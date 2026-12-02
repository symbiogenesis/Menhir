(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

open StackLang

let empty, singleton, mem, (+), (-) =
  Reg.Set.(empty, singleton, mem, union, diff)

(* -------------------------------------------------------------------------- *)

(* [prune block query] computes the registers needed by the block [block] and,
   at the same time, transforms the block by removing DEF and (pure) PRIM
   instructions whose destination register is dead. *)

(* Because instructions inside a block do not have addresses, we cannot easily
   construct a table that maps each instruction to the set of used registers.
   Thus, we must recompute the set of needed registers, bottom-up, while we
   transform a block. This creates a redundancy between [needed] and [prune],
   which seems tolerable. Removing [needed] and keeping just [prune] would
   cause us to perform useless transformation work during the fixed point
   computation. *)

(* [prune] preserves sharing: when no instruction is removed or modified
   inside a block, this block itself is returned (as opposed to a copy of
   it). In each case below, the block that is returned in this situation is
   structurally equal to the block that would otherwise be constructed. *)

let prune block (query : label -> registers) : registers * block =
  let rec prune block0 =
    match block0 with
    | IPush (vs, cell, block) ->
        let used, block' = prune block in
        Value.registers vs + used,
        if block' == block then block0 else IPush (vs, cell, block')
    | IPop (ps, cell, block) ->
        let used, block' = prune block in
        (* We also prune POPs by replacing unused registers with wildcards. *)
        let ps' = Pattern.restrict used ps in
        used - Pattern.registers ps',
        if block' == block && ps' == ps then block0
        else IPop (ps', cell, block')
    | IPeek (ps, cell, block) ->
        let used, block' = prune block in
        let ps' = Pattern.restrict used ps in
        (* If all of the pruned patterns [ps'] are wildcards, then the PEEK
           instruction could be removed. We do not bother; we expect PEEKs
           to be rare anyway, and a PEEK whose destination registers are dead
           should in principle never appear. *)
        used - Pattern.registers ps',
        if block' == block && ps' == ps then block0
        else IPeek (ps', cell, block')
    | IDef (bs, block) ->
        let used, block' = prune block in
        (* This is where we prune unused definitions. *)
        let bs' = Bindings.restrict used bs in
        Bindings.codomain bs' + (used - Bindings.domain bs'),
        (* If no binding is removed, if the remainder of the block is
           unchanged, and if the smart constructor [Block.def] would
           perform no simplification, then this instruction is unchanged. *)
        if block' == block
        && Bindings.cardinal bs' = Bindings.cardinal bs
        && not (Bindings.is_empty bs')
        && (match block' with IDef _ -> false | _ -> true)
        then block0
        else Block.def bs' block'
    | IPrim (p, prim, block) ->
        let used, block' = prune block in
        let p' = Pattern.restrict1 used p in
        if Primitive.pure prim && p' = PWildcard then
          used, block'
        else
          Primitive.registers prim + (used - Pattern.registers [p']),
          if block' == block && p' == p then block0
          else IPrim (p', prim, block')
    | ITrace (trace, block) ->
        let used, block' = prune block in
        used,
        if block' == block then block0 else ITrace (trace, block')
    | IComment (comment, block) ->
        let used, block' = prune block in
        used,
        if block' == block then block0 else IComment (comment, block')
    | IDead _ ->
        empty,
        block0
    | IStop _ ->
        empty,
        block0
    | IReturn (_nt, v) ->
        Value.registers [v],
        block0
    | IJump label ->
        query label,
        block0
    | ICaseToken (r, branches, odefault) ->
        let used1, branches' = prune_branches prune_casetok_branch branches in
        let used2, odefault' =
          match odefault with
          | None ->
              empty, odefault
          | Some block ->
              let used, block' = prune block in
              used, if block' == block then odefault else Some block'
        in
        singleton r + used1 + used2,
        if branches' == branches && odefault' == odefault then block0
        else ICaseToken (r, branches', odefault')
    | ICaseTag (r, branches) ->
        let used, branches' = prune_branches prune_casetag_branch branches in
        singleton r + used,
        if branches' == branches then block0 else ICaseTag (r, branches')

  (* [prune_branches prune_branch branches] prunes a list of branches. It
     returns the union of the sets of registers that these branches need. *)

  and prune_branches : 'pat.
    ('pat * block -> registers * ('pat * block)) ->
    ('pat * block) list -> registers * ('pat * block) list
  = fun prune_branch branches ->
    match branches with
    | [] ->
        empty, branches
    | branch :: rest ->
        let used, branch' = prune_branch branch in
        let used', rest' = prune_branches prune_branch rest in
        used + used',
        if branch' == branch && rest' == rest then branches
        else branch' :: rest'

  and prune_casetok_branch ((tokpat, block) as branch) =
    let used, block' = prune block in
    match tokpat with
    | TokSingle (tok, r) ->
        (* If [r] is not used, then we can turn it into a wildcard pattern.
           This requires turning [TokSingle] into [TokMultiple], which is a
           bit weird, but works. *)
        if mem r used then
          used - singleton r,
          if block' == block then branch else (tokpat, block')
        else
          used,
          (TokMultiple (Grammar.TerminalSet.singleton tok), block')
    | TokMultiple _ ->
        used,
        if block' == block then branch else (tokpat, block')

  and prune_casetag_branch ((tagpat, block) as branch) =
    let used, block' = prune block in
    used,
    if block' == block then branch else (tagpat, block')

  in
  prune block

(* -------------------------------------------------------------------------- *)

(* Restore integer subtraction shadowed by [Reg.Set.diff] above. *)
let (-) = Stdlib.(-)

(* Fast block-summarized fixed-point computation using dense register IDs
   and bitsets ([WordBitSet] when <= 63 distinct registers, else [SparseBitSet]). *)

module RegTable = Hashtbl.Make(Reg)
module S = Bitsets.SparseBitSet
module W = Bitsets.WordBitSet
module IntMap = Map.Make(Int)

type transfer = {
  killed : S.t;
  conds : S.t IntMap.t;
}

let id_transfer =
  { killed = S.empty; conds = IntMap.empty }

type block_summary_s = {
  s_direct : S.t;
  s_plain : int array;
  s_killed : (int * S.t) array;
  s_cond : (int * S.t * (int * S.t) array) array;
}

module type BITSET = sig
  type t
  val empty : t
  val equal : t -> t -> bool
  val union : t -> t -> t
  val diff : t -> t -> t
  val mem : int -> t -> bool
end

module Solve (BS : BITSET) = struct
  module P = Fix.Prop.Set(BS)

  let solve n_blocks summaries =
    let module F = Fix.Fix.ForIntSegment(struct let n = n_blocks end)(P) in
    let rhs id query =
      let direct, plain, killed, cond = Array.unsafe_get summaries id in
      let acc = ref direct in
      for i = 0 to Array.length plain - 1 do
        acc := BS.union !acc (query (Array.unsafe_get plain i))
      done;
      for i = 0 to Array.length killed - 1 do
        let tid, k = Array.unsafe_get killed i in
        acc := BS.union !acc (BS.diff (query tid) k)
      done;
      for i = 0 to Array.length cond - 1 do
        let tid, k, cs = Array.unsafe_get cond i in
        let q = query tid in
        acc := BS.union !acc (BS.diff q k);
        for j = 0 to Array.length cs - 1 do
          let x, d = Array.unsafe_get cs j in
          if BS.mem x q then acc := BS.union !acc d
        done
      done;
      !acc
    in
    let needed = F.lfp rhs in
    Array.init n_blocks (fun id -> needed id)
end

module SolveW = Solve(W)
module SolveS = Solve(S)

let[@inline] sparse_to_word (s : S.t) : W.t =
  match S.view s with
  | S.N -> W.empty
  | S.C (0, w, rest) ->
      assert (S.is_empty rest);
      w
  | S.C _ ->
      assert false

let update program =
  if Label.Map.is_empty program.cfg then
    program
  else
    let n_blocks = Label.Map.cardinal program.cfg in
    let label_to_id = LabelTable.create n_blocks in
    let _, first_tblock = Label.Map.choose program.cfg in
    let tblocks = Array.make n_blocks first_tblock in
    let () =
      let id = ref 0 in
      Label.Map.iter (fun label tblock ->
        let i = !id in
        incr id;
        LabelTable.add label_to_id label i;
        Array.unsafe_set tblocks i tblock
      ) program.cfg
    in

    let reg_table = RegTable.create 64 in
    let id_to_reg = Vector.create () in
    let[@inline] reg_id (r : register) : int =
      try RegTable.find reg_table r
      with Not_found ->
        let id = Vector.length id_to_reg in
        RegTable.add reg_table r id;
        Vector.push id_to_reg r;
        id
    in
    let regset_to_s rs =
      Reg.Set.fold (fun r acc -> S.add (reg_id r) acc) rs S.empty
    in

    let[@inline] apply_reg t id =
      if S.mem id t.killed then
        match IntMap.find_opt id t.conds with
        | Some s -> s
        | None -> S.empty
      else
        S.singleton id
    in
    let apply_set t s =
      let base = S.diff s t.killed in
      if IntMap.is_empty t.conds then
        base
      else
        IntMap.fold (fun id d acc ->
          if S.mem id s then S.union acc d else acc
        ) t.conds base
    in
    let[@inline] kill_reg t id =
      {
        killed = S.add id t.killed;
        conds =
          if IntMap.is_empty t.conds then t.conds
          else IntMap.remove id t.conds;
      }
    in
    let kill_set t ks =
      if S.is_empty ks then
        t
      else
        {
          killed = S.union t.killed ks;
          conds =
            if IntMap.is_empty t.conds then t.conds
            else IntMap.filter (fun id _ -> not (S.mem id ks)) t.conds;
        }
    in
    let add_def_bindings t bs =
      if Bindings.is_empty bs then
        t
      else
        let dom, entries =
          Bindings.fold (fun r v (dom, entries) ->
            let rid = reg_id r in
            let rhs =
              match v with
              | VReg r' -> apply_reg t (reg_id r')
              | VTag _ | VUnit -> S.empty
            in
            S.add rid dom, (rid, rhs) :: entries
          ) bs (S.empty, [])
        in
        let conds =
          List.fold_left (fun conds (rid, rhs) ->
            if S.is_empty rhs then IntMap.remove rid conds
            else IntMap.add rid rhs conds
          ) t.conds entries
        in
        { killed = S.union t.killed dom; conds }
    in
    let add_pure_prim t r prim =
      let rid = reg_id r in
      let rhs = apply_set t (regset_to_s (Primitive.registers prim)) in
      let conds =
        if S.is_empty rhs then IntMap.remove rid t.conds
        else IntMap.add rid rhs t.conds
      in
      { killed = S.add rid t.killed; conds }
    in

    let summarize_block block =
      let direct = ref S.empty in
      let plain = ref [] in
      let killed = ref [] in
      let cond = ref [] in
      let rec walk t block =
        match block with
        | IPush (vs, _, b) ->
            List.iter (function
              | VReg r -> direct := S.union !direct (apply_reg t (reg_id r))
              | VTag _ | VUnit -> ()
            ) vs;
            walk t b
        | IPop (ps, _, b)
        | IPeek (ps, _, b) ->
            let ks =
              List.fold_left (fun acc p ->
                match p with
                | PWildcard -> acc
                | PReg r -> S.add (reg_id r) acc
              ) S.empty ps
            in
            walk (kill_set t ks) b
        | IDef (bs, b) ->
            walk (add_def_bindings t bs) b
        | IPrim (p, prim, b) ->
            if Primitive.pure prim then
              (match p with
               | PWildcard -> walk t b
               | PReg r -> walk (add_pure_prim t r prim) b)
            else begin
              let used_prim = regset_to_s (Primitive.registers prim) in
              direct := S.union !direct (apply_set t used_prim);
              let t =
                match p with
                | PWildcard -> t
                | PReg r -> kill_reg t (reg_id r)
              in
              walk t b
            end
        | ITrace (_, b)
        | IComment (_, b) ->
            walk t b
        | IDead _
        | IStop _ ->
            ()
        | IReturn (_, v) ->
            (match v with
             | VReg r -> direct := S.union !direct (apply_reg t (reg_id r))
             | VTag _ | VUnit -> ())
        | IJump label ->
            let tid =
              try LabelTable.find label_to_id label
              with Not_found ->
                Printf.eprintf "Argh! Cannot find label %s.\n%!" (Label.export label);
                assert false
            in
            if S.is_empty t.killed && IntMap.is_empty t.conds then
              plain := tid :: !plain
            else if IntMap.is_empty t.conds then
              killed := (tid, t.killed) :: !killed
            else
              cond := (tid, t.killed, Array.of_list (IntMap.bindings t.conds)) :: !cond
        | ICaseToken (r, branches, odefault) ->
            direct := S.union !direct (apply_reg t (reg_id r));
            (match odefault with None -> () | Some b -> walk t b);
            List.iter (fun (tokpat, b) ->
              match tokpat with
              | TokSingle (_, r') -> walk (kill_reg t (reg_id r')) b
              | TokMultiple _ -> walk t b
            ) branches
        | ICaseTag (r, branches) ->
            direct := S.union !direct (apply_reg t (reg_id r));
            List.iter (fun (_, b) -> walk t b) branches
      in
      walk id_transfer block;
      let s_plain =
        match !plain with
        | [] -> [||]
        | xs -> Array.of_list (List.sort_uniq Int.compare xs)
      in
      {
        s_direct = !direct;
        s_plain;
        s_killed = Array.of_list !killed;
        s_cond = Array.of_list !cond;
      }
    in

    (* Summarize every block and compute the fixed point, timed together. *)
    let results : Reg.Set.t array =
      Time.time "StackLang: computing needed registers" @@ fun () ->
      let summaries_s =
        Array.init n_blocks (fun id ->
          summarize_block (Array.unsafe_get tblocks id).block
        )
      in
      let n_regs = Vector.length id_to_reg in
      let reg_arr = Array.init n_regs (Vector.get id_to_reg) in
      if n_regs <= W.bound then begin
        let summaries_w =
          Array.map (fun s ->
            sparse_to_word s.s_direct,
            s.s_plain,
            Array.map (fun (tid, k) -> (tid, sparse_to_word k)) s.s_killed,
            Array.map (fun (tid, k, cs) ->
              (tid, sparse_to_word k,
               Array.map (fun (x, d) -> (x, sparse_to_word d)) cs)
            ) s.s_cond
          ) summaries_s
        in
        let sol = SolveW.solve n_blocks summaries_w in
        Array.map (fun w ->
          W.fold (fun id acc -> Reg.Set.add (Array.unsafe_get reg_arr id) acc) w Reg.Set.empty
        ) sol
      end else begin
        let summaries =
          Array.map (fun s ->
            s.s_direct, s.s_plain, s.s_killed, s.s_cond
          ) summaries_s
        in
        let sol = SolveS.solve n_blocks summaries in
        Array.map (fun s ->
          S.fold (fun id acc -> Reg.Set.add (Array.unsafe_get reg_arr id) acc) s Reg.Set.empty
        ) sol
      end
    in

    let needed label =
      Array.unsafe_get results (LabelTable.find label_to_id label)
    in

    (* Transform every block by pruning its dead DEF and PRIM instructions
       and by updating its [needed] field. *)
    let cfg =
      Time.time "StackLang: updating needed registers" @@ fun () ->
      Label.Map.mapi (fun _label tblock ->
        let needed, block = prune tblock.block needed in
        { tblock with needed; block }
      ) program.cfg
    in

    (* Done. *)
    { program with cfg }
