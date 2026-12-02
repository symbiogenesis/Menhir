(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

open Printf
open StackLang
let state = EmitStackLang.state

(* -------------------------------------------------------------------------- *)

(* Error reporting machinery. *)

(* Every error that is reported here is an internal error.
   These errors are supposed to occur in production. *)

type error = {
  (* The program that is being checked. *)
  error_program : program;
  (* The label of the block that is being checked. *)
  error_label : label;
  (* The instruction that is being checked. *)
  error_pc : block;
  (* The message that must be displayed. *)
  error_message : string;
}

exception Error of error

let fail error_program error_label error_pc error_message =
  let error = { error_program; error_label; error_pc; error_message } in
  raise (Error error)

let handle f x =
  try
    f x
  with Error error ->
    eprintf "StackLangCheck: internal error.\n";
    eprintf "%s" error.error_message;
    eprintf "\nInside %s, at this instruction:\n"
      (Label.export error.error_label);
    StackLangPrinter.ToChannel.instruction stderr error.error_pc;
    if true then begin
      eprintf "\n\nThis is the complete block:\n";
      StackLangPrinter.ToChannel.typed_block stderr
        (lookup error.error_program error.error_label)
    end;
    if true then begin
      eprintf "\n\nStates:\n";
      StackLangPrinter.ToChannel.states stderr error.error_program.states
    end;
    exit 1

(* -------------------------------------------------------------------------- *)

(* A StackLang program is well-formed if it contains no references to
   undefined registers or tags. *)

type wf_env = {
  (* The program that is being checked. *)
  program : program;
  (* The label of the block that is being checked. *)
  label : label;
  (* The instruction that is being checked. *)
  pc : block;
  (* The set of registers that are currently defined. *)
  registers : registers;
}

open Reg.Set

let wf_fail env format =
  Printf.ksprintf (fail env.program env.label env.pc) format

let wf_regs env required =
  (* Check that [required] is a subset of [env.registers]. *)
  let stray = diff required env.registers in
  if not (is_empty stray) then
    wf_fail env
      "Undefined register%s:\n\
      \  %s\n\
       The following registers are defined:\n\
      \  %s\n"
      (if cardinal stray > 1 then "s" else "")
      (print stray)
      (print env.registers)

let wf_reg env required =
  wf_regs env (singleton required)

let wf_tag env tag =
  if not (Tag.Map.mem tag env.program.states) then
    wf_fail env "Reference to an unknown tag: %s\n"
      (Tag.print tag)

let wf_tagpat env (TagSingle tag) =
  wf_tag env tag

let wf_value env v =
  match v with
  | VTag tag ->
      wf_tag env tag
  | VReg r ->
      wf_reg env r
  | VUnit ->
      ()

let wf_values env vs =
  List.iter (wf_value env) vs

let def rs p =
  match p with
  | PWildcard ->
      rs
  | PReg r ->
      (* Check that no name is bound twice by a pattern. *)
      assert (not (mem r rs));
      add r rs

let defs rs ps =
  List.fold_left def rs ps

let defs env ps =
  (* The newly defined registers are the previously defined registers
     plus the registers defined by the patterns [ps]. *)
  { env with registers = union env.registers (defs empty ps) }

let wf_bindings env bs =
  (* Check the codomain. *)
  Bindings.iter (fun _r v -> wf_value env v) bs;
  (* Extend the set [rs] with the domain. *)
  { env with registers = union env.registers (Bindings.domain bs) }

let wf_prim env p =
  match p with
  | PrimLexerCall vs ->
      List.iter (wf_value env) vs
  | PrimOCamlFieldAccess (v, _) ->
      wf_value env v
  | PrimOCamlAction (bs, _prod, action) ->
      let env = wf_bindings env bs in
      let vars = import (Action.vars action) in
      wf_regs env vars
  | PrimDump v ->
      wf_value env v

let def_tokpat env tokpat =
  match tokpat with
  | TokSingle (_, r) ->
      defs env [PReg r]
  | TokMultiple _ ->
      env

let rec wf_block env block =
  let env = { env with pc = block } in
  match block with
  | IPush (vs, _cell, block) ->
      wf_values env vs;
      wf_block env block
  | IPop (ps, _cell, block)
  | IPeek (ps, _cell, block) ->
      let env = defs env ps in
      wf_block env block
  | IDef (bs, block) ->
      let env = wf_bindings env bs in
      wf_block env block
  | IPrim (p, prim, block) ->
      wf_prim env prim;
      let env = defs env [p] in
      wf_block env block
  | ITrace (_, block) ->
      wf_block env block
  | IComment (_, block) ->
      wf_block env block
  | IDead _
  | IStop _ ->
      ()
  | IReturn (_nt, v) ->
      wf_value env v
  | IJump label' ->
      (* Check that every register that is needed at the destination label
         is defined here. *)
      wf_regs env (lookup env.program label').needed
  | ICaseToken (r, branches, odefault) ->
      wf_reg env r;
      List.iter (wf_tokbranch env) branches;
      Option.iter (wf_block env) odefault
  | ICaseTag (r, branches) ->
      wf_reg env r;
      List.iter (wf_tagbranch env) branches

and wf_tokbranch env (tokpat, block) =
  let env = def_tokpat env tokpat in
  wf_block env block

and wf_tagbranch env (tagpat, block) =
  wf_tagpat env tagpat;
  wf_block env block

(* [wf_tblock program label tblock] checks the block [tblock] at address
   [label]. The set of registers needed by this block is used to initialize
   the environment. *)

let wf_tblock program label { block; needed } =
  let pc = block
  and registers = needed in
  let env = { program; label; pc; registers } in
  wf_block env block

let wf program =
  Time.time "StackLang: checking well-formedness" @@ fun () ->
  Label.Map.iter (wf_tblock program) program.cfg

let wf program =
  handle wf program;
  program

(* -------------------------------------------------------------------------- *)

(**We keep track of the potential synchronization between the stack and the
   current state, which is held in the special register [state]. At any time,
   we are in one of three possible situations:

   - [Synced k] means that [state] is consistent with the stack that existed
     before the [k] most recent stack cells were pushed. In particular,
     [Sync 0] means that [state] is consistent with the stack.

   - [Constant tag] means that [state] definitely contains [tag].
     It is not necessarily consistent with the stack.

   - [Unknown] means that [state] is neither known nor consistent with the
     stack.

   The [state] register is not necessarily live everywhere, but that is not
   a problem. We can reason about its value, regardless of whether this value
   is used in the future. *)
type sync =
  | Synced of int
  | Constant of tag
  | Unknown

module Sync = struct

  let push sync =
    match sync with
    | Synced k ->
        Synced (k + 1)
    | Constant _
    | Unknown ->
        (* If the current state was known, it remains known. *)
        (* If it was unknown, it remains unknown. *)
        sync

  let pop sync =
    match sync with
    | Synced k ->
        (* In state [Sync 0], popping a cell off the stack destroys the
           synchronization between the current state and the stack. It can be
           restored by a POP instruction that assigns [state]. *)
        if k > 0 then Synced (k - 1) else Unknown
    | Constant _
    | Unknown ->
        (* If the current state was known, it remains known. *)
        (* If it was unknown, it remains unknown. *)
        sync

  let def bs sync =
    if Bindings.mem state bs then
      match Bindings.apply bs (VReg state) with
      | VTag tag ->
          Constant tag
      | VReg _ ->
          (* An assignment of the register [state] to itself is eliminated
             by the smart constructor [Bindings.assign], and we never move
             another register into [state], so this case cannot arise. *)
          assert false
      | _ ->
          assert false
    else
      sync

  let print sync =
    match sync with
    | Synced k ->
        sprintf "unknown state; synced with the stack at depth %d" k
    | Constant tag ->
        sprintf "known state: %s" (Tag.print tag)
    | Unknown ->
        sprintf "unknown state; unsynced"

end

(* -------------------------------------------------------------------------- *)

(* A table of the tags that exist in the program. It is built once per
   invocation of [wt] and allows [casetag] instructions to be examined
   efficiently. *)

(* A hash table keyed by [(lower, final)], avoiding polymorphic [=] and
   [Hashtbl.hash] on [Invariant.shape] because [cell.states] is a [Lazy.t]
   that can be [lazy (assert false)] (created by [Invariant.clobber]). *)

module ShapeFinalTbl = Hashtbl.Make (struct
  type t = Invariant.shape * final

  let equal (sh1, f1) (sh2, f2) =
    Option.equal Grammar.Nonterminal.equal f1 f2 &&
    let n = Invariant.length sh1 in
    n = Invariant.length sh2 &&
    let rec loop i =
      i = n ||
      (Invariant.similar (Invariant.get sh1 i) (Invariant.get sh2 i) &&
       loop (i + 1))
    in
    loop 0

  let hash (sh, f) =
    let h =
      ref (match f with None -> -1 | Some nt -> Grammar.Nonterminal.encode nt)
    in
    for i = 0 to Invariant.length sh - 1 do
      let cell = Invariant.get sh i in
      let symbol_code =
        match Invariant.symbol cell with
        | Grammar.Symbol.T t ->
            Grammar.Terminal.encode t lsl 1
        | Grammar.Symbol.N nt ->
            (Grammar.Nonterminal.encode nt lsl 1) lor 1
      in
      let cell_code =
        (symbol_code lsl 1) lor (if Invariant.holds_state cell then 1 else 0)
      in
      h := !h * 65599 + cell_code
    done;
    !h land max_int
end)

type dead_entry = {
  dead_bits : Bytes.t;
  dead_count : int;
  dead_tags : (int * tag) list;
}

type table = {
  (* A function that is equivalent to [lookup program]. *)
  find : label -> typed_block;
  (* An array, indexed by [Tag.encode tag], which contains the same
     information as the map [program.states]. An entry is [None] if
     the corresponding tag does not exist. *)
  info : (tag * block_type) option array;
  (* A scratch array of Boolean marks, also indexed by [Tag.encode tag].
     It is used (and reset) by [wt_casetag]. Outside [wt_casetag], no tag
     is marked. *)
  mark : Bytes.t;
  (* A memoization table mapping [(lower, final)] to the precomputed set
     of provably dead tags in [info]. *)
  dead_cache : dead_entry ShapeFinalTbl.t;
}

let unmarked, marked =
  '\000', '\001'

let make_table program : table =
  let n =
    match Tag.Map.max_binding_opt program.states with
    | None ->
        0
    | Some (tag, _) ->
        Tag.encode tag + 1
  in
  let info = Array.make n None in
  Tag.Map.iter (fun tag bty ->
    info.(Tag.encode tag) <- Some (tag, bty)
  ) program.states;
  let mark = Bytes.make n unmarked in
  let find = index program in
  let dead_cache = ShapeFinalTbl.create 64 in
  { find; info; mark; dead_cache }

(* The type-checking environment. *)

type wt_env = {
  (* The program that is being checked. *)
  program : program;
  (* The table of the tags that exist in the program. *)
  table : table;
  (* The label of the block that is being checked. *)
  label : label;
  (* The instruction that is being checked. *)
  mutable pc : block;
}

open Invariant

let wt_fail env format =
  Printf.ksprintf (fail env.program env.label env.pc) format

(* [wt_invariant env tag] is equivalent to [invariant env.program tag]. It
   uses the table [env.table], which is faster than a lookup in the map
   [env.program.states]. If the tag [tag] does not exist, it falls back on
   [invariant], which fails. *)

let wt_invariant env tag : block_type =
  let info = env.table.info in
  let i = Tag.encode tag in
  if i >= 0 && i < Array.length info then
    match Array.unsafe_get info i with
    | Some (_, bty) ->
        bty
    | None ->
        invariant env.program tag
  else
    invariant env.program tag

(* -------------------------------------------------------------------------- *)

(* The type-checker. *)

type direction =
  Push | Pop

let direction = function
  | Push ->
      "pushed value"
  | Pop ->
      "popped pattern"

(* Extracting the head of a list, which must be nonempty. *)

let[@inline] wt_uncons d kind env xs =
  match xs with
  | x :: xs ->
      x, xs
  | [] ->
      wt_fail env "Missing %s in %s.\n" kind (direction d)

(* Checking that a list is empty. *)

let[@inline] wt_unnil d env vs =
  match vs with
  | _ :: _ ->
      wt_fail env "Too many fields in %s.\n" (direction d)
  | [] ->
      ()

let wt_subtype env actual_stack actual_final context target =

  (* 1. Stacks. *)

  let expected = target.stack in
  let fail message =
    wt_fail env
      "Failed stack subtype check (%s) : %s\n\
       Actual shape:%s\n\
       Expected shape:%s\n"
      context
      message
      (show_shape actual_stack)
      (show_shape expected)
  in
  let n1, n2 = length actual_stack, length expected in
  if n1 < n2 then
    fail (sprintf "%i known cells; %i expected cells." n1 n2)
  else
    for i = 1 to n2 do
      if not ((similar (get actual_stack (n1 - i)) (get expected (n2 - i)))) then
        fail (sprintf "the cells at depth %d differ." i)
    done
  ;

  (* Finals. *)

  let actual, expected = target.final, actual_final in
  if not (Final.sub actual expected) then
    wt_fail env
      "Failed final subtype check (%s).\n\
       Actual final : %s\n\
       Expected final : %s\n"
      context
      (StackLangPrinter.ToString.final actual)
      (StackLangPrinter.ToString.final expected)

(* [wt_sync env stack final sync] checks that the stack and the current state are in sync. *)

let wt_sync env stack final sync =
  match sync with
  | Synced k ->
      (* [Synced 0] is great. [Synced k], where [k] is nonzero, is an error. *)
      if k <> 0 then
        wt_fail env "The state and stack are out of sync (%d).\n" k
  | Constant tag ->
      (* The current state is known to be [tag]. Check that the current
         stack is consistent with the shape predicted by the invariant
         for this state. If so, we are effectively also [Sync 0], and
         we are happy. *)
      wt_subtype env stack final "sync check" (wt_invariant env tag)
  | Unknown ->
      wt_fail env
        "The state and stack are out of sync (and the state is unknown).\n"

(* [wt_push_state env stack final sync v] checks that it is permitted to push
   the value [v], which represents a state, into a new cell on top of the
   current stack. *)

let wt_push_state env stack final sync v =
  let sync' =
    match v with
    | VTag tag ->
        Constant tag
    | VReg r ->
        assert (r = state);
        sync
    | VUnit ->
        assert false
  in
  wt_sync env stack final sync'

(* [wt_pop_state sync p] checks that it is permitted to pop the pattern [p],
   which represents a state, out of the top stack cell. It returns the updated
   [sync] reflecting a possible assignment to the [state] register. *)

let[@inline] wt_pop_state sync p =
  match p with
  | PReg r ->
      assert (r = state);
      Synced 0
  | PWildcard ->
      Sync.pop sync

(* [wt_push env stack final sync vs cell] checks that it is permitted to push
   a cell whose fields are the values [vs]. *)

let wt_push env stack final sync vs cell =
  let d = Push in
  let vs =
    if holds_state cell then
      let x, vs = wt_uncons d "state" env vs in
      wt_push_state env stack final sync x;
      vs
    else vs
  in
  let vs = if holds_semv cell then snd (wt_uncons d "semantic value" env vs) else vs in
  let vs = if holds_startp cell then snd (wt_uncons d "start position" env vs) else vs in
  let vs = if holds_endp cell then snd (wt_uncons d "end position" env vs) else vs in
  wt_unnil d env vs

(* [wt_pop env sync ps cell] checks that it is permitted to pop a cell using
   the patterns [ps]. *)

let wt_pop env sync ps cell =
  let d = Pop in
  let sync, ps =
    if holds_state cell then
      let p, ps = wt_uncons d "state" env ps in
      wt_pop_state sync p, ps
    else sync, ps
  in
  let ps = if holds_semv cell then snd (wt_uncons d "semantic value" env ps) else ps in
  let ps = if holds_startp cell then snd (wt_uncons d "start position" env ps) else ps in
  let ps = if holds_endp cell then snd (wt_uncons d "end position" env ps) else ps in
  wt_unnil d env ps;
  sync

(* [wt_peek env ps cell] checks that it is permitted to peek at a cell using
   the patterns [ps]. *)

let wt_peek env ps cell =
  assert (not (Pattern.occurs state ps));
  let d = Pop in
  let ps = if holds_state cell then snd (wt_uncons d "state" env ps) else ps in
  let ps = if holds_semv cell then snd (wt_uncons d "semantic value" env ps) else ps in
  let ps = if holds_startp cell then snd (wt_uncons d "start position" env ps) else ps in
  let ps = if holds_endp cell then snd (wt_uncons d "end position" env ps) else ps in
  wt_unnil d env ps

(* [wt_similar env expected actual] checks that the cell shapes [expected]
   and [actual] are similar. It returns one of them. *)

let wt_similar env expected actual =
  if not (Invariant.similar expected actual) then
    wt_fail env "Cell shape mismatch"
  else
    expected

(* [compatible sh1 sh2] determines whether the meet of the shapes [sh1] and
   [sh2] exists. It is equivalent to [meet sh1 sh2 <> None], but allocates no
   memory. By definition of [meet], this is the case if and only if [sh1] and
   [sh2] are pointwise similar on a suffix whose length is the length of the
   shortest shape. The index [i] is a depth: depth 1 is the top of the stack. *)

let rec compatible sh1 n1 sh2 n2 i n =
  n < i ||
  similar (get sh1 (n1 - i)) (get sh2 (n2 - i)) &&
  compatible sh1 n1 sh2 n2 (i + 1) n

let compatible sh1 sh2 =
  let n1, n2 = length sh1, length sh2 in
  compatible sh1 n1 sh2 n2 1 (if n1 < n2 then n1 else n2)

(* [wt_dead lower final bty] determines whether a branch in a [casetag]
   instruction is provably dead. [lower] is the part of the current stack with
   which the [state] register is in sync; [final] is the current final type;
   [bty] is the block type associated with the tag that guards this branch.
   The branch is provably dead if and only if one of [meet lower bty.stack]
   and [Final.lub final bty.final] is undefined. This function allocates no
   memory; it is used to examine the (many) branches of a [casetag]
   instruction that are dead. Its agreement with [meet] and [Final.lub] is
   verified in [wt_casetag_branch] every time an explicit branch is examined:
   always when [wt_dead] returns [false], and in development builds when it
   returns [true]. *)

let wt_dead lower final bty =
  not (compatible lower bty.stack && Final.compatible final bty.final)

(* [get_dead table lower final] returns the precomputed dead-tag summary for
   [(lower, final)], computing and caching it on first query. [dead_tags] is
   stored in ascending tag-index order so iterating over it and prepending
   yields decreasing tag-index order. *)

let get_dead table lower final : dead_entry =
  let key = (lower, final) in
  try
    ShapeFinalTbl.find table.dead_cache key
  with Not_found ->
    let info = table.info in
    let n = Array.length info in
    let dead_bits = Bytes.make n '\000' in
    let dead_count = ref 0 in
    let dead_tags = ref [] in
    for i = 0 to n - 1 do
      match info.(i) with
      | Some (tag, bty) ->
          if wt_dead lower final bty then begin
            Bytes.unsafe_set dead_bits i '\001';
            incr dead_count;
            dead_tags := (i, tag) :: !dead_tags
          end
      | None ->
          ()
    done;
    let entry = {
      dead_bits;
      dead_count = !dead_count;
      dead_tags = List.rev !dead_tags;
    } in
    ShapeFinalTbl.add table.dead_cache key entry;
    entry

(* [wt_block env block] type-checks the block [block]. It returns a new block,
   where provably dead branches in [casetag] instructions have been removed. *)

(* [wt_block] preserves sharing: if no branch is marked dead inside the
   block [block], then [block] itself is returned. This is the common case:
   the program is checked several times, and (except in [casetag]
   instructions, the first time they are checked) it is not modified. *)

let rec wt_block env stack final sync block0 : block =
  env.pc <- block0;
  match block0 with

  | IPush (vs, cell, block) ->
      (* Check that the values [vs] match the description [cell] and that
         it is permitted to push such a cell onto the stack. *)
      wt_push env stack final sync vs cell;
      let block' = wt_block env (push stack cell) final (Sync.push sync) block in
      if block' == block then block0 else IPush (vs, cell, block')

  | IPop (ps, expected, block) ->
      (* Check that it is possible to pop one cell, and find out about
         its shape. *)
      if length stack = 0 then
        wt_fail env "Unsafe pop (%s).\n" (Sync.print sync);
      let actual = top stack in
      (* Check that the cell shapes [expected] and [actual] match. *)
      let cell = wt_similar env expected actual in
      (* Check that the patterns [ps] match the description [cell]. *)
      let sync' = wt_pop env sync ps cell in
      let block' = wt_block env (pop stack) final sync' block in
      if block' == block && cell == expected then block0
      else IPop (ps, cell, block')

  | IPeek (ps, expected, block) ->
      if length stack = 0 then
        wt_fail env "Unsafe peek (%s).\n" (Sync.print sync);
      let actual = top stack in
      (* Check that the cell shapes [expected] and [actual] match. *)
      let cell = wt_similar env expected actual in
      (* We do not allow the [state] register to be written by PEEK.
         As a result, [sync] is not affected. *)
      wt_peek env ps cell;
      let block' = wt_block env stack final sync block in
      if block' == block && cell == expected then block0
      else IPeek (ps, cell, block')

  | IDef (bs, block) ->
      let sync' = Sync.def bs sync in
      let block' = wt_block env stack final sync' block in
      if block' == block then block0 else IDef (bs, block')

  | IJump label ->
      let tblock = env.table.find label in
      wt_jump env stack final sync "jump" tblock;
      block0

  | ICaseTag (r, branches) ->
      assert (r = state);
      let branches' = wt_casetag env stack final sync branches in
      if branches' == branches then block0 else ICaseTag (r, branches')

  | IPrim (p, prim, block) ->
      assert (not (Pattern.occurs state [p]));
      let block' = wt_block env stack final sync block in
      if block' == block then block0 else IPrim (p, prim, block')

  | IReturn (nt, _v) ->
      (* If this function contains a [return] instruction, then it cannot
         be polymorphic in its final type. So, the final type cannot be
         [None]. In fact, it must be [Some nt]. *)
      let expected = Some nt in
      if expected <> final then
        wt_fail env "Final type mismatch at RET: expected %s, got %s.\n"
          (StackLangPrinter.ToString.final final)
          (StackLangPrinter.ToString.final expected)
      ;
      block0

  | IDead `Static ->
      wt_fail env "IDead `Static must not be used outside ICaseTag.\n"

  | IDead `Dynamic
  | IStop _ ->
      block0

  | ITrace (t, block) ->
      let block' = wt_block env stack final sync block in
      if block' == block then block0 else ITrace (t, block')

  | IComment (content, block) ->
      let block' = wt_block env stack final sync block in
      if block' == block then block0 else IComment (content, block')

  | ICaseToken (r, branches, odefault) ->
      (* Transform [odefault] first, then [branches] from left to right,
         matching [Block.map]. *)
      let odefault' =
        match odefault with
        | None -> odefault
        | Some block ->
            let block' = wt_block env stack final sync block in
            if block' == block then odefault else Some block'
      in
      let branches' = wt_tokbranches env stack final sync branches in
      if branches' == branches && odefault' == odefault then
        block0
      else
        ICaseToken (r, branches', odefault')

and wt_tokbranches env stack final sync branches =
  match branches with
  | [] ->
      branches
  | ((pat, block) as branch) :: rest ->
      let block' = wt_block env stack final sync block in
      let rest' = wt_tokbranches env stack final sync rest in
      if block' == block && rest' == rest then branches
      else
        let branch' = if block' == block then branch else (pat, block') in
        branch' :: rest'

(* [wt_jump env stack final sync context tblock] checks a jump to the typed block
   [tblock]. *)

and wt_jump env stack final sync context tblock =
  (* Retrieve the type of the target block. *)
  let target = tblock.block_type in
  (* Check that this jump is permitted. *)
  wt_subtype env stack final context target;
  (* If the [state] register is needed by this block, then check that the
     current state and current stack are in sync. Indeed, our convention is
     that, at the beginning of every block, they must be in sync. *)
  if mem state tblock.needed then
    wt_sync env stack final sync

(* [wt_casetag] checks an [ICaseTag] instruction. *)

and wt_casetag env stack final sync branches : tagbranch list =
  match sync with

  | Synced k ->
      (* This [ICaseTag] instruction inspects the [state] register,
         which is known to be consistent with the stack, provided
         the [k] topmost stack cells are disregarded. *)
      assert (k <= length stack);
      let lower, upper = split stack k in

      let { dead_bits; dead_count; dead_tags } =
        get_dead env.table lower final
      in

      (* Check the explicit branches. A branch whose body is [IDead `Dynamic]
         after this check is made implicit, for the sake of compactness. *)
      let explicit =
        trim (
          wt_casetag_branches env lower upper final sync dead_bits branches
        )
      in

      if dead_count = 0 then
        explicit
      else begin
        let { mark; _ } = env.table in
        let marked_dead = ref 0 in
        List.iter (fun (TagSingle tag, _) ->
          let idx = Tag.encode tag in
          if Bytes.unsafe_get mark idx = unmarked then begin
            Bytes.unsafe_set mark idx marked;
            if Bytes.unsafe_get dead_bits idx <> '\000' then
              incr marked_dead
          end
        ) branches;
        let accu = ref explicit in
        if !marked_dead < dead_count then
          List.iter (fun (i, tag) ->
            if Bytes.unsafe_get mark i = unmarked then
              accu := (TagSingle tag, IDead `Static) :: !accu
          ) dead_tags;
        List.iter (fun (TagSingle tag, _) ->
          Bytes.unsafe_set mark (Tag.encode tag) unmarked
        ) branches;
        !accu
      end

  | Constant tag ->
      (* This [ICaseTag] instruction inspects the [state] register,
         whose value is statically known to be [tag]. This is illegal. *)
      wt_fail env "Case analysis on a statically known state (%s).\n"
        (Tag.print tag)

  | Unknown ->
      wt_fail env "Case analysis on an unknown and unsynced state.\n"

and wt_casetag_branches env lower upper final sync dead_bits branches =
  match branches with
  | [] ->
      branches
  | branch :: rest ->
      let branch' = wt_casetag_branch env lower upper final sync dead_bits branch in
      let rest' = wt_casetag_branches env lower upper final sync dead_bits rest in
      if branch' == branch && rest' == rest then branches
      else branch' :: rest'

(* [wt_casetag_branch] checks one explicit branch in an [ICaseTag]
   instruction. The current stack is [append lower upper], where [upper]
   represents the top [k] stack cells, and where [sync] is [Synced k].
   [final] is the current final type. [dead_bits] is the cached bitmask of
   provably dead tags for [(lower, final)]. *)

and wt_casetag_branch env lower upper final sync dead_bits branch : tagbranch =
  let (tagpat, block) = branch in
  let TagSingle tag = tagpat in
  let bty = wt_invariant env tag in
  if Bytes.unsafe_get dead_bits (Tag.encode tag) <> '\000' then begin
    assert (
      Profile.release ||
      match meet lower bty.stack, Final.lub final bty.final with
      | None, _ | _, None -> true
      | Some _, Some _ -> false
    );
    match block with
    | IDead `Static ->
        branch
    | _ ->
        tagpat, IDead `Static
  end
  else begin
    assert (
      Profile.release ||
      match meet lower bty.stack, Final.lub final bty.final with
      | Some _, Some _ -> true
      | None, _ | _, None -> false
    );
    (* [dead_bits] already guarantees [meet lower bty.stack <> None] and
       [Final.lub final bty.final <> None], so compute the refined stack
       shape and final type without calling [clobber] or [Array.append]
       when [upper] is empty. *)
    let lower' = if length lower < length bty.stack then bty.stack else lower in
    let stack = if length upper = 0 then lower' else append lower' upper in
    let final' = match final with None -> bty.final | Some _ -> final in
    let block' = wt_block env stack final' sync block in
    if block' == block then branch else (tagpat, block')
  end

(* [wt] checks a program. *)

let wt program =
  Time.time "StackLang: checking well-typedness" @@ fun () ->
  let table = make_table program in
  let updates = ref [] in
  Label.Map.iter (fun label tblock ->
    let { block; block_type; _ } = tblock in
    let env = { program; table; label; pc = block } in
    let block' = wt_block env block_type.stack block_type.final (Synced 0) block in
    if block' != block then
      updates := (label, { tblock with block = block' }) :: !updates
  ) program.cfg;
  match !updates with
  | [] -> program
  | us ->
      let cfg =
        List.fold_left (fun cfg (label, tblock) ->
          Label.Map.add label tblock cfg
        ) program.cfg us
      in
      { program with cfg }

let wt program =
  handle wt program
