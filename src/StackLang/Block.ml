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

(* -------------------------------------------------------------------------- *)

(* Constructors. *)

let def bs block =
  if Bindings.is_empty bs then
    block
  else
    match block with
    | IDef (bs', block) ->
        IDef (Bindings.seq bs bs', block)
    | _ ->
        IDef (bs, block)

let assign ps vs block =
  def (Bindings.assign ps vs) block

(* -------------------------------------------------------------------------- *)

(* Partial evaluation. *)

let rec select_branch tag branches =
  match branches with
  | (TagSingle tag', block) :: _ when tag = tag' ->
      block
  | _ :: branches ->
      select_branch tag branches
  | [] ->
      raise Not_found

(* -------------------------------------------------------------------------- *)

(* Visitors. *)

(* The transformation functions that follow preserve sharing: if a list, a
   branch, or a block is transformed into itself, then the original object
   is returned, and no memory is allocated. Because most program
   transformations leave most blocks unchanged, this avoids producing (and
   promoting to the major heap) a fresh copy of the whole program in each
   transformation pass. *)

let rec map_shared f xs =
  match xs with
  | [] ->
      xs
  | x :: rest ->
      (* The elements are transformed from left to right. *)
      let x' = f x in
      let rest' = map_shared f rest in
      if x' == x && rest' == rest then xs else x' :: rest'

let branch_map_shared f ((pat, block) as branch) =
  let block' = f block in
  if block' == block then branch else (pat, block')

let map f block0 =
  match block0 with
  | IPush (vs, cell, block) ->
      let block' = f block in
      if block' == block then block0 else IPush (vs, cell, block')
  | IPop (ps, cell, block) ->
      let block' = f block in
      if block' == block then block0 else IPop (ps, cell, block')
  | IPeek (ps, cell, block) ->
      let block' = f block in
      if block' == block then block0 else IPeek (ps, cell, block')
  | IDef (bs, block) ->
      let block' = f block in
      if block' == block then block0 else IDef (bs, block')
  | IPrim (r, prim, block) ->
      let block' = f block in
      if block' == block then block0 else IPrim (r, prim, block')
  | ITrace (t, block) ->
      let block' = f block in
      if block' == block then block0 else ITrace (t, block')
  | IComment (content, block) ->
      let block' = f block in
      if block' == block then block0 else IComment (content, block')
  | IDead _
  | IStop _
  | IReturn _
  | IJump _ ->
      block0
  | ICaseToken (r, branches, odefault) ->
      (* The default branch is transformed first, then the other branches,
         from left to right. (This order matters when [f] has a side effect,
         such as creating a label.) *)
      let odefault' =
        match odefault with
        | None ->
            odefault
        | Some block ->
            let block' = f block in
            if block' == block then odefault else Some block'
      in
      let branches' = map_shared (branch_map_shared f) branches in
      if branches' == branches && odefault' == odefault then
        block0
      else
        ICaseToken (r, branches', odefault')
  | ICaseTag (r, branches) ->
      let branches' = map_shared (branch_map_shared f) branches in
      if branches' == branches then block0 else ICaseTag (r, branches')

let iter f block =
  match block with
  | IPush (_, _, block)
  | IPop (_, _, block)
  | IPeek (_, _, block)
  | IDef (_, block)
  | IPrim (_, _, block)
  | ITrace (_, block)
  | IComment (_, block)
      -> f block
  | IDead _
  | IStop _
  | IReturn _
  | IJump _
      -> ()
  | ICaseToken (_, branches, odefault) ->
      List.iter (branch_iter f) branches;
      Option.iter f odefault
  | ICaseTag (_, branches) ->
      List.iter (branch_iter f) branches

let rec jumps yield block =
  match block with
  | IPush (_, _, block)
  | IPop (_, _, block)
  | IPeek (_, _, block)
  | IDef (_, block)
  | IPrim (_, _, block)
  | ITrace (_, block)
  | IComment (_, block) ->
      jumps yield block
  | IDead _
  | IStop _
  | IReturn _ ->
      ()
  | IJump label ->
      yield false label
  | ICaseToken (_, branches, oblock) ->
      List.iter (branch_iter (jumps yield)) branches;
      Option.iter (jumps yield) oblock
  | ICaseTag (_, branches) ->
      (* We are now inside a CASEtag. *)
      let yield _incasetag target = yield true target in
      List.iter (branch_iter (jumps yield)) branches

let successors yield block =
  jumps (fun _incasetag label -> yield label) block
