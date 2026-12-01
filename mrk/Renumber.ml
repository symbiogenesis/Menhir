(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

open MrkAPI

module type S = sig
  include LR1_AUTOMATON
  include SilentConflictResolution.S with module G := Lr0.G
                                      and type node := node
end

module Run (A : S) = struct
open A.Lr0.G

let start_time =
  Time.start()

(* -------------------------------------------------------------------------- *)

(* Include the automaton [A]. Although this may seem surprising, almost every
   function in the description of [A] can be retained, unchanged. Only [n],
   [encode], and [decode] must be redefined, so as to get a new numbering of
   nodes. *)

(* All of the data that describes [A] is retained, including the description
   of the unreachable nodes. This is a memory leak, but it is acceptable
   because the unreachable nodes are not numerous. *)

include A

(* -------------------------------------------------------------------------- *)

(* Traverse the transitions of the LR(1) automaton and renumber its nodes. *)

module G = struct
  type t = A.node
  let foreach_root yield =
    ProductionMap.iter (fun _prod node -> yield node) A.entry
  let foreach_successor node yield =
    SymbolMap.iter (fun _symbol node -> yield node) (A.transitions node)
end

include GraphNumberingRec.ForNumberedType(A)(G)
  (* type t = A.node        *)
  (* n : int                *)
  (* encode : A.node -> int *)
  (* decode : int -> A.node *)

(* The function [encode] defined above consults a memoization table, twice.
   Yet, because the type of nodes is unchanged, every access to a table
   indexed by nodes, in every later phase, goes through [encode]. So, we
   tabulate it in an array indexed by the old node numbers, where an
   unreachable node is mapped to -1. If [encode] is applied to an unreachable
   node, we fall back on the original function, which fails. *)

let renumbering : int array =
  let renumbering = Array.make A.n (-1) in
  for i = 0 to n - 1 do
    renumbering.(A.encode (decode i)) <- i
  done;
  renumbering

let encode (node : A.node) : int =
  let i = renumbering.(A.encode node) in
  if i >= 0 then i else encode node

(* -------------------------------------------------------------------------- *)

(* Diagnostics. *)

let diagnostics c =
  if n < A.n then
    Report.log c
      "Only %d states remain after resolving shift/reduce conflicts."
      n

(* -------------------------------------------------------------------------- *)

let () =
  Time.stop start_time "Renumbering the reachable states"

end (* Run *)
