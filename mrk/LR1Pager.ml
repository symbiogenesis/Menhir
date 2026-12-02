(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

(* This module implements the construction of an LR(1) automaton following a
   version of Pager's algorithm. *)

(* This is a complete re-implementation of Pager's algorithm, by FranÃ§ois
   Pottier, on 2020/01/31, following a suggestion by Jacques-Henri Jourdan.
   Our previous implementation of Pager's algorithm exhibited a rare bug that
   could create artificial (unexplainable) conflicts; see issue #21 at
   https://gitlab.inria.fr/fpottier/menhir/issues/21 . *)

(* This code can be viewed as a variant of [LR1Canonical]. However, there, the
   algorithm is just a traversal of a well-defined graph, whereas here, the
   situation is more complex. Indeed, when the algorithm asks the question:

   * What state should be the target of the transition labeled [symbol] out of
   the state [state]?

   the answer *depends on which states have been discovered so far*. In fact,
   the answer to this question can involve an arbitrary choice, as there are
   sometimes several acceptable target states. So, the first phase of our
   algorithm resembles a graph traversal, but the graph's "edges" depend on
   the history of the traversal itself. *)

(* The algorithm is in two phases: a nonstandard graph traversal, followed
   with a standard graph traversal. *)

(* The first traversal is concerned solely with discovering states; it follows
   edges, but does not actually construct them in memory. This traversal can
   discover more states than will be present in the automaton at the end:
   indeed, some states that are discovered along the way can later become
   unreachable, as they are subsumed by larger states, and the graph's edges
   change over time. *)

(* The second traversal determines which states are actually reachable,
   therefore present in the final automaton. It numbers these states. *)

(* This implementation of Pager's algorithm is more flexible than our previous
   implementation in a subtle and interesting way. This explains why issue #21
   was present and is now fixed. Imagine that the state B is created as a
   successor of A along some symbol [symbol]. (The previous algorithm would
   install an edge of A to B.) Now, imagine that, for some reason, the state A
   is subsumed by a larger state A', and for some independent reason, the
   state B is subsumed by a larger state B'. (The previous algorithm would
   grow the two states in place.) Now, the transition out of A' along [symbol]
   must be examined, and it is quite possible that its target B'' is
   incompatible with B', that is, the union of B' and B'' has a conflict that
   does not exist in the canonical automaton. In that case, the previous
   algorithm had painted itself into a corner; there was no way of detecting
   or avoiding this artificial conflict. The new algorithm, on the other hand,
   simply decides that the transition out of A' along [symbol] cannot lead to
   B' and must instead lead to B'' (or to a state that subsumes B''). Indeed,
   the new algorithm does not commit early to which states or edges will exist
   once the dust settles down. *)

open MrkAPI

module Make (Lr0 : LR0)
(X : sig val construction_mode : [`Pager | `InclusionOnly] end)
= struct
module Lr0 = Lr0
open Lr0.G

type lr0state =
  Lr0.node

type lr1state =
  Lr0.ALR1.t

(* -------------------------------------------------------------------------- *)

(* Give an implicit definition of the graph that we wish to traverse. *)

module G = struct

  let foreach_root f =
    Lr0.entry |> ProductionMap.iter @@ fun _prod (c : lr0state) ->
    f (Lr0.ALR1.start c)

  let foreach_successor (state : lr1state) f =
    Lr0.ALR1.foreach_successor state f

end

(* -------------------------------------------------------------------------- *)

(* Families of LR(1) states sharing the same LR(0) core. *)

(* We expect these families to have very few elements (usually zero or one,
   rarely more), as the automaton produced by Pager's algorithm will have only
   marginally more states than the LALR automaton. Representing each family as
   a list sorted in strictly increasing [Lr0.ALR1.compare] order avoids AVL
   tree allocations, closure allocations, and exception-based early exits. *)

(* Within each family [families.(c)], all states have the same core [c], no
   two states subsume each other, and no two states are compatible with each
   other. (Two states in the subsumption relation are also compatible, so the
   latter statement is stronger.) *)

let families : lr1state list array =
  Lr0.init @@ fun _ -> []

let[@inline] get_families (c : lr0state) =
  let i = Lr0.encode c in
  Array.unsafe_get families i

let[@inline] set_families (c : lr0state) (ss : lr1state list) =
  let i = Lr0.encode c in
  Array.unsafe_set families i ss

(* -------------------------------------------------------------------------- *)

(* The frontier of the first traversal. This is a set of states that are
   currently scheduled for later examination. *)

let frontier : lr1state Stack.t =
  Stack.create()

let[@inline] schedule state =
  Stack.push state frontier

(* -------------------------------------------------------------------------- *)

(* [subsume candidate state] determines whether [candidate] is a subset of
   [state], in the sense of set-theoretic inclusion of sets of LR(1) items. *)

(* [compatible candidate state] determines whether [candidate] and [state] are
   compatible according to Pager's weak compatibility criterion, modified so
   as to take end-of-stream conflicts into account. *)

(* Since 2011/01/24, both criteria take error compatibility into account. *)

let[@inline] subsume candidate state =
  candidate == state ||
  (Lr0.ALR1.subset candidate state &&
   Lr0.ALR1.error_compatible candidate state)

let[@inline] compatible candidate state =
  Lr0.ALR1.compatible candidate state &&
  Lr0.ALR1.eos_compatible candidate state &&
  Lr0.ALR1.error_compatible candidate state

(* In the construction mode [`InclusionOnly], the compatibility test is much
   weakened. In this mode, compatibility is defined as the symmetric closure
   of subsumption. This means that two states can be merged only if one
   subsumes the other. Thus, we get an LR(1) automaton where every state is
   a state that also exists in the canonical automaton. Thus, it is clear
   that no artificial conflicts can be created by this construction. *)

let[@inline] compatible candidate state =
  match X.construction_mode with
  | `Pager ->
      compatible candidate state
  | `InclusionOnly ->
      subsume candidate state || subsume state candidate

(* -------------------------------------------------------------------------- *)

(* Debugging code. *)

let debug =
  false

let rec no_two related xs =
  match xs with
  | [] ->
      true
  | x :: xs ->
      List.for_all (fun x' -> not (related x x')) xs &&
      no_two related xs

let well_formed (family : lr1state list) : bool =
  no_two compatible family

(* -------------------------------------------------------------------------- *)

(* Non-allocating list helpers preserving sorted [Lr0.ALR1.compare] order. *)

let rec exists_subsume candidate = function
  | [] -> false
  | state :: rest -> subsume candidate state || exists_subsume candidate rest

let rec extract_compatible candidate prev = function
  | [] ->
      None
  | state :: rest ->
      if compatible candidate state then
        Some (state, List.rev_append prev rest)
      else
        extract_compatible candidate (state :: prev) rest

let rec insert_sorted x = function
  | [] -> [x]
  | (y :: ys) as xs ->
      let cmp = Lr0.ALR1.compare x y in
      if cmp < 0 then x :: xs
      else if cmp > 0 then y :: insert_sorted x ys
      else assert false

let rec find_subsume candidate = function
  | [] ->
      (* This cannot happen. Trust me, I have often been wrong before. *)
      assert false
  | state :: rest ->
      if subsume candidate state then state
      else find_subsume candidate rest

(* -------------------------------------------------------------------------- *)

(* [examine candidate] is invoked whenever some state [state] has just been
   taken out of the frontier and the algorithm has determined that [candidate]
   should normally be its successor along a certain symbol. *)

let rec examine (candidate : lr1state) =

  (* Find out which already-discovered states are core-compatible with the
     candidate state. *)

  let c : lr0state = Lr0.ALR1.core candidate in
  let family : lr1state list = get_families c in
  if debug then assert (well_formed family);

  (* Is the candidate state a subset of an existing state? *)

  match family with
  | [] ->
      set_families c [candidate];
      schedule candidate
  | [state] ->
      if not (subsume candidate state) then
        if compatible candidate state then begin
          if debug then assert (not (subsume candidate state));
          let candidate = Lr0.ALR1.union candidate state in
          set_families c [candidate];
          schedule candidate
        end else begin
          let family =
            if Lr0.ALR1.compare candidate state < 0 then [candidate; state]
            else [state; candidate]
          in
          if debug then assert (well_formed family);
          set_families c family;
          schedule candidate
        end
  | _ ->
      if not (exists_subsume candidate family) then
        fuse c family candidate

and fuse (c : lr0state) (family : lr1state list) (candidate : lr1state) =

  (* Is the candidate state Pager-compatible with an existing state? *)

  match family with
  | [] ->
      set_families c [candidate];
      schedule candidate
  | [state] ->
      if compatible candidate state then begin
        if debug then assert (not (subsume candidate state));
        let candidate = Lr0.ALR1.union candidate state in
        set_families c [candidate];
        schedule candidate
      end else begin
        let family =
          if Lr0.ALR1.compare candidate state < 0 then [candidate; state]
          else [state; candidate]
        in
        if debug then assert (well_formed family);
        set_families c family;
        schedule candidate
      end
  | _ ->
      match extract_compatible candidate [] family with
      | Some (state, family) ->
          if debug then assert (not (subsume candidate state));
          if debug then assert (compatible candidate state);
          let candidate : lr1state = Lr0.ALR1.union candidate state in
          if debug then assert (well_formed family);
          fuse c family candidate
      | None ->
          let family = insert_sorted candidate family in
          if debug then assert (well_formed family);
          set_families c family;
          schedule candidate

(* -------------------------------------------------------------------------- *)

(* Carry out the first traversal. First schedule the roots, then repeatedly
   extract a node of out the frontier and examine its candidate successors. *)

let () =
  G.foreach_root @@ fun state ->
  let c = Lr0.ALR1.core state in
  if debug then assert (get_families c = []);
  set_families c [state];
  schedule state

let () =
  while not (Stack.is_empty frontier) do
    let state = Stack.pop frontier in
    G.foreach_successor state examine
  done

(* The first phase is now over. *)

(* -------------------------------------------------------------------------- *)

(* We are now ready for the second phase. *)

(* The array [families] is now read-only. *)

(* The function [examine] can be replaced by [redirect], where we are assured
   that the candidate state must be subsumed by some member of the family. *)

let redirect candidate =
  let c = Lr0.ALR1.core candidate in
  match get_families c with
  | [successor] ->
      if debug then assert (subsume candidate successor);
      successor
  | family ->
      find_subsume candidate family

(* The composition of [G.foreach_successor] and [redirect] defines the edges
   of a new graph [G'], whose vertices form a subset of the vertices that we
   have discovered during the first phase. *)

(* [compute_successors state] is the array of the successors of [state] in the graph
   [G'], in the order of [G.foreach_successor], that is, by increasing order
   of the symbols that label the transitions. *)

let compute_successors (state : lr1state) : lr1state array =
  let successors = ref [] in
  G.foreach_successor state (fun candidate ->
    successors := redirect candidate :: !successors
  );
  MArray.rev_of_list !successors

(* Traversing the graph [G'] yields a numbering of its vertices, which are
   the states of the final LR(1) automaton. *)

(* Every vertex of [G'] is a member of a family: this is true of the result
   of [redirect], and we apply [redirect] to the roots as well. (The family
   of a start node is a singleton, whose element is the root that was created
   during the first phase.) No two members of a family are equal, and members
   of distinct families have distinct cores, so two vertices of [G'] are equal
   if and only if they are physically equal. We exploit this: a vertex is
   mapped to its number by searching for its address in a list of the members
   of its family that have been numbered so far. This is much cheaper than
   comparing lookahead sets. *)

let numbers : (lr1state * int) list array =
  Lr0.init @@ fun _ -> []

let rec assq (state : lr1state) (numbers : (lr1state * int) list) : int =
  match numbers with
  | [] ->
      -1
  | (state', i) :: numbers ->
      if state == state' then i else assq state numbers

(* [number state] is the number of the vertex [state], if it has been
   numbered already; otherwise, it is -1. *)

let number (state : lr1state) : int =
  assq state numbers.(Lr0.encode (Lr0.ALR1.core state))

(* The traversal is depth-first, in the following sense: the roots are
   pushed onto a stack; then, repeatedly, a vertex is popped off the stack,
   and, if it has not yet been numbered, it receives the next number and its
   successors are pushed onto the stack, in order. (This is the discipline
   implemented by [Fix.GraphNumbering]; we must respect it, as it determines
   how the states of the automaton are numbered.) *)

(* The successors of each vertex, which are computed during this traversal,
   are recorded, so that the transitions of the automaton do not have to be
   computed again when the function [transitions] is invoked. *)

let (n : int), (states : lr1state array), (successors : int array array) =
  let n = ref 0
  and states = ref []
  and successorss = ref [] in
  let stack = Stack.create() in
  G.foreach_root (fun root -> Stack.push (redirect root) stack);
  while not (Stack.is_empty stack) do
    let state = Stack.pop stack in
    if number state < 0 then begin
      let c = Lr0.encode (Lr0.ALR1.core state) in
      numbers.(c) <- (state, !n) :: numbers.(c);
      incr n;
      let successors = compute_successors state in
      states := state :: !states;
      successorss := successors :: !successorss;
      Array.iter (fun successor -> Stack.push successor stack) successors
    end
  done;
  (* Every vertex has now been numbered. Convert the successors of each
     vertex to their numbers. *)
  let states = MArray.rev_of_list !states
  and successorss = MArray.rev_of_list !successorss in
  let number state =
    let i = number state in
    assert (i >= 0);
    i
  in
  !n, states, Array.map (Array.map number) successorss

type node =
  int

type t =
  node

(* -------------------------------------------------------------------------- *)

(* Expose the mapping of nodes to LR(1) states. *)

let state (i : node) : lr1state =
  states.(i)

(* -------------------------------------------------------------------------- *)

(* Expose the entry nodes of the LR(1) automaton. *)

let entry : node ProductionMap.t =
  Lr0.entry |> ProductionMap.map @@ fun (c : lr0state) ->
  number (redirect (Lr0.ALR1.start c))

(* -------------------------------------------------------------------------- *)

(* Expose the transitions of the LR(1) automaton. *)

(* The array [successors.(i)] lists the successors of the node [i] by
   increasing order of the symbols that label its outgoing transitions.
   [Lr0.outgoing_symbols] constructs a map by applying a function to these
   symbols, also in increasing order, so the two can be matched up. *)

let transitions (i : node) : node SymbolMap.t =
  let successors = successors.(i) in
  let j = ref 0 in
  let transitions =
    Lr0.outgoing_symbols (Lr0.ALR1.core (state i)) (fun _symbol ->
      let successor = successors.(!j) in
      incr j;
      successor
    )
  in
  assert (!j = Array.length successors);
  transitions

(* -------------------------------------------------------------------------- *)

(* Expose the bijection between nodes and numbers. *)

let encode (i : node) : int = i
let decode (i : int) : node = i

(* -------------------------------------------------------------------------- *)

end (* Make *)
