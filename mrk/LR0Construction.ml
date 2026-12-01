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

module Make (G : GRAMMAR) = struct

let start_time =
  Time.start()

module G = G
  open G

let sharp = Terminal.sharp
let error = Terminal.error

(* -------------------------------------------------------------------------- *)

(* [Closure] performs a precomputation which later helps efficiently compute
   the closure of an LR(0) or LR(1) state. This precomputation requires linear
   time in the size of the grammar. In this precomputation, the nature of the
   lookahead sets is abstract. The parameter [L] represents the lookahead
   sets. *)

module Closure (L : sig

  (**The type of lookahead sets. *)
  type t

  (**The empty lookahead set. *)
  val empty: t

  (**A concrete, constant set of terminal symbols. *)
  val constant: TerminalSet.t -> t

  (**The union of two lookahead sets. *)
  val union: t -> t -> t

end) : sig

  (**A state is a map of items to lookahead information. *)
  type state = L.t Item.Map.t

  (**[closure] computes the closure of a state through all epsilon
     transitions. *)
  val closure: state -> state

  (**[closure_explore items var] computes the closure of the state whose
     items are the elements of the array [items] and where the lookahead
     set of the item [items.(i)] is [var i]. The result is presented as a
     reverse reduction map and a transition map. *)
  val closure_explore:
    Item.t array ->
    (int -> L.t) ->
    L.t ProductionMap.t * L.t Item.Map.t SymbolMap.t

end = struct

  (* The precomputation builds the LR(0) nondeterministic automaton. This is
     a graph whose nodes are items and whose edges are epsilon transitions.
     (We do not care about shift transitions here.) Lookahead information
     can be attached to nodes and is propagated through the graph during
     closure computations. *)

  (* All of the epsilon transitions that leave a node have the same behavior
     with respect to lookahead information. *)

  (* The lookahead set that is transmitted along an epsilon transition is
     either a constant, or the union of a constant and the lookahead set at
     the source node. The former case corresponds to a source item whose
     trailer is not nullable; the latter case corresponds to a source item
     whose trailer is nullable. *)

  type state =
    L.t Item.Map.t

  type node = {

      item: Item.t;
        (**Each node represents an item. *)

      kind: Item.kind;
        (**Precomputed classification of [item]. *)

      constant: L.t;
        (**A constant lookahead set that is transmitted along every outgoing
           epsilon transition. *)

      transmits: bool;
        (**This Boolean flag indicates whether the lookahead set at this
           node is or is not transmitted along every outgoing transition. *)

      mutable transitions: node list;
        (**This node's successors through epsilon transitions.
           This field is never modified once initialization is over. *)

      (* The following fields are transient: that is, they are used only
         temporarily, during graph traversals. *)

      mutable mark: Mark.t;
        (**A (transient) mutable mark, used during graph traversal. *)

      mutable predecessors: node list;
         (**A (transient) list of predecessors, used to record which edges
            have been traversed. *)

      mutable lookahead: L.t;
        (**A (transient) lookahead set at this node. *)

    }

  (* Allocate one graph node per item. Build a mapping of items to nodes. *)

  let init prod pos : node =
    let item = Item.import (prod, pos) in
    let kind = Item.classify item in
    (* The lookahead set that is transmitted through an epsilon transition
       is the FIRST set of the remainder of the source item, plus, if that
       is nullable, the lookahead set of the source item. *)
    let constant, transmits =
      if pos < Production.length prod then
        let nullable, first = Analysis.nullable_first prod (pos + 1) in
        L.constant first, nullable
      else
        (* No epsilon transitions leave this item. *)
        L.empty, false
    and transitions = [] (* temporary placeholder *)
    and mark = Mark.none
    and predecessors = []
    and lookahead = L.empty
    in
    { item; kind; constant; transmits; transitions; mark; predecessors; lookahead }

  let mapping : Production.t -> node array =
    Production.tabulate @@ fun prod ->
    Array.init (Production.length prod + 1) @@ fun pos ->
    init prod pos

  let item2node item : node =
    let prod, pos = Item.export item in
    (mapping prod).(pos)

  (* At each node, compute outgoing transitions. *)

  let () =
    Production.iter @@ fun prod ->
    let rhs = Production.rhs prod in
    mapping prod |> Array.iteri @@ fun pos node ->
    node.transitions <-
      if pos < Array.length rhs then
        match rhs.(pos) with
        | Symbol.N nt ->
            Production.mapnt nt @@ fun prod ->
            item2node (Item.import (prod, 0))
        | Symbol.T _ ->
            []
      else
        []

  (* We can be certain that there are no cycles of transitions that transmit
     a lookahead set. This guarantees that we can traverse these transitions
     in a topological order.

     Indeed, if there was such a cycle, then every item in this cycle would
     have to be of the form A -> . B beta, where beta is nullable. DeRemer
     and Pennello (1982) call this an includes cycle. An includes cycle is a
     special case of a cycle, as defined by Aho and Ullman. The module
     [LoopDetection] detects and rejects cycles, so we can be assured at
     this point that no such cycle exists. *)

  (* Closure computation helpers shared between [closure] and [closure_explore]. *)

  let close_nodes seeds : node list =
    let this = Mark.fresh() in
    let nodes = ref [] in

    let rec visit father transmits toks node =
      if Mark.same node.mark this then begin
        node.lookahead <- L.union toks node.lookahead;
        if transmits then
          node.predecessors <- father :: node.predecessors
      end
      else begin
        node.predecessors <- if transmits then [ father ] else [];
        node.lookahead <- toks;
        follow node
      end

    and visit_list father transmits toks = function
      | [] -> ()
      | node :: rest ->
          visit father transmits toks node;
          visit_list father transmits toks rest

    and follow node =
      node.mark <- this;
      nodes := node :: !nodes;
      visit_list node node.transmits node.constant node.transitions

    in

    seeds visit;

    let nodes = !nodes in
    let this = Mark.fresh() in

    let rec walk node =
      if not (Mark.same node.mark this) then begin
        node.mark <- this;
        walk_preds node node.predecessors
      end
    and walk_preds node = function
      | [] -> ()
      | predecessor :: rest ->
          walk predecessor;
          node.lookahead <- L.union predecessor.lookahead node.lookahead;
          walk_preds node rest
    in

    List.iter walk nodes;
    nodes

  let closure (items : state) : state =
    let nodes =
      close_nodes (fun visit ->
        Item.Map.iter (fun item toks ->
          let node = item2node item in
          visit node (* dummy! *) false toks node
        ) items
      )
    in
    List.fold_left (fun closure node ->
      node.predecessors <- [];
      let closure = Item.Map.add node.item node.lookahead closure in
      node.lookahead <- L.empty;
      closure
    ) Item.Map.empty nodes

  let closure_explore (items : Item.t array) (var_of_index : int -> L.t) =
    let nodes =
      close_nodes (fun visit ->
        items |> Array.iteri @@ fun i item ->
        let node = item2node item in
        visit node (* dummy! *) false (var_of_index i) node
      )
    in
    let rec collect rev_reds trans = function
      | [] ->
          (rev_reds, trans)
      | node :: rest ->
          let ts = node.lookahead in
          node.predecessors <- [];
          node.lookahead <- L.empty;
          match node.kind with
          | Item.Reduce prod ->
              assert (not (ProductionMap.mem prod rev_reds));
              collect (ProductionMap.add prod ts rev_reds) trans rest
          | Item.Shift (symbol, item') ->
              let sub =
                try SymbolMap.find symbol trans
                with Not_found -> Item.Map.empty
              in
              let trans = SymbolMap.add symbol (Item.Map.add item' ts sub) trans in
              collect rev_reds trans rest
    in
    collect ProductionMap.empty SymbolMap.empty nodes

end (* Closure *)

(* -------------------------------------------------------------------------- *)

(* A set variable is represented as an integer value. *)

(* The number of distinct set variables that we need is not easily known
   ahead of time; it is the maximum number of items in a state. *)

module VarSet =
  Bitsets.SparseBitSet

(* -------------------------------------------------------------------------- *)

(* Symbolic lookahead sets. *)

module SymbolicLookahead = struct

  (* A symbolic lookahead set consists of a concrete set of terminal symbols
     and of a number of set variables. *)

  type t =
    TerminalSet.t * VarSet.t

  let constant ts =
    (ts, VarSet.empty)

  let empty =
    constant TerminalSet.empty

  let union ((ts1, vars1) as s1) ((ts2, vars2) as s2) =
    if s1 == s2 || (TerminalSet.is_empty ts1 && VarSet.is_empty vars1) then s2
    else if TerminalSet.is_empty ts2 && VarSet.is_empty vars2 then s1
    else
      let ts = TerminalSet.union ts1 ts2
      and vars = VarSet.union vars1 vars2 in
      if ts2 == ts && vars2 == vars then s2 else
      if ts1 == ts && vars1 == vars then s1 else
      (ts, vars)

  let variable (var : int) : t =
    (TerminalSet.empty, VarSet.singleton var)

  let project (ts, vars) =
    assert (VarSet.is_empty vars);
    ts

end

(* We perform closure computations with symbolic lookahead sets.
   This allows us to later represent LR(1) states as pairs of an
   LR(0) node number and an array of concrete lookahead sets. *)

module SymbolicClosure =
  Closure(SymbolicLookahead)

(* -------------------------------------------------------------------------- *)

(* Construction of the the LR(0) automaton. *)

(* Nodes are numbered sequentially. *)

type node =
  int

type t =
  node

(* A symbolic transition is a pair of the target state number and an array of
   symbolic lookahead sets. The variables in these sets are numbered in [0,g)
   where g is the number of items in the source LR(0) state. Items are
   numbered in the order of presentation by [Item.Set.fold]. *)

type symbolic_transition_target =
    node * SymbolicLookahead.t array

(* The automaton is represented by (growing) arrays of states (sets of items),
   symbolic transition information, and symbolic reduction information,
   indexed by node numbers. Conversely, a hash table maps states (sets of
   items) to node numbers. *)

let n =
  ref 0

let states : Item.Set.t InfiniteArray.t =
  InfiniteArray.make Item.Set.empty

let _transitions : symbolic_transition_target SymbolMap.t InfiniteArray.t =
  InfiniteArray.make SymbolMap.empty

let _reverse_reductions : SymbolicLookahead.t ProductionMap.t InfiniteArray.t =
  InfiniteArray.make ProductionMap.empty

(* During the construction, a state is represented as a kernel, that is, an
   array of its items, sorted by increasing order. (This is also the order in
   which [Item.Set.fold] presents the elements of a set of items.) Compared
   with a set of items, a kernel occupies less space and is faster to hash
   and to compare. This matters because one kernel is constructed, and one
   lookup in the hash table is performed, for every transition of the
   automaton. *)

type kernel =
  Item.t array

module KernelTable =
  Hashtbl.Make(struct

    type t = kernel

    let equal (kernel1 : kernel) (kernel2 : kernel) =
      let n = Array.length kernel1 in
      n = Array.length kernel2 &&
      let rec loop i =
        i = n || Item.equal kernel1.(i) kernel2.(i) && loop (i + 1)
      in
      loop 0

    (* Every item participates in the hash code. The multiplier is odd and
       is less than [2^30], so it is a valid literal even where integers have
       31 bits. This hash table is never iterated upon, so the hash function
       can influence only the speed of the construction, not its outcome. *)

    let hash (kernel : kernel) =
      let h = ref (Array.length kernel) in
      for i = 0 to Array.length kernel - 1 do
        h := (!h lxor Item.marshal kernel.(i)) * 0x2545F491
      done;
      let h = !h in
      (h lxor (h lsr 16)) land max_int

  end)

let map : node KernelTable.t =
  KernelTable.create 50021

let incoming : Symbol.t option InfiniteArray.t =
  InfiniteArray.make None

(* [split symbolic_state] converts a nonempty map of items to symbolic
   lookahead sets into a pair of a kernel and an array of symbolic lookahead
   sets. The two arrays have the same length; the lookahead set of the item
   found at index [i] in the first array is found at index [i] in the second
   array. *)

let split (symbolic_state : SymbolicLookahead.t Item.Map.t)
: kernel * SymbolicLookahead.t array =
  let n = Item.Map.cardinal symbolic_state in
  let item, _ = Item.Map.choose symbolic_state in
  let kernel = Array.make n item
  and lookahead = Array.make n SymbolicLookahead.empty in
  let (_ : int) = Item.Map.fold (fun item s i ->
    kernel.(i) <- item;
    lookahead.(i) <- s;
    i+1
  ) symbolic_state 0 in
  kernel, lookahead

(* The automaton is built depth-first. *)

let rec explore (symbol : Symbol.t option) (kernel : kernel) : node =

  (* Find out whether this state was already explored. *)

  try
    KernelTable.find map kernel
  with Not_found ->

    (* If not, create a new node. *)

    let k = !n in
    n := k + 1;
    let state =
      Array.fold_left (fun state item -> Item.Set.add item state)
        Item.Set.empty kernel
    in
    InfiniteArray.set states k state;
    KernelTable.add map kernel k;

    (* Record its incoming symbol. *)

    InfiniteArray.set incoming k symbol;

    (* Compute the symbolic closure, symbolic reductions, and transitions. *)

    let rev_reds, trans =
      SymbolicClosure.closure_explore kernel SymbolicLookahead.variable
    in

    InfiniteArray.set _reverse_reductions k rev_reds;

    (* For each transition, extract the kernel of the target state and the
       symbolic lookahead sets of its items. This is done for all transitions
       before any of them is explored, so that the map [trans], which is much
       more bulky than these arrays, can be reclaimed at once, as opposed to
       being kept alive throughout the exploration of the states that lie
       beyond this one. Because the exploration is depth-first, the opposite
       choice would keep a map alive for every state along the current path,
       and would force the garbage collector to repeatedly traverse them. *)

    let targets = SymbolMap.map split trans in

    (* Explore the transitions to further LR(0) states. *)

    InfiniteArray.set _transitions k (
      targets |> SymbolMap.mapi @@ fun symbol (kernel, lookahead) ->
      let (k : node) = explore (Some symbol) kernel in
      ((k, lookahead) : symbolic_transition_target)
    );

    k

(* [start prod] is the start state that corresponds to the start production
   [prod]. It contains a single item, consisting of the start production, at
   position 0. *)

let start prod : kernel =
   [| Item.import (prod, 0) |]

(* The construction of the LR(0) automaton is started here. The entry nodes
   are recorded in the array [entry]. *)

let entry : node ProductionMap.t =
  ProductionMap.start (fun prod ->
    explore None (start prod)
  )

let () =
  KernelTable.reset map

let n =
  !n

(* -------------------------------------------------------------------------- *)

(* Accessors. *)

include Fix.Numbering.OperationsForIntSegment(struct let n = n end)

let start_node nt =
  let prod = Production.start_production nt in
  ProductionMap.find prod entry

let items node =
  InfiniteArray.get states node

let incoming_symbol node =
  InfiniteArray.get incoming node

let is_start node =
  incoming_symbol node = None

let get_start node =
  assert (is_start node);
  let items = items node in
  assert (Item.Set.cardinal items = 1);
  let item = Item.Set.choose items in
  let prod, pos = Item.export item in
  assert (pos = 0);
  Production.get_start prod

let outgoing_edges node =
  InfiniteArray.get _transitions node
  |> SymbolMap.map @@ fun (target, _) ->
     target

let foreach_outgoing_edge node yield =
  InfiniteArray.get _transitions node
  |> SymbolMap.iter @@ fun symbol (target, _) ->
     yield symbol target

let outgoing_symbols node f =
  InfiniteArray.get _transitions node
  |> SymbolMap.mapi @@ fun symbol _ ->
     f symbol

(* -------------------------------------------------------------------------- *)

(* Help for building the LR(1) automaton. *)

(* -------------------------------------------------------------------------- *)

(* Concrete LR(1) states. *)

module CLR1 = struct

  type t =
    TerminalSet.t Item.Map.t

  (* [closure] computes the closure of a concrete LR(1) state. In principle,
     this requires working with concrete lookahead sets. This could be done by
     taking a second instance of the functor [Closure]. The approach below is
     somewhat less elegant and makes each call to [closure] somewhat slower,
     but saves the cost of applying [Closure] again. This cost is linear in
     the size of the grammar. *)

  let closure (state : t) : t =
    state
    |> Item.Map.map SymbolicLookahead.constant
    |> SymbolicClosure.closure
    |> Item.Map.map SymbolicLookahead.project

  let transitions =
    AbstractState.transitions

  let reverse_reductions =
    AbstractState.reverse_reductions

  let reductions s =
    Reductions.flip (reverse_reductions s)

  let has_conflict s =
    Reductions.has_conflict (transitions s) (reductions s)

  let print leading (state : t) =
    MString.with_buffer 1024 @@ fun buffer ->
    state |> Item.Map.iter @@ fun item ts ->
    Printf.bprintf buffer "%s%s [ %s ]\n"
      leading
      (Item.print item)
      (TerminalSet.print ts)

end (* CLR1 *)

(* -------------------------------------------------------------------------- *)

(* Operations on abstract LR(1) states. *)

module ALR1 = struct

(* An LR(1) state is internally represented as a pair of an LR(0) state number
   and an array of concrete lookahead sets, whose length depends on the LR(0)
   state. This representation is made available as an abstract type. *)

(* In the following, by convention, we write [k] for the LR(0) state number
   and [tsr] for the array of sets of terminal symbols. Thus, an LR(1) state
   is a pair [(k, tsr)]. *)

type t =
  node * TerminalSet.t array

(* This total order can be used with [Fix.Memoize], [Fix.Numbering], etc. For
   example, a numbering facility based on this mechanism is able to number
   10000 states in about 0.01s. *)

let compare s1 s2 =
  let (k1, tsr1) = s1
  and (k2, tsr2) = s2 in
  let c = k1 - k2 in
  if c <> 0 then c
  else MArray.compare TerminalSet.compare tsr1 tsr2

let export (s : t) : CLR1.t =
  let (k, tsr) = s in
  let (_ : int), items = Item.Set.fold (fun item (i, items) ->
    i+1, Item.Map.add item tsr.(i) items
  ) (InfiniteArray.get states k) (0, Item.Map.empty) in
  items

let[@inline] core (s : t) =
  let (k, _) = s in
  k

(* A sanity check. This well-formedness check is quite costly, due to the
   use of [Item.Set.cardinal]. Therefore, it is enabled only when [debug]
   is [true]. *)

let debug =
  false

let[@inline] well_formed (s : t) =
  let (k, tsr) = s in
  not debug ||
  Array.length tsr = Item.Set.cardinal (InfiniteArray.get states k)

(* An LR(1) start state is the combination of an LR(0) start state
   (which consists of a single item) with a singleton lookahead set
   that consists of the special terminal symbol [#]. *)

let start k =
  let state = (k, [| TerminalSet.singleton sharp |]) in
  assert (well_formed state);
  state

(* [interpret s sls] interprets the symbolic lookahead set [sls] with respect
   to the source state [s]. The variables in the symbolic lookahead set (which
   are integers) are interpreted as indices into the state's array of concrete
   lookahead sets. The result is a concrete lookahead set. *)

let interpret (s : t) (sls : SymbolicLookahead.t) : TerminalSet.t =
  assert (well_formed s);
  let (_, tsr) = s
  and (ts, vars) = sls in
  if VarSet.is_empty vars then
    ts
  else if TerminalSet.is_empty ts && VarSet.is_singleton vars then begin
    let var = VarSet.minimum vars in
    assert (0 <= var && var < Array.length tsr);
    tsr.(var)
  end
  else
    VarSet.fold (fun var ts ->
      assert (0 <= var && var < Array.length tsr);
      TerminalSet.union tsr.(var) ts
    ) vars ts

(* Out of an LR(1) state, one can produce information about transitions
   and reductions. This is done in an efficient way by interpreting
   the precomputed symbolic information with respect to that state. *)

let transitions (s : t) : t SymbolMap.t =
  let (k, _) = s in
  InfiniteArray.get _transitions k
  |> SymbolMap.map @@ fun ((k, sr) : symbolic_transition_target) ->
     (k, Array.map (interpret s) sr)

let foreach_successor (s : t) (yield : t -> unit) : unit =
  let (k, _) = s in
  InfiniteArray.get _transitions k
  |> SymbolMap.iter @@ fun _symbol ((k', sr) : symbolic_transition_target) ->
     yield (k', Array.map (interpret s) sr)

let map_transitions (s : t) (f : t -> 'a) : 'a SymbolMap.t =
  let (k, _) = s in
  InfiniteArray.get _transitions k
  |> SymbolMap.map @@ fun ((k', sr) : symbolic_transition_target) ->
     f (k', Array.map (interpret s) sr)

let transition symbol (s : t) : t =
  let (k, _) = s in
  let ((k, sr) : symbolic_transition_target) =
    try
      SymbolMap.find symbol (InfiniteArray.get _transitions k)
    with Not_found ->
      assert false (* no transition along this symbol *)
  in
  (k, Array.map (interpret s) sr)

let reverse_reductions (s : t) : Reductions.reverse =
  let (k, _) = s in
  InfiniteArray.get _reverse_reductions k
  |> ProductionMap.map (interpret s)

let reductions s : Reductions.t =
  Reductions.flip (reverse_reductions s)

let equal s1 s2 =
  let (k1, tsr1) = s1
  and (k2, tsr2) = s2 in
  assert (k1 = k2 && well_formed s1 && well_formed s2);
  MArray.equal TerminalSet.equal tsr1 tsr2

let subset s1 s2 =
  let (k1, tsr1) = s1
  and (k2, tsr2) = s2 in
  assert (k1 = k2 && well_formed s1 && well_formed s2);
  MArray.equal TerminalSet.subset tsr1 tsr2

(* This function determines whether two (core-equivalent) states are
   compatible, according to a criterion that is close to Pager's weak
   compatibility criterion.

   Pager's criterion guarantees that if a merged state has a potential
   conflict at [(i, j)] -- that is, some token [t] appears within the
   lookahead sets of both item [i] and item [j] -- then there exists a
   state in the canonical automaton that also has a potential conflict
   at [(i, j)] -- that is, some token [u] appears within the lookahead
   sets of both item [i] and item [j]. Note that [t] and [u] can be
   distinct.

   Pager has shown that his weak compatibility criterion is stable,
   that is, preserved by transitions and closure. This means that, if
   two states can be merged, then so can their successors. This is
   important, because merging two states means committing to merging
   their successors, even though we have not even built these
   successors yet.

   The criterion used here is a slightly more restrictive version of
   Pager's criterion, which guarantees equality of the tokens [t] and
   [u]. This is done essentially by applying Pager's original
   criterion on a token-wise basis. Pager's original criterion states
   that two states can be merged if the new state has no conflict or
   one of the original states has a conflict. Our more restrictive
   criterion states that two states can be merged if, for every token
   [t], the new state has no conflict at [t] or one of the original
   states has a conflict at [t].

   This modified criterion is also stable. My experiments show that it
   is almost as effective in practice: out of more than a hundred
   real-world sample grammars, only one automaton was affected, and
   only one extra state appeared as a result of using the modified
   criterion. Its advantage is to potentially make conflict
   explanations easier: if there appears to be a conflict at [t], then
   some conflict at [t] can be explained. This was not true when using
   Pager's original criterion. *)

(* A word of caution: reasoning about compatibility is tricky and often
   counter-intuitive. Here is a list of properties and non-properties:

   - Compatibility is reflexive and symmetric.

   - Compatibility is *not* transitive.

   - If two states A and B are in the subumption relation (i.e., one is a
     subset of the other), then A and B are compatible.

   - Compatibility is *not* monotonic. That is, it is *not* the case that if
     two states A and B are incompatible, then two larger states A' and B'
     must be incompatible as well. (The fact that the state A U B is
     compatible with itself shows that this is false.) In the contrapositive,
     it is *not* the case that if A and B are compatible, then two smaller
     states A' and B' must be compatible as well.

   - Compatibility is preserved by union of compatible states. That is, if
     A and B are compatible, then C is compatible with (A U B) if and only
     if C is compatible with both A and B. *)

let compatible (k1, tsr1) (k2, tsr2) =
  let open TerminalSet in
  assert (k1 = k2);
  let n = Array.length tsr1 in
  (* Two states are compatible at (i, j) iff for every token t,
     (t ∈ tsr2.(i) ∧ t ∈ tsr1.(j) ⇒ t ∈ tsr1.(i) ∨ t ∈ tsr2.(j)) and
     (t ∈ tsr1.(i) ∧ t ∈ tsr2.(j) ⇒ t ∈ tsr2.(i) ∨ t ∈ tsr1.(j)).
     Equivalently, (tsr2.(i) \ tsr1.(i)) is disjoint from ⋃_{j<i} (tsr1.(j) \ tsr2.(j)),
     and symmetrically, checked in O(n) via running difference unions. *)
  if n <= 1 then true
  else if n = 2 then
    let s1_0 = tsr1.(0) and s2_0 = tsr2.(0) in
    s1_0 == s2_0 ||
    let s1_1 = tsr1.(1) and s2_1 = tsr2.(1) in
    s1_1 == s2_1 ||
    (disjoint (diff s2_1 s1_1) (diff s1_0 s2_0) &&
     disjoint (diff s1_1 s2_1) (diff s2_0 s1_0))
  else
    let rec start i =
      if i >= n - 1 then true
      else
        let s1 = tsr1.(i) and s2 = tsr2.(i) in
        if s1 == s2 then start (i + 1)
        else loop (i + 1) (diff s1 s2) (diff s2 s1)
    and loop i acc12 acc21 =
      let s1 = tsr1.(i) and s2 = tsr2.(i) in
      if i = n - 1 then
        s1 == s2 ||
        (disjoint (diff s2 s1) acc12 && disjoint (diff s1 s2) acc21)
      else if s1 == s2 then
        loop (i + 1) acc12 acc21
      else
        let d12 = diff s1 s2
        and d21 = diff s2 s1 in
        disjoint d21 acc12 &&
        disjoint d12 acc21 &&
        loop (i + 1) (union acc12 d12) (union acc21 d21)
    in
    start 0

(* This function determines whether two (core-equivalent) states can
   be merged without creating an end-of-stream conflict, now or in the
   future.

   The rule is, if an item appears in one state with the singleton "#"
   as its lookahead set, then its lookahead set in the other state
   must contain "#".

   So, either the second lookahead set is also the singleton "#", and
   no end-of-stream conflict exists, or it is larger, and the second
   state already contains an end-of-stream conflict.

   Put another way, we do not want to merge two lookahead sets when one
   contains "#" alone and the other does not contain "#".

   I invented this rule to complement Pager's criterion. I believe,
   but I am not 100% sure, that it does indeed prevent end-of-stream
   conflicts and that it is stable.

   Thanks to SÃ©bastien Hinderer for reporting the bug caused by the
   absence of this extra criterion. *)

let eos_compatible (k1, tsr1) (k2, tsr2) =
  let open TerminalSet in
  assert (k1 = k2);
  let n = Array.length tsr1 in
  let rec loop i =
    i = n ||
    let ts1 = tsr1.(i)
    and ts2 = tsr2.(i) in
    begin
      if is_singleton ts1 && mem sharp ts1 then
        (* "#" is alone in one set: it must be a member of the other set. *)
        mem sharp ts2
      else if is_singleton ts2 && mem sharp ts2 then
        (* Symmetric condition. *)
        mem sharp ts1
      else
        true
    end
    && loop (i+1)
  in
  loop 0

(* This function determines whether two (core-equivalent) states can
   be merged without creating spurious reductions on the [error]
   token.

   The rule is, we merge two states only if they agree on which
   reductions are permitted on the [error] token.

   Without this restriction, we might end up in a situation where we
   decide to introduce an [error] token into the input stream and
   perform a reduction, whereas a canonical LR(1) automaton,
   confronted with the same input string, would fail normally -- that
   is, it would introduce an [error] token into the input stream, but
   it would not be able to perform a reduction right away: the current
   state would be discarded.

   In the interest of more accurate (or sane, or predictable) error
   handling, I decided to introduce this restriction as of 20110124.
   This will cause an increase in the size of automata for grammars
   that use the [error] token. It might actually make the [error]
   token somewhat easier to use.

   Note that two sets can be in the subsumption relation and still
   be error-incompatible. Error-compatibility requires equality of
   the lookahead sets, restricted to [error].

   Thanks to Didier RÃ©my for reporting a bug caused by the absence
   of this extra criterion. *)

let error_compatible (k1, tsr1) (k2, tsr2) =
  let open TerminalSet in
  assert (k1 = k2);
  let n = Array.length tsr1 in
  let rec loop i =
    i = n ||
    let ts1 = tsr1.(i)
    and ts2 = tsr2.(i) in
    begin
      if mem error ts1 then
        (* [error] is a member of one set: it must be a member of the other set. *)
        mem error ts2
      else if mem error ts2 then
        (* Symmetric condition. *)
        mem error ts1
      else
        true
    end
    && loop (i+1)
  in
  loop 0

let union s1 s2 =
  let (k1, tsr1) = s1
  and (k2, tsr2) = s2 in
  assert (k1 = k2);
  let tsr = MArray.leq_join TerminalSet.union tsr1 tsr2 in
  (* If the fresh array [tsr] has the same content as [tsr2],
     then we must return the state [s2], unchanged. *)
  if tsr2 == tsr then s2 else (k1, tsr)

let restrict ts (k, tsr) =
  k, Array.map (TerminalSet.inter ts) tsr

let print leading state =
  CLR1.print leading (export state)

(* -------------------------------------------------------------------------- *)

end (* ALR1 *)

let () =
  Time.stop start_time "Construction of the LR(0) automaton"

end (* Make *)
