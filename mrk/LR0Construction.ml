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
     set of the item [items.(i)] is [var i]. The array [items] must be the
     kernel of an LR(0) state. The result is presented as a reverse
     reduction map and a transition map. *)
  val closure_explore:
    Item.t array ->
    (int -> L.t) ->
    L.t ProductionMap.t * L.t Item.Map.t SymbolMap.t

end = struct

  type state =
    L.t Item.Map.t

  (* In principle, the closure of a state is computed by traversing the LR(0)
     nondeterministic automaton. This is a graph whose nodes are items and
     whose edges are epsilon transitions: there is an edge of the item
     [A -> alpha . C beta] to every item of the form [C -> . gamma]. (We do
     not care about shift transitions here.) The lookahead set that is
     transmitted along such an edge is the FIRST set of [beta], plus, if
     [beta] is nullable, the lookahead set of the source item. *)

  (* In this graph, all of the items of the form [C -> . gamma], which we
     refer to as the initial items of the nonterminal symbol [C], have the
     same predecessors, namely, all items where [C] appears after the bullet.
     Thus, they receive the same lookahead set. For this reason, we do not
     build this graph, whose number of edges can be quadratic in the size of
     the grammar. Instead, we build a quotient graph, whose nodes are the
     nonterminal symbols. The node [C] stands for all of the initial items of
     [C] at once. There is an edge of [D] to [C] if and only if [D] has at
     least one production of the form [D -> C beta]. This edge stands for
     the edges of every item [D -> . C beta] to every initial item of [C]. *)

  (* The lookahead set that is transmitted along an edge of [D] to [C] is
     either a constant, or the union of a constant and the lookahead set at
     [D]. The constant is the union of the sets FIRST(beta), where
     [D -> C beta] ranges over the productions of [D] that begin with [C].
     The lookahead set at [D] is transmitted if at least one of these
     suffixes [beta] is nullable. Because set union is associative,
     commutative and idempotent, the least solution of the data flow
     equations in the quotient graph assigns to the node [C] the lookahead
     set that the least solution of the equations in the original graph
     assigns to every initial item of [C]. *)

  type node = {

      initial: Item.t array;
        (**The initial items of this nonterminal symbol. *)

      reduces: Production.t array;
        (**The epsilon productions of this nonterminal symbol. Each of them
           gives rise to a reduce item among the initial items. *)

      shifts: (Symbol.t * Item.t array) array;
        (**The shift items among the initial items, grouped by symbol. If
           this nonterminal symbol is [C], then the symbol [s] is associated
           with the array of all items of the form [C -> s . beta]. Each
           symbol appears at most once. *)

      mutable edges: edge list;
        (**The outgoing edges of this node.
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

  and edge = {

      target: node;
        (**The target node of this edge. *)

      constant: L.t;
        (**A constant lookahead set that is transmitted along this edge. *)

      transmits: bool;
        (**This Boolean flag indicates whether the lookahead set at the
           source node is or is not transmitted along this edge. *)

    }

  (* [group xs] groups the elements of the association list [xs] by key. The
     keys appear in the result in the order of their first occurrence in the
     list [xs]; the values associated with a key appear in the order of their
     occurrence in the list [xs]. *)

  let rec group (xs : (Symbol.t * 'a) list) : (Symbol.t * 'a array) list =
    match xs with
    | [] ->
        []
    | (symbol, _) :: _ ->
        let same, others =
          List.partition (fun (symbol', _) -> Symbol.equal symbol symbol') xs
        in
        (symbol, Array.of_list (List.map snd same)) :: group others

  (* Allocate one graph node per nonterminal symbol. *)

  let init nt : node =
    let prods = Production.mapnt nt (fun prod -> prod) in
    let initial = List.map (fun prod -> Item.import (prod, 0)) prods in
    let reduces, shifts =
      List.fold_right (fun item (reduces, shifts) ->
        match Item.classify item with
        | Item.Reduce prod ->
            prod :: reduces, shifts
        | Item.Shift (symbol, item') ->
            reduces, (symbol, item') :: shifts
      ) initial ([], [])
    in
    {
      initial = Array.of_list initial;
      reduces = Array.of_list reduces;
      shifts = Array.of_list (group shifts);
      edges = [] (* temporary placeholder *);
      mark = Mark.none;
      predecessors = [];
      lookahead = L.empty;
    }

  let node : Nonterminal.t -> node =
    Nonterminal.tabulate init

  (* The following information about an item [A -> alpha . s beta] is
     precomputed. If the symbol [s] is a nonterminal symbol [C], then there
     are epsilon transitions out of this item towards the initial items of
     [C], which are represented by the node [C]. *)

  type info = {

      kind: Item.kind;
        (**Precomputed classification of this item. *)

      successor: node option;
        (**The node that represents the targets of the epsilon transitions
           out of this item, if there are such transitions. *)

      first: L.t;
        (**A constant lookahead set that is transmitted along every outgoing
           epsilon transition. *)

      nullable: bool;
        (**This Boolean flag indicates whether the lookahead set at this
           item is or is not transmitted along every outgoing transition. *)

    }

  let info : Production.t -> info array =
    Production.tabulate @@ fun prod ->
    let rhs = Production.rhs prod in
    Array.init (Array.length rhs + 1) @@ fun pos ->
    let item = Item.import (prod, pos) in
    let kind = Item.classify item in
    if pos < Array.length rhs then
      (* The lookahead set that is transmitted through an epsilon transition
         is the FIRST set of the remainder of the source item, plus, if that
         is nullable, the lookahead set of the source item. *)
      let nullable, first = Analysis.nullable_first prod (pos + 1) in
      let successor =
        match rhs.(pos) with
        | Symbol.N nt -> Some (node nt)
        | Symbol.T _  -> None
      in
      { kind; successor; first = L.constant first; nullable }
    else
      (* No epsilon transitions leave this item. *)
      { kind; successor = None; first = L.empty; nullable = false }

  let[@inline] item2info item : info =
    let prod, pos = Item.export item in
    (info prod).(pos)

  (* At each node, compute outgoing edges. For each initial item of this
     node that has outgoing epsilon transitions, either a new edge is created
     or (if an edge towards the same target exists already) the contribution
     of this item is merged into an existing edge. *)

  let rec insert (target : node) constant transmits edges =
    match edges with
    | [] ->
        [ { target; constant; transmits } ]
    | edge :: edges ->
        if edge.target == target then
          let constant = L.union constant edge.constant
          and transmits = transmits || edge.transmits in
          { target; constant; transmits } :: edges
        else
          edge :: insert target constant transmits edges

  let () =
    Nonterminal.iter @@ fun nt ->
    let node = node nt in
    node.edges <-
      Array.fold_left (fun edges item ->
        let info = item2info item in
        match info.successor with
        | Some target ->
            insert target info.first info.nullable edges
        | None ->
            edges
      ) [] node.initial

  (* We can be certain that there are no cycles of edges that transmit a
     lookahead set. This guarantees that we can traverse these edges in a
     topological order.

     Indeed, if there was such a cycle, then there would be a cycle of
     items of the form A -> . B beta, where beta is nullable. DeRemer
     and Pennello (1982) call this an includes cycle. An includes cycle is a
     special case of a cycle, as defined by Aho and Ullman. The module
     [LoopDetection] detects and rejects cycles, so we can be assured at
     this point that no such cycle exists. *)

  (* [close roots] computes a closure. The function [roots] is applied to a
     function [root] and must call [root node toks] to indicate that the set
     [toks] flows into the node [node]. It can do so several times for the
     same node. The result is the list of the nodes that have been reached.
     For each of them, the field [lookahead] holds the lookahead set of its
     initial items. The caller is expected to read this field, then reset the
     fields [lookahead] and [predecessors], so that no memory is retained. *)

  let close roots : node list =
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
        node.mark <- this;
        nodes := node :: !nodes;
        visit_edges node node.edges
      end

    and visit_edges father = function
      | [] -> ()
      | edge :: edges ->
          visit father edge.transmits edge.constant edge.target;
          visit_edges father edges

    in

    roots (fun node toks -> visit node (* dummy! *) false toks node);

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

  (* [seed root item toks] takes care of the epsilon transitions that leave
     the item [item], whose lookahead set is [toks]. An item whose lookahead
     set is supplied by the caller is not a node in the graph: its lookahead
     set is known, so what it transmits can be computed at once. *)

  let[@inline] seed root item toks =
    let info = item2info item in
    match info.successor with
    | Some node ->
        root node
          (if info.nullable then L.union info.first toks else info.first)
    | None ->
        ()

  let closure (items : state) : state =
    let nodes = close (fun root -> Item.Map.iter (seed root) items) in
    (* The initial items of every node that has been reached are part of the
       closure. *)
    let closure =
      List.fold_left (fun closure node ->
        let ts = node.lookahead in
        node.predecessors <- [];
        node.lookahead <- L.empty;
        Array.fold_left (fun closure item ->
          Item.Map.add item ts closure
        ) closure node.initial
      ) Item.Map.empty nodes
    in
    (* So are the items that were supplied by the caller. If one of them is
       also an initial item of a node that has been reached, then its
       lookahead set is the union of the set supplied by the caller and of
       the set found at this node. *)
    Item.Map.fold (fun item toks closure ->
      let toks =
        match Item.Map.find item closure with
        | ts ->
            L.union toks ts
        | exception Not_found ->
            toks
      in
      Item.Map.add item toks closure
    ) items closure

  (* [closure_explore] must be applied to the kernel of an LR(0) state, that
     is, either to a single start item or to an array of items where the
     bullet is not at the beginning. Thus, none of these items is an initial
     item of a node that is reached. (A start item is an initial item of an
     internal start symbol, which does not appear in any right-hand side.) *)

  let closure_explore (items : Item.t array) (var_of_index : int -> L.t) =
    let rev_reds = ref ProductionMap.empty
    and trans = ref SymbolMap.empty in
    let reduce prod ts =
      assert (not (ProductionMap.mem prod !rev_reds));
      rev_reds := ProductionMap.add prod ts !rev_reds
    and submap symbol =
      try SymbolMap.find symbol !trans with Not_found -> Item.Map.empty
    in
    let nodes =
      close (fun root ->
        items |> Array.iteri @@ fun i item ->
        let toks = var_of_index i in
        begin match (item2info item).kind with
        | Item.Reduce prod ->
            reduce prod toks
        | Item.Shift (symbol, item') ->
            trans :=
              SymbolMap.add symbol (Item.Map.add item' toks (submap symbol))
                !trans
        end;
        seed root item toks
      )
    in
    nodes |> List.iter begin fun node ->
      let ts = node.lookahead in
      node.predecessors <- [];
      node.lookahead <- L.empty;
      Array.iter (fun prod -> reduce prod ts) node.reduces;
      node.shifts |> Array.iter @@ fun (symbol, items') ->
        let sub =
          Array.fold_left (fun sub item' ->
            Item.Map.add item' ts sub
          ) (submap symbol) items'
        in
        trans := SymbolMap.add symbol sub !trans
    end;
    !rev_reds, !trans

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

(* The field [target] is mutable because, while the automaton is under
   construction, a transition can be created before its target state has
   received a number. This field is never modified once the construction of
   the automaton is over. *)

type symbolic_transition_target = {
  mutable target: node;
  lookahead: SymbolicLookahead.t array;
}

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
       symbolic lookahead sets of its items, and create the transition. This
       is done for all transitions before any target state is explored, so
       that the map [trans], which is bulky, can be reclaimed at once, as
       opposed to being kept alive throughout the exploration of the states
       that lie beyond this one. Because the exploration is depth-first, the
       opposite choice would keep a map alive for every state along the
       current path, and would force the garbage collector to repeatedly
       traverse them. *)

    (* If the target state exists already, then its number is recorded at
       once, and its kernel is dropped. Otherwise, the transition is created
       with a dummy target and is added to a list of pending transitions. *)

    let pending = ref [] in
    InfiniteArray.set _transitions k (
      trans |> SymbolMap.mapi @@ fun symbol symbolic_state ->
      let kernel, lookahead = split symbolic_state in
      match KernelTable.find map kernel with
      | target ->
          { target; lookahead }
      | exception Not_found ->
          let transition = { target = -1; lookahead } in
          pending := (symbol, kernel, transition) :: !pending;
          transition
    );

    (* Explore the pending transitions, by increasing order of symbols. This
       creates the missing target states in the same order as if all of the
       transitions were explored by increasing order of symbols, since
       exploring a transition whose target state exists has no effect. *)

    List.rev !pending |> List.iter begin fun (symbol, kernel, transition) ->
      transition.target <- explore (Some symbol) kernel
    end;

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
  |> SymbolMap.map @@ fun { target; _ } ->
     target

let foreach_outgoing_edge node yield =
  InfiniteArray.get _transitions node
  |> SymbolMap.iter @@ fun symbol { target; _ } ->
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
  |> SymbolMap.map @@ fun { target = k; lookahead = sr } ->
     (k, Array.map (interpret s) sr)

let foreach_successor (s : t) (yield : t -> unit) : unit =
  let (k, _) = s in
  InfiniteArray.get _transitions k
  |> SymbolMap.iter @@ fun _symbol { target = k'; lookahead = sr } ->
     yield (k', Array.map (interpret s) sr)

let map_transitions (s : t) (f : t -> 'a) : 'a SymbolMap.t =
  let (k, _) = s in
  InfiniteArray.get _transitions k
  |> SymbolMap.map @@ fun { target = k'; lookahead = sr } ->
     f (k', Array.map (interpret s) sr)

let transition symbol (s : t) : t =
  let (k, _) = s in
  let { target = k; lookahead = sr } =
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

let compatible ((k1, tsr1) : t) ((k2, tsr2) : t) =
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

let eos_compatible ((k1, tsr1) : t) ((k2, tsr2) : t) =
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

(* If the [error] token does not appear in the grammar, then it does not
   appear in any FIRST set, therefore does not appear in any lookahead set,
   since a lookahead set is either the singleton [#] or obtained by taking
   unions and intersections of FIRST sets and lookahead sets. In that case,
   two states are always error-compatible, and inspecting their lookahead
   sets is unnecessary. *)

let uses_error =
  grammar_uses_error_token()

let error_compatible ((k1, tsr1) : t) ((k2, tsr2) : t) =
  let open TerminalSet in
  assert (k1 = k2);
  not uses_error ||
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

let union (s1 : t) (s2 : t) : t =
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
