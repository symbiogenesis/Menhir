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
open MrkAPI

module Run
(A : LR1_AUTOMATON)
(X : CONSTRUCTION_MODE_SETTINGS)
= struct
module Lr0 = A.Lr0
module G = Lr0.G
open G
module Derivation = Derivation.Make(G)
include Fix.Numbering.Operations(A)

(* -------------------------------------------------------------------------- *)

(* Symbolic execution of the nondeterministic LR(0) and LR(1) automata. *)

(* Explaining a shift action requires executing the nondeterministic LR(0)
   automaton. Explaining a reduce action requires executing the
   nondeterministic LR(1) automaton, where lookahead sets are abstracted by
   Boolean values. The module [Search] serves both purposes. *)

(* A configuration is a triple of an LR(0) item, a Boolean flag, and an
   offset into the input string, which indicates how much has been read so
   far. When the LR(1) automaton is executed, the flag indicates whether the
   terminal symbol of interest [z] appears or does not appear in the
   lookahead set: thus, an LR(1) item is represented as a pair of an LR(0)
   item and a flag. When the LR(0) automaton is executed, the flag is
   irrelevant: it is always [false]. *)

(* Symbolic execution begins with a start item [start] and a string of input
   symbols [input], which is to be fully consumed. The objective is to find
   a path through the automaton that leads from the start configuration to a
   certain goal configuration. The automaton is explored via breadth-first
   search. For each configuration that has been discovered, we record its
   ancestor, that is, the configuration out of which it was first reached.
   This yields a spanning tree of shortest paths. *)

(* A conflict explanation can involve several searches, each of which can
   discover a large number of configurations, and there can be thousands of
   conflicts to explain. For this reason, a search does not allocate memory
   for each configuration. Instead, a configuration is identified with its
   index in the order of discovery, and its components are stored at this
   index in a few flat arrays, which are reused by successive searches.
   Because a breadth-first search processes configurations in the order of
   their discovery, these arrays also play the role of the queue of the
   configurations that await processing. *)

(* A flag and an offset are packed in a single integer [key], which is
   [2 * offset + 1] if the flag is set and [2 * offset] otherwise. *)

module Search : sig

  (**A search. This is a mutable data structure. *)
  type t

  (**[create()] creates a new search, which can then be used repeatedly. *)
  val create: unit -> t

  (**[reset s z start input] abandons the search in progress, if there is
     one, and prepares a new search. If [z] is [None], then the LR(0)
     automaton is executed. If [z] is [Some z], then the LR(1) automaton is
     executed, where lookahead sets are restricted to the terminal symbol
     [z]. In either case, the start configuration is formed by the item
     [start], at offset 0, with the initial lookahead set [#]. *)
  val reset: t -> Terminal.t option -> Item.t -> Symbol.t array -> unit

  (**[reach s stop flag] continues the search [s] until the configuration
     formed by the item [stop], the flag [flag], and the offset [n] is
     discovered, where [n] is the length of the input. It then returns the
     list of the proper ancestors of this configuration, beginning with its
     parent and ending with the start configuration. Each of them is
     presented as a pair of an item and an offset. The search remains valid
     and can be continued by further calls to [reach]. The path that is
     returned for a goal configuration does not depend on the calls to
     [reach] that have taken place earlier in the same search. If the goal
     configuration is unreachable, an assertion fails. *)
  val reach: t -> Item.t -> bool -> (Item.t * int) list

end = struct

  type t = {

    mutable z: Terminal.t option;
      (**The terminal symbol of interest, if the LR(1) automaton is executed. *)

    mutable input: Symbol.t array;
      (**The input. *)

    mutable items: Item.t array;
    mutable keys: int array;
    mutable ancestors: int array;
      (**The configuration [i], where [0 <= i < size], is described by its
         item [items.(i)], its key [keys.(i)], and its ancestor
         [ancestors.(i)], which is the index of a configuration, or -1 for
         the start configuration. These three arrays have the same length. *)

    mutable size: int;
      (**The number of configurations discovered so far. *)

    mutable head: int;
      (**The number of configurations processed so far. The configurations
         whose index lies in the semi-open interval [\[head, size)] form the
         queue. *)

    mutable stamps: int array;
    mutable slots: int array;
      (**A hash table, with open addressing and linear probing, maps a pair
         of an item and a key to the index of the corresponding
         configuration. The slot [j] is occupied if and only if [stamps.(j)]
         is [generation]; then, [slots.(j)] is the index of a configuration.
         These two arrays have the same length, which is a power of two and
         is at least twice [size], so there is always an empty slot. *)

    mutable generation: int;
      (**The number of the current search. Incrementing it empties the hash
         table in constant time. It is always positive, whereas the array
         [stamps] is initialized with zeros. *)

  }

  (* [initial_items nt] is the array of the items [nt -> . rhs], where [rhs]
     ranges over the right-hand sides of the productions of the nonterminal
     symbol [nt], in the order of [Production.iternt]. *)

  let initial_items : Nonterminal.t -> Item.t array =
    Nonterminal.tabulate @@ fun nt ->
    let items = ref [] in
    Production.iternt nt (fun prod ->
      items := Item.import (prod, 0) :: !items
    );
    Array.of_list (List.rev !items)

  let create () = {
    z = None;
    input = [||];
    items = [||];
    keys = [||];
    ancestors = [||];
    size = 0;
    head = 0;
    stamps = Array.make 1024 0;
    slots = Array.make 1024 0;
    generation = 1;
  }

  (* The constants used in [hash] are less than [2^30], so they are valid
     literals even where integers have 31 bits. A poor distribution of the
     hash codes could affect only the speed of a search, never its result. *)

  let[@inline] hash item key mask =
    let h = Item.marshal item * 0x2545F491 + key * 0x1B873593 in
    (h lxor (h lsr 15)) land mask

  (* [lookup s item key j] searches the hash table for the configuration
     [(item, key)], beginning at slot [j]. If this configuration has been
     discovered already, then its index is returned. Otherwise, [-1 - j'] is
     returned, where [j'] is the empty slot where this configuration should
     be inserted. *)

  let rec lookup s item key j =
    if s.stamps.(j) <> s.generation then
      -1 - j
    else
      let i = s.slots.(j) in
      if s.keys.(i) = key && Item.equal s.items.(i) item then
        i
      else
        lookup s item key ((j + 1) land (Array.length s.slots - 1))

  let[@inline] find s item key =
    lookup s item key (hash item key (Array.length s.slots - 1))

  (* [grow_configurations s item] makes room for more configurations.
     [item] is an arbitrary item, which is used to fill the new array. *)

  let grow_configurations s item =
    let n = Array.length s.keys in
    let n' = max 1024 (2 * n) in
    let items = Array.make n' item
    and keys = Array.make n' 0
    and ancestors = Array.make n' 0 in
    Array.blit s.items 0 items 0 n;
    Array.blit s.keys 0 keys 0 n;
    Array.blit s.ancestors 0 ancestors 0 n;
    s.items <- items;
    s.keys <- keys;
    s.ancestors <- ancestors

  (* [grow_table s] doubles the size of the hash table. *)

  let grow_table s =
    let capacity = 2 * Array.length s.slots in
    s.stamps <- Array.make capacity 0;
    s.slots <- Array.make capacity 0;
    for i = 0 to s.size - 1 do
      let j = -1 - find s s.items.(i) s.keys.(i) in
      assert (j >= 0);
      s.stamps.(j) <- s.generation;
      s.slots.(j) <- i
    done

  (* [enqueue s ancestor item key] tests whether the configuration
     [(item, key)] has been discovered already. If so, it does nothing.
     Otherwise, it records that this configuration has been discovered and
     that its ancestor is [ancestor], and enqueues it. *)

  let enqueue s ancestor item key =
    let j = find s item key in
    if j < 0 then begin
      let j = -1 - j in
      let i = s.size in
      if i = Array.length s.keys then grow_configurations s item;
      s.items.(i) <- item;
      s.keys.(i) <- key;
      s.ancestors.(i) <- ancestor;
      s.size <- i + 1;
      s.stamps.(j) <- s.generation;
      s.slots.(j) <- i;
      if 2 * s.size > Array.length s.slots then grow_table s
    end

  let reset s z start input =
    assert (Item.is_start start);
    s.z <- z;
    s.input <- input;
    s.size <- 0;
    s.head <- 0;
    s.generation <- s.generation + 1;
    (* The initial lookahead set is the singleton [#]. Therefore, if the
       terminal symbol of interest is [#], then it appears in the initial
       lookahead set; otherwise it doesn't. *)
    let flag =
      match z with
      | Some z when Terminal.equal z Terminal.sharp -> 1
      | Some _ | None -> 0
    in
    enqueue s (-1) start flag

  (* [process s i] explores the transitions out of the configuration [i]. *)

  let process s i =
    let item = s.items.(i)
    and key = s.keys.(i) in
    let prod, pos = Item.export item in
    let rhs = Production.rhs prod in
    if pos < Array.length rhs then begin
      let symbol = rhs.(pos) in
      let offset = key lsr 1 in

      (* A shift transition is followed only if its symbol
         matches the symbol found in the input string. *)
      if offset < Array.length s.input
      && Symbol.equal symbol s.input.(offset) then
        enqueue s i (Item.import (prod, pos+1)) (key + 2);

      (* Epsilon transitions. *)
      match symbol with
      | Symbol.T _  -> ()
      | Symbol.N nt ->
          let flag =
            match s.z with
            | None ->
                0
            | Some z ->
                let nullable, first = Analysis.nullable_first prod (pos + 1) in
                if TerminalSet.mem z first then 1
                else if nullable then key land 1
                else 0
          in
          let key = 2 * offset + flag in
          let items = initial_items nt in
          (* The configurations formed by [key] and by each of the initial
             items of [nt] are always discovered together, by the following
             loop. Indeed, an initial item cannot be reached via a shift
             transition, and [nt] cannot be an internal start symbol, so
             none of these configurations is the start configuration. Thus,
             if the first of them has been discovered already, then all of
             them have, and the loop would have no effect: we skip it. *)
          let n = Array.length items in
          if n > 0 && find s items.(0) key < 0 then
            for k = 0 to n - 1 do
              enqueue s i items.(k) key
            done

    end

  let rec ancestors s i =
    let i = s.ancestors.(i) in
    if i < 0 then
      []
    else
      (s.items.(i), s.keys.(i) lsr 1) :: ancestors s i

  let rec reach s stop key =
    let i = find s stop key in
    if i >= 0 then
      (* We have found a (shortest) path from the start configuration to
         the goal configuration. *)
      ancestors s i
    else begin
      (* If the queue is empty, then the goal configuration is unreachable. *)
      assert (s.head < s.size);
      let i = s.head in
      s.head <- i + 1;
      process s i;
      reach s stop key
    end

  let reach s stop flag =
    let n = Array.length s.input in
    reach s stop (2 * n + if flag then 1 else 0)

end (* Search *)

(* -------------------------------------------------------------------------- *)

(* Explaining shift actions. *)

(* The existence of a shift action stems from the existence of a shift item
   in the LR(0) core that underlies the LR(1) state of interest. That is,
   lookahead sets are not relevant. The existence of a shift item in the
   LR(0) core is explained by finding a path from a start item to the shift
   item in the LR(0) nondeterministic automaton, such that the symbols read
   along this path form the (previously fixed) symbol string that leads to
   the conflict state in the LR(1) automaton. There may be several such
   paths: a shortest one is chosen. There may also be several shift items in
   the conflict state: an arbitrary one is chosen. I believe it would not be
   interesting to display traces for several shift items: they would be
   identical except in their last line (where the desired shift item
   actually appears). *)

(* [follow] builds a derivation out of a (nonempty, reversed) sequence of
   configurations of the nondeterministic LR(0) automaton. Each configuration
   is a pair of an LR(0) item and an offset into the input string. The
   derivation is constructed from bottom to top, that is, beginning at the
   last configuration and moving back towards to the start configuration. *)

let rec follow derivation offset' configs =
  match configs with
  | [] ->
      assert (offset' = 0);
      derivation
  | (item, offset) :: configs ->
      let prod, pos = Item.export item in
      let rhs = Production.rhs prod in
      let derivation =
        if offset = offset' then
          (* This is an epsilon transition. Put a new root node on top of
             the existing derivation. *)
          Derivation.build pos rhs derivation None
        else
          (* This was a shift transition. Tack symbol in front of the
             forest. *)
          Derivation.prepend rhs.(pos) derivation
      in
      follow derivation offset configs

(* Symbolic execution begins with a start item [start], a string of input
   symbols [input], which is to be fully consumed, and a goal item [stop].
   The objective is to find a path through the automaton that leads from the
   start configuration [(start, 0)] to the goal configuration [(stop, n)],
   where [n] is the length of the input string. *)

let shift_search =
  Search.create()

let explain_shift_item start input stop : Derivation.t =
  Search.reset shift_search None start input;
  let configs = Search.reach shift_search stop false in
  (* Turn this path into an explicit derivation. *)
  let n = Array.length input in
  let prod, pos = Item.export stop in
  let rhs = Production.rhs prod in
  let derivation = Derivation.tail pos rhs in
  let derivation = follow derivation n configs in
  derivation

(* -------------------------------------------------------------------------- *)

(* Explaining reduce actions. *)

(* The existence of a reduce action stems from the existence of a reduce
   item, whose lookahead set contains the terminal symbol of interest, in
   the state of interest. Here, lookahead sets are relevant only insofar as
   they contain or do not contain the terminal symbol of interest. In other
   words, lookahead sets can be abstracted by Boolean values. The existence
   of the reduce item is explained by finding a path from a start item to
   the reduce item in the LR(1) nondeterministic automaton, such that the
   symbols read along this path form the (previously fixed) symbol string
   that leads to the conflict state in the LR(1) automaton. There may be
   several such paths: a shortest one is chosen. *)

(* Textual helpers. *)

let because e =
  if e = "" then "" else " because " ^ e

let because_segment_can_vanish pos rhs =
  if pos < Array.length rhs then
    sprintf " because %s can vanish"
      (Symbol.print_subarray false pos rhs)
  else
    ""

(* [follow1] builds a derivation out of a sequence of configurations. The
   end of the sequence is dealt with specially: we want to explain how the
   lookahead symbol appears and is inherited. Once that is done, the rest
   (that is, the beginning) of the derivation is dealt with as above. *)

(* [z] is the lookahead symbol. *)

let rec follow1 z derivation offset' configs =
  match configs with
  | [] ->
      assert (Terminal.equal z Terminal.sharp);
      (* One could emit a comment saying that the lookahead symbol is
         initially [#]. That comment would have to be displayed above
         the derivation, though, and there is no support for that at
         the moment, so let's skip it. *)
      derivation
  | (item, offset) :: configs ->
      let prod, pos = Item.export item in
      let rhs = Production.rhs prod in
      if offset = offset' then

        (* This is an epsilon transition. Attack a new line and add a comment
           that explains why the lookahead symbol is produced or inherited. *)
        let nullable, first = Analysis.nullable_first prod (pos + 1) in
        if TerminalSet.mem z first then
          (* The lookahead symbol is produced (and perhaps also inherited). *)
          let e = Analysis.explain_first z prod (pos + 1) in
          let comment = "lookahead token appears" ^ because e in
          let derivation = Derivation.build pos rhs derivation (Some comment) in
          (* Print the rest of the derivation without paying attention to the
             lookahead symbols. *)
          follow derivation offset configs
        else
          (* The lookahead symbol is not produced; it is inherited. *)
          let comment =
            assert nullable;
            "lookahead token is inherited" ^
            (because_segment_can_vanish (pos + 1) rhs)
          in
          let derivation = Derivation.build pos rhs derivation (Some comment) in
          follow1 z derivation offset configs

      else

        (* This is a shift transition. Tack symbol in front of forest. *)
        let derivation = Derivation.prepend rhs.(pos) derivation in
        follow1 z derivation offset configs

(* Symbolic execution is performed in the same manner as above. The goal
   configuration is formed by the goal item [stop], with the terminal symbol
   of interest [z] in its lookahead set, at offset [n]. *)

(* The search for a path towards a goal configuration depends on the goal
   only insofar as it stops when the goal is discovered. In particular, the
   ancestor of each configuration, which is the configuration out of which it
   is first reached, in breadth-first order, depends only on [z], [start] and
   [input]. Therefore, when several reduce items must be explained in the same
   state, on the same terminal symbol [z], a single search is shared between
   them: for each goal in turn, it is continued until this goal is discovered.
   The paths that are found in this way are identical to those that would be
   found by performing a fresh search for each goal. *)

let reduce_search =
  Search.create()

(* [begin_explaining_reduce_items z start input] prepares a search. It can
   be followed with any number of calls to [explain_reduce_item z input stop],
   with the same terminal symbol [z] and the same input. *)

let begin_explaining_reduce_items z start input =
  Search.reset reduce_search (Some z) start input

let explain_reduce_item z input stop : Derivation.t =
  let configs = Search.reach reduce_search stop true in
  (* Turn this path into an explicit derivation. *)
  let n = Array.length input in
  let derivation = Derivation.empty in
  let derivation = follow1 z derivation n configs in
  derivation

(* -------------------------------------------------------------------------- *)

(* A counter of how many conflicts could *not* be explained. *)

(* When this counter is nonzero, we display a message on the standard output
   channel. This can help us detect regressions via [make test]. *)

let unexplainable =
  ref 0

let log_unexplainable c =
  if !unexplainable > 0 then
    Report.log c
      "%d conflict%s could not be explained."
      !unexplainable
      (if !unexplainable > 1 then "s" else "")

(* -------------------------------------------------------------------------- *)

(* [foreach_conflict_node] enumerates every node [node] that has a conflict,
   together with the set [ts] of conflict symbols at this node. *)

let foreach_conflict_node yield =
  iter @@ fun node ->
  let transitions = A.transitions node
  and reductions = A.reductions node in
  let ts = Reductions.conflict_symbols transitions reductions in
  if not (TerminalSet.is_empty ts) then
    yield node ts

(* -------------------------------------------------------------------------- *)

(* [count z state] counts the shift and reduce items
   that involve the lookahead symbol [z]
   in the closed LR(1) state [state]. *)

let count z (state : Lr0.CLR1.t) : int * int =
  Item.Map.fold (fun item ts (shift, reduce) ->
    match Item.classify item with
    | Item.Shift (Symbol.T t, _)
      when Terminal.equal t z ->
        shift + 1, reduce
    | Item.Reduce _
      when TerminalSet.mem z ts ->
        shift, reduce + 1
    | _ ->
        shift, reduce
  ) state (0, 0)

(* [derivations z start input state] builds a map of items to derivations.
   [z] is the terminal symbol of interest. [start], [input], and [state] are
   the start item, sequence of input symbols, and closed goal state. *)

(* We build a map that contains at most one shift item and as many reduce
   items as possible. Including multiple shift items would not help produce
   a better explanation. *)

let derivations z start input (state : Lr0.CLR1.t) : Derivation.t Item.Map.t =
  let still_looking_for_shift_item = ref true in
  begin_explaining_reduce_items z start input;
  Item.Map.fold (fun item ts derivations ->
    match Item.classify item with
    | Item.Shift (Symbol.T t, _)
      when !still_looking_for_shift_item && Terminal.equal t z ->
        still_looking_for_shift_item := false;
        let derivation = explain_shift_item start input item in
        Item.Map.add item derivation derivations
    | Item.Reduce _
      when TerminalSet.mem z ts ->
        let derivation = explain_reduce_item z input item in
        Item.Map.add item derivation derivations
    | _ ->
        derivations
  ) state Item.Map.empty

(* -------------------------------------------------------------------------- *)

(* Textual helpers. *)

let conflict_kind shift reduce =
  if shift > 0 && reduce > 1 then
    "shift/reduce/reduce"
  else if shift > 0 then
    "shift/reduce"
  else
    "reduce/reduce"

let if_plural ts text =
  if TerminalSet.cardinal ts > 1 then text else ""

(* -------------------------------------------------------------------------- *)

(* [try_explain out node ts] explains a conflict at [node] on the symbols
   [ts]. The explanation is written to the output channel [out]. In rare
   cases, discussed further on, this attempt can fail; then [Oops] is
   raised. *)

(* To explain a conflict at [node], we construct a partial canonical LR(1)
   automaton, looking for a conflict in a state of the canonical automaton
   that corresponds to [node]. *)

(* If Pager's original compatibility criterion is used, then Pager's
   algorithm can merge two states as soon as one of them has a conflict.
   Therefore we cannot be too specific about the conflict that we expect to
   find in the canonical automaton. So, we must supply a set [ts] of
   conflict symbols and accept any conflict that involves one of them. *)

(* Our variant of Pager's compatibility criterion is less aggressive, and
   can create a new conflict on the symbol [t], by merging two states, only
   if one of these states already has a conflict on the symbol [t].
   Therefore, if desired, we would be able to explain a conflict on every
   symbol in the set [ts]. Nevertheless, to avoid drowning the user with
   information, we prefer to focus on a single arbitrary symbol in [ts]. *)

module Partial =
  LR1Partial.Make(A)

let try_explain out node ts =

  (* Construct a partial canonical automaton. *)
  let module P = Partial.Run(struct
    let goal = node
    let conflicts = ts
  end) in
  assert (Item.is_start P.source);
  let closure = Lr0.CLR1.closure P.goal in

  (* Determine what kind of conflict was found. *)
  let shift, reduce = count P.t closure in
  let kind = conflict_kind shift reduce in

  (* Explain how the conflict state is reached. *)
  fprintf out "\n\
    ** Conflict (%s) in state %d.\n\
    ** Token%s involved: %s\n%s\
    ** This state is reached from %s after reading:\n\n%s\n"
    kind (A.encode node)
    (if_plural ts "s")
    (TerminalSet.print ts)
    (if_plural ts @@
      sprintf "** The following explanations concentrate on token %s.\n"
        (Terminal.print P.t)
    )
    (Nonterminal.print false (Item.get_start P.source))
    (Symbol.print_array false P.path)
  ;

  (* Examine the items in that state, focusing on one particular symbol.
     Out of the shift items, we explain just one -- this seems enough.
     We explain each of the reduce items. *)

  (* Build a mapping of items to derivations. *)
  let derivations = derivations P.t P.source P.path closure in

  (* Factor out the common context among all derivations, so as to avoid
     repeating it. This helps prevent derivation trees from drifting too
     far away towards the right. It also helps produce sub-derivations
     that are quite compact. *)
  let context, derivations = Derivation.factor derivations in

  (* Display the common context. *)
  fprintf out
    "\n** The derivations that appear below have the following common factor:\
     \n** (The question mark symbol (?) represents the spot where the derivations begin to differ.)\n\n";
  Derivation.printc out context;

  (* Then, display the sub-derivations. *)
  derivations |> Item.Map.iter @@ fun item derivation ->

    fprintf out
      "\n** In state %d, looking ahead at %s, "
      (A.encode node)
      (Terminal.print P.t);

    begin match Item.classify item with
    | Item.Shift _ ->
        fprintf out
          "shifting is permitted\n** because of the following sub-derivation:\n\n"
    | Item.Reduce prod ->
        fprintf out
          "reducing production\n** %s\n** is permitted because of the following sub-derivation:\n\n"
          (Production.print prod)
    end;

    Derivation.print out derivation

(* This comment is emitted when we are unable to explain a conflict. *)

let construction_mode_comment () =
  match X.construction_mode with
  | `LALR ->
      "This may be an artificial conflict caused by your use of --lalr"
  | `Canonical
  | `InclusionOnly
  | `Pager ->
      "Please send your grammar to Menhir's developers"

(* [cannot_explain out node ts] is invoked when we are unable to explain a
   conflict at [node] on the symbols [ts]. This can happen either because the
   automaton has been butchered by conflict resolution directives or because
   [--lalr] is enabled, giving rise to so-called mysterious (unexplainable)
   LALR conflicts. We write an error message to the .conflicts file and
   continue. *)

let cannot_explain out node ts =
  incr unexplainable;
  fprintf out "\n\
    ** Conflict (unexplainable) in state %d.\n\
    ** Token%s involved: %s\n\
    ** %s.\n%!"
    (A.encode node)
    (if_plural ts "s")
    (TerminalSet.print ts)
    (construction_mode_comment())

let explain out node ts =
  try
    try_explain out node ts;
    flush out
  with LR1Partial.Oops ->
    cannot_explain out node ts

(* -------------------------------------------------------------------------- *)

(* The main loop. *)

(* 2018/09/05: when [--explain] is enabled, always create a fresh .conflicts
   file (wiping out any pre-existing file), even if there are in fact no
   conflicts. This should avoid confusion with outdated .conflicts files. *)

let write filename =
  IO.write filename @@ fun out ->
  foreach_conflict_node @@ fun node ts ->
  explain out node ts

let write c filename =
  unexplainable := 0;
  write filename;
  log_unexplainable c

end (* Run *)
