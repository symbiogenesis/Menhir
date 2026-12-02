(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU Library General Public License version 2, with a    *)
(*   special exception on linking, as described in the file LICENSE.          *)
(*                                                                            *)
(******************************************************************************)

open GSS

module Make (T : sig

  (**We exploit the fact that LR(1) states are integers. *)
  type state = private int

  (**The type of semantic values is arbitrary. *)
  type semv

end) = struct
open T
type node = (state, semv) GSS.node

(* The set of the top nodes. *)

(* A node in the most recent generation (that is, the current generation) is
   known as a top node. It can also be thought of as the root of an LR stack. *)

(* Two nodes in the same generation cannot correspond to the same state; that
   is, they cannot have the same [state] field. Therefore, in particular, two
   top nodes cannot have the same state. *)

(* A mutable data structure, [tops], keeps track of the set of the top nodes.
   This data structure must support the following operations:

   - iterating over all top nodes (in the current generation);
   - determining whether a top node with a certain state number exists;
   - inserting a new top node;
   - iterating over all top nodes in the previous generation;
   - switching to a fresh new generation. *)

(* To support iteration, we use an array of nodes, of which a prefix is in
   use. To support iterating over the previous generation, we keep a second
   array of nodes. To support fast switching to a new generation, we simply
   swap the two arrays.

   The number of nodes is bounded by the number of states, but most
   generations have just a few nodes, and a set of top nodes is created each
   time a parser that has entered the nondeterministic mode is run. So, we do
   not want to allocate arrays whose size is the number of states unless
   they are needed. The data structure is therefore in one of two modes:

   - In the small mode, which is the initial mode, the two arrays of nodes
     have length [threshold], and a lookup by state number is performed by
     searching the array of nodes of the current generation. This requires
     at most [threshold] comparisons.

   - In the large mode, the two arrays of nodes have length [n], where [n] is
     the number of states, so they never need to grow, and a lookup by state
     number uses a table, an array indexed by states. Inside each array
     slot, we do not store an optional node, as one might expect; instead we
     store a node. A current entry and an outdated entry can be distinguished
     by testing the field [date]. This implies that the table never needs to
     be reset.

   The data structure moves to the large mode, and stays there, as soon as a
   generation receives more than [threshold] nodes, or as soon as the number
   of lookups that have been performed in the small mode reaches a quarter of
   the number of states. Thus, a parser that spends a long time in
   nondeterministic mode quickly gets the table, at a cost that is at most
   proportional to the work that it has already performed; whereas a parser
   that enters the nondeterministic mode briefly, perhaps because its input
   is short, never pays a cost that is proportional to the number of states.

   In the small mode, the table is an empty array. The field [limit] is the
   length of the table; thus, the test [s < tops.limit], where [s] is a state
   number, tells whether the large mode is active. *)

let threshold =
  4

type t = {

  n: int;
  (**[n] is the number of states of the LR(1) automaton. *)

  mutable count: int;
  (**[count] is the number of top nodes in the current generation. This number
     can grow as new nodes as registered. *)

  mutable nodes: node array;
  (**[nodes] is the set of top nodes in the current generation. These nodes
     are stored in the array [nodes] in the interval [\[0, count)]. The
     length of this array is [threshold] in the small mode and [n] in the
     large mode. *)

  mutable now: int;
  (**The current date; that is, the number of the current generation. *)

  mutable table: node array;
  (**In the small mode, [table] is an empty array. In the large mode, it is
     a finite map of state numbers to nodes, an array of length [n]. If the
     node [node] found at offset [s] in the table is such that [node.date =
     now] then it is the top node that corresponds to the state [s].
     Otherwise it is a stale node and should be ignored. *)

  mutable limit: int;
  (**[limit] is the length of the array [table]: 0 in the small mode, [n] in
     the large mode. *)

  mutable budget: int;
  (**In the small mode, [budget] is the number of lookups that can still be
     performed before moving to the large mode. *)

  mutable prev_count: int;
  (**[prev_count] is the number of top nodes in the previous generation. *)

  mutable prev_nodes: node array;
  (**[prev_nodes] is the set of top nodes in the previous generation. They are
     stored in the array [prev_nodes] in the interval [\[0, prev_count)]. The
     length of this array is the same as the length of the array [nodes]. *)

}

(* [large tops] tells whether the large mode is active. *)

let[@inline] large tops =
  tops.limit > 0

let check tops =
  let n = tops.n in
  assert (0 <= tops.count && tops.count <= n);
  assert (tops.count <= Array.length tops.nodes);
  assert (0 <= tops.prev_count && tops.prev_count <= n);
  assert (tops.prev_count <= Array.length tops.prev_nodes);
  assert (tops.limit = Array.length tops.table);
  assert (Array.length tops.prev_nodes = Array.length tops.nodes);
  assert (Array.length tops.nodes = if large tops then n else threshold);
  (* Check that every node in [tops.nodes] is current and (if the table
     exists) is present in the table. Mark which states are represented.
     Check that no state is represented twice. *)
  let mark = Array.make n None in
  for i = 0 to tops.count-1 do
    let node = tops.nodes.(i) in
    assert (node.date = tops.now);
    let s = (node.state :> int) in
    if large tops then assert (tops.table.(s) == node);
    assert (mark.(s) = None);
    mark.(s) <- Some node
  done;
  (* Check that every current node in [tops.table] is present in
     [tops.nodes]. *)
  if large tops then begin
    assert (Array.length tops.table = n);
    for s = 0 to n-1 do
      let node = tops.table.(s) in
      assert (node.date <= tops.now);
      if node.date = tops.now then
        match mark.(s) with
        | None ->
            assert false
        | Some node' ->
            assert (node == node')
    done
  end;
  (* Check that every node in [tops.prev_nodes] belongs in the previous
     generation. *)
  for i = 0 to tops.prev_count-1 do
    let node = tops.prev_nodes.(i) in
    assert (node.date = tops.now - 1)
  done

(* The node [sentinel] is used to fill the logically empty slots of the arrays
   [nodes], [table], and [prev_nodes]. The main thing that matters about this
   node is that its [date] field must contain a recognizably invalid value. We
   use [-1]. *)

(* Our use of [Obj.magic] to obtain a dummy state is not really dangerous,
   considering that states are really integers. *)

let sentinel = {
  state = (Obj.magic 0 : state);
  date = -1;
  edges = MiniBabySet.empty;
  ddepth = 0;
}

let create n =
  let count = 0
  and nodes = [| sentinel; sentinel; sentinel; sentinel |]
  and now = 0
  and table = [||]
  and limit = 0
  and budget = n / 4
  and prev_count = 0
  and prev_nodes = [| sentinel; sentinel; sentinel; sentinel |] in
  (* The function [search] relies on the following fact. *)
  assert (threshold = 4);
  { n; count; nodes; now; table; limit; budget; prev_count; prev_nodes }

let[@inline] iter tops yield =
  for i = 0 to tops.count-1 do
    let node = tops.nodes.(i) in
    yield node
  done

let[@inline] for_all tops p =
  (* We cannot use [Array.for_all] because we are interested in a segment
     of the array, not in the whole array. *)
  let i = ref (tops.count - 1) in
  while 0 <= !i && p tops.nodes.(!i) do i := !i - 1 done;
  !i = -1

let[@inline] iter_prev tops yield =
  for i = 0 to tops.prev_count-1 do
    let node = tops.prev_nodes.(i) in
    yield node
  done

let elements_prev tops =
  let nodes = ref [] in
  iter_prev tops (fun node -> nodes := node :: !nodes);
  !nodes

let[@inline] is_sentinel (node : node) =
  node == sentinel

(* [search tops s] searches the array [tops.nodes] for a node whose state is
   [s]. It returns [sentinel] if there is no such node. It is used in the
   small mode only, so the length of this array is [threshold], that is, 4.
   At most one node can match, so the order in which the nodes are examined
   is irrelevant. *)

let[@inline] search tops (s : int) =
  let nodes = tops.nodes
  and count = tops.count in
  if count > 0 && (nodes.(0).state :> int) = s then nodes.(0)
  else if count > 1 && (nodes.(1).state :> int) = s then nodes.(1)
  else if count > 2 && (nodes.(2).state :> int) = s then nodes.(2)
  else if count > 3 && (nodes.(3).state :> int) = s then nodes.(3)
  else sentinel

(* [enlarge tops] moves from the small mode to the large mode. It allocates
   the table, inserts the nodes of the current generation into it, and
   replaces the two arrays of nodes with arrays of length [n]. *)

let[@inline never] enlarge tops =
  assert (not (large tops));
  let n = tops.n in
  let table = Array.make n sentinel
  and nodes = Array.make n sentinel
  and prev_nodes = Array.make n sentinel in
  for i = 0 to tops.count - 1 do
    let node = tops.nodes.(i) in
    nodes.(i) <- node;
    table.((node.state :> int)) <- node
  done;
  for i = 0 to tops.prev_count - 1 do
    prev_nodes.(i) <- tops.prev_nodes.(i)
  done;
  tops.table <- table;
  tops.limit <- n;
  tops.nodes <- nodes;
  tops.prev_nodes <- prev_nodes

(* [lookup tops s] returns the top node whose state is [s], if there is one,
   and [sentinel] otherwise. *)

let[@inline never] lookup_small tops (s : int) =
  let node = search tops s in
  (* Charge this lookup to the budget. When the budget is exhausted, move
     to the large mode, which serves the following lookups. *)
  let budget = tops.budget - 1 in
  tops.budget <- budget;
  if budget <= 0 then enlarge tops;
  node

let[@inline] lookup tops (s : int) =
  if s < tops.limit then begin
    let node = tops.table.(s) in
    let date = node.date
    and now = tops.now in
    if date = now then
      node
    else begin
      (* This is a stale node. *)
      assert (date < now);
      sentinel
    end
  end
  else
    lookup_small tops s

let present tops (node : node) =
  let s = (node.state :> int) in
  let node' = if large tops then lookup tops s else search tops s in
  let present = not (is_sentinel node') in
  assert (if present then node == node' else true);
  present

let[@inline] date tops =
  tops.now

let[@inline] cardinal tops =
  tops.count

let[@inline] prev_nodes tops =
  tops.prev_nodes

let[@inline] prev_count tops =
  tops.prev_count

let[@inline] extract_singleton tops =
  assert (cardinal tops = 1);
  let node = tops.nodes.(0) in
  tops.count <- 0;
  (* In the large mode, this node must be removed from the table, because
     the date may remain the same until nodes are registered again. *)
  let s = (node.state :> int) in
  if s < tops.limit then
    tops.table.(s) <- sentinel;
  (* The previous generation should not be consulted.
     Out of precaution, make it empty. *)
  tops.prev_count <- 0;
  node

let[@inline never] register_small tops (node : node) (s : int) =
  (* The node must be absent. *)
  assert (is_sentinel (search tops s));
  (* If the array of nodes is full, move to the large mode. *)
  if tops.count = threshold then enlarge tops;
  (* Push this node into the array of nodes. *)
  let count = tops.count in
  tops.nodes.(count) <- node;
  tops.count <- count + 1;
  (* If the large mode is now active, register this node in the table. *)
  if s < tops.limit then
    tops.table.(s) <- node

let[@inline] register tops (node : node) =
  assert (node.date = tops.now);
  let s = (node.state :> int) in
  if s < tops.limit then begin
    let table = tops.table in
    (* The node must be absent. *)
    assert (table.(s).date <> tops.now);
    (* Push this node into the array of nodes. *)
    let count = tops.count in
    tops.nodes.(count) <- node;
    tops.count <- count + 1;
    (* Register this node in the table. *)
    table.(s) <- node
  end
  else
    register_small tops node s

let[@inline] find_or_sentinel tops (state : state) =
  lookup tops (state :> int)

let[@inline] find tops (state : state) =
  let node = find_or_sentinel tops state in
  if is_sentinel node then None else Some node
let[@inline] bump tops =
  (* Bump the date. *)
  tops.now <- tops.now + 1;
  (* Swap the arrays [nodes] and [prev_nodes]. *)
  let nodes = tops.nodes
  and prev_nodes = tops.prev_nodes in
  tops.nodes <- prev_nodes;
  tops.prev_nodes <- nodes;
  (* Record the number of nodes in the previous generation. *)
  tops.prev_count <- tops.count;
  (* The current generation is fresh, therefore empty. *)
  tops.count <- 0

let[@inline] advance tops date =
  assert (cardinal tops = 0);
  assert (tops.now <= date);
  (* Set the date. *)
  tops.now <- date

end (* Make *)