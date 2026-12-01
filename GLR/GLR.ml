(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU Library General Public License version 2, with a    *)
(*   special exception on linking, as described in the file LICENSE.          *)
(*                                                                            *)
(******************************************************************************)

open Printf
open GLRAPI
open GSS
let empty, singleton = MiniBabySet.(empty, singleton)

(* [debug] enables well-formedness checks. It should normally be [false]. *)
let debug   = false

(* [verbose] enables information messages. It should normally be [false]. *)
let verbose = false

(* [deterministic_mode_enabled] enables the deterministic mode. It should
   normally be [true]. *)
let deterministic_mode_enabled =
  true

(* See the long comment above the function [deterministic_mode]. *)
let no_ddepth = -1

(* -------------------------------------------------------------------------- *)

(* The exception [Reject] is raised by a semantic action to forbid (cancel) a
   reduction. We publish the function [reject], so we retain the possibility
   of using a different mechanism in the future. *)

exception Reject

let[@inline] reject () =
  raise Reject

(* -------------------------------------------------------------------------- *)

module Make (D : DATA) = struct
open D

type node = (state, semv) GSS.node
type path = (state, semv) Path.t

(* The components of the structure [D] that the parser uses at every step are
   bound here, once. Inside the functions that follow, a reference to one of
   these variables is a single read, whereas a reference to a component of
   [D] follows a path through this structure every time it is evaluated. *)

let start : int =
  (Production.start :> int)

let length =
  Production.length

let token2value =
  Semv.token2value

let unique_action_code =
  State.unique_action_code

let goto_prod =
  State.goto_prod

(* [is_start prod] determines whether the production [prod] is a start
   production. It is defined in terms of [Production.start] as follows. *)

let[@inline] is_start (prod : production) : bool =
  (prod :> int) < start

(* [action prod input path] executes the semantic action of the production
   [prod], which must not be a start production. It fetches the semantic
   action in the array [Production.actions], whose indexing is off by
   [Production.start], and calls it; this is cheaper than a call to
   [Production.action], which itself must call the semantic action. *)

let actions =
  Production.actions

let[@inline] action (prod : production) input path =
  actions.((prod :> int) - start) input path

(* Somewhat remarkably, the fact that LR(1) states are integers in the range
   [\[0, n)] is exploited only inside [Tops]. In the present file, states are
   considered entirely opaque, except in [compare_nodes] below. *)

module Tops =
  Tops.Make(struct
    type state = D.state
    type semv = D.semv
  end)

(* -------------------------------------------------------------------------- *)

(* Operations on sets of edges. *)

(* An ordering on nodes; an ordering on edges. *)

let[@inline] compare_nodes (node1 : node) (node2 : node) =
  let c = node1.date - node2.date in
  if c <> 0 then c else (node1.state :> int) - (node2.state :> int)
    (* here, too, we use the fact that states are integers *)

let compare_edges edge1 edge2 =
  compare_nodes edge1.node edge2.node

let sentinel_edge : (state, semv) GSS.edge =
  let dummy_node = {
    state = (Obj.magic 0 : state);
    date = -1;
    edges = empty;
    ddepth = 0;
  } in
  { node = dummy_node; semv = Obj.magic (); locked = false }

(* Installing and finding edges. *)

(**[install parent edge] installs the new edge [edge] on the node [parent].   *)
let[@inline] install parent edge : unit =
  (* This is not the first edge carried by the node [parent]. Therefore the
     node [parent] becomes a join point in the GSS. The node [parent] must
     be a top node. Its deterministic depth must be [no_ddepth], which means
     that its deterministic depth has not yet been computed. *)
  (* The physical comparison of [parent.edges] with [empty], a constant
     constructor, is exact, and (unlike the generic structural comparison)
     costs one instruction. *)
  assert (parent.edges != empty);
  assert (parent.ddepth = no_ddepth);
  parent.edges <- MiniBabySet.add_absent compare_edges edge parent.edges;
  if debug then MiniBabySet.check parent.edges

(**[foreach_edge parent] enumerates the outgoing edges of the node [parent].  *)
let[@inline] foreach_edge parent yield =
  MiniBabySet.iter yield parent.edges

(**[find_existing_edge parent child] determines whether an edge from
   [parent] to [child] already exists, returning [sentinel_edge] if not. *)
let[@inline] find_existing_edge (parent : node) (child : node) =
  let date1 = child.date
  and state1 = (child.state :> int) in
  let rec loop (t : (state, semv) GSS.edge MiniBabySet.tree) =
    match t with
    | MiniBabySet.TLeaf ->
        sentinel_edge
    | MiniBabySet.TSingle edge ->
        let node2 = edge.node in
        if date1 = node2.date && state1 = (node2.state :> int) then edge
        else sentinel_edge
    | MiniBabySet.TNode { l; v; r; _ } ->
        let node2 = v.node in
        let c = date1 - node2.date in
        let c = if c <> 0 then c else state1 - (node2.state :> int) in
        if c = 0 then v
        else loop (if c < 0 then l else r)
  in
  loop parent.edges

(**[has_edge parent edge] determines whether the edge [edge] appear among
   the outgoing edges of the node [parent]. It is used for debugging only. *)
let has_edge node edge =
  assert debug;
  MiniBabySet.mem compare_edges edge node.edges

(**[unique_path node n path] grows the path [path], whose leftmost node is
   [node], with [n] edges. This function is invoked when the parser runs in
   deterministic mode; it is known that there is a unique way of growing this
   path with [n] edges. *)
let rec unique_path node n path =
  if debug then assert (node == Path.leftmost path);
  if n = 0 then
    path
  else begin
    match (node.edges : (state, semv) GSS.edge MiniBabySet.tree) with
    | MiniBabySet.TSingle edge ->
        unique_path edge.node (n-1) (Path.grow edge path)
    | _ ->
        assert false
  end

let[@inline] unique_path node n =
  assert (n <= node.ddepth);
  unique_path node n (Path.empty node)

(* -------------------------------------------------------------------------- *)

(* A linear-time validity check for the GSS. (Debugging only.) *)

module Node = struct
  type t = node
  let equal node1 node2 =
    assert debug;
    node1.state = node2.state && node1.date = node2.date
  let hash node =
    assert debug;
    Hashtbl.hash (node.state, node.date)
end

module NodeTable =
  Hashtbl.Make(Node)

(* [check_GSS tops] traverses the GSS, starting from the top nodes in
   the set [tops], and checks that the GSS seems well-formed. *)

let check_GSS (tops : Tops.t) =
  assert debug;
  let visited  = NodeTable.create 1024
  and visiting = NodeTable.create 1024 in
  let while_visiting node action =
    (* If this assertion fails, the GSS is cyclic. *)
    assert (not (NodeTable.mem visiting node));
    NodeTable.add visiting node ();
    action();
    NodeTable.remove visiting node
  in
  let rec visit node =
    match NodeTable.find visited node with
    | node' ->
        (* If this assertion fails, then there are two physically distinct
           nodes with the same [state] and [date] fields. *)
        assert (node == node')
    | exception Not_found ->
        discover node
  and discover node =
    NodeTable.add visited node node;
    while_visiting node @@ fun () ->
    (* This node is the initial node if and only if it has no edges. *)
    (* We assume that this fact is true; we cannot check it. We do not
       have a way of testing whether [node.state] is an initial state. *)
    let initial = (node.edges = empty) in
    (* If this is the initial node then [node.date] must be zero. The converse
       implication is false: there can exist several nodes at date zero. *)
    if initial then assert (node.date = 0);
    (* If this node's deterministic depth is nonzero then it must have
       exactly one child, whose deterministic depth is smaller by one.
       If this node's deterministic depth is zero then either it is the
       initial node or it must carry several edges. *)
    assert (node.ddepth >= 0);
    if node.ddepth > 0 then begin
      assert (MiniBabySet.is_singleton node.edges);
      let edge = MiniBabySet.extract_singleton node.edges in
      let child = edge.node in
      assert (child.ddepth = node.ddepth - 1)
    end
    else
      assert (initial || MiniBabySet.cardinal node.edges > 0);
    (* Along every outgoing edge, the generation index must be preserved or
       must decrease. *)
    foreach_edge node @@ fun edge ->
    let child = edge.node in
    assert (child.date <= node.date);
    visit child
  in
  Tops.iter tops visit

(* [check_path tops path] checks that the reduction path [path] seems
   well-formed. *)

let rec check_path tops path =
  assert debug;
  match path with
  | Path.Empty top ->
      (* [top] must be a top node. *)
      assert (Tops.present tops top)
  | Path.Edge (edge, path) ->
      let node = Path.leftmost path in
      (* [edge] must be an outgoing edge of the node [node]. *)
      assert (has_edge node edge);
      check_path tops path

(* -------------------------------------------------------------------------- *)

(* Verbosity. *)

(* [show_node node] shows one node. *)

let show_node (node : node) =
  assert verbose;
  sprintf "%d/%d" (node.state :> int) node.date

(* [show_path path] shows a path.
   The path, read from left to right,
   goes from top node to bottom node. *)

let rec show_path path =
  match path with
  | Path.Empty top ->
      show_node top
  | Path.Edge (edge, path) ->
      show_path path ^ " -> " ^ show_node edge.node

(* [show_tops tops] shows a list of the current top nodes. *)

let show_tops tops =
  assert verbose;
  eprintf "There are currently %d top nodes:" (Tops.cardinal tops);
  Tops.iter tops (fun node -> eprintf " %s" (show_node node));
  eprintf "\n%!"

(* [discovered_reduction top prod path] announces that a reduction path has
   been discovered and is about to be inserted into the reduction queue. *)

let discovered_reduction top prod path =
  assert verbose;
  eprintf "In node %s, " (show_node top);
  if is_start prod then
    eprintf "can accept via the path %s\n"
      (show_path path)
  else
    eprintf "can reduce %s via the path %s\n"
      (Production.print prod) (show_path path)

(* [creating_new_node_and_edge top edge] announces the creation of a new top
   node and a new edge. *)

let creating_new_node_and_edge top edge =
  assert verbose;
  eprintf "Creating a new node %s and a new edge %s -> %s.\n"
    (show_node top) (show_node top) (show_node edge.node)

(* [creating_new_edge top edge] announces the creation of a new edge out of an
   existing top node. *)

let creating_new_edge top edge =
  assert verbose;
  eprintf "Creating a new edge %s -> %s out of the existing node %s.\n"
    (show_node top) (show_node edge.node) (show_node top)

(* [merging top edge] announces that two semantic values are being merged
   on the edge [edge] out of the top node [top]. *)

let merging top edge =
  assert verbose;
  eprintf "Merging semantic values on existing edge %s -> %s...\n"
    (show_node top) (show_node edge.node)

(* [reducing prod path] announces that the production [prod] is being reduced
   along the path [path]. *)

let reducing prod path =
  assert verbose;
  eprintf "Now reducing %s along the path %s...\n"
    (Production.print prod) (show_path path)

(* -------------------------------------------------------------------------- *)

(* Following McPeak, we use a priority queue of reduction tasks. *)

(* McPeak calls it the reduction worklist. *)

(* The queue is a binary min-heap. It preserves McPeak's priority order: a
   task with a smaller extent comes first, and, among tasks with the same
   extent, a task with a greater production index comes first. The order in
   which two tasks with the same extent and production are extracted depends
   on the history of the heap; it influences the order in which the merge
   functions are applied, so the heap algorithm (that is, the sequence of
   comparisons and moves performed by [sift_up] and [sift_down]) must not be
   changed lightly. *)

(* The heap itself contains only integers. The entry at heap index [i]
   occupies three consecutive slots of the array [heap], beginning at offset
   [3 * i]: the extent, the production index, and a ticket. A ticket is an
   index into the array [paths], where the path of the task is stored. Thus,
   sifting an entry up or down the heap moves three integers and requires no
   write barrier, whereas moving a pointer to a path inside a long-lived
   array would cost one write barrier per level.

   The extent and the production are compared lexicographically; they are not
   packed into a single integer, so there is no assumption about the width of
   an integer and no bound on the extent or on the number of productions.

   Let [capacity] be the length of the array [paths]. The length of the array
   [heap] is [3 * capacity]. The tickets found at the heap indices in the
   interval [\[0, capacity)] always form a permutation of this interval. The
   entries at the indices in [\[0, size)] are live: their tickets designate
   the paths of the pending tasks. The tickets at the indices in
   [\[size, capacity)] are free; the corresponding entries of [paths] contain
   a dummy path, so a path is not retained after its task has been
   extracted. *)

module Q : sig
  type t
  val create      : node -> t
  val insert      : t -> node -> production -> path -> unit
  val is_empty    : t -> bool
  val peek_prod   : t -> production
  val peek_path   : t -> path
  val discard_min : t -> unit
end = struct

  type t = {
    mutable size : int;
    mutable heap : int array;
    mutable paths : path array;
    dummy_path : path;
  }

  let create dummy_node = {
    size = 0;
    heap = [||];
    paths = [||];
    dummy_path = Path.empty dummy_node;
  }

  let[@inline] is_empty q =
    q.size = 0

  (* The accesses to the array [heap] are not checked. They are safe because
     the length of this array is [3 * capacity] and because every heap index
     [j] that is read or written satisfies [0 <= j < capacity], so the
     offsets [3 * j], [3 * j + 1] and [3 * j + 2] lie within the array:

     - [peek_prod], [peek_path] and [discard_min] require a nonempty queue,
       that is, [0 < size <= capacity], and access the heap indices [0] and
       [size - 1];
     - [insert] accesses the heap index [size] after making sure that [size <
       capacity] holds, and passes it to [sift_up];
     - [sift_up heap i ...] calls itself with the parent index [(i - 1) / 2],
       which lies in [\[0, i)], because [i] is then positive;
     - [sift_down heap len i ...] is called by [discard_min] with [i = 0] and
       [0 < len < capacity], and accesses and calls itself with a child index
       [left] or [right] only after checking that it is less than [len].

     The accesses to the array [paths], which are indexed by tickets, are
     checked. *)

  (* The following two functions require the queue to be nonempty. *)

  let[@inline] peek_prod q =
    (* This integer was obtained from a production in [insert]. *)
    (Obj.magic (Array.unsafe_get q.heap 1 : int) : production)

  let[@inline] peek_path q =
    q.paths.(Array.unsafe_get q.heap 2)

  (* [grow q] is called when the queue is full. The new heap indices receive
     the new tickets. *)

  let[@inline never] grow q =
    let cap = Array.length q.paths in
    assert (q.size = cap);
    let new_cap =
      if cap = 0 then 8
      else if cap <= 512 then cap * 2
      else cap + cap / 2
    in
    let heap = Array.make (3 * new_cap) 0
    and paths = Array.make new_cap q.dummy_path in
    Array.blit q.heap 0 heap 0 (3 * cap);
    Array.blit q.paths 0 paths 0 cap;
    for i = cap to new_cap - 1 do
      heap.(3 * i + 2) <- i
    done;
    q.heap <- heap;
    q.paths <- paths

  let[@inline] set (heap : int array) i (ext : int) (prod : int) (ticket : int) =
    let o = 3 * i in
    Array.unsafe_set heap o ext;
    Array.unsafe_set heap (o + 1) prod;
    Array.unsafe_set heap (o + 2) ticket

  (* [less ext1 prod1 ext2 prod2] is the strict priority order on tasks. *)

  let[@inline] less (ext1 : int) (prod1 : int) (ext2 : int) (prod2 : int) =
    ext1 < ext2 || (ext1 = ext2 && prod1 > prod2)

  let rec sift_up (heap : int array) i ext prod ticket =
    if i = 0 then
      set heap 0 ext prod ticket
    else
      let p = (i - 1) lsr 1 in
      let o = 3 * p in
      let pext = Array.unsafe_get heap o
      and pprod = Array.unsafe_get heap (o + 1) in
      if less ext prod pext pprod then begin
        set heap i pext pprod (Array.unsafe_get heap (o + 2));
        sift_up heap p ext prod ticket
      end
      else
        set heap i ext prod ticket

  let[@inline] insert q top (prod : production) path =
    if debug then assert (Path.rightmost path == top);
    (* Both endpoints are known when the path is discovered. *)
    let i = q.size in
    if i = Array.length q.paths then grow q;
    q.size <- i + 1;
    let ext = top.date - (Path.leftmost path).date in
    assert (0 <= ext);
    let heap = q.heap in
    (* The heap index [i] holds a free ticket. *)
    let ticket = Array.unsafe_get heap (3 * i + 2) in
    q.paths.(ticket) <- path;
    sift_up heap i ext (prod : production :> int) ticket

  let rec sift_down (heap : int array) len i ext prod ticket =
    let left = (i lsl 1) + 1 in
    if left >= len then
      set heap i ext prod ticket
    else
      let l = 3 * left in
      let lext = Array.unsafe_get heap l
      and lprod = Array.unsafe_get heap (l + 1) in
      let right = left + 1 in
      if right >= len then begin
        if less lext lprod ext prod then begin
          set heap i lext lprod (Array.unsafe_get heap (l + 2));
          set heap left ext prod ticket
        end
        else
          set heap i ext prod ticket
      end
      else
        let r = l + 3 in
        let rext = Array.unsafe_get heap r
        and rprod = Array.unsafe_get heap (r + 1) in
        if less lext lprod rext rprod then begin
          if less lext lprod ext prod then begin
            set heap i lext lprod (Array.unsafe_get heap (l + 2));
            sift_down heap len left ext prod ticket
          end
          else
            set heap i ext prod ticket
        end
        else begin
          if less rext rprod ext prod then begin
            set heap i rext rprod (Array.unsafe_get heap (r + 2));
            sift_down heap len right ext prod ticket
          end
          else
            set heap i ext prod ticket
        end

  let discard_min q =
    let n = q.size - 1 in
    q.size <- n;
    let heap = q.heap in
    (* Release the path of the minimum entry, so it is not retained, and
       remember its ticket. *)
    let ticket0 = Array.unsafe_get heap 2 in
    q.paths.(ticket0) <- q.dummy_path;
    (* If the queue is now empty, then the heap index 0 keeps this ticket,
       which is now free. *)
    if n > 0 then begin
      (* Remove the last entry; its heap index receives the free ticket. *)
      let o = 3 * n in
      let ext = Array.unsafe_get heap o
      and prod = Array.unsafe_get heap (o + 1)
      and ticket = Array.unsafe_get heap (o + 2) in
      Array.unsafe_set heap (o + 2) ticket0;
      (* Re-insert the last entry at the root. *)
      sift_down heap n 0 ext prod ticket
    end

end

let rec enqueue_paths queue top prod node n path =
  if debug then assert (node == Path.leftmost path);
  if n = 0 then begin
    if verbose then discovered_reduction top prod path;
    Q.insert queue top prod path
  end
  else begin
    let edges = node.edges in
    assert (edges != empty);
    enqueue_paths_tree queue top prod (n - 1) path edges
  end

and enqueue_paths_tree queue top prod n_minus_1 path
    (t : (state, semv) GSS.edge MiniBabySet.tree) =
  match t with
  | MiniBabySet.TLeaf ->
      ()
  | MiniBabySet.TSingle edge ->
      enqueue_paths queue top prod edge.node n_minus_1 (Path.grow edge path)
  | MiniBabySet.TNode { l; v = edge; r; _ } ->
      enqueue_paths_tree queue top prod n_minus_1 path l;
      enqueue_paths queue top prod edge.node n_minus_1 (Path.grow edge path);
      enqueue_paths_tree queue top prod n_minus_1 path r

(* -------------------------------------------------------------------------- *)

(* Populating the priority queue [queue] with reduction tasks. *)

(* The parameter [input] is used to determine which reductions are enabled. *)

(* The treatment of default reductions is entirely implicit. The function
   [State.foreach_reduction state input], which enumerates the enabled
   reductions, does not expect the lookahead symbol as a parameter; instead
   it expects the input stream [input]. If the state [state] has a default
   reduction then this function does not query [input] to see the lookahead
   symbol. Thus, the next input symbol is requested only if and when needed.
   This is important, as a correct parser (without end-of-stream conflicts)
   should accept a segment of the input without requesting the input symbol
   that follows this segment. *)

(* [accumulate_reduction_paths'' input queue top edge] searches for all
   reduction paths that start at the node [top], whose first edge is [edge],
   and that are permitted by the current lookahead symbol [lookahead input].
   It inserts all such paths into the queue [queue]. *)

let accumulate_reduction_paths'' input queue top edge =
  if debug then assert (has_edge top edge);
  State.foreach_reduction top.state input @@ fun prod ->
  let n = length prod in
  if 0 < n then
    let path = Path.grow edge (Path.empty top) in
    enqueue_paths queue top prod edge.node (n-1) path

(* [accumulate_reduction_paths' input queue top] searches for all reduction
   paths that start at the node [top] and are permitted by the current
   lookahead symbol. It inserts all such paths into the queue [queue]. *)

let accumulate_reduction_paths' input queue top =
  State.foreach_reduction top.state input @@ fun prod ->
  let n = length prod in
  let path = Path.empty top in
  enqueue_paths queue top prod top n path

(* [accumulate_reduction_paths input queue tops] searches for all reduction
   paths that start at a top node in the set [tops] and are permitted by the
   current lookahead symbol. It inserts all such paths into the queue
   [queue]. *)

let[@inline] accumulate_reduction_paths input queue tops =
  Tops.iter tops @@ fun top ->
  accumulate_reduction_paths' input queue top

(* -------------------------------------------------------------------------- *)

(* [reduce ... prod path] deals with a reduction task that has just been
   extracted out of the priority queue. The task is to reduce the production
   [prod] along the path [path]. *)

(* The parameter [input] is used to determine which reductions are enabled. *)

(* The parameter [queue] is used to enqueue new reduction tasks. *)

(* The parameter [tops] is used to test for the existence of top nodes
   and to register new top nodes. *)

let reduce input queue tops prod path =
  if debug then assert (not (is_start prod));
  if debug then check_path tops path;

  (* Lock the edges of this path. *)
  if debug then Path.lock path;

  (* Execute the semantic action. Give it access to the path [path] so it can
     extract semantic values out of the path's edges. The semantic action can
     raise [Reject] to cancel this reduction. *)
  match action prod input path with
  | exception Reject -> ()
  | semv ->

  (* Determine the target state of the goto transition that we want to take. *)
  let left = Path.leftmost path in
  let state = goto_prod left.state prod in

  (* Test whether a top node for this state already exists. *)
  let right = Tops.find_or_sentinel tops state in

  if Tops.is_sentinel right then
      (* A node that represents the desired state does not yet exist. *)
      (* Create a new edge and a new node. *)
      let edge = { node = left; semv; locked = false } in
      let date = Tops.date tops in
      let edges = singleton edge
      and ddepth = no_ddepth in
      let right = { state; date; edges; ddepth } in
      (* This node is a new top node. *)
      let top = right in
      Tops.register tops top;
      if debug then Tops.check tops;
      (* New reduction opportunities may exist at this new node,
         which we must insert into the queue. (NOTE A) *)
      if verbose then creating_new_node_and_edge top edge;
      if verbose then eprintf "Discovering paths out of this new node...\n";
      accumulate_reduction_paths' input queue top

  else begin
      assert (right.date = Tops.date tops);
      (* There is already a node [right] which represents the desired state. *)
      (* Test whether there exists an edge from [right] down to [left]. *)
      let edge = find_existing_edge right left in

      if edge != sentinel_edge then begin
          (* There is already an edge. This edge carries a semantic value.
             We must merge it with the new semantic value [semv] that we
             have just computed. *)
          (* It must be the case that this edge is not yet locked; otherwise,
             this implies that McPeak's bottom-up strategy does not achieve
             the desired effect. *)
          assert (edge.node == left);
          if verbose then merging right edge;
          if debug then assert (not edge.locked);
          let nt = Production.lhs prod in
          edge.semv <- Semv.merge nt edge.semv semv input left.date right.date
      end
      else begin
          (* There is no edge. We must create and install this edge. *)
          let edge = { node = left; semv; locked = false } in
          install right edge;
          if verbose then creating_new_edge right edge;
          (* This new edge may create new reduction opportunities. We must
             detect them and insert them into the queue. We limit our search
             to paths whose top node is [right] and whose first edge is
             [edge]. (NOTE B) (NOTE C) *)
          let top = right in
          if verbose then eprintf "Discovering paths out of this new edge...\n";
          accumulate_reduction_paths'' input queue top edge
      end
  end

(* NOTE A: This function call is missing in McPeak's pseudo-code
   (TR UCB/CSD-2-1214, Figure 8, reduceViaPath, last case).
   This has been acknowledged by McPeak:
   https://scottmcpeak.com/elkhound/reduceViaPath_bug.html *)

(* NOTE B. This is where McPeak calls [enqueueLimitedReductions]. McPeak
   himself follows Farshi and Rekers. In McPeak's code, this function searches
   *every top node* for paths that use the new edge, *not necessarily as their
   first edge*. This is a source of inefficiency. However, in our case, there
   cannot be a reduction path that uses the new edge, but not as its first
   edge. Such a path would start at an ancestor of [right], say [ancestor].
   (This ancestor could be [right] itself, if there is a cycle, but this is
   irrelevant.) Because [right] and all of its ancestors are top nodes, the
   (nonempty) path segment from [ancestor] to [right] would have to be labeled
   with nullable symbols. Thus, the production that we might hope to reduce
   would necessarily exhibit a nullable suffix. We assume that the grammar has
   no right nullable rules; therefore this situation cannot arise. *)

(* NOTE C. Scott and Johnstone ("Right Nulled GLR Parsers", 2006) seem to
   claim that if the grammar has no right nullable rules then a new child
   (a new edge) is never added to a node that already has a parent. They
   make this claim (in section 3.2 and on page 594) about their Algorithm
   1e, a variant of Tomita's Algorithm 1. If this property were true also
   of our algorithm, then we could assert that the node [right] has no
   parent. (That would not be useful; just good to know.) However, it is
   unclear to me why this property might be true. Scott and Johnstone do
   not give a proof. They cite a technical report which does not seem to
   be available online ("Tomita-Style generalized LR parsers"). *)

(* It is important to ensure that every reduction path is enqueued at most
   once. This is the case because [accumulate_reduction_paths] and friends
   are called in just three places, which cover distinct paths:

   - initially, in [accumulate_reduction_paths], we discover the reduction
     paths that start at existing top nodes;
   - when a new top node is created, we discover the reduction paths that
     start at this node (NOTE A), and only those;
   - when a new edge towards an existing node is created, we discover the
     reduction paths that begin with this edge (NOTE B), and only those.

   It seems easy to convince oneself that no path is discovered twice. *)

(* This property is important because it guarantees that two identical
   parse trees, spanning the same input segment, are never constructed.
   This in turn guarantees that among the semantic values that we merge
   using [merge], no two values can be identical. (That is, unless the
   user intentionally discards information -- but that is her concern.) *)

(* -------------------------------------------------------------------------- *)

(* Success (acceptance) is detected when a start production is reduced. *)

(* Our ordering, [Task.compare], is such that a reduction task that concerns
   a start production is always treated last. (Its extent is maximal, and
   the start symbol is shallowest.) Therefore, the reduction queue must be
   empty. This implies that this successful result is the only successful
   result that one might hope to find at this input offset. *)

(* This said, perhaps it would be possible to continue parsing and succeed
   at a greater input offset. *)

let accept prod path =
  assert (is_start prod);
  assert (Production.length prod = 1);
  assert (Path.length path = 1);
  let edge = Path.extract path in
  edge.semv

(* -------------------------------------------------------------------------- *)

(* The following two mutually recursive functions form the main loop of the
   GLR algorithm. The algorithm alternates between reductions and shifts. *)

type work = {
  queue: Q.t;
  tops: Tops.t;
}

(* [exhaust_reductions ...] repeatedly performs reductions until the reduction
   queue [queue] becomes empty. A call [reduce ... path] can insert new
   reduction tasks into the queue. Once the queue becomes empty, control is
   transmitted to [perform_shifts]. *)

let rec exhaust_reductions input ({ queue; tops } as work) =
  if Q.is_empty queue then begin
    compute_ddepths tops;
    perform_shifts input work
  end
  else
    let prod = Q.peek_prod queue
    and path = Q.peek_path queue in
    Q.discard_min queue;
    if is_start prod then begin
      assert (Q.is_empty queue);
      accept prod path
    end
    else begin
      if verbose then reducing prod path;
      reduce input queue tops prod path;
      exhaust_reductions input work
    end

(* [perform_shifts ...] consumes one input symbol and performs all shifts,
   creating a new generation of top nodes. Then, it populates the reduction
   queue with the reductions that are enabled in these new nodes, and
   transfers control back to [exhaust_reductions]. *)

and perform_shifts input ({ queue; tops } as work) =
  if debug then check_GSS tops;
  if verbose then show_tops tops;
  let date = Tops.date tops in
  (* Before consuming the next input symbol, retrieve its semantic value. *)
  let semv = token2value (Input.lookahead input) in
  (* Increment the date. The set [tops] becomes empty and ready to be
     populated with the top nodes of the new generation. *)
  Tops.bump tops;
  if debug then Tops.check tops;
  (* Now perform the shifts. *)
  let () =
    (* For every top node [node] in the previous generation, *)
    Tops.iter_prev tops @@ fun node ->
    (* if this node can shift the next input symbol, *)
    State.foreach_shift node.state input @@ fun state ->
    (* construct an edge, *)
    let edge = { node; semv; locked = true } in
    (* leading either to an existing top node in the new generation
       or to a new top node that we create and register. *)
    let top = Tops.find_or_sentinel tops state in
    if not (Tops.is_sentinel top) then begin
        if verbose then eprintf "Shifting from node %s to existing node %s.\n"
          (show_node node) (show_node top);
        install top edge
    end
    else begin
        let date = date + 1
        and edges = singleton edge
        and ddepth = no_ddepth in
        let top = { state; date; edges; ddepth } in
        Tops.register tops top;
        if verbose then eprintf "Shifting from node %s to new node %s.\n"
          (show_node node) (show_node top);
        if debug then Tops.check tops
    end
  in
  (* Now declare the current input symbol consumed. This cannot be done
     earlier, because [State.foreach_shift] implicitly consults it. *)
  Input.consume input;
  (* If the number of shifts that have been performed is zero, fail. *)
  if Tops.cardinal tops = 0 then
    raise (Error (Tops.elements_prev tops));
  (* Populate the reduction queue and go back to performing reductions. *)
  assert (Q.is_empty queue);
  (* At this point, if there is only one node in the new generation,
     then we can switch to deterministic mode. *)
  if deterministic_mode_enabled && Tops.cardinal tops = 1 then
    let () = compute_ddepths tops in
    let top = Tops.extract_singleton tops in
    if verbose then eprintf "Entering deterministic mode.\n%!";
    deterministic_mode (Lazy.from_val work) input top
  else
    normal_mode input work

and normal_mode input ({ queue; tops } as work) =
  if verbose then eprintf "Discovering reduction paths...\n";
  accumulate_reduction_paths input queue tops;
  exhaust_reductions input work

(* -------------------------------------------------------------------------- *)

(* The deterministic mode. *)

(* McPeak suggests that GLR is significantly slower than LR, so one can save
   significant time by switching to a "deterministic mode" when there is only
   one stack top. As far as I can see, the main reasons why the deterministc
   mode can be faster are:

   - there is no need to maintain the top set;
   - there is no need for reductions to travel through the reduction queue;
   - one can look up an LR action table, which combines shift and reduce
     actions, instead of separately looking up a shift table and a reduction
     table;
   - once a sequence of reductions is over, there is no need to test every
     node in the sequence to find out which nodes can shift.

   The main potential overhead introduced by the deterministic mode is the
   need to maintain each node's deterministic depth. Our measurements show
   that this overhead is very small.

   This said, our measurements suggest that the performance improvement
   permitted by the deterministic mode is not so great as one might expect.
   On a fully deterministic grammar, we measure it as roughly 1.6x, that is,
   a 60% performance improvement. *)

(* The manner in which we compute each node's deterministic depth is not the
   same as McPeak. He initializes a node's ddepth to its correct value when
   this node is first created; and, when an existing node receives a new edge,
   he resets this node's ddepth to zero. The problem, though, is that if this
   node has parents then the ddepth of every top node must be recomputed.
   (McPeak uses the reference counts to efficiently detect this situation.)
   (This problem arises only in the presence of ε productions.) McPeak does
   not indicate when and how he performs this recomputation. A look at his
   code (glr.cc, GLR::rwlShiftNonterminal, line 2061) shows that he performs
   it immediately and in a naïve way, by repeatedly iterating over all top
   nodes. Instead, we note that it is possible to perform it just once and in
   only one iteration over the top nodes. We proceed as follows:

   - When a new generation is opened, every newly created node in this
     generation temporarily receives ddepth [no_ddepth].

   - When a top node receives a new edge, its ddepth is [no_ddepth]
     and remains [no_ddepth].

   - When a generation is about to be closed,
     in one iteration over the top nodes,
     we compute the true ddepth of every top node.

   The computation described in the last point involves traversing the acyclic
   graph formed by the top nodes. (If the grammar has no ε productions then
   this graph has no edges.) We see two ways of performing this computation:

   - Traverse the graph in topological order, using, say, depth-first search.
     The [ddepth] field itself can be exploited to mark nodes.

   - Iterate over the top nodes in an arbitrary order. If a node has a single
     child, set its ddepth to the ddepth of its child plus one; otherwise set
     it to zero. This computation always yields a sound over-approximation of
     the true ddepth. If the grammar has no ε productions then it yields an
     exact result.

   The first approach seems preferable, as it always yields an exact result.
   The second approach might be cheaper by a constant factor, because it is
   linear scan versus depth-first search. If the grammar has no ε productions
   then the two approaches are the same. *)

(* When running in deterministic mode, the reduction queue and top set are
   either still unallocated or empty. The parameter [input] is the remaining
   input; the parameter [top] is the top node of the stack. *)

and deterministic_mode work input top =
  assert (top.ddepth <> no_ddepth);
  let code = unique_action_code top.state input in
  let opcode = code land 0b11 in
  if opcode = 0b10 then begin
      let state : state = Obj.magic (code lsr 2) in
      let node = top in
      (* Construct an edge and a new node. *)
      let semv = token2value (Input.lookahead input) in
      let edge = { node; semv; locked = true } in
      let date = node.date + 1
      and edges = singleton edge
      and ddepth = node.ddepth + 1 in
      let top = { state; date; edges; ddepth } in
      if verbose then creating_new_node_and_edge top edge;
      (* Consume the current input symbol. *)
      Input.consume input;
      (* Continue. *)
      deterministic_mode work input top
  end
  else if opcode = 0b01 then begin
      let prod : production = Obj.magic (code lsr 2) in
      (* Test whether we can remain in deterministic mode. This is the case if
         the deterministic depth of the current node is large enough. *)
      let n = length prod in
      if top.ddepth < n then begin
        if verbose then eprintf
            "Unable to reduce down to depth %d in deterministic mode.\n" n;
        leave_deterministic_mode work input top
      end
      else
        (* Construct the reduction path. *)
        let path = unique_path top n in
        if is_start prod then
          accept prod path
        else
          let () = if verbose then reducing prod path in
          (* Lock the edges of this path. *)
          if debug then Path.lock path;
          (* Execute the semantic action. *)
          match action prod input path with
          | exception Reject -> raise (Error [top])
          | semv ->
          (* Take a goto transition. *)
          let left = Path.leftmost path in
          let state = goto_prod left.state prod in
          (* Create a new edge and a new node. *)
          let node = left in
          let edge = { node; semv; locked = false } in
          let date = top.date in
          let edges = singleton edge
          and ddepth = left.ddepth + 1 in
          let top = { state; date; edges; ddepth } in
          if verbose then creating_new_node_and_edge top edge;
          (* Continue. *)
          deterministic_mode work input top
  end
  else if code = 0b11 then begin
      if verbose then eprintf
        "Unable to remain in deterministic mode due to multiple actions.\n";
      leave_deterministic_mode work input top
  end
  else
      raise (Error [top])

(* Leaving the deterministic mode requires restoring the invariant of the
   normal mode.  *)

and leave_deterministic_mode work input top =
  let ({ queue; tops } as work) = Lazy.force work in
  assert (Q.is_empty queue);
  assert (Tops.cardinal tops = 0);
  if verbose then eprintf "Leaving deterministic mode.\n%!";
  (* Restore the set of top nodes. Its current date should be [top.date]. *)
  let now = top.date in
  Tops.advance tops now;
  (* In order to respect the invariant of the GLR mode, all nodes whose date
     is [top.date] should be top nodes, that is, members of the top set, and
     their ddepth should be reset to [no_ddepth]. We can find these nodes by
     following the unique path out of [top]. *)
  reset tops now top;
  (* We should be good. *)
  if debug then Tops.check tops;
  (* Start parsing in GLR mode again. *)
  normal_mode input work

(* [reset] follows the unique path out of [top], as described above, and
   resets the ddepth of every node along the path to [no_ddepth]. *)

and reset tops now node =
  assert (node.date = now);
  if verbose then eprintf "Registering node %s as a top node.\n"
    (show_node node);
  Tops.register tops node;
  node.ddepth <- no_ddepth;
  let edges = node.edges in
  if MiniBabySet.is_singleton edges then begin
    assert (MiniBabySet.is_singleton edges);
    let edge = MiniBabySet.extract_singleton edges in
    let child = edge.node in
    if child.date = now then
      reset tops now child
  end
  else
    (* There are several edges. The children cannot be top nodes,
       I believe, because they must have been created in GLR mode,
       before deterministic mode was entered. Do not visit them. *)
    if debug then
      assert (MiniBabySet.for_all (fun edge -> edge.node.date < now) edges)

(* -------------------------------------------------------------------------- *)

(* [compute_ddepths tops] computes the deterministic depth of every top node,
   as described by the long comment above the function [deterministic_mode].  *)

and compute_ddepths tops =
  (* Every top node initially has ddepth [no_ddepth]. *)
  if debug then
    assert (Tops.for_all tops @@ fun node -> node.ddepth = no_ddepth);
  (* Traverse the graph of the top nodes via depth-first search. Because this
     graph is acyclic, we cannot possibly hit a node that is currently being
     visited. Thus, when we reach a node, either its ddepth is [no_ddepth],
     which means that this node has not yet been visited, or its ddepth has
     already been set to its correct value. *)
  let now = Tops.date tops in
  Tops.iter tops (compute now)

and compute_edges now (t : (state, semv) GSS.edge MiniBabySet.tree) =
  match t with
  | MiniBabySet.TLeaf ->
      ()
  | MiniBabySet.TSingle edge ->
      let child = edge.node in
      if child.date = now then compute now child
  | MiniBabySet.TNode { l; v = edge; r; _ } ->
      compute_edges now l;
      let child = edge.node in
      if child.date = now then compute now child;
      compute_edges now r

and compute now node =
  assert (node.date = now);
  if node.ddepth = no_ddepth then
    (* This node has not yet been visited. *)
    let edges = node.edges in
    if MiniBabySet.is_singleton edges then begin
      let edge = MiniBabySet.extract_singleton edges in
      let child = edge.node in
      if child.date = now then
        compute now child;
      assert (child.ddepth <> no_ddepth);
      node.ddepth <- 1 + child.ddepth
    end
    else begin
      compute_edges now edges;
      node.ddepth <- 0
    end;
    if verbose then
      eprintf "The deterministic depth of node %s is %d.\n"
        (show_node node) node.ddepth

(* -------------------------------------------------------------------------- *)

(* The entry point. *)

(* [start state input] starts the parser in the initial state [state]. *)

let start state input =
  (* assert (State.is_start state); *)
  (* Initialize a start node. *)
  let date = 0
  and edges = MiniBabySet.empty
  and ddepth = no_ddepth in
  let top = { state; date; edges; ddepth } in
  (* Allocate the top set and reduction queue when first entering GLR mode.
     The top set's arrays are proportional to the size of the automaton. *)
  let work = lazy (
    let tops = Tops.create State.n in
    if debug then Tops.check tops;
    { queue = Q.create top; tops }
  ) in
  (* Start parsing in deterministic mode (if enabled). *)
  if deterministic_mode_enabled then begin
    if verbose then eprintf "Starting in deterministic mode.\n%!";
    top.ddepth <- 0;
    deterministic_mode work input top
  end
  else begin
    let work = Lazy.force work in
    let tops = work.tops in
    Tops.register tops top;
    if debug then Tops.check tops;
    normal_mode input work
  end

(* -------------------------------------------------------------------------- *)

end (* Make *)
