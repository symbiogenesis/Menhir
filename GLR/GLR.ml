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

(* Operations on sets of edges. *)

(* In both [Make] and [MakePacked], states are represented as integers. *)

let[@inline] compare_nodes (node1 : ('s, 'v) GSS.node) (node2 : ('s, 'v) GSS.node) =
  let c = node1.date - node2.date in
  if c <> 0 then c else (Obj.magic node1.state : int) - (Obj.magic node2.state : int)

let compare_edges edge1 edge2 =
  compare_nodes edge1.node edge2.node

let sentinel_edge_raw : (int, Obj.t) GSS.edge =
  let dummy_node = {
    state = 0;
    date = -1;
    edges = empty;
    ddepth = 0;
  } in
  { node = dummy_node; semv = Obj.magic (); locked = false }

let[@inline] sentinel_edge () : ('s, 'v) GSS.edge =
  Obj.magic sentinel_edge_raw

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

(* Specialized monomorphic [add_absent_edge] over [MiniBabySet.tree] with
   [compare_nodes] inlined directly, avoiding indirect [cmp] closure calls. *)

type 'v raw_tree =
  | RLeaf
  | RSingle of 'v
  | RNode of { l : 'v raw_tree; v : 'v; r : 'v raw_tree; w : int }

let () =
  assert (Obj.magic MiniBabySet.empty == RLeaf);
  assert (match Obj.magic (MiniBabySet.singleton 42) with
    | RSingle 42 -> true
    | _ -> false);
  assert (match Obj.magic (MiniBabySet.add_absent compare 1 (MiniBabySet.singleton 2)) with
    | RNode { l = RSingle 1; v = 2; r = RLeaf; w = 3 } -> true
    | _ -> false)

let[@inline] raw_weight t =
  match t with
  | RLeaf -> 1
  | RSingle _ -> 2
  | RNode { w; _ } -> w

let raw_alpha = 29

let[@inline] raw_not_left_heavy wl wr =
  raw_alpha * wl <= (100 - raw_alpha) * wr

let[@inline] raw_not_right_heavy wl wr =
  raw_not_left_heavy wr wl

let[@inline] raw_like_weights wl wr =
  raw_not_left_heavy wl wr && raw_not_right_heavy wl wr

let[@inline] raw_create'' w l v r =
  if w = 2 then RSingle v
  else RNode { l; v; r; w }

let[@inline] raw_create l v r =
  raw_create'' (raw_weight l + raw_weight r) l v r

let[@inline] raw_create' wl l v wr r =
  raw_create'' (wl + wr) l v r

let raw_rotate_left l v r =
  match r with
  | RLeaf -> assert false
  | RSingle rv ->
      raw_create (raw_create l v RLeaf) rv RLeaf
  | RNode { l = rl; v = rv; r = rr; _ } ->
      raw_create (raw_create l v rl) rv rr

let raw_rotate_right l v r =
  match l with
  | RLeaf -> assert false
  | RSingle lv ->
      raw_create RLeaf lv (raw_create RLeaf v r)
  | RNode { l = ll; v = lv; r = lr; _ } ->
      raw_create ll lv (raw_create lr v r)

let raw_balance_right_heavy wl l v wr r =
  match r with
  | RLeaf | RSingle _ -> assert false
  | RNode { l = rl; v = rv; r = rr; _ } ->
      let wrl = raw_weight rl in
      let wrr = wr - wrl in
      if raw_like_weights wl wrl && raw_like_weights (wl + wrl) wrr then
        raw_create'' (wl + wr) (raw_create' wl l v wrl rl) rv rr
      else
        raw_rotate_left l v (raw_rotate_right rl rv rr)

let raw_balance_left_heavy wl l v wr r =
  match l with
  | RLeaf | RSingle _ -> assert false
  | RNode { l = ll; v = lv; r = lr; _ } ->
      let wll = raw_weight ll in
      let wlr = wl - wll in
      if raw_like_weights wlr wr && raw_like_weights wll (wlr + wr) then
        raw_create'' (wl + wr) ll lv (raw_create' wlr lr v wr r)
      else
        raw_rotate_right (raw_rotate_left ll lv lr) v r

let raw_join_quasi_siblings l v r =
  let wl = raw_weight l and wr = raw_weight r in
  if raw_not_left_heavy wl wr then
    if raw_not_right_heavy wl wr then
      raw_create' wl l v wr r
    else
      raw_balance_right_heavy wl l v wr r
  else
    raw_balance_left_heavy wl l v wr r

let add_absent_edge (edge : (int, Obj.t) GSS.edge)
    (t : (int, Obj.t) GSS.edge MiniBabySet.tree)
    : (int, Obj.t) GSS.edge MiniBabySet.tree =
  let date1 = edge.node.date
  and state1 = edge.node.state in
  let rec go (t : (int, Obj.t) GSS.edge raw_tree) =
    match t with
    | RLeaf ->
        RSingle edge
    | RSingle v ->
        let node2 = v.node in
        let c = date1 - node2.date in
        let c = if c <> 0 then c else state1 - node2.state in
        assert (c <> 0);
        if c < 0 then
          RNode { l = RSingle edge; v; r = RLeaf; w = 3 }
        else
          RNode { l = RLeaf; v; r = RSingle edge; w = 3 }
    | RNode { l; v; r; _ } ->
        let node2 = v.node in
        let c = date1 - node2.date in
        let c = if c <> 0 then c else state1 - node2.state in
        assert (c <> 0);
        if c < 0 then
          let l' = go l in
          if l == l' then t else raw_join_quasi_siblings l' v r
        else
          let r' = go r in
          if r == r' then t else raw_join_quasi_siblings l v r'
  in
  Obj.magic (go (Obj.magic t))

let[@inline] install_edge (parent : (int, Obj.t) GSS.node)
    (edge : (int, Obj.t) GSS.edge) : unit =
  assert (parent.edges != empty);
  assert (parent.ddepth = no_ddepth);
  parent.edges <- add_absent_edge edge parent.edges;
  if debug then MiniBabySet.check parent.edges

(**[foreach_edge parent] enumerates the outgoing edges of the node [parent].  *)
let[@inline] foreach_edge parent yield =
  MiniBabySet.iter yield parent.edges

(**[find_existing_edge parent child] determines whether an edge from
   [parent] to [child] already exists, returning [sentinel_edge ()] if not. *)
let[@inline] find_existing_edge (parent : ('s, 'v) GSS.node) (child : ('s, 'v) GSS.node) =
  let date1 = child.date
  and state1 : int = Obj.magic child.state
  and sentinel : ('s, 'v) GSS.edge = sentinel_edge () in
  let rec loop (t : ('s, 'v) GSS.edge MiniBabySet.tree) =
    match t with
    | MiniBabySet.TLeaf ->
        sentinel
    | MiniBabySet.TSingle edge ->
        let node2 = edge.node in
        if date1 = node2.date && state1 = (Obj.magic node2.state : int) then edge
        else sentinel
    | MiniBabySet.TNode { l; v; r; _ } ->
        let node2 = v.node in
        let c = date1 - node2.date in
        let c = if c <> 0 then c else state1 - (Obj.magic node2.state : int) in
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
    match (node.edges : ('s, 'v) GSS.edge MiniBabySet.tree) with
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

module IntNode = struct
  type t = (int, Obj.t) GSS.node
  let equal node1 node2 =
    assert debug;
    node1.state = node2.state && node1.date = node2.date
  let hash node =
    assert debug;
    Hashtbl.hash (node.state, node.date)
end

module NodeTable =
  Hashtbl.Make(IntNode)

(* [check_GSS iter_tops] traverses the GSS, starting from the top nodes
   enumerated by [iter_tops], and checks that the GSS seems well-formed. *)

let check_GSS (iter_tops : (('s, 'v) GSS.node -> unit) -> unit) =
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
  iter_tops (fun node -> visit (Obj.magic node : IntNode.t))

(* [check_path present_top path] checks that the reduction path [path] seems
   well-formed. *)

let rec check_path present_top path =
  assert debug;
  match path with
  | Path.Empty top ->
      (* [top] must be a top node. *)
      assert (present_top top)
  | Path.Edge (edge, path) ->
      let node = Path.leftmost path in
      (* [edge] must be an outgoing edge of the node [node]. *)
      assert (has_edge node edge);
      check_path present_top path

(* -------------------------------------------------------------------------- *)

(* Verbosity. *)

(* [show_node node] shows one node. *)

let show_node (node : ('s, 'v) GSS.node) =
  assert verbose;
  sprintf "%d/%d" (Obj.magic node.state : int) node.date

(* [show_path path] shows a path.
   The path, read from left to right,
   goes from top node to bottom node. *)

let rec show_path path =
  match path with
  | Path.Empty top ->
      show_node top
  | Path.Edge (edge, path) ->
      show_path path ^ " -> " ^ show_node edge.node

(* [show_tops cardinal iter] shows a list of the current top nodes. *)

let show_tops cardinal iter =
  assert verbose;
  eprintf "There are currently %d top nodes:" cardinal;
  iter (fun node -> eprintf " %s" (show_node node));
  eprintf "\n%!"

(* [discovered_reduction top prod path] announces that a reduction path has
   been discovered and is about to be inserted into the reduction queue. *)

let discovered_reduction top prod path =
  assert verbose;
  eprintf "In node %s, " (show_node top);
  eprintf "can reduce #%d via the path %s\n"
    prod (show_path path)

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

(* [reducing prod_name path] announces that the production [prod_name] is being
   reduced along the path [path]. *)

let reducing prod_name path =
  assert verbose;
  eprintf "Now reducing %s along the path %s...\n"
    prod_name (show_path path)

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

(* The heap itself contains only integers. When [Sys.int_size >= 63] and the
   number of productions is at most [2^20] (the common 64-bit case), each entry
   whose extent is below [2^42] occupies two consecutive slots of [heap] at
   offset [2 * i]: a single 63-bit integer key
   [(ext lsl 20) lor (0xfffff - prod)] and a ticket. A smaller extent gives a
   smaller key, and among equal extents a greater production gives a smaller
   [0xfffff - prod] and thus a smaller key, so single-integer comparison
   preserves the exact priority order and sift tie-breaking sequence.

   Otherwise (on 32-bit platforms, when there are more than [2^20]
   productions, or if an extent reaches [2^42]), an entry occupies three
   consecutive slots at offset [3 * i]: the extent, the production index, and
   a ticket.

   A ticket is an index into the array [paths], where the path of the task is
   stored. Thus, sifting an entry up or down the heap moves only unboxed
   integers and requires no write barrier, whereas moving a pointer to a path
   inside a long-lived array would cost one write barrier per level.

   Let [capacity] be the length of the array [paths]. The length of the array
   [heap] is [2 * capacity] (packed) or [3 * capacity] (unpacked). The tickets
   found at the heap indices in the interval [\[0, capacity)] always form a
   permutation of this interval. The entries at the indices in [\[0, size)]
   are live: their tickets designate the paths of the pending tasks. The
   tickets at the indices in [\[size, capacity)] are free; the corresponding
   entries of [paths] contain a dummy path, so a path is not retained after
   its task has been extracted. *)

module Q : sig
  type ('s, 'v) t
  val create      : n_prods:int -> ('s, 'v) GSS.node -> ('s, 'v) t
  val insert      : ('s, 'v) t -> ('s, 'v) GSS.node -> int -> ('s, 'v) Path.t -> unit
  val is_empty    : ('s, 'v) t -> bool
  val peek_prod   : ('s, 'v) t -> int
  val peek_path   : ('s, 'v) t -> ('s, 'v) Path.t
  val discard_min : ('s, 'v) t -> unit
end = struct

  let prod_mask = 0xfffff
  let max_packed_prods = 1 lsl 20
  let max_ext = if Sys.int_size >= 63 then 1 lsl 42 else 0

  type ('s, 'v) t = {
    mutable size : int;
    mutable heap : int array;
    mutable paths : ('s, 'v) Path.t array;
    dummy_path : ('s, 'v) Path.t;
    mutable packed : bool;
  }

  let create ~n_prods dummy_node = {
    size = 0;
    heap = [||];
    paths = [||];
    dummy_path = Path.empty dummy_node;
    packed = Sys.int_size >= 63 && n_prods <= max_packed_prods;
  }

  let[@inline] is_empty q =
    q.size = 0

  (* [grow ~slots q] is called when the queue is full. The new heap indices
     receive the new tickets. *)

  let[@inline never] grow ~slots q =
    let cap = Array.length q.paths in
    assert (q.size = cap);
    let new_cap =
      if cap = 0 then 8
      else if cap <= 512 then cap * 2
      else cap + cap / 2
    in
    let heap = Array.make (slots * new_cap) 0
    and paths = Array.make new_cap q.dummy_path in
    Array.blit q.heap 0 heap 0 (slots * cap);
    Array.blit q.paths 0 paths 0 cap;
    let ticket_off = slots - 1 in
    for i = cap to new_cap - 1 do
      heap.(slots * i + ticket_off) <- i
    done;
    q.heap <- heap;
    q.paths <- paths

  module Q2 = struct

    let[@inline] peek_prod q =
      prod_mask - ((Array.unsafe_get q.heap 0) land prod_mask)

    let[@inline] peek_path q =
      q.paths.(Array.unsafe_get q.heap 1)

    let[@inline] set (heap : int array) i (key : int) (ticket : int) =
      let o = i lsl 1 in
      Array.unsafe_set heap o key;
      Array.unsafe_set heap (o + 1) ticket

    let rec sift_up (heap : int array) i key ticket =
      if i = 0 then
        set heap 0 key ticket
      else
        let p = (i - 1) lsr 1 in
        let o = p lsl 1 in
        let pkey = Array.unsafe_get heap o in
        if key < pkey then begin
          set heap i pkey (Array.unsafe_get heap (o + 1));
          sift_up heap p key ticket
        end
        else
          set heap i key ticket

    let[@inline] insert_key q key path =
      let i = q.size in
      if i = Array.length q.paths then grow ~slots:2 q;
      q.size <- i + 1;
      let heap = q.heap in
      let ticket = Array.unsafe_get heap ((i lsl 1) + 1) in
      q.paths.(ticket) <- path;
      sift_up heap i key ticket

    let rec sift_down (heap : int array) len i key ticket =
      let left = (i lsl 1) + 1 in
      if left >= len then
        set heap i key ticket
      else
        let l = left lsl 1 in
        let lkey = Array.unsafe_get heap l in
        let right = left + 1 in
        if right >= len then begin
          if lkey < key then begin
            set heap i lkey (Array.unsafe_get heap (l + 1));
            set heap left key ticket
          end
          else
            set heap i key ticket
        end
        else
          let r = l + 2 in
          let rkey = Array.unsafe_get heap r in
          if lkey < rkey then begin
            if lkey < key then begin
              set heap i lkey (Array.unsafe_get heap (l + 1));
              sift_down heap len left key ticket
            end
            else
              set heap i key ticket
          end
          else begin
            if rkey < key then begin
              set heap i rkey (Array.unsafe_get heap (r + 1));
              sift_down heap len right key ticket
            end
            else
              set heap i key ticket
          end

    let[@inline] discard_min q =
      let n = q.size - 1 in
      q.size <- n;
      let heap = q.heap in
      let ticket0 = Array.unsafe_get heap 1 in
      q.paths.(ticket0) <- q.dummy_path;
      if n > 0 then begin
        let o = n lsl 1 in
        let key = Array.unsafe_get heap o
        and ticket = Array.unsafe_get heap (o + 1) in
        Array.unsafe_set heap (o + 1) ticket0;
        sift_down heap n 0 key ticket
      end

  end (* Q2 *)

  module Q3 = struct

    let[@inline] peek_prod q =
      Array.unsafe_get q.heap 1

    let[@inline] peek_path q =
      q.paths.(Array.unsafe_get q.heap 2)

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

    let[@inline] insert_with_ext q ext prod path =
      let i = q.size in
      if i = Array.length q.paths then grow ~slots:3 q;
      q.size <- i + 1;
      let heap = q.heap in
      (* The heap index [i] holds a free ticket. *)
      let ticket = Array.unsafe_get heap (3 * i + 2) in
      q.paths.(ticket) <- path;
      sift_up heap i ext prod ticket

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

    let[@inline] discard_min q =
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

  end (* Q3 *)

  let[@inline never] promote_to_unpacked q =
    let cap = Array.length q.paths in
    let old_heap = q.heap in
    let new_heap = Array.make (3 * cap) 0 in
    for i = 0 to q.size - 1 do
      let o2 = i lsl 1 in
      let key = Array.unsafe_get old_heap o2 in
      let ticket = Array.unsafe_get old_heap (o2 + 1) in
      let ext = key lsr 20 in
      let prod = prod_mask - (key land prod_mask) in
      Q3.set new_heap i ext prod ticket
    done;
    for i = q.size to cap - 1 do
      let ticket = Array.unsafe_get old_heap ((i lsl 1) + 1) in
      Array.unsafe_set new_heap (3 * i + 2) ticket
    done;
    q.heap <- new_heap;
    q.packed <- false

  let[@inline] peek_prod q =
    if q.packed then Q2.peek_prod q else Q3.peek_prod q

  let[@inline] peek_path q =
    if q.packed then Q2.peek_path q else Q3.peek_path q

  let[@inline] insert q top prod path =
    if debug then assert (Path.rightmost path == top);
    (* Both endpoints are known when the path is discovered. *)
    let ext = top.date - (Path.leftmost path).date in
    assert (0 <= ext);
    if q.packed then begin
      if ext < max_ext then begin
        assert (0 <= prod && prod <= prod_mask);
        Q2.insert_key q ((ext lsl 20) lor (prod_mask - prod)) path
      end
      else begin
        promote_to_unpacked q;
        Q3.insert_with_ext q ext prod path
      end
    end
    else
      Q3.insert_with_ext q ext prod path

  let[@inline] discard_min q =
    if q.packed then Q2.discard_min q else Q3.discard_min q

end

(* Leaf-edge-eliminating priority queue for [MakePacked]. For reductions of
   length [n >= 1], the leftmost edge is stored in [edges.(ticket)] alongside
   its remaining [Path.t] in [paths.(ticket)], avoiding allocation of the leaf
   [Path.Edge] node. For [n = 0], [edges.(ticket)] holds [sentinel_edge ()]
   and [paths.(ticket)] holds [Path.Empty top]. [extract_min] fuses peek and
   discard_min, returning [prod] and placing the extracted edge/path in
   [q.min_edge] and [q.min_path]. *)

module PQ = struct

  let prod_mask = 0xfffff
  let max_packed_prods = 1 lsl 20
  let max_ext = if Sys.int_size >= 63 then 1 lsl 42 else 0

  type t = {
    mutable size : int;
    mutable heap : int array;
    mutable edges : (int, Obj.t) GSS.edge array;
    mutable paths : (int, Obj.t) Path.t array;
    mutable min_edge : (int, Obj.t) GSS.edge;
    mutable min_path : (int, Obj.t) Path.t;
    dummy_edge : (int, Obj.t) GSS.edge;
    dummy_path : (int, Obj.t) Path.t;
    mutable packed : bool;
  }

  let create ~n_prods dummy_node =
    let dummy_edge = sentinel_edge ()
    and dummy_path = Path.empty dummy_node in
    {
      size = 0;
      heap = [||];
      edges = [||];
      paths = [||];
      min_edge = dummy_edge;
      min_path = dummy_path;
      dummy_edge;
      dummy_path;
      packed = Sys.int_size >= 63 && n_prods <= max_packed_prods;
    }

  let[@inline] is_empty q =
    q.size = 0

  let[@inline never] grow ~slots q =
    let cap = Array.length q.paths in
    assert (q.size = cap);
    let new_cap =
      if cap = 0 then 8
      else if cap <= 512 then cap * 2
      else cap + cap / 2
    in
    let heap = Array.make (slots * new_cap) 0
    and edges = Array.make new_cap q.dummy_edge
    and paths = Array.make new_cap q.dummy_path in
    Array.blit q.heap 0 heap 0 (slots * cap);
    Array.blit q.edges 0 edges 0 cap;
    Array.blit q.paths 0 paths 0 cap;
    let ticket_off = slots - 1 in
    for i = cap to new_cap - 1 do
      Array.unsafe_set heap (slots * i + ticket_off) i
    done;
    q.heap <- heap;
    q.edges <- edges;
    q.paths <- paths

  module Q2 = struct

    let[@inline] set (heap : int array) i (key : int) (ticket : int) =
      let o = i lsl 1 in
      Array.unsafe_set heap o key;
      Array.unsafe_set heap (o + 1) ticket

    let rec sift_up (heap : int array) i key ticket =
      if i = 0 then
        set heap 0 key ticket
      else
        let p = (i - 1) lsr 1 in
        let o = p lsl 1 in
        let pkey = Array.unsafe_get heap o in
        if key < pkey then begin
          set heap i pkey (Array.unsafe_get heap (o + 1));
          sift_up heap p key ticket
        end
        else
          set heap i key ticket

    let[@inline] insert_key q key edge path =
      let i = q.size in
      if i = Array.length q.paths then grow ~slots:2 q;
      q.size <- i + 1;
      let heap = q.heap in
      let ticket = Array.unsafe_get heap ((i lsl 1) + 1) in
      Array.unsafe_set q.edges ticket edge;
      Array.unsafe_set q.paths ticket path;
      sift_up heap i key ticket

    let rec sift_down (heap : int array) len i key ticket =
      let left = (i lsl 1) + 1 in
      if left >= len then
        set heap i key ticket
      else
        let l = left lsl 1 in
        let lkey = Array.unsafe_get heap l in
        let right = left + 1 in
        if right >= len then begin
          if lkey < key then begin
            set heap i lkey (Array.unsafe_get heap (l + 1));
            set heap left key ticket
          end
          else
            set heap i key ticket
        end
        else
          let r = l + 2 in
          let rkey = Array.unsafe_get heap r in
          if lkey < rkey then begin
            if lkey < key then begin
              set heap i lkey (Array.unsafe_get heap (l + 1));
              sift_down heap len left key ticket
            end
            else
              set heap i key ticket
          end
          else begin
            if rkey < key then begin
              set heap i rkey (Array.unsafe_get heap (r + 1));
              sift_down heap len right key ticket
            end
            else
              set heap i key ticket
          end

    let[@inline] extract_min q =
      let n = q.size - 1 in
      q.size <- n;
      let heap = q.heap in
      let key0 = Array.unsafe_get heap 0 in
      let ticket0 = Array.unsafe_get heap 1 in
      q.min_edge <- Array.unsafe_get q.edges ticket0;
      q.min_path <- Array.unsafe_get q.paths ticket0;
      Array.unsafe_set q.edges ticket0 q.dummy_edge;
      Array.unsafe_set q.paths ticket0 q.dummy_path;
      if n > 0 then begin
        let o = n lsl 1 in
        let key = Array.unsafe_get heap o
        and ticket = Array.unsafe_get heap (o + 1) in
        Array.unsafe_set heap (o + 1) ticket0;
        sift_down heap n 0 key ticket
      end;
      prod_mask - (key0 land prod_mask)

  end (* Q2 *)

  module Q3 = struct

    let[@inline] set (heap : int array) i (ext : int) (prod : int) (ticket : int) =
      let o = 3 * i in
      Array.unsafe_set heap o ext;
      Array.unsafe_set heap (o + 1) prod;
      Array.unsafe_set heap (o + 2) ticket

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

    let[@inline] insert_with_ext q ext prod edge path =
      let i = q.size in
      if i = Array.length q.paths then grow ~slots:3 q;
      q.size <- i + 1;
      let heap = q.heap in
      let ticket = Array.unsafe_get heap (3 * i + 2) in
      Array.unsafe_set q.edges ticket edge;
      Array.unsafe_set q.paths ticket path;
      sift_up heap i ext prod ticket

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

    let[@inline] extract_min q =
      let n = q.size - 1 in
      q.size <- n;
      let heap = q.heap in
      let prod = Array.unsafe_get heap 1 in
      let ticket0 = Array.unsafe_get heap 2 in
      q.min_edge <- Array.unsafe_get q.edges ticket0;
      q.min_path <- Array.unsafe_get q.paths ticket0;
      Array.unsafe_set q.edges ticket0 q.dummy_edge;
      Array.unsafe_set q.paths ticket0 q.dummy_path;
      if n > 0 then begin
        let o = 3 * n in
        let ext = Array.unsafe_get heap o
        and prod = Array.unsafe_get heap (o + 1)
        and ticket = Array.unsafe_get heap (o + 2) in
        Array.unsafe_set heap (o + 2) ticket0;
        sift_down heap n 0 ext prod ticket
      end;
      prod

  end (* Q3 *)

  let[@inline never] promote_to_unpacked q =
    let cap = Array.length q.paths in
    let old_heap = q.heap in
    let new_heap = Array.make (3 * cap) 0 in
    for i = 0 to q.size - 1 do
      let o2 = i lsl 1 in
      let key = Array.unsafe_get old_heap o2 in
      let ticket = Array.unsafe_get old_heap (o2 + 1) in
      let ext = key lsr 20 in
      let prod = prod_mask - (key land prod_mask) in
      Q3.set new_heap i ext prod ticket
    done;
    for i = q.size to cap - 1 do
      let ticket = Array.unsafe_get old_heap ((i lsl 1) + 1) in
      Array.unsafe_set new_heap (3 * i + 2) ticket
    done;
    q.heap <- new_heap;
    q.packed <- false

  let[@inline] insert_with_ext q ext prod edge path =
    assert (0 <= ext);
    if q.packed then begin
      if ext < max_ext then begin
        assert (0 <= prod && prod <= prod_mask);
        Q2.insert_key q ((ext lsl 20) lor (prod_mask - prod)) edge path
      end
      else begin
        promote_to_unpacked q;
        Q3.insert_with_ext q ext prod edge path
      end
    end
    else
      Q3.insert_with_ext q ext prod edge path

  let[@inline] extract_min q =
    if q.packed then Q2.extract_min q else Q3.extract_min q

end

let rec enqueue_paths_packed queue top prod node n path =
  if debug then assert (node == Path.leftmost path);
  if n = 0 then begin
    if verbose then discovered_reduction top prod path;
    PQ.insert_with_ext queue 0 prod (sentinel_edge ()) path
  end
  else if n = 1 then begin
    let edges = node.edges in
    assert (edges != empty);
    enqueue_leaf_edges queue top prod path edges
  end
  else begin
    let edges = node.edges in
    assert (edges != empty);
    enqueue_paths_packed_tree queue top prod (n - 1) path edges
  end

and enqueue_leaf_edges queue top prod path
    (t : (int, Obj.t) GSS.edge MiniBabySet.tree) =
  match t with
  | MiniBabySet.TLeaf ->
      ()
  | MiniBabySet.TSingle edge ->
      if verbose then discovered_reduction top prod (Path.grow edge path);
      PQ.insert_with_ext queue (top.date - edge.node.date) prod edge path
  | MiniBabySet.TNode { l; v = edge; r; _ } ->
      enqueue_leaf_edges queue top prod path l;
      if verbose then discovered_reduction top prod (Path.grow edge path);
      PQ.insert_with_ext queue (top.date - edge.node.date) prod edge path;
      enqueue_leaf_edges queue top prod path r

and enqueue_paths_packed_tree queue top prod n_minus_1 path
    (t : (int, Obj.t) GSS.edge MiniBabySet.tree) =
  match t with
  | MiniBabySet.TLeaf ->
      ()
  | MiniBabySet.TSingle edge ->
      enqueue_paths_packed queue top prod edge.node n_minus_1 (Path.grow edge path)
  | MiniBabySet.TNode { l; v = edge; r; _ } ->
      enqueue_paths_packed_tree queue top prod n_minus_1 path l;
      enqueue_paths_packed queue top prod edge.node n_minus_1 (Path.grow edge path);
      enqueue_paths_packed_tree queue top prod n_minus_1 path r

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
    (t : ('s, 'v) GSS.edge MiniBabySet.tree) =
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

(* Success (acceptance) is detected when a start production is reduced. *)

(* Our ordering is such that a reduction task that concerns a start production
   is always treated last. (Its extent is maximal, and the start symbol is
   shallowest.) Therefore, the reduction queue must be empty. This implies that
   this successful result is the only successful result that one might hope to
   find at this input offset. *)

(* This said, perhaps it would be possible to continue parsing and succeed
   at a greater input offset. *)

let accept (prod_length : int array) prod path =
  assert (prod_length.(prod) = 1);
  assert (Path.length path = 1);
  let edge = Path.extract path in
  edge.semv

(* -------------------------------------------------------------------------- *)

(* [compute_edges] and [compute] traverse the graph of the top nodes via
   depth-first search to compute the deterministic depth of every top node,
   as described by the long comment above [deterministic_mode]. *)

let rec compute_edges now (t : ('s, 'v) GSS.edge MiniBabySet.tree) =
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

(* Helpers for unpacking [PackedIntArray.t] tables in [MakePacked]. *)

let table_length ((k, s) : PackedIntArray.t) : int =
  if k = 8 || k = 16 || k = 32 then
    String.length s / (k lsr 3)
  else if k = 1 || k = 2 || k = 4 then
    String.length s * (8 / k)
  else
    invalid_arg "MenhirGLR.GLR.MakePacked: unsupported bit width"

let unpack_array_map (f : int -> int) ((k, s) as table : PackedIntArray.t) : int array =
  let n = table_length table in
  Array.init n (fun i -> f (PackedIntArray.unpack k s i))

let unpack_bitmap name ((k, s) : PackedIntArray.t) : string =
  if k <> 1 then
    invalid_arg
      (sprintf "MenhirGLR.GLR.MakePacked: the %s bitmap must have bit width 1" name);
  s

let unpack_reductions_pool packed_data packed_entry : int array array =
  let pool_data = unpack_array_map (fun x -> x) packed_data in
  let pool_entry = unpack_array_map (fun x -> x) packed_entry in
  (* [PackedIntArray.pack] may pad [pool_entry] with trailing zeros when
     [k < 8]; entries [0..pool_len] are non-decreasing, whereas any padding
     after a non-empty pool drops back to 0. *)
  let m = Array.length pool_entry in
  let pool_len = ref 0 in
  while !pool_len + 1 < m && pool_entry.(!pool_len + 1) >= pool_entry.(!pool_len) do
    incr pool_len
  done;
  Array.init !pool_len (fun i ->
    let start_off = pool_entry.(i) in
    let stop_off = pool_entry.(i + 1) in
    Array.sub pool_data start_off (stop_off - start_off)
  )

(* -------------------------------------------------------------------------- *)

module Make (D : DATA) = struct
open D

type node = (state, semv) GSS.node

(* The components of the structure [D] that the parser uses at every step are
   bound here, once. Inside the functions that follow, a reference to one of
   these variables is a single read, whereas a reference to a component of
   [D] follows a path through this structure every time it is evaluated. *)

let start : int =
  (Production.start :> int)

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

let n_prods =
  start + Array.length actions

let prod_length : int array =
  Array.init n_prods (fun i -> Production.length (Obj.magic i : production))

let prod_lhs : nonterminal array =
  Array.init n_prods (fun i -> Production.lhs (Obj.magic i : production))

let[@inline] action (prod : production) input path =
  Array.unsafe_get actions ((prod :> int) - start) input path

(* Somewhat remarkably, the fact that LR(1) states are integers in the range
   [\[0, n)] is exploited only inside [Tops]. In the present file, states are
   considered entirely opaque, except in [compare_nodes] above. *)

module Tops =
  Tops.Make(struct
    type state = D.state
    type semv = D.semv
  end)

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
  let p = (prod :> int) in
  let n = Array.unsafe_get prod_length p in
  if 0 < n then
    let path = Path.grow edge (Path.empty top) in
    enqueue_paths queue top p edge.node (n - 1) path

(* [accumulate_reduction_paths' input queue top] searches for all reduction
   paths that start at the node [top] and are permitted by the current
   lookahead symbol. It inserts all such paths into the queue [queue]. *)

let accumulate_reduction_paths' input queue top =
  State.foreach_reduction top.state input @@ fun prod ->
  let p = (prod :> int) in
  let n = Array.unsafe_get prod_length p in
  let path = Path.empty top in
  enqueue_paths queue top p top n path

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

let reduce input queue tops (prod : production) path =
  if debug then assert (not (is_start prod));
  if debug then check_path (Tops.present tops) path;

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

      if edge != sentinel_edge () then begin
          (* There is already an edge. This edge carries a semantic value.
             We must merge it with the new semantic value [semv] that we
             have just computed. *)
          (* It must be the case that this edge is not yet locked; otherwise,
             this implies that McPeak's bottom-up strategy does not achieve
             the desired effect. *)
          assert (edge.node == left);
          if verbose then merging right edge;
          if debug then assert (not edge.locked);
          let nt = Array.unsafe_get prod_lhs (prod :> int) in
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

(* The following two mutually recursive functions form the main loop of the
   GLR algorithm. The algorithm alternates between reductions and shifts. *)

type work = {
  queue: (state, semv) Q.t;
  tops: Tops.t;
}

let compute_ddepths tops =
  if debug then
    assert (Tops.for_all tops @@ fun node -> node.ddepth = no_ddepth);
  let now = Tops.date tops in
  Tops.iter tops (compute now)

let rec reset tops now node =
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
    if debug then
      assert (MiniBabySet.for_all (fun edge -> edge.node.date < now) edges)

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
    let prod : production = Obj.magic (Q.peek_prod queue)
    and path = Q.peek_path queue in
    Q.discard_min queue;
    if is_start prod then begin
      assert (Q.is_empty queue);
      accept prod_length (prod :> int) path
    end
    else begin
      if verbose then reducing (Production.print prod) path;
      reduce input queue tops prod path;
      exhaust_reductions input work
    end

(* [perform_shifts ...] consumes one input symbol and performs all shifts,
   creating a new generation of top nodes. Then, it populates the reduction
   queue with the reductions that are enabled in these new nodes, and
   transfers control back to [exhaust_reductions]. *)

and perform_shifts input ({ queue; tops } as work) =
  if debug then check_GSS (Tops.iter tops);
  if verbose then show_tops (Tops.cardinal tops) (Tops.iter tops);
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
      let n = Array.unsafe_get prod_length (prod :> int) in
      if top.ddepth < n then begin
        if verbose then eprintf
            "Unable to reduce down to depth %d in deterministic mode.\n" n;
        leave_deterministic_mode work input top
      end
      else
        (* Construct the reduction path. *)
        let path = unique_path top n in
        if is_start prod then
          accept prod_length (prod :> int) path
        else
          let () = if verbose then reducing (Production.print prod) path in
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
     A parse that remains deterministic never needs them. *)
  let work = lazy (
    let tops = Tops.create State.n in
    if debug then Tops.check tops;
    { queue = Q.create ~n_prods top; tops }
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

end (* Make *)

(* -------------------------------------------------------------------------- *)

(* Direct packed-table GLR engine. *)

(* Like [MenhirLib.TableInterpreter.Make], [MakePacked] unpacks the compact
   tables once at functor instantiation into flat [int array]s (keeping the
   1-bit bitmaps packed), and inlines all table lookups directly into the
   engine functions using [Array.unsafe_get], avoiding indirect calls,
   closure allocations, and [int list] allocations on fork states. *)

module MakePacked (T : TableFormat.PACKED_TABLES) = struct

type state = int
type semv = Obj.t
type node = (state, semv) GSS.node

exception Error = T.Error

let start = T.start
let n_states = T.n
let width = T.terminal_count
let actions = T.semantic_action
let flat_actions = T.flat_action
let needs_positions = T.needs_positions
let n_prods = start + Array.length actions
let token2terminal = T.token2terminal
let token2value = T.token2value
let merge = T.merge

let unit_semv : Obj.t = Obj.repr ()

let dr = unpack_array_map (fun x -> x) T.packed_default_reduction
let uab_s = unpack_bitmap "unique action" T.packed_unique_action_bitmap
let ua_disp = unpack_array_map RowDisplacementDecode.decode T.packed_unique_action_displacement
let ua_data = unpack_array_map (fun x -> x) T.packed_unique_action_data
let sb_s = unpack_bitmap "shift" T.packed_shift_bitmap
let shift_disp = unpack_array_map RowDisplacementDecode.decode T.packed_shift_displacement
let shift_data = unpack_array_map (fun c -> c - 1) T.packed_shift_data
let goto_disp = unpack_array_map RowDisplacementDecode.decode T.packed_goto_displacement
let goto_data = unpack_array_map (fun c -> c - 1) T.packed_goto_data
let prod_lhs = unpack_array_map (fun x -> x) T.packed_lhs
let prod_length = unpack_array_map (fun x -> x) T.packed_length
let red_idx_disp = unpack_array_map RowDisplacementDecode.decode T.packed_reductions_index_displacement
let red_idx_data = unpack_array_map (fun x -> x) T.packed_reductions_index_data
let red_pool =
  unpack_reductions_pool
    T.packed_reductions_pool_data
    T.packed_reductions_pool_entry

let tok_has_val =
  let s = unpack_bitmap "token has value" T.packed_token_has_value in
  Array.init width (fun t -> PackedIntArray.get1 s t <> 0)

let use_flat_ua = n_states * width <= 65536

let ua_row_base =
  Array.init n_states (fun s ->
    let c = Array.unsafe_get dr s in
    if c <> 0 then lnot (c lsr 2)
    else s * width
  )

let flat_ua =
  if use_flat_ua then
    Array.init (n_states * width) (fun idx ->
      let s = idx / width in
      if Array.unsafe_get dr s <> 0 then 0
      else if PackedIntArray.get1 uab_s idx = 0 then 0
      else
        let t = idx - s * width in
        Array.unsafe_get ua_data (Array.unsafe_get ua_disp s + t)
    )
  else
    [||]

let () =
  assert (Array.length dr >= n_states);
  assert (Array.length ua_disp >= n_states);
  assert (Array.length shift_disp >= n_states);
  assert (Array.length goto_disp >= n_states);
  assert (Array.length red_idx_disp >= n_states);
  assert (Array.length prod_lhs >= n_prods);
  assert (Array.length prod_length >= n_prods)

module Tops =
  Tops.Make(struct
    type state = int
    type semv = Obj.t
  end)

let prod_print prod =
  sprintf "#%d" prod

(* -------------------------------------------------------------------------- *)

(* Populating the priority queue [queue] with reduction tasks. *)

let[@inline] lookup_ua s base t =
  if use_flat_ua then Array.unsafe_get flat_ua (base + t)
  else if PackedIntArray.get1 uab_s (base + t) = 0 then 0
  else Array.unsafe_get ua_data (Array.unsafe_get ua_disp s + t)

let accumulate_reduction_paths'' input queue top edge =
  if debug then assert (has_edge top edge);
  let s = top.state in
  let base = Array.unsafe_get ua_row_base s in
  if base < 0 then begin
    let prod = lnot base in
    let n = Array.unsafe_get prod_length prod in
    if n = 1 then begin
      let base_path = Path.empty top in
      if verbose then discovered_reduction top prod (Path.grow edge base_path);
      PQ.insert_with_ext queue (top.date - edge.node.date) prod edge base_path
    end
    else if 1 < n then
      let path = Path.grow edge (Path.empty top) in
      enqueue_paths_packed queue top prod edge.node (n - 1) path
  end
  else
    let t = Input.lookahead_terminal input token2terminal in
    let action = lookup_ua s base t in
    if action land 0b11 = 0b01 then begin
      let prod = action lsr 2 in
      let n = Array.unsafe_get prod_length prod in
      if n = 1 then begin
        let base_path = Path.empty top in
        if verbose then discovered_reduction top prod (Path.grow edge base_path);
        PQ.insert_with_ext queue (top.date - edge.node.date) prod edge base_path
      end
      else if 1 < n then
        let path = Path.grow edge (Path.empty top) in
        enqueue_paths_packed queue top prod edge.node (n - 1) path
    end
    else if action = 0b11 then begin
      let idx = Array.unsafe_get red_idx_data (Array.unsafe_get red_idx_disp s + t) in
      let prods = Array.unsafe_get red_pool idx in
      let base_path = Path.empty top in
      let ext1 = top.date - edge.node.date in
      let path1 = ref (Obj.magic () : (int, Obj.t) Path.t)
      and path1_init = ref false in
      for i = 0 to Array.length prods - 1 do
        let prod = Array.unsafe_get prods i in
        let n = Array.unsafe_get prod_length prod in
        if n = 1 then begin
          if verbose then discovered_reduction top prod (Path.grow edge base_path);
          PQ.insert_with_ext queue ext1 prod edge base_path
        end
        else if 1 < n then begin
          if not !path1_init then begin
            path1 := Path.grow edge base_path;
            path1_init := true
          end;
          enqueue_paths_packed queue top prod edge.node (n - 1) !path1
        end
      done
    end

let accumulate_reduction_paths' input queue top =
  let s = top.state in
  let base = Array.unsafe_get ua_row_base s in
  if base < 0 then begin
    let prod = lnot base in
    let n = Array.unsafe_get prod_length prod in
    enqueue_paths_packed queue top prod top n (Path.empty top)
  end
  else
    let t = Input.lookahead_terminal input token2terminal in
    let action = lookup_ua s base t in
    if action land 0b11 = 0b01 then begin
      let prod = action lsr 2 in
      let n = Array.unsafe_get prod_length prod in
      enqueue_paths_packed queue top prod top n (Path.empty top)
    end
    else if action = 0b11 then begin
      let idx = Array.unsafe_get red_idx_data (Array.unsafe_get red_idx_disp s + t) in
      let prods = Array.unsafe_get red_pool idx in
      let base_path = Path.empty top in
      for i = 0 to Array.length prods - 1 do
        let prod = Array.unsafe_get prods i in
        let n = Array.unsafe_get prod_length prod in
        enqueue_paths_packed queue top prod top n base_path
      done
    end

let[@inline] accumulate_reduction_paths input queue tops =
  Tops.iter tops @@ fun top ->
  accumulate_reduction_paths' input queue top

(* -------------------------------------------------------------------------- *)

(* [reduce ... prod first_edge rest_path] performs a reduction task extracted
   from [queue]. *)

type work = {
  queue: PQ.t;
  tops: Tops.t;
  mutable scratch_semvs: Obj.t array;
  mutable scratch_dates: int array;
  mutable det_states: int array;
  mutable det_dates: int array;
  mutable det_semvs: Obj.t array;
  mutable det_locked: bytes;
}

let[@inline never] grow_scratch work n =
  let cur = Array.length work.scratch_semvs in
  let new_cap = ref (if cur = 0 then 8 else cur * 2) in
  while n >= !new_cap do
    new_cap := !new_cap * 2
  done;
  let cap = !new_cap in
  work.scratch_semvs <- Array.make cap unit_semv;
  if needs_positions then
    work.scratch_dates <- Array.make cap 0

let rec fill_scratch semvs dates i path =
  match path with
  | Path.Empty top ->
      Array.unsafe_set dates i top.date
  | Path.Edge (edge, rest) ->
      Array.unsafe_set semvs i edge.semv;
      Array.unsafe_set dates i edge.node.date;
      fill_scratch semvs dates (i + 1) rest

let rec fill_scratch_semvs semvs i path =
  match path with
  | Path.Empty _ ->
      ()
  | Path.Edge (edge, rest) ->
      Array.unsafe_set semvs i edge.semv;
      fill_scratch_semvs semvs (i + 1) rest

let reduce input ({ queue; tops; _ } as work) prod first_edge rest_path =
  if debug then assert (prod >= start);
  let n = Array.unsafe_get prod_length prod in
  if n >= Array.length work.scratch_semvs then grow_scratch work n;
  let semvs = work.scratch_semvs
  and dates = work.scratch_dates in
  let left =
    if n = 0 then begin
      match rest_path with
      | Path.Empty top ->
          if debug then check_path (Tops.present tops) rest_path;
          if needs_positions then Array.unsafe_set dates 0 top.date;
          top
      | Path.Edge _ ->
          assert false
    end
    else begin
      if debug then begin
        assert (has_edge (Path.leftmost rest_path) first_edge);
        check_path (Tops.present tops) rest_path;
        first_edge.locked <- true;
        Path.lock rest_path
      end;
      let left = first_edge.node in
      Array.unsafe_set semvs 0 first_edge.semv;
      if needs_positions then begin
        Array.unsafe_set dates 0 left.date;
        fill_scratch semvs dates 1 rest_path
      end
      else
        fill_scratch_semvs semvs 1 rest_path;
      left
    end
  in
  match Array.unsafe_get flat_actions (prod - start) input semvs dates n with
  | exception Reject -> ()
  | semv ->
  let state =
    Array.unsafe_get goto_data
      (Array.unsafe_get goto_disp left.state +
       Array.unsafe_get prod_lhs prod)
  in
  assert (state >= 0);
  let right = Tops.find_or_sentinel tops state in
  if Tops.is_sentinel right then
      let edge = { node = left; semv; locked = false } in
      let date = Tops.date tops in
      let edges = singleton edge
      and ddepth = no_ddepth in
      let right = { state; date; edges; ddepth } in
      let top = right in
      Tops.register tops top;
      if debug then Tops.check tops;
      if verbose then creating_new_node_and_edge top edge;
      if verbose then eprintf "Discovering paths out of this new node...\n";
      accumulate_reduction_paths' input queue top
  else begin
      assert (right.date = Tops.date tops);
      let edge = find_existing_edge right left in
      if edge != sentinel_edge () then begin
          assert (edge.node == left);
          if verbose then merging right edge;
          if debug then assert (not edge.locked);
          let nt = Array.unsafe_get prod_lhs prod in
          edge.semv <- merge nt edge.semv semv input left.date right.date
      end
      else begin
          let edge = { node = left; semv; locked = false } in
          install_edge right edge;
          if verbose then creating_new_edge right edge;
          let top = right in
          if verbose then eprintf "Discovering paths out of this new edge...\n";
          accumulate_reduction_paths'' input queue top edge
      end
  end

(* -------------------------------------------------------------------------- *)

(* Main loop and deterministic mode. *)

let compute_ddepths tops =
  if debug then
    assert (Tops.for_all tops @@ fun node -> node.ddepth = no_ddepth);
  let now = Tops.date tops in
  Tops.iter tops (compute now)

let rec reset tops now node =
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
    if debug then
      assert (MiniBabySet.for_all (fun edge -> edge.node.date < now) edges)

let rec exhaust_reductions input ({ queue; tops; _ } as work) =
  if PQ.is_empty queue then begin
    queue.min_edge <- queue.dummy_edge;
    queue.min_path <- queue.dummy_path;
    compute_ddepths tops;
    perform_shifts input work
  end
  else
    let prod = PQ.extract_min queue in
    let first_edge = queue.min_edge
    and rest_path = queue.min_path in
    if prod < start then begin
      assert (PQ.is_empty queue);
      assert (Array.unsafe_get prod_length prod = 1);
      assert (first_edge != sentinel_edge ());
      first_edge.semv
    end
    else begin
      if verbose then reducing (prod_print prod) (Path.grow first_edge rest_path);
      reduce input work prod first_edge rest_path;
      exhaust_reductions input work
    end

and perform_shifts input ({ queue; tops; _ } as work) =
  if debug then check_GSS (Tops.iter tops);
  if verbose then show_tops (Tops.cardinal tops) (Tops.iter tops);
  let date = Tops.date tops in
  Tops.bump tops;
  if debug then Tops.check tops;
  let t_ref = ref (-1) in
  let semv_computed = ref false in
  let semv_ref = ref unit_semv in
  let () =
    Tops.iter_prev tops @@ fun node ->
    let s = node.state in
    if Array.unsafe_get dr s = 0 then begin
      let t =
        let t = !t_ref in
        if t >= 0 then t
        else begin
          let t = Input.lookahead_terminal input token2terminal in
          t_ref := t;
          t
        end
      in
      if PackedIntArray.get1 sb_s (width * s + t) = 1 then begin
        let state = Array.unsafe_get shift_data (Array.unsafe_get shift_disp s + t) in
        assert (state >= 0);
        let semv =
          if !semv_computed then !semv_ref
          else begin
            semv_computed := true;
            let v =
              if Array.unsafe_get tok_has_val t then
                token2value (Input.lookahead input)
              else
                unit_semv
            in
            semv_ref := v;
            v
          end
        in
        let edge = { node; semv; locked = true } in
        let top = Tops.find_or_sentinel tops state in
        if not (Tops.is_sentinel top) then begin
            if verbose then eprintf "Shifting from node %s to existing node %s.\n"
              (show_node node) (show_node top);
            install_edge top edge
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
      end
    end
  in
  if !t_ref < 0 then ignore (Input.lookahead input);
  Input.consume input;
  if Tops.cardinal tops = 0 then
    raise (Error (Tops.elements_prev tops));
  assert (PQ.is_empty queue);
  if deterministic_mode_enabled && Tops.cardinal tops = 1 then
    let () = compute_ddepths tops in
    let top = Tops.extract_singleton tops in
    if verbose then eprintf "Entering deterministic mode.\n%!";
    deterministic_mode (Lazy.from_val work) input top
  else
    normal_mode input work

and normal_mode input ({ queue; tops; _ } as work) =
  if verbose then eprintf "Discovering reduction paths...\n";
  accumulate_reduction_paths input queue tops;
  exhaust_reductions input work

and materialize base_node det_states det_dates det_semvs det_locked sp =
  let rec build i prev =
    if i = sp then prev
    else
      let edge = {
        node = prev;
        semv = Array.unsafe_get det_semvs i;
        locked = (Bytes.unsafe_get det_locked i <> '\000');
      } in
      let node = {
        state = Array.unsafe_get det_states (i + 1);
        date = Array.unsafe_get det_dates (i + 1);
        edges = singleton edge;
        ddepth = prev.ddepth + 1;
      } in
      build (i + 1) node
  in
  build 0 base_node

and grow_det det_states det_dates det_semvs det_locked =
  let cap = Array.length det_states in
  let new_cap = cap * 2 in
  let new_states = Array.make new_cap 0 in
  let new_dates = Array.make new_cap 0 in
  let new_semvs = Array.make new_cap unit_semv in
  let new_locked = Bytes.create new_cap in
  Array.blit det_states 0 new_states 0 cap;
  Array.blit det_dates 0 new_dates 0 cap;
  Array.blit det_semvs 0 new_semvs 0 cap;
  Bytes.blit det_locked 0 new_locked 0 cap;
  new_states, new_dates, new_semvs, new_locked

and deterministic_mode work input base_node =
  assert (base_node.ddepth <> no_ddepth);
  let det_states, det_dates, det_semvs, det_locked =
    if Lazy.is_val work then
      let w = Lazy.force work in
      if Array.length w.det_states > 0 then begin
        Array.unsafe_set w.det_states 0 base_node.state;
        Array.unsafe_set w.det_dates 0 base_node.date;
        w.det_states, w.det_dates, w.det_semvs, w.det_locked
      end
      else begin
        let s = [| base_node.state; 0; 0; 0; 0; 0; 0; 0 |]
        and d = [| base_node.date; 0; 0; 0; 0; 0; 0; 0 |]
        and v =
          [| unit_semv; unit_semv; unit_semv; unit_semv;
             unit_semv; unit_semv; unit_semv; unit_semv |]
        and l = Bytes.create 8 in
        w.det_states <- s;
        w.det_dates <- d;
        w.det_semvs <- v;
        w.det_locked <- l;
        s, d, v, l
      end
    else
      let s = [| base_node.state; 0; 0; 0; 0; 0; 0; 0 |]
      and d = [| base_node.date; 0; 0; 0; 0; 0; 0; 0 |]
      and v =
        [| unit_semv; unit_semv; unit_semv; unit_semv;
           unit_semv; unit_semv; unit_semv; unit_semv |]
      and l = Bytes.create 8 in
      s, d, v, l
  in
  let rec det_loop base_node det_states det_dates det_semvs det_locked sp =
    let s = Array.unsafe_get det_states sp in
    let base = Array.unsafe_get ua_row_base s in
    if base < 0 then
      det_reduce base_node det_states det_dates det_semvs det_locked sp (lnot base)
    else
      let t = Input.lookahead_terminal input token2terminal in
      let code = lookup_ua s base t in
      let opcode = code land 0b11 in
      if opcode = 0b10 then begin
        let state = code lsr 2 in
        let semv =
          if Array.unsafe_get tok_has_val t then
            token2value (Input.lookahead input)
          else
            unit_semv
        in
        if sp + 1 < Array.length det_states then begin
          Array.unsafe_set det_semvs sp semv;
          Array.unsafe_set det_states (sp + 1) state;
          Array.unsafe_set det_dates (sp + 1) (Array.unsafe_get det_dates sp + 1);
          Bytes.unsafe_set det_locked sp '\001';
          Input.consume input;
          det_loop base_node det_states det_dates det_semvs det_locked (sp + 1)
        end
        else begin
          let det_states, det_dates, det_semvs, det_locked =
            grow_det det_states det_dates det_semvs det_locked
          in
          Array.unsafe_set det_semvs sp semv;
          Array.unsafe_set det_states (sp + 1) state;
          Array.unsafe_set det_dates (sp + 1) (Array.unsafe_get det_dates sp + 1);
          Bytes.unsafe_set det_locked sp '\001';
          Input.consume input;
          det_loop base_node det_states det_dates det_semvs det_locked (sp + 1)
        end
      end
      else if opcode = 0b01 then
        det_reduce base_node det_states det_dates det_semvs det_locked sp (code lsr 2)
      else if code = 0b11 then begin
        if verbose then eprintf
          "Unable to remain in deterministic mode due to multiple actions.\n";
        let top = materialize base_node det_states det_dates det_semvs det_locked sp in
        let w = Lazy.force work in
        if Array.length det_states > Array.length w.det_states then begin
          w.det_states <- det_states;
          w.det_dates <- det_dates;
          w.det_semvs <- det_semvs;
          w.det_locked <- det_locked
        end;
        leave_deterministic_mode work input top
      end
      else begin
        let top = materialize base_node det_states det_dates det_semvs det_locked sp in
        raise (Error [top])
      end

  and det_reduce base_node det_states det_dates det_semvs det_locked sp prod =
    let n = Array.unsafe_get prod_length prod in
    if sp >= n then begin
      if prod < start then begin
        assert (n = 1);
        Array.unsafe_get det_semvs (sp - 1)
      end
      else
        match Array.unsafe_get flat_actions (prod - start) input det_semvs det_dates sp with
        | exception Reject ->
            let top = materialize base_node det_states det_dates det_semvs det_locked sp in
            raise (Error [top])
        | semv ->
            let top = sp - n in
            let cur_date = Array.unsafe_get det_dates sp in
            let left_state = Array.unsafe_get det_states top in
            let state =
              Array.unsafe_get goto_data
                (Array.unsafe_get goto_disp left_state +
                 Array.unsafe_get prod_lhs prod)
            in
            assert (state >= 0);
            if top + 1 < Array.length det_states then begin
              Array.unsafe_set det_semvs top semv;
              Array.unsafe_set det_states (top + 1) state;
              Array.unsafe_set det_dates (top + 1) cur_date;
              Bytes.unsafe_set det_locked top '\000';
              det_loop base_node det_states det_dates det_semvs det_locked (top + 1)
            end
            else begin
              let det_states, det_dates, det_semvs, det_locked =
                grow_det det_states det_dates det_semvs det_locked
              in
              Array.unsafe_set det_semvs top semv;
              Array.unsafe_set det_states (top + 1) state;
              Array.unsafe_set det_dates (top + 1) cur_date;
              Bytes.unsafe_set det_locked top '\000';
              det_loop base_node det_states det_dates det_semvs det_locked (top + 1)
            end
    end
    else begin
      let top = materialize base_node det_states det_dates det_semvs det_locked sp in
      if top.ddepth < n then begin
        if verbose then eprintf
          "Unable to reduce down to depth %d in deterministic mode.\n" n;
        let w = Lazy.force work in
        if Array.length det_states > Array.length w.det_states then begin
          w.det_states <- det_states;
          w.det_dates <- det_dates;
          w.det_semvs <- det_semvs;
          w.det_locked <- det_locked
        end;
        leave_deterministic_mode work input top
      end
      else
        let path = unique_path top n in
        if prod < start then
          accept prod_length prod path
        else begin
          if verbose then reducing (prod_print prod) path;
          if debug then Path.lock path;
          match Array.unsafe_get actions (prod - start) input path with
          | exception Reject -> raise (Error [top])
          | semv ->
              let left = Path.leftmost path in
              let state =
                Array.unsafe_get goto_data
                  (Array.unsafe_get goto_disp left.state +
                   Array.unsafe_get prod_lhs prod)
              in
              assert (state >= 0);
              let edge = { node = left; semv; locked = false } in
              let date = top.date in
              let edges = singleton edge
              and ddepth = left.ddepth + 1 in
              let new_top = { state; date; edges; ddepth } in
              if verbose then creating_new_node_and_edge new_top edge;
              Array.unsafe_set det_states 0 state;
              Array.unsafe_set det_dates 0 date;
              det_loop new_top det_states det_dates det_semvs det_locked 0
        end
    end
  in
  det_loop base_node det_states det_dates det_semvs det_locked 0

and leave_deterministic_mode work input top =
  let ({ queue; tops; _ } as work) = Lazy.force work in
  assert (PQ.is_empty queue);
  assert (Tops.cardinal tops = 0);
  if verbose then eprintf "Leaving deterministic mode.\n%!";
  let now = top.date in
  Tops.advance tops now;
  reset tops now top;
  if debug then Tops.check tops;
  normal_mode input work

let start state input =
  let date = 0
  and edges = MiniBabySet.empty
  and ddepth = no_ddepth in
  let top = { state; date; edges; ddepth } in
  let work = lazy (
    let tops = Tops.create n_states in
    if debug then Tops.check tops;
    {
      queue = PQ.create ~n_prods top;
      tops;
      scratch_semvs =
        [| unit_semv; unit_semv; unit_semv; unit_semv;
           unit_semv; unit_semv; unit_semv; unit_semv |];
      scratch_dates =
        if needs_positions then [| 0; 0; 0; 0; 0; 0; 0; 0 |] else [||];
      det_states = [||];
      det_dates = [||];
      det_semvs = [||];
      det_locked = Bytes.empty;
    }
  ) in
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

end (* MakePacked *)
