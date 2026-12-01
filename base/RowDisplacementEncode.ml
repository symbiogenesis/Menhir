(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

(* -------------------------------------------------------------------------- *)

(**A displacement is a nonnegative integer, which, once decoded in a certain
   way, represents a possibly negative offset into a data array. *)
type displacement =
  int

(**A compressed table is represented as a pair of a displacement array and a
   data array. The displacement array is an array of (encoded) offsets into
   the data array. *)
type 'a table =
  displacement array * 'a array

(* -------------------------------------------------------------------------- *)

(* In order to avoid producing negative displacements, we encode displacements
   by moving to the sign bit to the least significant position. This encoding
   function undoes this. *)

(* One could also think, say, of adding [n] to every displacement, so as to
   ensure that all displacements are nonnegative. This would work, but would
   require [n] to be published, for use by the decoder. *)

let[@inline] encode (displacement : int) : displacement =
  if displacement >= 0 then
    displacement lsl 1
  else
    (-displacement) lsl 1 + 1

(* -------------------------------------------------------------------------- *)

module A = Bitsets.WordBitSet
module S = Bitsets.SparseBitSet
module V = Bitsets.DenseBitVector

let all_ones : A.t = Obj.magic (lnot 0)

let () =
  assert (A.cardinal all_ones = A.bound)

(* A cell is a pair of an index and a piece of data. *)
type 'a cell =
  int * 'a

(* A sparse row is a list of cells, whose indices must be pairwise distinct.
   A sparse row may have holes: that is, it may be that, for some index [i],
   there is no cell of the form [(i, v)]. *)
type 'a sparse_row =
  'a cell list

(* This fast packing algorithm proceeds in two steps:

   1. Determine which rows can be merged;
   2. Pack the merged rows into a one-dimensional array,
      without allowing any new merges.

   Two sparse rows are compatible (mergeable) if the values of the cells on
   which they overlap are equal. That is, if one row has a cell [(i, v1)]
   and the other row has a cell [(i, v2)] then the values [v1] and [v2] must
   be equal.

   The classic implementation of compression in Menhir performs both steps in
   a single pass. This implies checking for compatibility while fitting a row
   in the sparse table; this forbids the use of vectorised operations (i.e.,
   operations on bit sets) to speed things up.

   By separating the two steps, this algorithm enables the use of bit sets. *)

(* -------------------------------------------------------------------------- *)

(* The first step is to compute a merge plan, that is, a partition of the
   rows, grouped by compatibility. This is done in two passes:

   1. For each column, a set of rows defined in this column.
      For each cell, a set of "compatible" rows having this cell.
      (Rows and columns are represented by their index, a cell is represented as
      a pair of a column index and a value.)

   2. For each row, merging the next non-merged row that is compatible with this
      row (the step 1. allows compatibility to be quickly determined). *)

(**A row is represented by its index in the array of rows that is passed
   to [merge_rows]. *)
type index =
  int

(**A group is a list of row indices. *)
 type group =
   index list

(**[merge_rows rows cols] determines which rows in the array [rows] are
   compatible and therefore can be merged. [cols] is the common logical
   width of all rows. *)

let merge_rows (type a) (rows : a sparse_row array) (cols : int) : group list =
  let module M = struct

  (* This function is quite long, so, for syntactic comfort,
     we write its body as a local module. *)

  (* A rich row, or ranked row, is a row that has been decorated with:

     - the index of this row in the original array of rows;
     - its rank, that is, the number of its nonempty cells.

     We sort the array [rows] in place, which is why a row must be
     explicitly decorated with its original index. Outside of this
     specific field, when we use row indices, these are indices
     into the *sorted* array [rows]. *)
  type 'a rrow = {
    index: int;
    rank: int;
    cells: 'a sparse_row;
  }

  (* Enrich each row with its index and rank. *)
  let enrich index cells =
    let rank = List.length cells in
    { index; rank; cells }
  let rows : a rrow array = Array.mapi enrich rows

  (* Sort the rows by decreasing rank. *)
  let decreasing_rank r1 r2 = Int.compare r2.rank r1.rank
  let () = Array.sort decreasing_rank rows

  (* Compute two mappings, [compatible] and [defined].

     The function [compatible] maps a cell to a set of all rows that
     have this cell. (This cell must exist in some row.)

     The array [defined] maps a column to the set of all rows that
     have a cell in this column. *)

  let
    (compatible_ref : a cell -> S.t ref),
    (defined : S.t array)
  =

    (* We use a single hash table whose keys are cells, sized to avoid
       repeated resizing on large grammars. *)
    let compatibility = Hashtbl.create (max 16 (cols * 4)) in
    let defined = Array.make cols S.empty in

    (* [register i cell] registers the existence of cell [cell] in row [i]. *)
    let register i cell =
      (* Extract the column index [j]. *)
      let j, _ = cell in
      (* Record that this row is defined on column [j]. *)
      defined.(j) <- S.add i defined.(j);
      (* Record that the cell [cell] appears in row [i]. *)
      match Hashtbl.find compatibility cell with
      | rows ->
          rows := S.add i !rows
      | exception Not_found ->
          let rows = ref (S.singleton i) in
          Hashtbl.add compatibility cell rows
    in

    (* Treat each row in turn. [i] is the row's index. Within each row, treat
       each cell in turn. *)
    for i = Array.length rows - 1 downto 0 do
      List.iter (register i) rows.(i).cells
    done;

    let compatible_ref cell = Hashtbl.find compatibility cell in
    compatible_ref, defined

  (* During the construction of a merge plan, a row is available until it
     becomes part of a group; then, it is no longer available. We track
     availability both per-row and as a compact bitset so finding the next
     available candidate scans 63 rows per word without closures/exceptions. *)

  let n_rows =
    Array.length rows

  let available =
    Array.make n_rows true

  let available_bits : A.t array =
    let n_words = (n_rows + A.bound - 1) / A.bound in
    Array.make n_words all_ones

  let[@inline] mark_unavailable i =
    available.(i) <- false;
    let w_idx = i / A.bound in
    let bit_pos = i - w_idx * A.bound in
    available_bits.(w_idx) <- A.remove bit_pos available_bits.(w_idx)

  let rec find_first_available (s : S.t) : int option =
    match S.view s with
    | S.N ->
        None
    | S.C (o, w, qs) ->
        let m = A.inter w available_bits.(o / A.bound) in
        if not (A.is_empty m) then
          Some (o + A.minimum m)
        else
          find_first_available qs

  (* [build_group i] builds a new group, which contains at least the row [i].
     The array [available] is updated: the rows in the new group are marked as
     no longer available. *)

  let build_group (i : index) : group =

    (* Accumulate the rows that are candidates for inclusion in the current
       group. This set grows; but, because we are interested only in rows
       above the current row [i], we remove rows whose index is less than [i];
       and, because an incompatible row is not a suitable candidate, we also
       (lazily) remove incompatible rows. *)
    let candidates = ref S.empty in
    (* Accumulate the rows that are incompatible with the current group.
       This set grows; but, because we are interested only in rows above
       the current row [i], we remove rows whose index is less than [i]. *)
    let incompatible = ref S.empty in

    let rec drop_before base s =
      match S.view s with
      | S.C (o, _, qs) when o < base -> drop_before base qs
      | _ -> s
    in

    (* [update is_root i cell] updates the sets [candidates] and [incompatible]
       so as to reflect the existence in row [i] of the cell [cell].
       When [is_root] is true, [i] is the increasing outer-loop root, so no
       future query will ever inspect chunks below [i - (i mod A.bound)]; we
       prune dead whole-word prefixes in place without creating minor->major
       pointers. *)
    let update is_root i cell =
      let (j, _) = cell in
      let compat_ref = compatible_ref cell in
      let compat = !compat_ref in
      let def_j = defined.(j) in
      let compat, def_j =
        if is_root then begin
          let base = i - (i mod A.bound) in
          let compat' = drop_before base compat in
          if compat' != compat then compat_ref := compat';
          let def_j' = drop_before base def_j in
          if def_j' != def_j then defined.(j) <- def_j';
          compat', def_j'
        end else
          compat, def_j
      in
      (* Restricting our attention to rows whose index is above [i], compute
         which rows are compatible / incompatible with this cell. *)
      let compatible_at_j = S.above i compat
      and defined_at_j = S.above i def_j in
      let incompatible_at_j = S.diff defined_at_j compatible_at_j in
      (* The compatible cells become new candidates for inclusion in this
         group. The incompatible cells are recorded. *)
      candidates := S.union compatible_at_j !candidates;
      incompatible := S.union incompatible_at_j !incompatible
    in

    (* [add_row is_root group i] adds the row [i] to the group [group], then
       continues extending this group with rows whose indices lie above [i]. *)
    let rec add_row is_root group i : group =
      (* Mark the row [i] as unavailable. *)
      assert available.(i);
      mark_unavailable i;
      (* Fetch the row whose index is [i]. Extend the group with its index.
         (A group is a list of *original* indices.) *)
      let row = rows.(i) in
      let group = row.index :: group in
      (* Update the sets [incompatible] and [candidates]. *)
      List.iter (update is_root i) row.cells;
      candidates := S.diff !candidates !incompatible;
      (* Find the first (available) candidate, if there are any. *)
      match find_first_available !candidates with
      | None ->
          (* Done. *)
          group
      | Some i ->
          (* The next candidate is row [i]. Prune the sets [incompatible] and
             [candidate] by removing now-irrelevant rows. Then, add row [i] to
             the group and continue. *)
          incompatible := S.above i !incompatible;
          candidates := S.above i !candidates;
          add_row false group i
    in

    (* Start with the row [i] and build a group for it. *)
    add_row true [] i

  (* A merge plan is a partition of the rows; it is represented as a list of
     groups. The rows within a group are compatible with each other. We are
     now ready to build a merge plan.  *)

  let merge_plan : group list =

    (* Process each row in turn. For each available row, greedily build a new
       group, which contains at least this row. Because the arrays [rows] has
       been sorted by decreasing rank, we begin with the rows that have higher
       ranks. *)
    let merge_plan = ref [] in
    for i = 0 to Array.length rows - 1 do
      if available.(i) then
        let group = build_group i in
        merge_plan := group :: !merge_plan
    done;
    !merge_plan

  end (* M *)
  (* Return the merge plan. *)
  in M.merge_plan

(* -------------------------------------------------------------------------- *)

(* The second step is specialized to work on bit sets:

   - a row is represented as a sparse bit set;
   - the table is represented as a dense bit vector.

   No merging is attempted; only packing (fitting all rows in a single table)
   is attempted. For this reason, in a row of type [a sparse_row], the data of
   type [a] is irrelevant. This data is ignored; only occupancy matters. This
   explains why a row can be represented as a bit set.

   The function [add] allows adding rows one by one to the table, in a greedy
   manner. As each row is added, its final offset within the table is computed.

   In the worst case, the cost of adding one row is quadratic in the number
   of non-empty cells in this row. Therefore, in the worst case, the cost of
   adding all rows is cubic. However, according to Yao and Tarjan, under a
   certain harmonic decay assumption, the worst-case is only quadratic.

   Anyway, the use of bit vectors allows this code to be significantly faster
   than the classic algorithm. *)

module Pack : sig

  (**A table is a bit set where a number of rows have been packed. *)
  type table

  (**[create()] creates an empty table. *)
  val create : unit -> table

  (**[add table row] adds the row [row] to the table [table]. This row is
     moved towards by a certain offset so that it fits in a position where it
     does not collide with previously added rows. This offset is returned.
     This offset can be negative. *)
  val add : table -> 'a sparse_row -> int

  (**[width table] returns the current width of the table [table], expressed
     in bits. *)
  val width : table -> int

end = struct

  type table = {
    occupancy: V.vector;
    last_offset: (S.t, int) Hashtbl.t;
    mutable first_free_word: int;
  }

  let create () = {
    occupancy = V.create ();
    last_offset = Hashtbl.create 16;
    first_free_word = 0;
  }

  let width table = V.width table.occupancy

  (* [set_mask v a mask] updates the word at address [a] in the vector [v]
     by setting the bits in [mask]. These bits must not be set already. *)

  let[@inline] set_mask v a mask =
    let word = V.get v a in
    assert (A.disjoint word mask);
    V.set v a (A.union word mask)

  (* A row is represented internally as a pair of
     - an offset [delta] that must be added to all elements, and
     - a sparse bit set of elements, [cells].
     If [cells] is empty then the value of [delta] is irrelevant. *)

  type row =
    int * S.t

  (* [import] converts a sparse row to the above representation. *)

  let import (type a) (row : a sparse_row) : row =
    match row with
    | [] ->
        (0, S.empty)
    | (delta, _) :: row ->
        let add cells (i, _) = S.add (i - delta) cells in
        (* We iterate on the list [row] from back to front, so each
           invocation of [S.add] inserts at or near the front of the
           sparse bit set. This avoids a quadratic blowup. *)
        let cells = List.fold_left add S.empty (List.rev row) in
        (delta, S.add 0 cells)

  (* [compatible cells0 cells1 mask shift] determines whether the two
     words [cells0] and [cells1] are compatible with the mask [mask],
     shifted up by the offset [shift]. This offset must be comprised
     between 0 included and [A.bound] excluded. *)

  let[@inline] compatible cells0 cells1 mask shift : bool =
    let mask0, mask1 = A.shift mask shift in
    A.disjoint cells0 mask0 &&
    A.disjoint cells1 mask1

  let rec skip_chunk cells0 cells1 mask free =
    if free = 0 then
      A.bound
    else
      let lsb = free land (-free) in
      let cand' = A.minimum (Obj.magic lsb : A.t) in
      if compatible cells0 cells1 mask cand' then
        cand'
      else
        skip_chunk cells0 cells1 mask (free lxor lsb)

  let rec fit_rest occ len oaddr free cand rest : int =
    match S.view rest with
    | S.N ->
        cand
    | S.C (base, mask, rest) ->
        let addr = oaddr + base / A.bound in
        if addr >= len then
          cand
        else
          let cells0 = V.get occ addr in
          let cells1 = if addr + 1 < len then V.get occ (addr + 1) else A.empty in
          if compatible cells0 cells1 mask cand then
            fit_rest occ len oaddr free cand rest
          else
            skip_chunk cells0 cells1 mask (free lxor (1 lsl cand))

  let rec write occ oaddr shift cells =
    match S.view cells with
    | S.N ->
        ()
    | S.C (base, mask, cells) ->
        let addr = oaddr + base / A.bound in
        V.grow occ (addr + 1);
        let mask0, mask1 = A.shift mask shift in
        set_mask occ (addr + 0) mask0;
        set_mask occ (addr + 1) mask1;
        write occ oaddr shift cells

  (* [collisions cells0 cells1 elements] computes the set of the shifts,
     comprised between 0 included and [A.bound] excluded, at which some
     nonzero element of a mask collides with the two words [cells0] and
     [cells1]. The mask is described by the array [elements] of its nonzero
     elements. The two words and the result are bit sets, viewed as integers.

     The element 0, which every mask has, is not taken into account: it
     collides at the shifts that are elements of [cells0], and these shifts
     are not candidates in the first place.

     Whereas testing one shift at a time (using [compatible]) requires a
     number of steps that is proportional to the number of shifts that are
     tested, this function requires a number of steps that is proportional to
     the number of elements of the mask. Indeed, an element [b] of the mask
     collides with an element [x] of [cells0] at the shift [x - b], and with
     an element [y] of [cells1] at the shift [y + A.bound - b]. The first set
     of shifts is [cells0], shifted down by [b]; the second one is [cells1],
     shifted up by [A.bound - b]. Because [b] is nonzero, both shift amounts
     lie strictly between 0 and [A.bound]. *)

  let collisions (cells0 : int) (cells1 : int) (elements : int array) : int =
    let bad = ref 0 in
    for i = 0 to Array.length elements - 1 do
      let b = elements.(i) in
      bad := !bad lor (cells0 lsr b) lor (cells1 lsl (A.bound - b))
    done;
    !bad

  (* [find_fit] looks for the first position, in the lexicographic ordering
     of pairs [(oaddr, shift)], at or after the position that it is given,
     where the row whose first chunk is [mask0] and whose remaining chunks
     are [rest] fits. At address [oaddr], the candidate shifts are the
     elements of the set [free]; they are tried in increasing order. Every
     shift that is skipped is known to be incompatible with some chunk of the
     row. Therefore, how eagerly the candidates are filtered affects the time
     that the search takes, but not its result. *)

  (* The array [elements0] is either empty or the array of the nonzero
     elements of [mask0]. If it is nonempty, and if there are more than two
     candidates, then the shifts at which [mask0] does not fit are removed
     from [free] in one go, using [collisions]. Otherwise, each candidate is
     tested individually, in [try_shifts]. (This test is redundant, but
     cheap, for a candidate that has survived the filter.) In a large table,
     the search spends most of its time scanning words that have many free
     bits (often half of them), none of which is a shift where a mask of a
     dozen elements or more fits: there, testing the candidates one by one
     costs several times more than filtering them. *)

  let rec try_shifts occ len oaddr cells0 cells1 elements0 mask0 rest free =
    if free = 0 then
      find_fit occ len (oaddr + 1) 0 elements0 mask0 rest
    else
      let lsb = free land (-free) in
      let cand = A.minimum (Obj.magic lsb : A.t) in
      if not (compatible cells0 cells1 mask0 cand) then
        try_shifts occ len oaddr cells0 cells1 elements0 mask0 rest (free lxor lsb)
      else
        let cand' = fit_rest occ len oaddr free cand rest in
        if cand' = cand then
          (oaddr, cand)
        else if cand' < A.bound then
          try_shifts occ len oaddr cells0 cells1 elements0 mask0 rest
            (free land (lnot ((1 lsl cand') - 1)))
        else
          find_fit occ len (oaddr + 1) 0 elements0 mask0 rest

  and find_fit occ len oaddr shift elements0 mask0 rest =
    if oaddr >= len then
      (oaddr, shift)
    else
      let cells0 = V.get occ oaddr in
      let cells0_int = (cells0 :> int) in
      let free = (lnot cells0_int) land (lnot ((1 lsl shift) - 1)) in
      if free = 0 then
        find_fit occ len (oaddr + 1) 0 elements0 mask0 rest
      else
        let cells1 = if oaddr + 1 < len then V.get occ (oaddr + 1) else A.empty in
        let free =
          (* [free land (free - 1)] is [free] deprived of its least element. *)
          let free' = free land (free - 1) in
          if Array.length elements0 > 0 && free' land (free' - 1) <> 0 then
            free land (lnot (collisions cells0_int (cells1 :> int) elements0))
          else
            free
        in
        try_shifts occ len oaddr cells0 cells1 elements0 mask0 rest free

  (* [nonzero_elements mask0] is the array [elements0] that is passed to
     [find_fit]. It is empty if [mask0] is more than half full: then, the
     cost of [collisions], which is proportional to the number of elements
     of [mask0], could exceed the cost of testing the candidates one by one,
     which is proportional to the number of candidates, at most [A.bound]. *)

  let nonzero_elements mask0 =
    if A.cardinal mask0 <= A.bound / 2 then
      Array.of_list (A.elements (A.remove 0 mask0))
    else
      [||]
  (* [add table row] fits the row [row] in the table [table].
     The position at which this row was inserted is returned. *)

  let add table row =
    let index, cells = import row in
    match S.view cells with
    | S.N ->
        0
    | S.C (base0, mask0, rest) ->
        assert (base0 = 0 && A.mem 0 mask0);
        let cached_start =
          match Hashtbl.find_opt table.last_offset cells with
          | None -> 0
          | Some offset -> offset + 1
        in
        let start = max cached_start (table.first_free_word * A.bound) in
        let occ = table.occupancy in
        let len = V.length occ in
        let elements0 = nonzero_elements mask0 in
        let oaddr, shift =
          find_fit occ len (start / A.bound) (start mod A.bound)
            elements0 mask0 rest
        in
        write occ oaddr shift cells;
        let len' = V.length occ in
        while table.first_free_word < len' &&
              A.equal (V.get occ table.first_free_word) all_ones
        do
          table.first_free_word <- table.first_free_word + 1
        done;
        let offset = oaddr * A.bound + shift in
        Hashtbl.replace table.last_offset cells offset;
        offset - index

end (* Pack *)

(* -------------------------------------------------------------------------- *)

(* The main function is organized as follows:
   - Determine which rows can be merged;
   - Determine how to pack the (merged) rows,
     now assumed to be pairwise incompatible,
     can be packed within a one-dimensional table;
   - Based on this information,
     construct a displacement table and a data table. *)

let compress_sparse (type a) ~cols (dummy : a) (rows : a sparse_row array)
: a table =
  let module C = struct

  (* Construct a merge plan; that is, gather compatible rows in groups. *)

  let merge_plan : group list =
    merge_rows rows cols

  (* [compare_cells] compares two cells that originate in two rows that we
     wish to merge. Because we assume that the two rows are compatible, if
     the column indices [j1] and [j2] are equal then the pieces of data [a1]
     and [a2] must be equal as well. Thus, two cells can be compared based
     on [j1] and [j2] alone. *)

  let compare_cells (j1, a1) (j2, a2) =
    let c = Int.compare j1 j2 in
    (* Sanity check: only two equal values can be merged. *)
    assert (c <> 0 || a1 = a2);
    c

  (* The type ['a rgroup] is analogous to the type ['a rrow] that was used
     earlier, except it represents a group of merged rows, as opposed to a
     single row. Therefore, instead of an [index] field, it carries a [group]
     field, a list of indices. *)

  type 'a rgroup = {
    group: group;
    rank: int;
    cells: 'a sparse_row;
  }

  (* [enrich] converts a group (a list of row indices) to a rich group,
     as described above. *)

  let enrich (group : group) : a rgroup =
    (* Gather every row in this group. *)
    let rows : a sparse_row list = List.map (Array.get rows) group in
    (* Merge these rows into a single row using via merge sort. *)
    let cells : a sparse_row =
      MList.reduce [] (MList.merge_uniq compare_cells) rows in
    (* Done. *)
    let rank = List.length cells in
    { group; rank; cells }

  (* Construct a list of rich groups. Sort it by decreasing rank. *)

  let decreasing_rank rgroup1 rgroup2 =
    Int.compare rgroup2.rank rgroup1.rank

  let rgroups : a rgroup list =
    List.map enrich merge_plan
    |> List.sort decreasing_rank

  (* Pack each rich group in turn into a one-dimensional table.
     This yields a list [offsets], which maps each rich group
     to an offset, and an integer [width], which is the length
     of the necessary table. *)

  let v = Pack.create ()
  let add rgroup = Pack.add v rgroup.cells
  let offsets : int list = List.map add rgroups
  let width : int = Pack.width v

  (* Allocate and populate the displacement and data arrays. *)

  let displacement : int array = Array.make (Array.length rows) 0
  let data : a array = Array.make width dummy

  let store offset rgroup =
    (* Store an (encoded) offset in the displacement table. *)
    let code = encode offset in
    List.iter (fun row -> displacement.(row) <- code) rgroup.group;
    (* Store the content of the data cells in the data table. *)
    List.iter (fun (j, a) -> data.(offset + j) <- a) rgroup.cells

  let () =
    List.iter2 store offsets rgroups

  end (* C *)
  (* Return the compressed tables. *)
  in C.(displacement, data)

let compress insignificant dummy t =
  let rec sparsify line j row =
    if j < 0 then
      row
    else
      let x = line.(j) in
      if insignificant x then
        sparsify line (j - 1) row
      else
        sparsify line (j - 1) ((j, x) :: row)
  in
  if Array.length t = 0 then
    ([||], [||])
  else
    let cols = Array.length t.(0) in
    let rows = Array.map (fun line -> sparsify line (Array.length line - 1) []) t in
    compress_sparse ~cols dummy rows
