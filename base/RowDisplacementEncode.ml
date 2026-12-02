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

(**A value table maps cell values within a single column to sets of row
   indices. Parameterizing compression over this signature lets integer tables
   avoid OCaml's polymorphic [caml_hash] and [caml_equal]. *)
module type VAL_TBL = sig
  type key
  type 'b t
  val create : int -> 'b t
  val find : 'b t -> key -> 'b
  val add : 'b t -> key -> 'b -> unit
  val equal : key -> key -> bool
end

module IntValTbl : VAL_TBL with type key = int = struct
  include Hashtbl.Make(struct
    type t = int
    let equal (x : int) (y : int) = x = y
    let hash (x : int) =
      (* Mix bits in pure OCaml so sequential/aligned integers spread well
         across power-of-two buckets without calling C [caml_hash]. *)
      let x = x lxor (x lsr 16) in
      x * 0x45d9f3b
  end)
  let equal (x : int) (y : int) = x = y
end

(**[MakeMerge(ValTbl).merge_rows rows cols] determines which rows in the array
   [rows] are compatible and therefore can be merged. [cols] is the common
   logical width of all rows. *)
module MakeMerge (ValTbl : VAL_TBL) = struct

  let merge_rows (rows : ValTbl.key sparse_row array) (cols : int) : group list =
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
    let rows : ValTbl.key rrow array = Array.mapi enrich rows

    (* Sort the rows by decreasing rank. *)
    let decreasing_rank r1 r2 = Int.compare r2.rank r1.rank
    let () = Array.sort decreasing_rank rows

    (* Compute two mappings, [compatibility] and [defined].

       [compatibility.(j)] maps a value [v] occurring in column [j] to a ref
       holding the set of all rows that have cell [(j, v)]. Indexing by column
       avoids allocating and hashing [(j, v)] pairs.

       The array [defined] maps a column to the set of all rows that
       have a cell in this column. *)

    let
      (compatibility : S.t ref ValTbl.t array),
      (defined : S.t array)
    =
      let compatibility = Array.init cols (fun _ -> ValTbl.create 4) in
      let defined = Array.make cols S.empty in

      (* [register i (j, v)] registers the existence of cell [(j, v)] in row [i]. *)
      let register i (j, v) =
        (* Record that this row is defined on column [j]. *)
        defined.(j) <- S.add i defined.(j);
        (* Record that the cell [(j, v)] appears in row [i]. *)
        let tbl = compatibility.(j) in
        match ValTbl.find tbl v with
        | rows ->
            rows := S.add i !rows
        | exception Not_found ->
            let rows = ref (S.singleton i) in
            ValTbl.add tbl v rows
      in

      (* Treat each row in turn. [i] is the row's index. Within each row, treat
         each cell in turn. *)
      for i = Array.length rows - 1 downto 0 do
        List.iter (register i) rows.(i).cells
      done;

      compatibility, defined

    (* During the construction of a merge plan, a row is available until it
       becomes part of a group; then, it is no longer available. We track
       availability both per-row and as a compact bitset so finding the next
       available candidate scans 63 rows per word without closures/exceptions. *)

    let n_rows =
      Array.length rows

    let available =
      Array.make n_rows true

    let n_words =
      (n_rows + A.bound - 1) / A.bound

    let available_bits : A.t array =
      Array.make n_words all_ones

    let[@inline] mark_unavailable i =
      available.(i) <- false;
      let w_idx = i / A.bound in
      let bit_pos = i - w_idx * A.bound in
      available_bits.(w_idx) <- A.remove bit_pos available_bits.(w_idx)

    (* Reusable scratch bitsets for [build_group], avoiding persistent
       [SparseBitSet] allocations during group construction. [dirty] records
       each word index touched so clearing takes time proportional to touched
       words rather than [n_words]. *)

    let cand_bits = Array.make n_words 0
    let incomp_bits = Array.make n_words 0
    let dirty = Array.make n_words 0
    let dirty_len = ref 0

    let rec drop_before base s =
      match S.view s with
      | S.C (o, _, qs) when o < base -> drop_before base qs
      | _ -> s

    (* [build_group i] builds a new group, which contains at least the row [i].
       The array [available] is updated: the rows in the new group are marked as
       no longer available. *)

    let build_group (i : index) : group =
      let max_cand_word = ref (-1) in

      let[@inline] emit_word w new_c new_i =
        if new_c <> 0 || new_i <> 0 then begin
          if cand_bits.(w) = 0 && incomp_bits.(w) = 0 then begin
            let n = !dirty_len in
            dirty.(n) <- w;
            dirty_len := n + 1
          end;
          if new_c <> 0 then begin
            cand_bits.(w) <- cand_bits.(w) lor new_c;
            if w > !max_cand_word then max_cand_word := w
          end;
          if new_i <> 0 then
            incomp_bits.(w) <- incomp_bits.(w) lor new_i
        end
      in

      (* [update_bits is_root base_o above_mask (j, v)] merges [compat] and
         [def_j] strictly above the current row into [cand_bits] and
         [incomp_bits] in a single allocation-free pass.
         When [is_root] is true, [i] is the increasing outer-loop root, so no
         future query will inspect chunks below [base_o]; we prune dead
         whole-word prefixes in place without creating minor->major pointers. *)
      let update_bits is_root base_o above_mask (j, v) =
        let compat_ref = ValTbl.find compatibility.(j) v in
        let compat = !compat_ref in
        let def_j = defined.(j) in
        let compat, def_j =
          if is_root then begin
            let compat' = drop_before base_o compat in
            if compat' != compat then compat_ref := compat';
            let def_j' = drop_before base_o def_j in
            if def_j' != def_j then defined.(j) <- def_j';
            compat', def_j'
          end else
            drop_before base_o compat, drop_before base_o def_j
        in
        let rec walk_incomp s =
          match S.view s with
          | S.N ->
              ()
          | S.C (o2, w2, qs2) ->
              let d2 = (w2 :> int) in
              let new_i = if o2 = base_o then d2 land above_mask else d2 in
              emit_word (o2 / A.bound) 0 new_i;
              walk_incomp qs2
        in
        let rec walk c s =
          match S.view c, S.view s with
          | S.N, S.N ->
              ()
          | S.N, S.C _ ->
              walk_incomp s
          | S.C (o1, w1, qs1), S.N ->
              (* Unreachable because [compat] is a subset of [def_j]. *)
              let c1 = (w1 :> int) in
              let new_c = if o1 = base_o then c1 land above_mask else c1 in
              emit_word (o1 / A.bound) new_c 0;
              walk qs1 S.empty
          | S.C (o1, w1, qs1), S.C (o2, w2, qs2) ->
              if o1 = o2 then begin
                let c1 = (w1 :> int) in
                let d2 = (w2 :> int) in
                let new_c, new_i =
                  if o1 = base_o then
                    c1 land above_mask, (d2 land (lnot c1)) land above_mask
                  else
                    c1, d2 land (lnot c1)
                in
                emit_word (o1 / A.bound) new_c new_i;
                walk qs1 qs2
              end else if o2 < o1 then begin
                let d2 = (w2 :> int) in
                let new_i = if o2 = base_o then d2 land above_mask else d2 in
                emit_word (o2 / A.bound) 0 new_i;
                walk c qs2
              end else begin
                (* Unreachable because [compat] is a subset of [def_j]. *)
                let c1 = (w1 :> int) in
                let new_c = if o1 = base_o then c1 land above_mask else c1 in
                emit_word (o1 / A.bound) new_c 0;
                walk qs1 s
              end
        in
        walk compat def_j
      in

      let find_first_available cur_w above_mask =
        let max_w = !max_cand_word in
        if cur_w > max_w then
          -1
        else
          let c = cand_bits.(cur_w) in
          let m =
            if c = 0 then 0
            else
              c land (lnot incomp_bits.(cur_w))
              land (available_bits.(cur_w) :> int) land above_mask
          in
          if m <> 0 then
            cur_w * A.bound + A.minimum (Obj.magic m : A.t)
          else
            let rec scan w =
              if w > max_w then
                -1
              else
                let c = cand_bits.(w) in
                let m =
                  if c = 0 then 0
                  else
                    c land (lnot incomp_bits.(w))
                    land (available_bits.(w) :> int)
                in
                if m <> 0 then
                  w * A.bound + A.minimum (Obj.magic m : A.t)
                else
                  scan (w + 1)
            in
            scan (cur_w + 1)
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
        (* Update [cand_bits] and [incomp_bits] for rows strictly above [i]. *)
        let base_w = i / A.bound in
        let bit_i = i - base_w * A.bound in
        let base_o = base_w * A.bound in
        (* Safe for all [0 <= bit_i < A.bound], including [bit_i = A.bound - 1]
           where [1 lsl bit_i = min_int] and [b lor (b - 1) = -1]. *)
        let above_mask = lnot (let b = 1 lsl bit_i in b lor (b - 1)) in
        List.iter (update_bits is_root base_o above_mask) row.cells;
        (* Find the first (available) candidate strictly above [i], if any. *)
        let next_i = find_first_available base_w above_mask in
        if next_i < 0 then
          (* Done. *)
          group
        else
          add_row false group next_i
      in

      (* Start with the row [i] and build a group for it. *)
      let group = add_row true [] i in
      for k = 0 to !dirty_len - 1 do
        let w = dirty.(k) in
        cand_bits.(w) <- 0;
        incomp_bits.(w) <- 0
      done;
      dirty_len := 0;
      group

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

end (* MakeMerge *)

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

  module SparseBitSetTbl = Hashtbl.Make(struct
    type t = S.t
    let equal = S.equal
    let hash s =
      let rec loop acc s =
        match S.view s with
        | S.N -> acc
        | S.C (o, w, qs) ->
            let acc = acc * 65599 + o in
            let acc = acc * 65599 + (w :> int) in
            loop acc qs
      in
      loop 0 s
  end)

  type table = {
    occupancy: V.vector;
    last_offset: int SparseBitSetTbl.t;
    mutable first_free_word: int;
  }

  let create () = {
    occupancy = V.create ();
    last_offset = SparseBitSetTbl.create 16;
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
     from [free] in one go, using [collisions], and [try_shifts_filtered]
     skips the redundant [compatible cells0 cells1 mask0 cand] check.
     Otherwise, each candidate is tested individually in
     [try_shifts_unfiltered]. When [rest] is empty ([S.N]), both functions
     accept the first valid candidate without calling [fit_rest]. *)

  let rec try_shifts_filtered occ len oaddr elements0 mask0 rest free =
    if free = 0 then
      find_fit occ len (oaddr + 1) 0 elements0 mask0 rest
    else
      let lsb = free land (-free) in
      let cand = A.minimum (Obj.magic lsb : A.t) in
      match S.view rest with
      | S.N ->
          (oaddr, cand)
      | S.C _ ->
          let cand' = fit_rest occ len oaddr free cand rest in
          if cand' = cand then
            (oaddr, cand)
          else if cand' < A.bound then
            try_shifts_filtered occ len oaddr elements0 mask0 rest
              (free land (lnot ((1 lsl cand') - 1)))
          else
            find_fit occ len (oaddr + 1) 0 elements0 mask0 rest

  and try_shifts_unfiltered occ len oaddr cells0 cells1 elements0 mask0 rest free =
    if free = 0 then
      find_fit occ len (oaddr + 1) 0 elements0 mask0 rest
    else
      let lsb = free land (-free) in
      let cand = A.minimum (Obj.magic lsb : A.t) in
      if not (compatible cells0 cells1 mask0 cand) then
        try_shifts_unfiltered occ len oaddr cells0 cells1 elements0 mask0 rest (free lxor lsb)
      else
        match S.view rest with
        | S.N ->
            (oaddr, cand)
        | S.C _ ->
            let cand' = fit_rest occ len oaddr free cand rest in
            if cand' = cand then
              (oaddr, cand)
            else if cand' < A.bound then
              try_shifts_unfiltered occ len oaddr cells0 cells1 elements0 mask0 rest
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
        (* [free land (free - 1)] is [free] deprived of its least element. *)
        let free' = free land (free - 1) in
        if Array.length elements0 > 0 && free' land (free' - 1) <> 0 then
          let free = free land (lnot (collisions cells0_int (cells1 :> int) elements0)) in
          try_shifts_filtered occ len oaddr elements0 mask0 rest free
        else
          try_shifts_unfiltered occ len oaddr cells0 cells1 elements0 mask0 rest free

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
          match SparseBitSetTbl.find table.last_offset cells with
          | offset -> offset + 1
          | exception Not_found -> 0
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
        SparseBitSetTbl.replace table.last_offset cells offset;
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

module MakeCompress (ValTbl : VAL_TBL) = struct

  module Merge = MakeMerge(ValTbl)

  let compress_sparse ~cols (dummy : ValTbl.key)
      (rows : ValTbl.key sparse_row array) : ValTbl.key table =
    let module C = struct

    (* Construct a merge plan; that is, gather compatible rows in groups. *)

    let merge_plan : group list =
      Merge.merge_rows rows cols

    (* [compare_cells] compares two cells that originate in two rows that we
       wish to merge. Because we assume that the two rows are compatible, if
       the column indices [j1] and [j2] are equal then the pieces of data [a1]
       and [a2] must be equal as well. Thus, two cells can be compared based
       on [j1] and [j2] alone. *)

    let compare_cells (j1, a1) (j2, a2) =
      let c = Int.compare j1 j2 in
      (* Sanity check: only two equal values can be merged. *)
      assert (c <> 0 || ValTbl.equal a1 a2);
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

    let enrich (group : group) : ValTbl.key rgroup =
      (* Gather every row in this group. *)
      let rows : ValTbl.key sparse_row list = List.map (Array.get rows) group in
      (* Merge these rows into a single row using via merge sort. *)
      let cells : ValTbl.key sparse_row =
        MList.reduce [] (MList.merge_uniq compare_cells) rows in
      (* Done. *)
      let rank = List.length cells in
      { group; rank; cells }

    (* Construct a list of rich groups. Sort it by decreasing rank. *)

    let decreasing_rank rgroup1 rgroup2 =
      Int.compare rgroup2.rank rgroup1.rank

    let rgroups : ValTbl.key rgroup list =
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
    let data : ValTbl.key array = Array.make width dummy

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

end (* MakeCompress *)

module IntCompress = MakeCompress(IntValTbl)

let compress_sparse_int ~cols dummy rows =
  IntCompress.compress_sparse ~cols dummy rows

let compress_sparse (type a) ~cols (dummy : a) (rows : a sparse_row array)
: a table =
  let module C = MakeCompress(struct
    type key = a
    type 'b t = (a, 'b) Hashtbl.t
    let create n = Hashtbl.create n
    let find = Hashtbl.find
    let add = Hashtbl.add
    let equal = (=)
  end) in
  C.compress_sparse ~cols dummy rows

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
