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

let all_ones : A.t = Obj.magic (lnot 0)
let all_ones_int : int = (all_ones :> int)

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
  type key = int

  (* Open-addressed hash table with linear probing; [min_int] marks empty slots
     and is stored separately if ever inserted. *)
  type 'b t = {
    mutable mask : int;
    mutable size : int;
    mutable keys : int array;
    mutable vals : 'b array;
    mutable has_min : bool;
    mutable min_val : 'b;
  }

  let empty_key = min_int

  let[@inline] hash_int (x : int) =
    let x = x lxor (x lsr 16) in
    x * 0x45d9f3b

  let create n =
    let cap = ref 8 in
    while !cap < n * 2 do cap := !cap lsl 1 done;
    let c = !cap in
    {
      mask = c - 1;
      size = 0;
      keys = Array.make c empty_key;
      vals = Array.make c (Obj.magic 0);
      has_min = false;
      min_val = Obj.magic 0;
    }

  let find tbl k =
    if k = empty_key then begin
      if tbl.has_min then tbl.min_val else raise Not_found
    end else begin
      let mask = tbl.mask in
      let keys = tbl.keys in
      let idx = ref (hash_int k land mask) in
      let rec probe () =
        let k' = Array.unsafe_get keys !idx in
        if k' = k then Array.unsafe_get tbl.vals !idx
        else if k' = empty_key then raise Not_found
        else begin
          idx := (!idx + 1) land mask;
          probe ()
        end
      in
      probe ()
    end

  let grow tbl =
    let old_keys = tbl.keys in
    let old_vals = tbl.vals in
    let old_cap = Array.length old_keys in
    let new_cap = old_cap lsl 1 in
    let new_mask = new_cap - 1 in
    let new_keys = Array.make new_cap empty_key in
    let new_vals = Array.make new_cap (Obj.magic 0) in
    for i = 0 to old_cap - 1 do
      let k = Array.unsafe_get old_keys i in
      if k <> empty_key then begin
        let idx = ref (hash_int k land new_mask) in
        while Array.unsafe_get new_keys !idx <> empty_key do
          idx := (!idx + 1) land new_mask
        done;
        Array.unsafe_set new_keys !idx k;
        Array.unsafe_set new_vals !idx (Array.unsafe_get old_vals i)
      end
    done;
    tbl.mask <- new_mask;
    tbl.keys <- new_keys;
    tbl.vals <- new_vals

  let add tbl k v =
    if k = empty_key then begin
      tbl.has_min <- true;
      tbl.min_val <- v
    end else begin
      if (tbl.size + 1) * 4 >= Array.length tbl.keys * 3 then grow tbl;
      let mask = tbl.mask in
      let keys = tbl.keys in
      let idx = ref (hash_int k land mask) in
      let rec probe () =
        let k' = Array.unsafe_get keys !idx in
        if k' = empty_key then begin
          Array.unsafe_set keys !idx k;
          Array.unsafe_set tbl.vals !idx v;
          tbl.size <- tbl.size + 1
        end else if k' = k then
          Array.unsafe_set tbl.vals !idx v
        else begin
          idx := (!idx + 1) land mask;
          probe ()
        end
      in
      probe ()
    end

  let equal (x : int) (y : int) = x = y
end

(* Sparse list of [(word_index, nonzero_bitmask)] chunks sorted by strictly
   increasing [word_index]. *)
type word_list =
  | WN
  | WC of int * int * word_list

(* Mutable builder for descending-index insertion into a [word_list]. *)
type builder = {
  mutable cur_w : int;
  mutable cur_bits : int;
  mutable tail : word_list;
}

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

       [compatibility.(j)] maps a value [v] occurring in column [j] to a
       [builder] holding the set of all rows that have cell [(j, v)].
       [defined.(j)] holds the set of all rows that have a cell in column [j]. *)

    let
      (compatibility : builder ValTbl.t array),
      (defined : word_list array)
    =
      let compatibility = Array.init cols (fun _ -> ValTbl.create 4) in
      let def_w = Array.make cols max_int in
      let def_bits = Array.make cols 0 in
      let def_tail = Array.make cols WN in

      let register w_idx bit (j, v) =
        (* Record that this row is defined on column [j]. *)
        let cw = Array.unsafe_get def_w j in
        if w_idx = cw then
          Array.unsafe_set def_bits j ((Array.unsafe_get def_bits j) lor bit)
        else begin
          let cb = Array.unsafe_get def_bits j in
          if cb <> 0 then
            Array.unsafe_set def_tail j (WC (cw, cb, Array.unsafe_get def_tail j));
          Array.unsafe_set def_w j w_idx;
          Array.unsafe_set def_bits j bit
        end;
        (* Record that the cell [(j, v)] appears in row [i]. *)
        let tbl = Array.unsafe_get compatibility j in
        match ValTbl.find tbl v with
        | b ->
            if w_idx = b.cur_w then
              b.cur_bits <- b.cur_bits lor bit
            else begin
              if b.cur_bits <> 0 then
                b.tail <- WC (b.cur_w, b.cur_bits, b.tail);
              b.cur_w <- w_idx;
              b.cur_bits <- bit
            end
        | exception Not_found ->
            ValTbl.add tbl v { cur_w = w_idx; cur_bits = bit; tail = WN }
      in

      (* Treat each row in turn from [n_rows - 1] down to [0], so [w_idx] is
         monotonically non-increasing and chunks are built in ascending order
         without per-element bitset node allocations. *)
      for i = Array.length rows - 1 downto 0 do
        let w_idx = i / A.bound in
        let bit = 1 lsl (i - w_idx * A.bound) in
        List.iter (register w_idx bit) (Array.unsafe_get rows i).cells
      done;

      let defined = Array.init cols (fun j ->
        let cb = Array.unsafe_get def_bits j in
        if cb <> 0 then WC (Array.unsafe_get def_w j, cb, Array.unsafe_get def_tail j)
        else Array.unsafe_get def_tail j
      ) in
      compatibility, defined

    let[@inline] freeze_builder b =
      if b.cur_bits <> 0 then begin
        b.tail <- WC (b.cur_w, b.cur_bits, b.tail);
        b.cur_bits <- 0;
        b.cur_w <- max_int
      end;
      b.tail

    (* During the construction of a merge plan, a row is available until it
       becomes part of a group; then, it is no longer available. *)

    let n_rows =
      Array.length rows

    let available =
      Array.make n_rows true

    let n_words =
      (n_rows + A.bound - 1) / A.bound

    let available_bits : int array =
      Array.make n_words all_ones_int

    let[@inline] mark_unavailable i =
      Array.unsafe_set available i false;
      let w_idx = i / A.bound in
      let bit_pos = i - w_idx * A.bound in
      Array.unsafe_set available_bits w_idx
        ((Array.unsafe_get available_bits w_idx) land lnot (1 lsl bit_pos))

    (* Reusable scratch bitsets for [build_group]. *)

    let cand_bits = Array.make n_words 0
    let incomp_bits = Array.make n_words 0
    let dirty = Array.make n_words 0
    let dirty_len = ref 0

    let rec drop_before base_w = function
      | WC (w, _, qs) when w < base_w -> drop_before base_w qs
      | s -> s

    (* [build_group i] builds a new group, which contains at least the row [i].
       The array [available] is updated: the rows in the new group are marked as
       no longer available. *)

    let build_group (i : index) : group =
      let max_cand_word = ref (-1) in

      let[@inline] emit_word w new_c new_i =
        if new_c <> 0 || new_i <> 0 then begin
          let old_c = Array.unsafe_get cand_bits w in
          let old_i = Array.unsafe_get incomp_bits w in
          if old_c = 0 && old_i = 0 then begin
            let n = !dirty_len in
            Array.unsafe_set dirty n w;
            dirty_len := n + 1
          end;
          if new_c <> 0 then begin
            Array.unsafe_set cand_bits w (old_c lor new_c);
            if w > !max_cand_word then max_cand_word := w
          end;
          if new_i <> 0 then
            Array.unsafe_set incomp_bits w (old_i lor new_i)
        end
      in

      let update_bits is_root base_w above_mask (j, v) =
        let compat_b = ValTbl.find (Array.unsafe_get compatibility j) v in
        let compat = freeze_builder compat_b in
        let def_j = Array.unsafe_get defined j in
        let compat, def_j =
          if is_root then begin
            let compat' = drop_before base_w compat in
            if compat' != compat then compat_b.tail <- compat';
            let def_j' = drop_before base_w def_j in
            if def_j' != def_j then Array.unsafe_set defined j def_j';
            compat', def_j'
          end else
            drop_before base_w compat, drop_before base_w def_j
        in
        let rec walk_incomp = function
          | WN ->
              ()
          | WC (w2, d2, qs2) ->
              let new_i = if w2 = base_w then d2 land above_mask else d2 in
              emit_word w2 0 new_i;
              walk_incomp qs2
        in
        let rec walk c s =
          match c, s with
          | WN, WN ->
              ()
          | WN, WC _ ->
              walk_incomp s
          | WC (w1, c1, qs1), WN ->
              (* Unreachable because [compat] is a subset of [def_j]. *)
              let new_c = if w1 = base_w then c1 land above_mask else c1 in
              emit_word w1 new_c 0;
              walk qs1 WN
          | WC (w1, c1, qs1), WC (w2, d2, qs2) ->
              if w1 = w2 then begin
                let new_c, new_i =
                  if w1 = base_w then
                    c1 land above_mask, (d2 land (lnot c1)) land above_mask
                  else
                    c1, d2 land (lnot c1)
                in
                emit_word w1 new_c new_i;
                walk qs1 qs2
              end else if w2 < w1 then begin
                let new_i = if w2 = base_w then d2 land above_mask else d2 in
                emit_word w2 0 new_i;
                walk c qs2
              end else begin
                (* Unreachable because [compat] is a subset of [def_j]. *)
                let new_c = if w1 = base_w then c1 land above_mask else c1 in
                emit_word w1 new_c 0;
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
          let c = Array.unsafe_get cand_bits cur_w in
          let m =
            if c = 0 then 0
            else
              c land (lnot (Array.unsafe_get incomp_bits cur_w))
              land (Array.unsafe_get available_bits cur_w) land above_mask
          in
          if m <> 0 then
            cur_w * A.bound + A.minimum (Obj.magic m : A.t)
          else
            let rec scan w =
              if w > max_w then
                -1
              else
                let c = Array.unsafe_get cand_bits w in
                let m =
                  if c = 0 then 0
                  else
                    c land (lnot (Array.unsafe_get incomp_bits w))
                    land (Array.unsafe_get available_bits w)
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
        assert (Array.unsafe_get available i);
        mark_unavailable i;
        (* Fetch the row whose index is [i]. Extend the group with its index.
           (A group is a list of *original* indices.) *)
        let row = Array.unsafe_get rows i in
        let group = row.index :: group in
        (* Update [cand_bits] and [incomp_bits] for rows strictly above [i]. *)
        let base_w = i / A.bound in
        let bit_i = i - base_w * A.bound in
        (* Safe for all [0 <= bit_i < A.bound], including [bit_i = A.bound - 1]
           where [1 lsl bit_i = min_int] and [b lor (b - 1) = -1]. *)
        let above_mask = lnot (let b = 1 lsl bit_i in b lor (b - 1)) in
        List.iter (update_bits is_root base_w above_mask) row.cells;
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
        let w = Array.unsafe_get dirty k in
        Array.unsafe_set cand_bits w 0;
        Array.unsafe_set incomp_bits w 0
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
        if Array.unsafe_get available i then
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

  (* A packed row shape is a flat [int array] of pairs [(w_off, mask)] with
     strictly increasing [w_off] and nonzero [mask]s, starting with
     [w_off = 0] and bit 0 set in [mask0]. *)
  module CellsTbl = Hashtbl.Make(struct
    type t = int array
    let equal (a : int array) (b : int array) =
      let n = Array.length a in
      n = Array.length b &&
      let rec loop i =
        i = n ||
        (Array.unsafe_get a i = Array.unsafe_get b i && loop (i + 1))
      in
      loop 0
    let hash (a : int array) =
      let acc = ref 0 in
      for i = 0 to Array.length a - 1 do
        acc := !acc * 65599 + Array.unsafe_get a i
      done;
      !acc
  end)

  type table = {
    mutable occupancy: int array;
    last_offset: int CellsTbl.t;
    mutable first_free_word: int;
  }

  let create () = {
    occupancy = [| 0 |];
    last_offset = CellsTbl.create 16;
    first_free_word = 0;
  }

  let width table =
    let occ = table.occupancy in
    let last = ref (Array.length occ - 1) in
    while !last >= 0 && Array.unsafe_get occ !last = 0 do decr last done;
    if !last < 0 then
      0
    else
      let w = Array.unsafe_get occ !last in
      !last * A.bound + A.maximum (Obj.magic w : A.t) + 1

  let grow table addr =
    let occ = table.occupancy in
    let len = Array.length occ in
    if addr >= len then begin
      let rlen = ref len in
      while !rlen <= addr do rlen := !rlen * 2 done;
      let occ' = Array.make !rlen 0 in
      Array.blit occ 0 occ' 0 len;
      table.occupancy <- occ'
    end

  let[@inline] set_mask occ a mask =
    let word = Array.unsafe_get occ a in
    assert (word land mask = 0);
    Array.unsafe_set occ a (word lor mask)

  (* [import] converts a sparse row (strictly increasing column indices)
     to [(delta, cells)] in a single forward pass without list reversal. *)

  let import (type a) (row : a sparse_row) : int * int array =
    match row with
    | [] ->
        (0, [||])
    | (delta, _) :: rest ->
        let cur_w = ref 0 in
        let cur_bits = ref 1 in
        let extra = ref [] in
        let n_chunks = ref 1 in
        List.iter (fun (j, _) ->
          let d = j - delta in
          let w = d / A.bound in
          let bit = 1 lsl (d - w * A.bound) in
          if w = !cur_w then
            cur_bits := !cur_bits lor bit
          else begin
            extra := (!cur_w, !cur_bits) :: !extra;
            incr n_chunks;
            cur_w := w;
            cur_bits := bit
          end
        ) rest;
        let arr =
          if !n_chunks = 1 then
            [| 0; !cur_bits |]
          else begin
            let n = !n_chunks in
            let arr = Array.make (n * 2) 0 in
            Array.unsafe_set arr (n * 2 - 2) !cur_w;
            Array.unsafe_set arr (n * 2 - 1) !cur_bits;
            let idx = ref (n * 2 - 4) in
            List.iter (fun (w, b) ->
              Array.unsafe_set arr !idx w;
              Array.unsafe_set arr (!idx + 1) b;
              idx := !idx - 2
            ) !extra;
            arr
          end
        in
        (delta, arr)

  let[@inline] compatible (cells0 : int) (cells1 : int) (mask : int) (shift : int) : bool =
    (cells0 land (mask lsl shift)) = 0 &&
    (cells1 land (mask lsr (A.bound - shift))) = 0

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

  let rec fit_rest occ len oaddr free cand cells idx cells_len : int =
    if idx >= cells_len then
      cand
    else
      let w_off = Array.unsafe_get cells idx in
      let addr = oaddr + w_off in
      if addr >= len then
        cand
      else
        let mask = Array.unsafe_get cells (idx + 1) in
        let cells0 = Array.unsafe_get occ addr in
        let cells1 = if addr + 1 < len then Array.unsafe_get occ (addr + 1) else 0 in
        if compatible cells0 cells1 mask cand then
          fit_rest occ len oaddr free cand cells (idx + 2) cells_len
        else
          skip_chunk cells0 cells1 mask (free lxor (1 lsl cand))

  let write table oaddr shift cells cells_len =
    let max_addr = oaddr + Array.unsafe_get cells (cells_len - 2) + 1 in
    grow table max_addr;
    let occ = table.occupancy in
    let rec loop idx =
      if idx < cells_len then begin
        let addr = oaddr + Array.unsafe_get cells idx in
        let mask = Array.unsafe_get cells (idx + 1) in
        let mask0 = mask lsl shift in
        let mask1 = mask lsr (A.bound - shift) in
        set_mask occ addr mask0;
        set_mask occ (addr + 1) mask1;
        loop (idx + 2)
      end
    in
    loop 0

  let collisions (cells0 : int) (cells1 : int) (elements : int array) : int =
    let bad = ref 0 in
    for i = 0 to Array.length elements - 1 do
      let b = Array.unsafe_get elements i in
      bad := !bad lor (cells0 lsr b) lor (cells1 lsl (A.bound - b))
    done;
    !bad

  let rec try_shifts_filtered occ len oaddr elements0 mask0 cells cells_len free =
    if free = 0 then
      find_fit occ len (oaddr + 1) 0 elements0 mask0 cells cells_len
    else
      let lsb = free land (-free) in
      let cand = A.minimum (Obj.magic lsb : A.t) in
      if cells_len = 2 then
        (oaddr, cand)
      else
        let cand' = fit_rest occ len oaddr free cand cells 2 cells_len in
        if cand' = cand then
          (oaddr, cand)
        else if cand' < A.bound then
          try_shifts_filtered occ len oaddr elements0 mask0 cells cells_len
            (free land (lnot ((1 lsl cand') - 1)))
        else
          find_fit occ len (oaddr + 1) 0 elements0 mask0 cells cells_len

  and try_shifts_unfiltered occ len oaddr cells0 cells1 elements0 mask0 cells cells_len free =
    if free = 0 then
      find_fit occ len (oaddr + 1) 0 elements0 mask0 cells cells_len
    else
      let lsb = free land (-free) in
      let cand = A.minimum (Obj.magic lsb : A.t) in
      if not (compatible cells0 cells1 mask0 cand) then
        try_shifts_unfiltered occ len oaddr cells0 cells1 elements0 mask0 cells cells_len (free lxor lsb)
      else if cells_len = 2 then
        (oaddr, cand)
      else
        let cand' = fit_rest occ len oaddr free cand cells 2 cells_len in
        if cand' = cand then
          (oaddr, cand)
        else if cand' < A.bound then
          try_shifts_unfiltered occ len oaddr cells0 cells1 elements0 mask0 cells cells_len
            (free land (lnot ((1 lsl cand') - 1)))
        else
          find_fit occ len (oaddr + 1) 0 elements0 mask0 cells cells_len

  and find_fit occ len oaddr shift elements0 mask0 cells cells_len =
    if oaddr >= len then
      (oaddr, shift)
    else
      let cells0 = Array.unsafe_get occ oaddr in
      let free = (lnot cells0) land (lnot ((1 lsl shift) - 1)) in
      if free = 0 then
        find_fit occ len (oaddr + 1) 0 elements0 mask0 cells cells_len
      else
        let cells1 = if oaddr + 1 < len then Array.unsafe_get occ (oaddr + 1) else 0 in
        let free' = free land (free - 1) in
        if Array.length elements0 > 0 && free' land (free' - 1) <> 0 then
          let free = free land (lnot (collisions cells0 cells1 elements0)) in
          try_shifts_filtered occ len oaddr elements0 mask0 cells cells_len free
        else
          try_shifts_unfiltered occ len oaddr cells0 cells1 elements0 mask0 cells cells_len free

  let nonzero_elements mask0 =
    let m = mask0 lxor 1 in
    let c = A.cardinal (Obj.magic m : A.t) in
    if c > 0 && c <= A.bound / 2 then begin
      let arr = Array.make c 0 in
      let w = ref m in
      for idx = 0 to c - 1 do
        let lsb = !w land (- !w) in
        w := !w lxor lsb;
        Array.unsafe_set arr idx (A.minimum (Obj.magic lsb : A.t))
      done;
      arr
    end else
      [||]

  (* [add table row] fits the row [row] in the table [table].
     The position at which this row was inserted is returned. *)

  let add table row =
    let index, cells = import row in
    let cells_len = Array.length cells in
    if cells_len = 0 then
      0
    else begin
      let mask0 = Array.unsafe_get cells 1 in
      assert (Array.unsafe_get cells 0 = 0 && (mask0 land 1) <> 0);
      let cached_start =
        match CellsTbl.find table.last_offset cells with
        | offset -> offset + 1
        | exception Not_found -> 0
      in
      let start = max cached_start (table.first_free_word * A.bound) in
      let occ = table.occupancy in
      let len = Array.length occ in
      let start_w = start / A.bound in
      let elements0 =
        if start_w >= len then [||] else nonzero_elements mask0
      in
      let oaddr, shift =
        find_fit occ len start_w (start - start_w * A.bound)
          elements0 mask0 cells cells_len
      in
      write table oaddr shift cells cells_len;
      let occ' = table.occupancy in
      let len' = Array.length occ' in
      while table.first_free_word < len' &&
            Array.unsafe_get occ' table.first_free_word = all_ones_int
      do
        table.first_free_word <- table.first_free_word + 1
      done;
      let offset = oaddr * A.bound + shift in
      CellsTbl.replace table.last_offset cells offset;
      offset - index
    end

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
