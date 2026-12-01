open Base

let absent = 0

let insignificant value =
  value = absent

let check_decode rows table =
  let get = MenhirLib.RowDisplacementDecode.get Array.get Array.get table in
  Array.iteri (fun i row ->
    List.iter (fun (j, value) -> assert (get i j = value)) row
  ) rows

module P = MenhirLib.PackedIntArray

(* [check_packed_decode rows table] checks that a compressed table whose two
   components have been packed can be decoded by reading the packed arrays.
   This is how [MenhirLib.TableInterpreter.Make] reads the action and goto
   tables. *)

let check_packed_decode rows (displacement, data) =
  let displacement = P.pack displacement and data = P.pack data in
  let get = MenhirLib.RowDisplacementDecode.get P.get P.get (displacement, data) in
  Array.iteri (fun i row ->
    List.iter (fun (j, value) -> assert (get i j = value)) row
  ) rows

let check cols rows =
  let dense = Array.map (fun row ->
    let values = Array.make cols absent in
    List.iter (fun (j, value) -> values.(j) <- value) row;
    values
  ) rows in
  let fast = RowDisplacementEncode.compress_sparse ~cols absent rows in
  let classic = RowDisplacementEncodeClassic.compress_sparse insignificant absent rows in
  assert (fast = RowDisplacementEncode.compress insignificant absent dense);
  assert (classic = RowDisplacementEncodeClassic.compress insignificant absent dense);
  check_decode rows fast;
  check_decode rows classic;
  check_packed_decode rows fast;
  check_packed_decode rows classic

(* [check_packed a] checks that every element of the array [a] can be read
   back out of [PackedIntArray.pack a], both through the generic accessors,
   which dispatch on the bit width, and through the accessor that is
   specialized for this bit width. *)

let check_packed expected_width a =
  let (k, s) as packed = P.pack a in
  assert (k = expected_width);
  let specialized =
    match k with
    | 1 -> P.get1
    | 2 -> P.get2
    | 4 -> P.get4
    | 8 -> P.get8
    | 16 -> P.get16
    | 32 -> P.get32
    | _ -> assert false
  in
  Array.iteri (fun i v ->
    assert (P.get packed i = v);
    assert (P.unpack k s i = v);
    assert (specialized s i = v)
  ) a

let () =
  let rng = Random.State.make [| 1975 |] in
  List.iter (fun (width, bound) ->
    (* Lengths that are not a multiple of the number of entries per byte
       exercise the padding of the last byte. An entry that is wider than a
       byte spans several characters of the string. *)
    for length = 0 to 67 do
      let a = Array.init length (fun _ -> Random.State.int rng bound) in
      (* Force the expected bit width by including the largest value. *)
      if length > 0 then begin
        a.(Random.State.int rng length) <- bound - 1;
        check_packed width a
      end
      else
        check_packed 1 a
    done;
    (* The extreme values, in every position within a byte. *)
    check_packed width (Array.init 16 (fun i -> if i mod 3 = 0 then bound - 1 else 0));
    check_packed width (Array.make 9 (bound - 1))
  ) [ 1, 2; 2, 4; 4, 16; 8, 256; 16, 65536; 32, 0x3FFFFFFF ];
  (* Values that need more than 16 bits are packed in 32 bits. *)
  check_packed 32 [| 0; 65536; 0x3FFFFFFF; 1; 0x12345678 land 0x3FFFFFFF |]

let () =
  check 0 [||];
  check 0 [| []; []; [] |];
  check 130 [| []; [(129, 1)]; [(64, 2); (129, 1)]; [(64, 1)]; [] |];
  (* Distinct rows with the same normalized shape pack into successive pairs,
     including across word boundaries and with negative displacements. *)
  let first_column i = 65 + i mod 5 in
  let rows = Array.init 70 (fun i ->
    let j = first_column i in
    [j, i + 1; j + 1, i + 1]
  ) in
  let (displacement, _) as packed =
    RowDisplacementEncode.compress_sparse ~cols:71 absent rows
  in
  check_decode rows packed;
  let offsets = Array.mapi (fun i d ->
    first_column i + MenhirLib.RowDisplacementDecode.decode d
  ) displacement in
  Array.sort Int.compare offsets;
  Array.iteri (fun i offset -> assert (offset = 2 * i)) offsets;
  (* Verify branchless displacement decoding on edge values and full-word
     skipping across word boundaries. *)
  let encode_disp d = if d >= 0 then d lsl 1 else (-d) lsl 1 + 1 in
  List.iter (fun offset ->
    assert (MenhirLib.RowDisplacementDecode.decode (encode_disp offset) = offset)
  ) [ 0; 1; 2; 3; -1; -64; -128 ];
  let dense_block = [|
    List.init 64 (fun j -> (j, j + 1));
    [(5, 100)];
    [(10, 200)];
  |] in
  check 64 dense_block;
  let rng = Random.State.make [| 2026 |] in
  for trial = 0 to 199 do
    let cols = Random.State.int rng 151 in
    let rows = Array.init (Random.State.int rng 45) (fun _ ->
      let row = ref [] in
      for j = cols - 1 downto 0 do
        if Random.State.int rng 16 <= trial mod 16 then
          row := (j, 1 + Random.State.int rng 16) :: !row
      done;
      !row
    ) in
    check cols rows
  done

(* The following test pins down the exact tables that the fast packing
   algorithm produces. This algorithm is meant to be deterministic, and the
   search for a position where a row fits is meant to return the first such
   position, regardless of the shortcuts that it takes. So, a change in the
   digest below means that the content of every generated table-based parser
   may have changed. (The algorithm works on machine words, so its result
   depends on the word size; the digest is checked on 64-bit machines.) *)

(* The rows are wide and numerous enough for the table to span many words,
   and their density varies, so the first word of a row can be anything from
   almost empty to full. A small range of values lets some rows be merged. *)

let () =
  (* A linear congruential generator, so that the rows do not depend on the
     version of the OCaml standard library. *)
  let state = ref 2026 in
  let next bound =
    state := (!state * 1103515245 + 12345) land 0x3FFFFFFF;
    (!state lsr 8) mod bound
  in
  let digest = ref 0 in
  let mix x = digest := (!digest * 31 + x) land 0x3FFFFFFF in
  for trial = 0 to 59 do
    let cols = 20 + next 230 in
    let density = 1 + trial mod 15 in
    let rows = Array.init (40 + next 260) (fun _ ->
      let row = ref [] in
      for j = cols - 1 downto 0 do
        if next 16 < density then
          row := (j, 1 + next 5) :: !row
      done;
      !row
    ) in
    check cols rows;
    let displacement, data = RowDisplacementEncode.compress_sparse ~cols absent rows in
    Array.iter mix displacement;
    Array.iter mix data
  done;
  if Sys.word_size = 64 then
    assert (!digest = 585711929)