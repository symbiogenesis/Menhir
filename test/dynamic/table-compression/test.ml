open Base

let absent = 0

let insignificant value =
  value = absent

let check_decode rows table =
  let get = MenhirLib.RowDisplacementDecode.get Array.get Array.get table in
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
  check_decode rows classic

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
