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
