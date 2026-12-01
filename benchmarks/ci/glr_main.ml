open Parser

let deterministic count =
  Array.init (count + 1) (fun i -> if i < count then A else EOF), count

(* Count full binary trees modulo the OCaml integer range, matching the
   arithmetic used by the grammar's semantic actions. *)
let catalan operands =
  let counts = Array.make (operands + 1) 1 in
  for n = 2 to operands do
    counts.(n) <- 0;
    for k = 1 to n - 1 do
      counts.(n) <- counts.(n) + counts.(k) * counts.(n - k)
    done
  done;
  counts.(operands)

let ambiguous operands padding =
  let length = operands + (operands - 1) * (1 + padding) + 2 in
  let tokens = Array.init length (fun i ->
    if i = 0 then AMB
    else if i = length - 1 then EOF
    else
      match (i - 1) mod (2 + padding) with
      | 0 -> A
      | 1 -> PLUS
      | _ -> P
  ) in
  tokens, catalan operands

let cpu_time () =
  let times = Unix.times () in
  times.tms_utime +. times.tms_stime

let () =
  let tokens, expected =
    match Sys.argv.(1) with
    | "short" -> deterministic 1
    | "long" -> deterministic 100_000
    | "fork" -> ambiguous 100 0
    | "fork-long" -> ambiguous 100 16
    | _ -> invalid_arg "unknown GLR workload"
  in
  let parses = int_of_string Sys.argv.(2) in
  let lexer lexbuf =
    let offset = lexbuf.Lexing.lex_curr_pos in
    lexbuf.Lexing.lex_curr_pos <- offset + 1;
    tokens.(offset)
  in
  let parse () =
    let lexbuf = Lexing.from_string "" in
    let actual = Parser.main lexer lexbuf in
    if actual <> expected || lexbuf.Lexing.lex_curr_pos <> Array.length tokens then
      failwith "unexpected GLR parse result or remaining input"
  in
  parse ();
  Gc.full_major ();
  let start_words = Gc.allocated_bytes () in
  let start_cpu = cpu_time () in
  for _ = 1 to parses do parse () done;
  let seconds = cpu_time () -. start_cpu in
  let words = (Gc.allocated_bytes () -. start_words) /. float_of_int (Sys.word_size / 8) in
  Printf.printf "%.9f %.0f\n" seconds words
