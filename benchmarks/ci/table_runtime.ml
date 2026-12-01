let calc count =
  let lexbuf = Lexing.from_string "" in
  let length = 2 * count in
  let value = Calc.INT 1 in
  let lexer lexbuf =
    let i = lexbuf.Lexing.lex_curr_pos in
    lexbuf.Lexing.lex_curr_pos <- i + 1;
    if i = length - 1 then Calc.EOL
    else if i < length then (if i land 1 = 0 then value else Calc.PLUS)
    else failwith "Calc read past end of input"
  in
  fun ~check_values:_ ->
    lexbuf.Lexing.lex_curr_pos <- 0;
    let result = Calc.main lexer lexbuf in
    if result <> count || lexbuf.Lexing.lex_curr_pos <> length then
      failwith "Calc returned an incorrect result or left unused input"

let json count =
  let lexbuf = Lexing.from_string "" in
  let length = 2 * count + 2 in
  let value = Json.INT 1 in
  let lexer lexbuf =
    let i = lexbuf.Lexing.lex_curr_pos in
    lexbuf.Lexing.lex_curr_pos <- i + 1;
    if i = 0 then Json.LEFT_BRACK
    else if i = length - 2 then Json.RIGHT_BRACK
    else if i = length - 1 then Json.EOF
    else if i < length then (if i land 1 = 1 then value else Json.COMMA)
    else failwith "JSON read past end of input"
  in
  fun ~check_values ->
    lexbuf.Lexing.lex_curr_pos <- 0;
    let result = Json.main lexer lexbuf in
    if lexbuf.Lexing.lex_curr_pos <> length then
      failwith "JSON left unused input";
    match result with
    | `List values when List.length values = count ->
        if check_values && not (List.for_all ((=) (`Int 1)) values) then
          failwith "JSON returned incorrect values"
    | _ -> failwith "JSON returned an incorrect result"

let () =
  let workload = Sys.argv.(1) in
  let count = int_of_string Sys.argv.(2) in
  let parses = int_of_string Sys.argv.(3) in
  let run =
    match workload with
    | "calc" -> calc count
    | "json" -> json count
    | _ -> invalid_arg "Unknown runtime benchmark"
  in
  run ~check_values:true;
  Gc.full_major ();
  let allocated = Gc.allocated_bytes () in
  let start = Sys.time () in
  for _ = 1 to parses do run ~check_values:false done;
  let cpu_seconds = Sys.time () -. start in
  let allocated = Gc.allocated_bytes () -. allocated in
  Printf.printf "%.6f %.0f\n" cpu_seconds allocated
