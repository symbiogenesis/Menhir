(* The incremental API of the table back-end, driven by a hand-written loop
   that observes every checkpoint, as an interactive client would. *)

module I = Parser.MenhirInterpreter

let rec run lexer lexbuf (checkpoint : _ I.checkpoint) =
  match checkpoint with
  | I.InputNeeded _ ->
      let token = lexer lexbuf in
      let startp = lexbuf.Lexing.lex_start_p
      and endp = lexbuf.Lexing.lex_curr_p in
      run lexer lexbuf (I.offer checkpoint (token, startp, endp))
  | I.Shifting _
  | I.AboutToReduce _ ->
      run lexer lexbuf (I.resume checkpoint)
  | I.HandlingError env ->
      let startp, endp = I.positions env in
      Bench.Rejected (startp, endp)
  | I.Accepted v ->
      Bench.Accepted v
  | I.Rejected ->
      assert false

let parse lexer lexbuf =
  run lexer lexbuf (Parser.Incremental.main lexbuf.Lexing.lex_curr_p)
