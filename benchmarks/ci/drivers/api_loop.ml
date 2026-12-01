(* The incremental API of the table back-end, driven by [loop]. *)

module I = Parser.MenhirInterpreter

let parse lexer lexbuf =
  let supplier = I.lexer_lexbuf_to_supplier lexer lexbuf in
  match I.loop supplier (Parser.Incremental.main lexbuf.Lexing.lex_curr_p) with
  | v -> Bench.Accepted v
  | exception Parser.Error ->
      Bench.Rejected (lexbuf.Lexing.lex_start_p, lexbuf.Lexing.lex_curr_p)
