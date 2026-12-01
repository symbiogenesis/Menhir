(* The monolithic API of the code back-end and of the table back-end. *)

let parse lexer lexbuf =
  match Parser.main lexer lexbuf with
  | v -> Bench.Accepted v
  | exception Parser.Error ->
      Bench.Rejected (lexbuf.Lexing.lex_start_p, lexbuf.Lexing.lex_curr_p)
