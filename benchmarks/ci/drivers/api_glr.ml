(* The monolithic API of the GLR back-end, whose exception [Error] carries
   the tops of the stacks that were alive when the error was detected. *)

let parse lexer lexbuf =
  match Parser.main lexer lexbuf with
  | v -> Bench.Accepted v
  | exception Parser.Error _ ->
      Bench.Rejected (lexbuf.Lexing.lex_start_p, lexbuf.Lexing.lex_curr_p)
