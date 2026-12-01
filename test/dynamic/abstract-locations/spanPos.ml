type t = int

let dummy : t = -1

let start_pos (lexbuf : Lexing.lexbuf) : t =
  lexbuf.Lexing.lex_abs_pos + lexbuf.Lexing.lex_start_pos

let curr_pos (lexbuf : Lexing.lexbuf) : t =
  lexbuf.Lexing.lex_abs_pos + lexbuf.Lexing.lex_curr_pos

let offset (pos : t) : int =
  pos
