type t = int

val dummy : t
val start_pos : Lexing.lexbuf -> t
val curr_pos : Lexing.lexbuf -> t
val offset : t -> int
