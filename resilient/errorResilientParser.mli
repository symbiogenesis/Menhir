(** Error-resilient incremental parser driver built on Menhir's incremental
    and inspection APIs. *)

val debug : bool ref

type 'token tok = string * ('token * Lexing.position * Lexing.position)

type ('token, 'production) recovery_action =
  | TurnInto of 'token tok
  | Generate of 'token tok
  | Reduce of 'production

module type Recovery = sig
  type token

  val show_token : token -> string

  type 'a symbol

  val show_symbol : 'a option -> 'a symbol -> string

  type 'a terminal
  type 'a env
  type production

  val token_of_terminal : 'a terminal -> (string * token) option
  val match_error_token : token -> ErrorToken.t Error.located option

  val handle_unexpected_token :
    'a env ->
    token tok ->
    token tok list ->
    (production * int) list ->
    token tok list ->
    production option ->
    (token, production) recovery_action * token tok list

  val reduce_as_parse_error :
    'a -> 'a symbol -> Lexing.position -> Lexing.position -> token

  val merge_parse_error : token -> token -> token
  val is_error : 'a -> 'a symbol -> bool
end

module type Main = sig
  type ast
  type 'a checkpoint

  val main : Lexing.position -> ast checkpoint

  type token

  val token : Lexing.lexbuf -> token
end

module Make
    (I : MenhirLib.IncrementalEngine.EVERYTHING)
    (M : Main
           with type 'a checkpoint = 'a I.checkpoint
            and type token = I.token)
    (R : Recovery
           with type token = I.token
            and type 'a symbol = 'a I.symbol
            and type 'a terminal = 'a I.terminal
            and type 'a env = 'a I.env
            and type production = I.production) : sig
  val parse : Lexing.lexbuf -> (Lexing.position * string) list * M.ast
end
