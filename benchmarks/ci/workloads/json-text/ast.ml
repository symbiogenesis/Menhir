(* JSON values where every value and every key carries its location. *)

type location = Lexing.position * Lexing.position

type value = { desc : desc; location : location }

and desc =
  | Assoc of (string * location * value) list
  | List of value list
  | String of string
  | Int of int
  | Float of float
  | Bool of bool
  | Null
