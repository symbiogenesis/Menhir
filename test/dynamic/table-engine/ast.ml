(* The abstract syntax trees built by the parsers in this test. They record
   as many positions as possible, so that comparing two trees also compares
   the positions that the two engines have computed. *)

type pos = Lexing.position

type loc = pos * pos

type op = Add | Sub | Mul | Div

type expr =
  | Int of int * pos
  | Var of string * loc
  | Paren of expr * pos * pos
  | Bin of op * expr * expr * loc
  | Neg of expr * pos * pos
  | Call of string * expr list * loc * int * int
  | Array of expr list * loc
  | Index of expr * expr * loc
  | Field of expr * string * loc

type stmt =
  | Expr of expr * loc
  | Let of string * (pos * pos * pos) * expr * loc
  | Block of stmt list * bool * loc
  | If of expr * stmt * stmt * loc
  | While of expr * stmt * loc
  | Bad of loc

type program = stmt list

(* This exception is raised by the semantic action of a production that ends
   with the [error] token. *)

exception Abort of loc
