(* The abstract syntax trees built by the parsers under test. Every node
   carries a location, so that the positions computed by each parser can
   be compared. *)

type loc = Lexing.position * Lexing.position

type op = Add | Sub | Mul | Div | Lt | Eq

type expr = { desc : desc; loc : loc }

and desc =
  | Int of int
  | Var of string
  | Bin of op * expr * expr
  | Neg of expr
  | Call of string * expr list
  | List of expr list
  | Let of string * expr * expr
  | If of expr * expr * expr
  | Fun of (string * int * int) list * expr
  | Unit of Lexing.position

type stmt = { s : expr; sloc : loc }

type program = stmt list

let mk desc loc = { desc; loc }

(* This exception is raised by the semantic action of an error production. *)

exception Syntax_error of loc

(* The semantic actions record the order in which they are executed. This
   order must not depend on the manner in which the parser is compiled. *)

let trace : string list ref =
  ref []

let note (production : string) =
  trace := production :: !trace
