(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

(**Pure abstract syntax for a plain context-free grammar, free of OCaml/Rocq
   semantic actions, types, attributes, and front-end file objects. *)

(**The associativity status of a terminal symbol. *)
type associativity =
  | LeftAssoc
  | RightAssoc
  | NonAssoc
  | UndefinedAssoc

(**The precedence level of a terminal symbol. The integer pair [(file, level)]
   identifies an input scope [file] and a precedence rank [level] within that
   scope. Levels originating in different scopes are incomparable. *)
type precedence_level =
  | UndefinedPrecedence
  | PrecedenceLevel of (int * int) Located.located

(**A production level is used to resolve reduce/reduce conflicts. *)
type production_level =
  | ProductionLevel of int * int

(**An optional [%prec] annotation on a production. *)
type prec_annotation =
  string Located.located option

(**A level attached to an [%on_error_reduce] declaration. *)
type on_error_reduce_level =
  production_level

(**The pure properties of a terminal symbol. *)
type token_properties = {
  tk_associativity : associativity;
  tk_precedence    : precedence_level;
  tk_is_declared   : bool;
}

(**A branch (production right-hand side). *)
type branch = {
  branch_position  : Range.range;
  rhs              : string list;
  prec_annotation  : prec_annotation;
  production_level : production_level;
}

(**A rule groups all branches for a single nonterminal symbol. *)
type rule = {
  branches  : branch list;
  positions : Range.ranges;
}

(**A pure plain grammar. *)
type grammar = {
  start_symbols   : StringSet.t;
  tokens          : token_properties StringMap.t;
  rules           : rule StringMap.t;
  on_error_reduce : on_error_reduce_level StringMap.t;
}

(**The outcome of a comparison in a possibly-non-total order. *)
type order =
  | Lt
  | Gt
  | Eq
  | Incomparable

(**[precedence_order p1 p2] compares two precedence levels. *)
val precedence_order : precedence_level -> precedence_level -> order

(**[production_order p1 p2] compares two production levels. *)
val production_order : production_level -> production_level -> order

(**[tokens grammar] returns the list of declared token names in [grammar]. *)
val tokens : grammar -> string list

(**[nonterminals grammar] returns the list of nonterminal names in [grammar]. *)
val nonterminals : grammar -> string list

(**[is_terminal grammar symbol] checks whether [symbol] is a declared terminal
   or pseudo-token or ["error"] in [grammar]. *)
val is_terminal : grammar -> string -> bool

(**[is_nonterminal grammar symbol] checks whether [symbol] is a nonterminal
   defined in [grammar]. *)
val is_nonterminal : grammar -> string -> bool

(**[topological_ordering grammar] returns a topological ordering of the
   nonterminals of [grammar] with respect to [A => B], or [None] if [grammar]
   is cyclic. *)
val topological_ordering : grammar -> string list option

(** {2 Programmatic Grammar Construction} *)

val default_token_properties : token_properties

val locate : ?range:Range.range -> 'a -> 'a Located.located

val make_precedence_level : ?file:int -> ?range:Range.range -> int -> precedence_level

val make_production_level : ?file:int -> int -> production_level

val empty : grammar

val add_start_symbol : string -> grammar -> grammar

val add_token :
  ?associativity:associativity ->
  ?precedence:precedence_level ->
  string -> grammar -> grammar

val add_pseudo_token :
  ?precedence:precedence_level ->
  string -> grammar -> grammar

val add_production :
  ?position:Range.range ->
  ?prec:string Located.located ->
  ?level:production_level ->
  string -> string list -> grammar -> grammar

val add_rule_positions : Range.ranges -> string -> grammar -> grammar

val add_on_error_reduce : string -> production_level -> grammar -> grammar
