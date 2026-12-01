(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

(**This module defines several signatures that play an important role
   in the middle-end and back-end, extending the pure signatures of
   [MenhirMrk.MrkAPI] with Menhir front-end metadata. *)

open Report
include FrontTypes

(* -------------------------------------------------------------------------- *)

(** {2 Numbered Types} *)

module type NUMBERING =
  MenhirMrk.MrkAPI.NUMBERING

module type NUMBERED =
  MenhirMrk.MrkAPI.NUMBERED

(* -------------------------------------------------------------------------- *)

(**The signature [GRAMMAR] offers a rich view of a grammar, extending
   [MenhirMrk.MrkAPI.GRAMMAR] with Menhir-specific metadata (OCaml types,
   semantic actions, identifiers, attributes, token aliases, precedence
   annotations, and sentence validation). *)
module type GRAMMAR = sig

(* -------------------------------------------------------------------------- *)

(** {2 Nonterminal Symbols} *)

module Nonterminal : sig

  type t
  include NUMBERED with type t := t

  val is_internal_start: t -> bool
  val is_user_start: t -> bool
  val lookup: string -> t
  val print: bool -> t -> string
  val ocamltype: t -> ocamltype option
  val ocamltype_of_start_symbol: t -> ocamltype
  val check_every_symbol_has_ocaml_type: string -> unit
  val positions: t -> ranges
  val attributes: t -> attributes
  val merge_function: t -> merge_fun option
  val iterx: (t -> unit) -> unit
  val foldx: (t -> 'a -> 'a) -> 'a -> 'a
  val mapx: (t -> 'a) -> 'a list
  val user_start_symbols: t list

end

(* -------------------------------------------------------------------------- *)

module NonterminalSet : sig
  include Bitsets.API.SET with type elt = Nonterminal.t
end

module NonterminalMap : sig
  include BaseAPI.MAP with type key = Nonterminal.t
end

(* -------------------------------------------------------------------------- *)

(** {2 Terminal Symbols} *)

module Terminal : sig

  type t
  include NUMBERED with type t := t

  val lookup: string -> t
  val print: t -> string
  val sharp: t
  val error: t
  val special: t -> bool
  val real: t -> bool
  val eof: t option
  val ocamltype: t -> ocamltype option
  val associativity: t -> associativity
  val attributes: t -> attributes
  val alias: t -> string option
  val unquoted_alias: t -> string option
  val every_token_has_an_alias: bool
  val iterx: (t -> unit) -> unit
  val foldx: (t -> 'a -> 'a) -> 'a -> 'a
  val mapx: (t -> 'a) -> 'a list
  val initx: (t -> 'a) -> 'a array
  val iter_real: (t -> unit) -> unit
  val fold_real: (t -> 'a -> 'a) -> 'a -> 'a
  val map_real: (t -> 'a) -> 'a list

end

(* -------------------------------------------------------------------------- *)

(** {2 Sets and Maps of Terminal Symbols} *)

module TerminalSet : sig

  include Bitsets.API.SET with type elt = Terminal.t

  val universe: t
  val of_list: elt list -> t
  val pick: (elt -> bool) -> t -> elt option
  val print: t -> string
  val identify: t -> string

end

module TerminalMap : sig
  include BaseAPI.MAP with type key = Terminal.t
  include BaseAPI.CONVERT
    with type key := key
     and type 'a map := 'a t
     and type set := TerminalSet.t
end

(* -------------------------------------------------------------------------- *)

(** {2 Symbols} *)

module Symbol : sig

  type t =
    | N of Nonterminal.t
    | T of Terminal.t

  val equal: t -> t -> bool
  val compare: t -> t -> int
  val is_terminal: t -> bool
  val is_nonterminal: t -> bool
  val lookup: string -> t
  val print: bool -> t -> string
  val print_array': bool -> t array -> string
  val print_array: bool -> t array -> string
  val print_subarray: bool -> int -> t array -> string
  val print_array_bullet: bool -> int -> t array -> string
  val iter: (t -> unit) -> unit

end

(* -------------------------------------------------------------------------- *)

(** {2 Sets and Maps of Symbols} *)

module SymbolSet : sig
  include Set.S with type elt = Symbol.t
  val print: bool -> t -> string
end

module SymbolMap : sig
  include Map.S with type key = Symbol.t
  val terminals: 'a t -> TerminalSet.t
end

(* -------------------------------------------------------------------------- *)

(** {2 Productions} *)

module Production : sig

  type t
  include NUMBERED with type t := t

  val start: int
  val start_production: Nonterminal.t -> t
  val def: t -> Nonterminal.t * Symbol.t array
  val nt: t -> Nonterminal.t
  val rhs: t -> Symbol.t array
  val length: t -> int
  val identifiers: t -> identifier array
  val action: t -> action
  val positions: t -> ranges
  val attributes: t -> attributes
  val rhs_attributes: t -> attributes array
  val prec_decl: t -> prec_annotation
  val production_level: t -> production_level
  val is_start: t -> bool
  val test_start: t -> Nonterminal.t option
  val get_start: t -> Nonterminal.t
  val error_free: t -> bool
  val print: t -> string
  val describe: bool -> t -> string
  val iterx: (t -> unit) -> unit
  val foldx: (t -> 'a -> 'a) -> 'a -> 'a
  val mapx: (t -> 'a) -> 'a list
  val iternt: Nonterminal.t -> (t -> unit) -> unit
  val foldnt: Nonterminal.t -> (t -> 'a -> 'a) -> 'a -> 'a
  val mapnt:  Nonterminal.t -> (t -> 'a) -> 'a list

end

(* -------------------------------------------------------------------------- *)

(** {2 Maps of Productions} *)

module ProductionMap : sig
  include BaseAPI.MAP with type key = Production.t
  val start: (Production.t -> 'a) -> 'a t
end

(* -------------------------------------------------------------------------- *)

(** {2 Reduction Tables} *)

module Reductions : sig

  type t =
    Production.t list TerminalMap.t

  type reverse =
    TerminalSet.t ProductionMap.t

  val reverse: t -> reverse
  val flip: reverse -> t
  val has_shift_reduce_conflict: _ SymbolMap.t -> t -> bool
  val has_reduce_reduce_conflict: t -> bool
  val has_conflict: _ SymbolMap.t -> t -> bool
  val conflict_symbols: _ SymbolMap.t -> t -> TerminalSet.t
  val has_eos_conflict: _ SymbolMap.t -> t -> bool

end

(* -------------------------------------------------------------------------- *)

(** {2 Items} *)

module Item : sig

  type t
  val equal: t -> t -> bool
  val import: Production.t * int -> t
  val export: t -> Production.t * int
  val marshal: t -> int
  val is_start: t -> bool
  val test_start: t -> Nonterminal.t option
  val get_start: t -> Nonterminal.t
  val print: t -> string

  type kind =
    | Shift of Symbol.t * t
    | Reduce of Production.t

  val classify: t -> kind

  module Set : sig
    include BaseAPI.SET with type elt = t
  end

  module Map : sig
    include BaseAPI.MAP with type key = t
    include BaseAPI.CONVERT
        with type key := key
        and type 'a map := 'a t
        and type set := Set.t
  end

end (* Item *)

(* -------------------------------------------------------------------------- *)

module AbstractState : sig

  type 'lookahead t =
    'lookahead Item.Map.t

  val transitions: 'lookahead t -> 'lookahead t SymbolMap.t
  val reverse_reductions:  'lookahead t -> 'lookahead ProductionMap.t

end

(* -------------------------------------------------------------------------- *)

(** {2 Properties of the Grammar} *)

val attributes: attributes
val grammar_uses_error_token: unit -> bool

(* -------------------------------------------------------------------------- *)

(** {2 Concrete Syntax Trees} *)

module CST : sig

  type cst =
    | CstTerminal of Terminal.t
    | CstNonTerminal of Production.t * cst array
    | CstError
    | CstDisj of Nonterminal.t * cst list

  val disj: Nonterminal.t -> cst -> cst -> cst
  val show: out_channel -> cst -> unit

end

(* -------------------------------------------------------------------------- *)

(** {2 Analyses of the Grammar} *)

module Analysis : sig

  val nonempty: Nonterminal.t -> bool
  val nullable: Nonterminal.t -> bool
  val nullable_symbol: Symbol.t -> bool
  val first: Nonterminal.t -> TerminalSet.t
  val first_symbol: Symbol.t -> TerminalSet.t
  val nullable_first: Production.t -> int -> bool * TerminalSet.t
  val explain_first: Terminal.t -> Production.t -> int -> string
  val follow: Nonterminal.t -> TerminalSet.t
  val tfollow: Terminal.t -> TerminalSet.t
  val sfollow: Nonterminal.t -> SymbolSet.t
  val minimal: Nonterminal.t -> int
  val minimal': Nonterminal.t -> Terminal.t CompletedNatWitness.t
  val minimal_prod: Production.t -> int -> int
  val maximal: Nonterminal.t -> int
  val maximal_prod: Production.t -> int -> int

end

(* -------------------------------------------------------------------------- *)

(** {2 [%on_error_reduce] declarations} *)

module OnErrorReduce : sig

  val reduce: Production.t -> bool
  val iter: (Nonterminal.t -> unit) -> unit
  val preferable: Production.t -> Production.t -> bool

end

(* -------------------------------------------------------------------------- *)

(** {2 Sentences} *)

module Sentence : sig

  type sentence =
    Nonterminal.t option * Terminal.t list

  open RawSentence
  open Validate

  val validate_sentence: (raw_sentence, sentence) validator
  val start: sentence -> Nonterminal.t
  val print_abstract: sentence -> string
  val print: [`Abstract | `Concrete] -> sentence -> string

end

(* -------------------------------------------------------------------------- *)

(* Information, errors and warnings. *)

val info: channel -> unit
val check_start_symbol: channel -> unit
val warn_empty_symbol: channel -> unit
val dump_nullable: channel -> unit
val dump_first: channel -> unit
val dump_minimal: channel -> unit
val dump_maximal: channel -> unit
val dump_follow: channel -> unit
val dump_tfollow: channel -> unit
val dump_sfollow: channel -> unit

(* -------------------------------------------------------------------------- *)

end (* GRAMMAR *)

(* -------------------------------------------------------------------------- *)
(* -------------------------------------------------------------------------- *)

module type LR0 = sig
  module G : GRAMMAR
  include MenhirMrk.MrkAPI.LR0 with module G := G
end

module type MINIMAL_LR1_AUTOMATON = sig
  module Lr0 : LR0
  include MenhirMrk.MrkAPI.MINIMAL_LR1_AUTOMATON with module Lr0 := Lr0
end

module type LR1_AUTOMATON = sig
  module Lr0 : LR0
  include MenhirMrk.MrkAPI.LR1_AUTOMATON with module Lr0 := Lr0
end

module type LR1 = sig
  module Lr0 : LR0
  include MenhirMrk.MrkAPI.LR1 with module Lr0 := Lr0
end

module type SHAPE = sig
  module G : GRAMMAR
  include MenhirMrk.MrkAPI.SHAPE with module G := G
end

module type KINDERGARTEN =
  MenhirMrk.MrkAPI.KINDERGARTEN

(* -------------------------------------------------------------------------- *)
(* -------------------------------------------------------------------------- *)

module type CONSTRUCTION_MODE_SETTINGS =
  MenhirMrk.MrkAPI.CONSTRUCTION_MODE_SETTINGS

module type NOPREFIX_SETTINGS = sig
  val noprefix: bool
end

module type REPRESENT_SETTINGS = sig
  val represent_states: bool
  val represent_positions: bool
  val represent_values: bool
end

module type STRATEGY_SETTINGS = sig
  val strategy: [`Legacy | `Simplified]
end

module type TRACE_SETTINGS = sig
  val trace: bool
end
