(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

(**This module contains the logic that decides how conflicts should be
   resolved. It also offers a mechanism to detect and report precedence
   declarations and %prec annotations that do not help resolve any
   conflicts. This mechanism involves mutable state, which is allocated
   and initialized when [Make] is applied. *)

open Report
open PureSyntax
open MrkAPI

module Make
(F : sig
  val grammar : grammar
end)
(G : sig
  include GRAMMAR
  val associativity: Terminal.t -> associativity
  val prec_decl: Production.t -> prec_annotation
  val production_level: Production.t -> production_level
end)
: sig
open G

  (**A choice indicates how a shift/reduce conflict should be resolved. *)
  type choice =
    | ChooseShift
    | ChooseReduce
    | ChooseNeither
    | DontKnow

  (**[shift_reduce t prod] determines how a shift/reduce conflict between the
     terminal symbol [t] and the production [prod] should be resolved. *)
  val shift_reduce: Terminal.t -> Production.t -> choice

  (**[reduce_reduce prod1 prod2] determines how a reduce/reduce conflict
     between the productions [prod1] and [prod2] should be resolved. *)
  val reduce_reduce:
    Production.t -> Production.t -> Production.t option

  (**[diagnostics c] should be called after the automaton has been
     constructed, that is, after all calls to {!shift_reduce} have taken
     place. It emits warnings on the channel [c] about useless precedence
     declarations for terminal symbols (%left, %right, %nonassoc) and
     productions (%prec). *)
  val diagnostics: channel -> unit

end
