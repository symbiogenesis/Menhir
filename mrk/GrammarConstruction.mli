(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

(**This module constructs a rich pure view of a grammar,
   which obeys the signature [GRAMMAR]. *)

open PureSyntax
open MrkAPI

(**The functor [Make] transforms a grammar in [PureSyntax] format
   into a rich internal view. *)
module Make (G : sig
  val grammar: grammar
end)
(X : sig
  (**If [topological_numbering] is [false] then the productions are numbered
     in an arbitrary order. If it is [true] and if the grammar is acyclic then
     they are numbered so as to satisfy the following property: if [A -> alpha]
     receives a smaller number than [B -> beta] then A => B is possible but B => A
     is not. This property is exploited by the GLR parsing algorithm. *)
  val topological_numbering: bool
end)
() : sig
  include GRAMMAR
  val associativity: Terminal.t -> associativity
  val prec_decl: Production.t -> prec_annotation
  val production_level: Production.t -> production_level
end
