(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

open PlainSyntax
open MiddleAPI

module Make
(F : sig
  val grammar : grammar
end)
(G : GRAMMAR)
= struct

let pure_grammar, map_file =
  PlainToPure.grammar F.grammar

module P =
  MenhirMrk.Precedence.Make
    (struct let grammar = pure_grammar end)
    (struct
      include G
      let associativity t =
        PlainToPure.associativity (G.Terminal.associativity t)
      let prec_decl prod =
        G.Production.prec_decl prod
      let production_level prod =
        PlainToPure.production_level map_file (G.Production.production_level prod)
    end)

include P

end (* Make *)
