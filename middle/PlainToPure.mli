(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

(**Internal helpers converting [PlainSyntax] types into [PureSyntax] types. *)

val associativity : FrontTypes.associativity -> PureSyntax.associativity

val production_level :
  (InputFile.file -> int) ->
  FrontTypes.production_level ->
  PureSyntax.production_level

val grammar : PlainSyntax.grammar -> PureSyntax.grammar * (InputFile.file -> int)
