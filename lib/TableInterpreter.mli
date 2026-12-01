(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU Library General Public License version 2, with a    *)
(*   special exception on linking, as described in the file LICENSE.          *)
(*                                                                            *)
(******************************************************************************)

(**This module provides a thin decoding layer for the generated tables, thus
   providing an API that is suitable for use by [Engine.Make]. *)
module MakeEngineTable
  (T : TableFormat.TABLES)
: EngineTypes.TABLE
    with type state = int
     and type token = T.token
     and type semantic_value = Obj.t
     and type production = int
     and type terminal = int
     and type nonterminal = int

(* The exception [Error] is declared within the generated parser. This is
   preferable to pre-declaring it here, as it ensures that each parser gets
   its own, distinct [Error] exception. This is consistent with the code-based
   back-end. *)

(**This functor builds an LR engine out of the generated tables. Its
   sub-module [ET] is [MakeEngineTable (T)]. The engine has the same
   observable behavior as [Engine.Make (ET)], but is faster, because it
   reads the packed tables directly. *)
module Make
  (T : TableFormat.PACKED_TABLES)
: sig

  module ET : EngineTypes.TABLE
    with type state = int
     and type token = T.token
     and type semantic_value = Obj.t
     and type production = int
     and type terminal = int
     and type nonterminal = int

  include EngineTypes.ENGINE
    with type state = int
     and type token = T.token
     and type semantic_value = Obj.t
     and type production = int
     and type 'a env = (int, Obj.t, T.token) EngineTypes.env

end
