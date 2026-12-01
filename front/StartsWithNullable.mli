(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

(**This module computes, for each symbol in a grammar, whether parsing this
   symbol can (transitively) start with a nullable symbol followed by at least
   one more symbol in a production. If so, it returns [Some s] where [s] is an
   offending nullable symbol; otherwise, it returns [None]. *)

open PlainSyntax

module Make (G : sig val grammar : grammar end) : sig

  (**[nonterminal nt] returns [Some s] if parsing the nonterminal symbol [nt]
     can transitively start with a nullable symbol [s] followed by at least one
     more symbol in a production, and [None] otherwise. *)
  val nonterminal : nonterminal -> symbol option

  (**[symbol sym] returns [Some s] if parsing the symbol [sym] can
     transitively start with a nullable symbol [s] followed by at least one
     more symbol in a production, and [None] otherwise. For terminal symbols,
     this always returns [None]. *)
  val symbol : symbol -> symbol option

end
