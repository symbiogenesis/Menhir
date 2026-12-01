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
open PlainSyntaxAccessors

module Make (G : sig val grammar : grammar end) = struct
  open G

  module N =
    Nullable.Make(G)

  module P =
    Fix.Prop.Option(struct type t = symbol end)

  module String = struct
    include String
    let hash = Hashtbl.hash
  end

  module F =
    Fix.Make
      (Fix.Glue.HashTablesAsImperativeMaps(String))
      (P)

  let symbol_rec get sym : symbol option =
    if is_nonterminal grammar sym then
      get sym
    else
      None

  let branch_prop get branch : symbol option =
    match branch.producers with
    | [] ->
        None
    | [ p ] ->
        symbol_rec get p.prod_symbol
    | p :: _ :: _ ->
        let sym = p.prod_symbol in
        if N.symbol sym then
          Some sym
        else
          symbol_rec get sym

  let rec branches_prop get branches : symbol option =
    match branches with
    | [] ->
        None
    | branch :: branches ->
        match branch_prop get branch with
        | Some _ as result ->
            result
        | None ->
            branches_prop get branches

  let nonterminal_eq nt get : symbol option =
    let rule = StringMap.find nt grammar.rules in
    branches_prop get rule.branches

  let nonterminal : nonterminal -> symbol option =
    F.lfp nonterminal_eq

  let symbol sym : symbol option =
    if is_nonterminal grammar sym then
      nonterminal sym
    else
      None

end
