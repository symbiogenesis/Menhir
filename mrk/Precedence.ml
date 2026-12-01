(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

open Located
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
= struct
open F
open G

(* -------------------------------------------------------------------------- *)

(* A "tick" is a suspended action whose effect (once it is evaluated) is to
   mark a declaration or annotation as useful. *)

type tick =
  unit Lazy.t

let force (tick : tick) =
  Lazy.force tick

let combine (tick1 : tick) (tick2 : tick) : tick =
  lazy (force tick1; force tick2)

(* -------------------------------------------------------------------------- *)

(* This submodule deals with precedence information for tokens, including
   pseudo-tokens. Therefore it is not based on the type [Terminal.t]; it
   uses the type [string] to represent both tokens and pseudo-tokens. *)

module Tok = struct

  let ever_useful : StringSet.t ref =
    ref StringSet.empty

  let use (tok : string) =
    ever_useful := StringSet.add tok !ever_useful

  let level (tok : string) : tick * precedence_level =
    match StringMap.find tok grammar.tokens with
    | properties ->
        lazy (use tok), properties.tk_precedence
    | exception Not_found ->
        assert (tok = "error");
        lazy (), UndefinedPrecedence

  let level' (t : Terminal.t) =
    level (Terminal.print t)

  let diagnostics c =
    grammar.tokens |> StringMap.iter @@ fun tok properties ->
    if not (StringSet.mem tok !ever_useful) then
      match properties.tk_precedence with
      | UndefinedPrecedence ->
          ()
      | PrecedenceLevel fl ->
          Report.warning c [position fl]
            "the precedence level assigned to %s is never useful." tok

end (* Tok *)

(* -------------------------------------------------------------------------- *)

(* This submodule deals with precedence information for productions. *)

module Prod = struct

  let ever_useful : (Range.range, unit) Hashtbl.t =
    Hashtbl.create 16

  let prec_decl prod : tick * prec_annotation =
    let osym = G.prec_decl prod in
    lazy (
      osym |> Option.iter @@ fun sym ->
      let pos = position sym in
      Hashtbl.add ever_useful pos ()
    ),
    osym

  let scan prod : Terminal.t option =
    Array.fold_left (fun accu symbol ->
      match symbol with
      | Symbol.T tok ->
          Some tok
      | Symbol.N _ ->
          accu
    ) None (Production.rhs prod)

  let precedence prod : tick * precedence_level =
    let tick1, prec_decl = prec_decl prod in
    match prec_decl with
    | Some terminal ->
        let tok = value terminal in
        let tick2, level = Tok.level tok in
        combine tick1 tick2, level
    | None ->
        match scan prod with
        | None ->
            tick1, UndefinedPrecedence
        | Some tok ->
            let tick2, level = Tok.level' tok in
            combine tick1 tick2, level

  let diagnostics c =
    Production.iterx @@ fun prod ->
    let osym = G.prec_decl prod in
    osym |> Option.iter @@ fun sym ->
    let pos = position sym in
    if not (Hashtbl.mem ever_useful pos) then begin
      Report.warning c [pos] "this %%prec declaration is never useful.";
      Hashtbl.add ever_useful pos ()
    end

end (* Prod *)

(* -------------------------------------------------------------------------- *)

(* Resolving shift/reduce conflicts. *)

type choice =
  | ChooseShift
  | ChooseReduce
  | ChooseNeither
  | DontKnow

let tick_unless_incomparable tick (o : order) =
  match o with
  | Incomparable ->
      ()
  | Eq | Lt | Gt ->
      force tick

let shift_reduce tok prod : choice =
  let tick1, tokp  = Tok.level' tok
  and tick2, prodp = Prod.precedence prod in
  let o = precedence_order tokp prodp in
  tick_unless_incomparable (combine tick1 tick2) o;
  match o with
  | Incomparable ->
      DontKnow
  | Lt ->
      ChooseReduce
  | Gt ->
      ChooseShift
  | Eq ->
      match G.associativity tok with
      | LeftAssoc  -> ChooseReduce
      | RightAssoc -> ChooseShift
      | NonAssoc   -> ChooseNeither
      | _          -> assert false

(* -------------------------------------------------------------------------- *)

(* Resolving reduce/reduce conflicts. *)

let reduce_reduce prod1 prod2 : Production.t option =
  let p1 = G.production_level prod1
  and p2 = G.production_level prod2 in
  match production_order p1 p2 with
  | Lt ->
      Some prod1
  | Gt ->
      Some prod2
  | Eq ->
      None
  | Incomparable ->
      None

(* -------------------------------------------------------------------------- *)

(* Combine the two [diagnostics] functions. *)

let diagnostics c =
  Tok.diagnostics c;
  Prod.diagnostics c

end (* Make *)
