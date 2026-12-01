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

module Make
(G : sig
  val grammar: grammar
end)
(X : sig
  val topological_numbering: bool
end)
() = struct

open G

let pure_grammar, _ =
  PlainToPure.grammar grammar

module Pure =
  MenhirMrk.GrammarConstruction.Make
    (struct let grammar = pure_grammar end)
    (X)
    ()

include Pure

(* -------------------------------------------------------------------------- *)

(* Nonterminal symbol metadata. *)

module Nonterminal = struct

  include Pure.Nonterminal

  let ocamltype : t -> ocamltype option =
    tabulate @@ fun nt ->
    try
      Some (StringMap.find (print false nt) grammar.types)
    with Not_found ->
      None

  let ocamltype nt =
    assert (not (is_internal_start nt));
    ocamltype nt

  let ocamltype_of_start_symbol nt =
    Option.get (ocamltype nt)

  let attributes : attributes array =
    Array.make n []

  let merge_function : merge_fun option array =
    Array.make n None

  let () =
    grammar.rules |> StringMap.iter @@ fun symbol rule ->
    let nt = lookup symbol in
    attributes.(encode nt) <- rule.attributes;
    merge_function.(encode nt) <- rule.merge

  let attributes nt =
    attributes.(encode nt)

  let merge_function nt =
    merge_function.(encode nt)

  let symbols_without_ocaml_type () =
    foldx (fun nt accu ->
      match ocamltype nt with
      | Some _ ->
          accu
      | None ->
          nt :: accu
    ) []

  let check_every_symbol_has_ocaml_type reason =
    let nts = symbols_without_ocaml_type() in
    if nts <> [] then
      let b = Buffer.create 1024 in
      Printf.bprintf b "\
        the %s requires the type of every nonterminal symbol to be\n\
        known. Please specify the type of every symbol via %%type declarations, or\n\
        enable type inference (look up --infer in the manual).\n\
        Type inference is automatically enabled when Menhir is used via Dune,\n\
        provided the dune-project file says (using menhir 2.0) or later.\n"
        reason
      ;
      Printf.bprintf b "The types of the following nonterminal symbols are unknown:";
      List.iter (fun nt ->
        Printf.bprintf b "\n%s" (print false nt)
      ) nts;
      Report.Just.error [] "%s" (Buffer.contents b)

end (* Nonterminal *)

(* -------------------------------------------------------------------------- *)

(* Terminal symbol metadata. *)

module Terminal = struct

  include Pure.Terminal

  let default = (* applicable to [error] and [#] *)
    {
      tk_precedence    = UndefinedPrecedence;
      tk_associativity = UndefinedAssoc;
      tk_ocamltype     = None;
      tk_is_declared   = true;
      tk_position      = Range.dummy;
      tk_attributes    = [];
      tk_alias         = None;
    }

  let properties =
    init @@ fun t ->
    try
      StringMap.find (print t) grammar.tokens
    with Not_found ->
      assert (special t);
      default

  let ocamltype t =
    properties.(encode t).tk_ocamltype

  let associativity t =
    properties.(encode t).tk_associativity

  let attributes t =
    properties.(encode t).tk_attributes

  let alias t =
    properties.(encode t).tk_alias

  let unquoted_alias t =
    alias t
    |> Option.map MString.unquote

  let tokens_without_an_alias =
    MRef.with_state 0 @@ fun accu ->
    iter_real @@ fun t ->
    if alias t = None then
      incr accu

  let every_token_has_an_alias =
    tokens_without_an_alias = 0

end (* Terminal *)

(* -------------------------------------------------------------------------- *)

(* Production metadata. *)

module Production = struct

  include Pure.Production

  let identifiers : identifier array array =
    Array.make n [||]

  let actions : action option array =
    Array.make n None

  let rhs_attributes : attributes array array =
    Array.make n [||]

  let prec_decl : prec_annotation array =
    Array.make n None

  let production_level : production_level array =
    let dummy = ProductionLevel (InputFile.builtin, 0) in
    Array.make n dummy

  let attributes : attributes array =
    Array.make n []

  let () =
    StringSet.iter (fun nonterminal ->
      let nt = Nonterminal.lookup nonterminal in
      let prod = start_production nt in
      identifiers.(encode prod) <- [| "_1" |]
    ) grammar.start_symbols

  let foreach_rule : (nonterminal -> rule -> 's -> 's) -> 's -> 's =
    fun yield s -> StringMap.fold yield grammar.rules s

  let foreach_rule : (nonterminal -> rule -> 's -> 's) -> 's -> 's =
    if X.topological_numbering then
      let module O = TopologicalOrdering.Make(G) in
      match O.nonterminals with
      | None ->
          foreach_rule
      | Some nts ->
          fun yield s ->
            List.fold_left (fun s nt ->
              let rule = StringMap.find nt grammar.rules in
              yield nt rule s
            ) s nts
    else
      foreach_rule

  let (_ : int) = foreach_rule (fun nonterminal rule k ->
    let expected_nt = Nonterminal.lookup nonterminal in
    MList.accumulate k rule.branches @@ fun k branch ->
    let prod = decode k in
    assert (nt prod = expected_nt);
    let producers = Array.of_list branch.producers in
    assert (length prod = Array.length producers);
    identifiers.(k) <- Array.map prod_id producers;
    actions.(k) <- Some branch.action;
    rhs_attributes.(k) <- Array.map prod_attributes producers;
    production_level.(k) <- branch.production_level;
    prec_decl.(k) <- branch.prec_annotation;
    attributes.(k) <- branch.br_attributes;
    k+1
  ) start

  let[@inline] identifiers prod =
    identifiers.(encode prod)

  let action prod =
    match actions.(encode prod) with
    | Some action ->
        action
    | None ->
        assert (is_start prod);
        assert false

  let[@inline] attributes prod =
    attributes.(encode prod)

  let[@inline] rhs_attributes prod =
    rhs_attributes.(encode prod)

  let[@inline] prec_decl k =
    prec_decl.(encode k)

  let[@inline] production_level k =
    production_level.(encode k)

end (* Production *)

(* -------------------------------------------------------------------------- *)

(* Properties of the grammar. *)

let attributes =
  grammar.gr_attributes

(* -------------------------------------------------------------------------- *)

(* Facilities for reading and printing sentences. *)

module Sentence = struct

  include Pure.Sentence

  open Validate

  let validate_nonterminal_symbol c raw_symbol =
    let (symbol, startpos, endpos) = raw_symbol in
    match Nonterminal.lookup symbol with
    | exception Not_found ->
        Report.signal c [Range.make (startpos, endpos)]
          "\"%s\" is not a known non-terminal symbol." symbol;
        raise Invalid
    | nt ->
        nt

  let validate_start_symbol c raw_symbol =
    let nt = validate_nonterminal_symbol c raw_symbol in
    if Nonterminal.is_user_start nt then
      nt
    else
      let (symbol, startpos, endpos) = raw_symbol in
      Report.signal c [Range.make (startpos, endpos)]
        "\"%s\" is not a start symbol." symbol;
      raise Invalid

  let validate_terminal_symbol c raw_symbol =
    let (symbol, startpos, endpos) = raw_symbol in
    try
      Terminal.lookup symbol
    with Not_found ->
      Report.signal c [Range.make (startpos, endpos)]
        "\"%s\" is not a known terminal symbol." symbol;
      raise Invalid

  let validate_sentence c raw_sentence : sentence =
    let (nto, terminals) = raw_sentence in
    Option.map (validate_start_symbol c) nto,
    List.map (validate_terminal_symbol c) terminals

  let validate_nto c raw_sentence nto =
    match nto with
    | Some nt ->
        nt
    | None ->
        if List.length Nonterminal.user_start_symbols > 1 then
          Report.error c [RawSentence.range raw_sentence]
            "because the grammar has multiple start symbols, each of the\n\
             sentences provided on the standard input channel must be of the\n\
             form: <start symbol>: <token>*"
        else
          List.hd Nonterminal.user_start_symbols

  let validate_sentence c raw_sentence : sentence =
    let sentence = validate_sentence c raw_sentence in
    let nto, terminals = sentence in
    let nt = validate_nto c raw_sentence nto in
    Some nt, terminals

  open Printf

  let print_concrete (_nto, terminals) : string =
    MString.with_buffer 128 @@ fun b ->
    let separator = MString.this_then_that "" " " in
    terminals |> List.iter @@ fun t ->
    bprintf b "%s%s" (separator()) (Option.get (Terminal.unquoted_alias t))

  let print style sentence =
    match style with
    | `Abstract ->
        print_abstract sentence
    | `Concrete ->
        print_concrete sentence

end (* Sentence *)

end (* Make *)
