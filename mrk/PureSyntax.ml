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

type associativity =
  | LeftAssoc
  | RightAssoc
  | NonAssoc
  | UndefinedAssoc

type precedence_level =
  | UndefinedPrecedence
  | PrecedenceLevel of (int * int) located

type production_level =
  | ProductionLevel of int * int

type prec_annotation =
  string located option

type on_error_reduce_level =
  production_level

type token_properties = {
  tk_associativity : associativity;
  tk_precedence    : precedence_level;
  tk_is_declared   : bool;
}

type branch = {
  branch_position  : Range.range;
  rhs              : string list;
  prec_annotation  : prec_annotation;
  production_level : production_level;
}

type rule = {
  branches  : branch list;
  positions : Range.ranges;
}

type grammar = {
  start_symbols   : StringSet.t;
  tokens          : token_properties StringMap.t;
  rules           : rule StringMap.t;
  on_error_reduce : on_error_reduce_level StringMap.t;
}

type order =
  | Lt
  | Gt
  | Eq
  | Incomparable

let precedence_order p1 p2 : order =
  match p1, p2 with
  | UndefinedPrecedence, _
  | _, UndefinedPrecedence ->
      Incomparable
  | PrecedenceLevel fl1, PrecedenceLevel fl2 ->
      let file1, level1 = value fl1
      and file2, level2 = value fl2 in
      if file1 <> file2 then
        Incomparable
      else if level1 > level2 then
        Gt
      else if level1 < level2 then
        Lt
      else
        Eq

let production_order p1 p2 : order =
  match p1, p2 with
  | ProductionLevel (file1, level1), ProductionLevel (file2, level2) ->
      if file1 <> file2 then
        Incomparable
      else if level1 > level2 then
        Gt
      else if level1 < level2 then
        Lt
      else
        Eq

let tokens grammar =
  StringMap.fold (fun token properties tokens ->
    if properties.tk_is_declared
    then token :: tokens
    else tokens
  ) grammar.tokens []

let nonterminals grammar =
  StringMap.fold (fun nt _ rules -> nt :: rules) grammar.rules []

let is_terminal grammar symbol =
  StringMap.mem symbol grammar.tokens || symbol = "error"

let is_nonterminal grammar symbol =
  let result = StringMap.mem symbol grammar.rules in
  assert (
    result || is_terminal grammar symbol ||
    (Printf.eprintf "DEBUG: unknown symbol: %s\n%!" symbol; false)
  );
  result

let topological_ordering grammar =
  let module G = struct
    type nonterminal = string
    type terminal = string
    type symbol = string
    type production = branch
    let classify symbol =
      if is_nonterminal grammar symbol then `N symbol else `T symbol
    let rhs branch =
      Array.of_list branch.rhs
    let productions nt =
      (StringMap.find nt grammar.rules).branches
    let ignore _prod = false
  end in
  let module StringKey = struct
    include String
    let hash = Hashtbl.hash
  end in
  let module Nullable =
    GenericAnalysis.Make
      (Fix.Glue.HashTablesAsImperativeMaps(StringKey))
      (Fix.Prop.Boolean)
      (G)
      (struct
        let shortcut _nt = None
        let terminal _ = false
        let disjunction p q = p || q()
        let conjunction _ p q = p && q()
        let epsilon = true
      end)
  in
  let successors nt yield =
    let rule = StringMap.find nt grammar.rules in
    rule.branches |> List.iter @@ fun branch ->
    let rhs = Array.of_list branch.rhs in
    let n = Array.length rhs in
    let nullable_prefix = ref true in
    let i = ref 0 in
    while !nullable_prefix && !i < n do
      let symbol = rhs.(MInt.postincrement i) in
      if is_terminal grammar symbol then
        nullable_prefix := false
      else begin
        if Nullable.production_suffix branch !i then
          yield symbol;
        nullable_prefix := Nullable.symbol symbol
      end
    done
  in
  let module M = Fix.Memoize.ForType(String) in
  let nts = ref [] in
  let visit : string -> unit =
    M.defensive_fix @@ fun visit nt ->
    successors nt visit;
    nts := nt :: !nts
  in
  try
    StringMap.iter (fun nt _rule -> visit nt) grammar.rules;
    Some !nts
  with M.Cycle _ ->
    None

(* Programmatic builders. *)

let default_token_properties = {
  tk_associativity = UndefinedAssoc;
  tk_precedence    = UndefinedPrecedence;
  tk_is_declared   = true;
}

let locate ?(range = Range.dummy) v =
  Located.locate range v

let make_precedence_level ?(file = 0) ?(range = Range.dummy) level =
  PrecedenceLevel (Located.locate range (file, level))

let make_production_level ?(file = 0) level =
  ProductionLevel (file, level)

let empty = {
  start_symbols   = StringSet.empty;
  tokens          = StringMap.empty;
  rules           = StringMap.empty;
  on_error_reduce = StringMap.empty;
}

let add_start_symbol nt grammar =
  { grammar with start_symbols = StringSet.add nt grammar.start_symbols }

let add_token ?(associativity = UndefinedAssoc) ?(precedence = UndefinedPrecedence) tok grammar =
  let props = {
    tk_associativity = associativity;
    tk_precedence    = precedence;
    tk_is_declared   = true;
  } in
  { grammar with tokens = StringMap.add tok props grammar.tokens }

let add_pseudo_token ?(precedence = UndefinedPrecedence) tok grammar =
  let props = {
    tk_associativity = UndefinedAssoc;
    tk_precedence    = precedence;
    tk_is_declared   = false;
  } in
  { grammar with tokens = StringMap.add tok props grammar.tokens }

let next_production_rank grammar =
  StringMap.fold (fun _ rule acc -> acc + List.length rule.branches) grammar.rules 0

let add_production ?(position = Range.dummy) ?prec ?level nt rhs grammar =
  let production_level =
    match level with
    | Some l -> l
    | None -> ProductionLevel (0, next_production_rank grammar)
  in
  let branch = {
    branch_position = position;
    rhs;
    prec_annotation = prec;
    production_level;
  } in
  let rule =
    match StringMap.find nt grammar.rules with
    | rule -> { rule with branches = rule.branches @ [branch] }
    | exception Not_found -> { branches = [branch]; positions = [] }
  in
  { grammar with rules = StringMap.add nt rule grammar.rules }

let add_rule_positions positions nt grammar =
  let rule =
    match StringMap.find nt grammar.rules with
    | rule -> { rule with positions }
    | exception Not_found -> { branches = []; positions }
  in
  { grammar with rules = StringMap.add nt rule grammar.rules }

let add_on_error_reduce nt level grammar =
  { grammar with on_error_reduce = StringMap.add nt level grammar.on_error_reduce }
