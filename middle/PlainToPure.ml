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
open PlainSyntax

let make_file_mapper () : InputFile.file -> int =
  let module FileMap = Map.Make(struct
    type t = InputFile.file
    let compare = InputFile.compare
  end) in
  let next = ref 0 in
  let map = ref FileMap.empty in
  fun file ->
    if InputFile.equal file InputFile.builtin then -1
    else
      match FileMap.find_opt file !map with
      | Some id -> id
      | None ->
          let id = !next in
          incr next;
          map := FileMap.add file id !map;
          id

let associativity = function
  | LeftAssoc      -> PureSyntax.LeftAssoc
  | RightAssoc     -> PureSyntax.RightAssoc
  | NonAssoc       -> PureSyntax.NonAssoc
  | UndefinedAssoc -> PureSyntax.UndefinedAssoc

let precedence_level map_file = function
  | UndefinedPrecedence ->
      PureSyntax.UndefinedPrecedence
  | PrecedenceLevel fl ->
      let file, level = value fl in
      PureSyntax.PrecedenceLevel (locate (position fl) (map_file file, level))

let production_level map_file (ProductionLevel (file, level)) =
  PureSyntax.ProductionLevel (map_file file, level)

let token_properties map_file (props : properties) : PureSyntax.token_properties = {
  tk_associativity = associativity props.tk_associativity;
  tk_precedence    = precedence_level map_file props.tk_precedence;
  tk_is_declared   = props.tk_is_declared;
}

let branch map_file (br : branch) : PureSyntax.branch = {
  branch_position  = br.branch_position;
  rhs              = List.map (fun p -> p.prod_symbol) br.producers;
  prec_annotation  = br.prec_annotation;
  production_level = production_level map_file br.production_level;
}

let rule map_file (r : rule) : PureSyntax.rule = {
  branches  = List.map (branch map_file) r.branches;
  positions = r.positions;
}

let grammar (g : grammar) =
  let map_file = make_file_mapper () in
  let pure : PureSyntax.grammar = {
    start_symbols   = g.start_symbols;
    tokens          = StringMap.map (token_properties map_file) g.tokens;
    rules           = StringMap.map (rule map_file) g.rules;
    on_error_reduce = StringMap.map (production_level map_file) g.on_error_reduce;
  } in
  pure, map_file
