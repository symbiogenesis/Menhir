(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

let provided = MList.provided
open ILConstruction
open Grammar
open IL
open Channels
open Printf
open NonterminalType
open PlainSyntax

module TokenType =
  TokenType.Make(Settings)
open TokenType

module Basics =
  Interface.Basics(Settings)
open Basics

module Interface =
  Interface.Make(Settings)
open Interface

module Conventions =
  Conventions.Make(Grammar)(Settings)
open Conventions

let runtimelib =
  "MenhirLib"

module TableGeneration = TableGeneration.Make(struct
  let runtimelib = runtimelib
  let info = getC 1
end)
open TableGeneration

module Run () = struct

let start_time =
  Time.start()

(* -------------------------------------------------------------------------- *)

(* [fold_entry] enumerates the start states of the LR(1) automaton.
   The user function [f] is applied to the start production [prod],
   the start state [state], the (user) start nonterminal symbol [nt],
   and the OCaml type of this symbol [ty]. *)

let fold_entry f accu =
  ProductionMap.fold (fun prod state accu ->
    let nt = Production.get_start prod in
    let ty = Nonterminal.ocamltype_of_start_symbol nt in
    f prod state nt ty accu
  ) Lr1.entry accu

(* -------------------------------------------------------------------------- *)

(* Conventional names for modules, exceptions, record fields, functions. *)

let make_engine =
  runtimelib ^ ".TableInterpreter.Make"

let make_symbol =
  runtimelib ^ ".InspectionTableInterpreter.Symbols"

let make_inspection =
  runtimelib ^ ".InspectionTableInterpreter.Make"

let engineTypes =
  runtimelib ^ ".EngineTypes"

let field x =
  engineTypes ^ "." ^ x

let fstate =
  field "state"

let fsemv =
  field "semv"

let fstartp =
  field "startp"

let fendp =
  field "endp"

let fnext =
  field "next"


let entry =
  interpreter_submodule_name ^ ".entry"

let start =
  interpreter_submodule_name ^ ".start"

let staticVersion =
  runtimelib ^ ".StaticVersion"

(* The following are names of internal sub-modules. *)

let tables =
  "Tables"

let symbols =
  "Symbols"

let et =
  "ET"

let ti =
  "TI"

(* -------------------------------------------------------------------------- *)

(* Code generation for semantic actions. *)

(* Each non-start production's user semantic action body is factored into a
   single helper [_menhir_action_<prod>] taking only the RHS semantic-value
   and position variables actually used by the action, so user code is never
   duplicated between [stack_action] and [flat_action]. *)

let action_fun_name prod =
  sprintf "_menhir_action_%d" (Production.encode prod)

type posvar_source =
  | PosBeforeEnd
  | PosStart of int
  | PosEnd of int

(* Compute the needed semantic-value parameters [(id, ty, rhs_index)] and
   needed position parameters [(var, source)] for a non-start production. *)
let production_action_vars prod =
  let _nt, rhs = Production.def prod
  and ids = Production.identifiers prod
  and length = Production.length prod
  and action = Production.action prod in
  let semvars = Action.semvars action
  and posvars = Action.posvars action in
  let needed_semvars =
    let acc = ref [] in
    for i = 0 to length - 1 do
      if StringSet.mem ids.(i) semvars then
        acc := (ids.(i), semvtype1 rhs.(i), i) :: !acc
    done;
    List.rev !acc
  in
  let needed_posvars =
    let acc = ref [] in
    if Action.has_beforeend action then
      acc := (beforeendp, PosBeforeEnd) :: !acc;
    for i = 0 to length - 1 do
      let spv = startpos ids i in
      if StringSet.mem spv posvars then
        acc := (spv, PosStart i) :: !acc;
      let epv = endpos ids i in
      if StringSet.mem epv posvars then
        acc := (epv, PosEnd i) :: !acc
    done;
    List.rev !acc
  in
  needed_semvars, needed_posvars

let action_def prod =
  assert (not (Production.is_start prod));
  let nt, _rhs = Production.def prod
  and action = Production.action prod in
  let needed_semvars, needed_posvars = production_action_vars prod in
  let params =
    match needed_semvars, needed_posvars with
    | [], [] ->
        [ PUnit ]
    | _ ->
        List.map (fun (v, _, _) -> PVar v) needed_semvars @
        List.map (fun (v, _) -> PVar v) needed_posvars
  in
  let casts =
    List.map (fun (v, ty, _) -> bcast v ty) needed_semvars
  in
  let act =
    annotate (semvtype nt) @@
    Action.expr action
  in
  def (action_fun_name prod) @@
  efun params @@
  ecomment (Production.print prod) @@
  blet (
    casts @
    [ PVar semv, act ]
  ) @@
  ERepr (EVar semv)

(* [reducecellparams] constructs a pattern that describes the contents
   of a stack cell. If this is the bottom cell, the variable [state]
   is bound to the state found in the cell. Only semantic-value and
   position fields needed by the action or output cell are bound. *)

let reducecellparams prod semvars posvars length i _symbol (next : pattern) : pattern =

  let ids = Production.identifiers prod in
  let spv = startpos ids i
  and epv = endpos ids i in

  PRecord [
    fstate, (if i = 0 then PVar state else PWildcard);
    fsemv, (if StringSet.mem ids.(i) semvars then PVar ids.(i) else PWildcard);
    fstartp, (if (length > 0 && i = 0) || StringSet.mem spv posvars then PVar spv else PWildcard);
    fendp, (if (length > 0 && i = length - 1) || StringSet.mem epv posvars then PVar epv else PWildcard);
    fnext, next;
  ]

(* 2015/11/04. The start and end positions of an epsilon production are obtained
   by taking the end position stored in the top stack cell (whatever it is). *)

let endpos_of_top_stack_cell =
  ERecordAccess(EVar stack, fendp)

(* This is the body of the [stack_action] function associated with production
   [prod]. It assumes that the variables [stack] and [state] are bound. *)

let reducebody prod =

  assert (not (Production.is_start prod));
  let _nt, rhs = Production.def prod
  and ids = Production.identifiers prod
  and length = Production.length prod
  and action = Production.action prod in
  let semvars = Action.semvars action
  and posvars = Action.posvars action in
  let needed_semvars, needed_posvars = production_action_vars prod in

  let (_ : int), pat =
    Array.fold_left (fun (i, pat) symbol ->
      i + 1,
      reducecellparams prod semvars posvars length i symbol pat
    ) (0, PVar stack) rhs
  in

  let has_beforeend = Action.has_beforeend action in

  let posbindings =
    (if has_beforeend then
       [ PVar beforeendp, endpos_of_top_stack_cell ]
     else
       []) @
    ( PVar startp,
      if length > 0 then
        EVar (startpos ids 0)
      else if has_beforeend then
        EVar beforeendp
      else
        endpos_of_top_stack_cell
    ) ::
    ( PVar endp,
      if length > 0 then
        EVar (endpos ids (length - 1))
      else
        EVar startp
    ) :: []
  in

  let args =
    match needed_semvars, needed_posvars with
    | [], [] ->
        [ EUnit ]
    | _ ->
        List.map (fun (v, _, _) -> EVar v) needed_semvars @
        List.map (fun (v, _) -> EVar v) needed_posvars
  in

  blet (
    (pat, EVar stack) ::
    posbindings @
    [ PVar semv, eapp (EVar (action_fun_name prod)) args ]
  ) @@

  (* Return a new stack, onto which we have pushed a new stack cell. *)
  ERecord [                             (* the new stack cell *)
    fstate, EVar state;                 (* the current state after popping; it will be updated by [goto] *)
    fsemv, EVar semv;                   (* the newly computed semantic value *)
    fstartp, EVar startp;               (* the newly computed start and end positions *)
    fendp, EVar endp;
    fnext, EVar stack;                  (* this is the stack after popping *)
  ]

(* This is the semantic action associated with production [prod]. It takes
   two parameters, namely the stack and the current state, which are the
   only two components of the engine's environment that it needs. (See the
   field [stack_action] in [TableFormat.PACKED_TABLES].) Thus, the engine
   does not have to allocate an environment in order to call it. *)

(* In fact, the current state is needed only if this is an epsilon
   production. Otherwise, the variable [state] is bound again by the
   pattern produced by [reducecellparams] above. *)

let stack_action prod =
  EFun ([ PVar stack; PVar state ], reducebody prod)

(* This is the flat-array semantic action associated with production [prod].
   Slot 0 of [endps] holds the bottom/initial end position and [sp >= 1] is
   the next free slot, so RHS symbol [i] ([0 <= i < len]) lives at index
   [sp - len + i], and [$endpos($0)] lives at [endps.(sp - len - 1)]. *)

let flat_semvs = "_menhir_semvs"
let flat_startps = "_menhir_startps"
let flat_endps = "_menhir_endps"
let flat_sp = "_menhir_sp"

let flat_array_get arr offset =
  EApp (
    EVar "Stdlib.Array.unsafe_get",
    [ EVar arr; EApp (EVar "(-)", [ EVar flat_sp; EIntConst offset ]) ]
  )

let flat_action_entry prod =
  assert (not (Production.is_start prod));
  let length = Production.length prod in
  let needed_semvars, needed_posvars = production_action_vars prod in
  let args =
    match needed_semvars, needed_posvars with
    | [], [] ->
        [ EUnit ]
    | _ ->
        List.map (fun (_, _, i) ->
          flat_array_get flat_semvs (length - i)
        ) needed_semvars @
        List.map (fun (_, src) ->
          match src with
          | PosBeforeEnd ->
              flat_array_get flat_endps (length + 1)
          | PosStart i ->
              flat_array_get flat_startps (length - i)
          | PosEnd i ->
              flat_array_get flat_endps (length - i)
        ) needed_posvars
  in
  EFun (
    [ PVar flat_semvs; PVar flat_startps; PVar flat_endps; PVar flat_sp ],
    eapp (EVar (action_fun_name prod)) args
  )

(* Export the number of start productions. *)

let start_def =
  def "start" @@
  EIntConst Production.start

(* -------------------------------------------------------------------------- *)

(* Table encodings. *)

(* Encodings of entries in the default reduction table. *)

let encode_DefRed prod =            (* 1 + prod *)
  1 + Production.encode prod

let encode_NoDefRed =               (* 0 *)
  0

(* Encodings of entries in the action table. *)

let encode_Reduce prod =            (* prod | 01 *)
  (Production.encode prod lsl 2) lor 1

let encode_ShiftDiscard s =         (*    s | 10 *)
  ((Lr1.encode s) lsl 2) lor 0b10

let encode_ShiftNoDiscard s =       (*    s | 11 *)
  ((Lr1.encode s) lsl 2) lor 0b11

(* In the encoding of a shift transition, if the target state has a default
   reduction on [#], we use [ShiftNoDiscard], otherwise [ShiftDiscard]. *)
let encode_Shift s =
  if Lr1.has_default_reduction_on_sharp s then
    encode_ShiftNoDiscard s
  else
    encode_ShiftDiscard s

(* Encodings of entries in the goto table. *)

let encode_Goto node =              (* 1 + node *)
  1 + Lr1.encode node

(* Encodings of terminal and nonterminal symbols in the production table. *)

let encode_no_symbol =
  0                                          (* 0 | 0 *)

let encode_terminal tok =
  (Terminal.encode tok + 1) lsl 1          (*  t + 1 | 0 *)

let encode_nonterminal nt =
  ((Nonterminal.encode nt) lsl 1) lor 1        (* nt | 1 *)

let encode_symbol = function
  | Symbol.T tok ->
      encode_terminal tok
  | Symbol.N nt ->
      encode_nonterminal nt

let encode_symbol_option = function
  | None ->
      encode_no_symbol
  | Some symbol ->
      encode_symbol symbol

(* Encoding a Boolean as an integer value. *)

let encode_bool b =
  if b then 1 else 0

(* -------------------------------------------------------------------------- *)

(* Table generation. *)

(* The action table and the error bitmap both omit the [#] column. *)

let action_width =
  assert (Terminal.encode Terminal.sharp = Terminal.n - 1);
  Terminal.n - 1

(* The folds below build descending rows. Merge them in that order and
   accumulate the result in ascending order. The reduction fold omits any
   column already present in the shift row. *)

let rec merge_action_rows shifts reductions row =
  match shifts, reductions with
  | [], rest | rest, [] ->
      List.rev_append rest row
  | ((t, _) as shift) :: remaining_shifts,
    ((u, _) as reduction) :: remaining_reductions ->
      if t > u then
        merge_action_rows remaining_shifts reductions (shift :: row)
      else
        merge_action_rows shifts remaining_reductions (reduction :: row)

let action_row node =
  if Lr1.has_default_reduction node then
    [] (* this row is never looked up *)
  else
    let transitions = Lr1.transitions node in
    let shifts =
      SymbolMap.fold (fun symbol target row ->
        match symbol with
        | Symbol.T t when not (Terminal.equal t Terminal.sharp) ->
            (Terminal.encode t, encode_Shift target) :: row
        | _ ->
            row
      ) transitions []
    in
    let reductions =
      TerminalMap.fold (fun t prods row ->
        if Terminal.equal t Terminal.sharp || SymbolMap.mem (Symbol.T t) transitions then
          row (* a shift takes precedence over a reduction *)
        else
          (Terminal.encode t, encode_Reduce (MList.single prods)) :: row
      ) (Lr1.reductions node) []
    in
    merge_action_rows shifts reductions []

(* The goto table. *)

let goto_row node =
  SymbolMap.fold (fun symbol target row ->
    match symbol with
    | Symbol.N nt ->
        (Nonterminal.encode nt, encode_Goto target) :: row
    | Symbol.T _ ->
        row
  ) (Lr1.transitions node) []
  |> List.rev

(* The default reductions table. *)

let default_reduction node =
  match Lr1.test_default_reduction node with
  | Some (prod, _) ->
      encode_DefRed prod
  | None ->
      encode_NoDefRed

(* Generate the table definitions. *)

(* The tables that the LR engine consults are exposed: that is, in addition
   to an accessor function, the packed array itself is published. This
   yields a module that has signature [TableFormat.PACKED_TABLES]. *)

let expose =
  true

let action, marshal_error =
  let rows = Lr1.init action_row in
  let action =
    marshal_2D_sparse_rows ~expose "action" "action" ~width:action_width rows in
  let marshal_error =
    prepare_2D_bitmap ~expose "error" "error" ~width:action_width rows in
  action, marshal_error

let goto =
  marshal_2D_sparse_rows ~expose "goto" "goto" ~width:Nonterminal.n
    (Lr1.init goto_row)

let error =
  marshal_error ()

let default_reduction =
  marshal_1D_array ~expose "default reduction" "default_reduction" @@
  Lr1.init @@ fun node ->
  default_reduction node

let lhs =
  marshal_1D_array ~expose "left-hand side" "lhs" @@
  Production.init @@ fun prod ->
  Nonterminal.encode (Production.nt prod)

let action_defs =
  Production.mapx action_def

let stack_action =
  def "stack_action" @@
  (* Non-start productions only. *)
  EArray (Production.mapx stack_action)

let flat_action_type =
  TypApp ("array", [
    marrow [
      TypApp ("array", [ tobj ]);
      TypApp ("array", [ tposition ]);
      TypApp ("array", [ tposition ]);
      tint;
    ] tobj
  ])

let flat_action =
  def "flat_action" @@
  (* Non-start productions only. *)
  annotate flat_action_type @@
  EArray (Production.mapx flat_action_entry)

let marshal_packed_tuple name a =
  let bits, text = MenhirLib.PackedIntArray.pack a in
  def name (ETuple [ EIntConst bits; EStringConst text ])

let packed_length =
  marshal_packed_tuple "packed_length" @@
  Production.init Production.length

let packed_token_has_value =
  marshal_packed_tuple "packed_token_has_value" @@
  Terminal.initx @@ fun tok ->
  encode_bool (Terminal.ocamltype tok <> None)

let needs_positions =
  let b =
    Production.foldx (fun prod accu ->
      accu || not (StringSet.is_empty (Action.posvars (Production.action prod)))
    ) false
  in
  def "needs_positions" (EData ((if b then "true" else "false"), []))

(* The table [semantic_action], which the signature [TableFormat.TABLES]
   requires, and where every action expects an environment, is derived from
   the table [stack_action]. *)

let semantic_action =
  def "semantic_action" @@
  EApp (
    EVar (runtimelib ^ ".TableInterpreter.semantic_action_of_stack_action"),
    [ EVar "stack_action" ]
  )

(* -------------------------------------------------------------------------- *)

(* When [--trace] is enabled, we need tables that map terminals and
   productions to strings. *)

let stringwrap f x =
  EStringConst (f x)

let reduce_or_accept prod =
  match Production.test_start prod with
  | Some _ ->
      "Accepting"
  | None ->
      "Reducing production " ^ (Production.print prod)

let trace =
  define_and_measure "trace" @@
  if Settings.trace then
    EData ("Some", [
      ETuple [
        EArray (Terminal.map (stringwrap Terminal.print));
        EArray (Production.map (stringwrap reduce_or_accept));
      ]
    ])
  else
    EData ("None", [])

(* -------------------------------------------------------------------------- *)

(* Generate the two functions that map a token to its integer code and to
   its semantic value, respectively. *)

let token2terminal =
  destruct_token_def
    "token2terminal"
    tint
    false
    (fun tok -> EIntConst (Terminal.encode tok))

let token2value =
  destruct_token_def
    "token2value"
    tobj
    true
    (fun tok ->
      ERepr (
        match Terminal.ocamltype tok with
        | None ->
            EUnit
        | Some typ ->
            (* 2025/09/12: a type annotation is required for safety when the
               user uses an external [token] type (via --external-tokens).
               We might have two inconsistent views of the type of the
               semantic value: one in our .mly file, and one in the external
               definition of the [token] type. See MR 38. *)
            EAnnot (EVar semv, type2scheme (TypTextual typ))
      )
    )

(* -------------------------------------------------------------------------- *)

(* The client APIs invoke the interpreter with an appropriate start state. The
   monolithic API uses the function [entry], which performs the entire parsing
   process, while the incremental API relies on the function [start], which
   returns just an initial checkpoint. Both functions are defined in
   [lib/Engine.ml]. *)

(* The function [entry] takes a [strategy] parameter, whose value is fixed at
   compile time, based on [Settings.strategy]. For users of the incremental
   API, the value of [Settings.strategy] is irrelevant; the functions [resume]
   and [loop] offered by the incremental API take a [strategy] parameter at
   runtime. *)

let strategy =
  match Settings.strategy with
  | `Legacy ->
      EData ("`Legacy", [])
  | `Simplified ->
      EData ("`Simplified", [])

(* An entry point to the monolithic API. *)

let monolithic_entry_point state nt t =
  def (Nonterminal.print true nt) @@
  let lexer = "lexer"
  and lexbuf = "lexbuf" in
  efun [ PVar lexer; PVar lexbuf ] @@
  annotate (TypTextual t) @@
  emagic @@
  eapp (EVar entry) [
    strategy;
    EIntConst (Lr1.encode state);
    EVar lexer;
    EVar lexbuf
  ]

(* The whole monolithic API. *)

let monolithic_api : IL.valdef list =
  fold_entry (fun _prod state nt t api ->
    monolithic_entry_point state nt t ::
    api
  ) []

(* An entry point to the incremental API. *)

let incremental_entry_point state nt t =
  let initial = "initial_position" in
  def (Nonterminal.print true nt) @@
  (* In principle the eta-expansion [fun initpos -> start s initpos] should
     not be necessary, since [start] is a pure function. However, if [--trace]
     is enabled, [start] logs messages to [stderr]. *)
  efun [ PVar initial ] @@
  annotate (tcheckpoint (TypTextual t)) @@
  emagic @@
  eapp (EVar start) [
    EIntConst (Lr1.encode state);
    EVar initial;
  ]

(* The whole incremental API. *)

let incremental_api : IL.valdef list =
  fold_entry (fun _prod state nt t api ->
    incremental_entry_point state nt t ::
    api
  ) []

(* -------------------------------------------------------------------------- *)

(* Constructing representations of symbols. *)

(* [eterminal t] is a value of type ['a terminal] (for some ['a]) that
   encodes the terminal symbol [t]. It is just a data constructor of
   the terminal GADT. *)

let eterminal (t : Terminal.t) : expr =
  EData (tokengadtdata (Terminal.print t), [])

(* [enonterminal nt] is a value of type ['a nonterminal] (for some
   ['a]) that encodes the nonterminal symbol [nt]. It is just a data
   constructor of the nonterminal GADT. *)

let enonterminal (nt : Nonterminal.t) : expr =
  EData (tnonterminalgadtdata (Nonterminal.print false nt), [])

(* [esymbol symbol] is a value of type ['a symbol] (for some ['a])
   that encodes the symbol [symbol]. It is built by applying the
   injection [T] or [N] to the terminal or nonterminal encoding. *)

let dataT =
  "T"

let dataN =
  "N"

let esymbol (symbol : Symbol.t) : expr =
  match symbol with
  | Symbol.T t ->
      EData (dataT, [ eterminal t ])
  | Symbol.N nt ->
      EData (dataN, [ enonterminal nt ])

(* [xsymbol symbol] is a value of type [xsymbol] that encodes the
   symbol [symbol]. It is built by applying the injection [X] (an
   existential quantifier) to [esymbol symbol]. *)

let dataX =
  "X"

let xsymbol (symbol : Symbol.t) : expr =
  EData (dataX, [ esymbol symbol ])

(* -------------------------------------------------------------------------- *)

(* Produce a function that maps a terminal symbol (represented as an integer
   code) to its representation as an [xsymbol]. Include [error] but not [#],
   i.e., include all of the symbols which can appear in a production. *)

(* Note that, instead of generating a function, we could (a) use an array
   or (b) use an unsafe conversion of an integer to a data constructor,
   then wrap it using [X] and [T/N]. Approach (b) is unsafe and causes
   memory allocation (due to the wrapping) at each call. *)

let terminal () =
  assert Settings.inspection;
  let t = "t" in
  def "terminal" @@
  EFun ([ PVar t ],
    EMatch (EVar t,
      Terminal.mapx (fun tok ->
        branch
          (pint (Terminal.encode tok))
          (xsymbol (Symbol.T tok))
      ) @ [
        branch
          PWildcard
          (EComment ("This terminal symbol does not exist.",
                     eassertfalse))
      ]
    )
  )

(* -------------------------------------------------------------------------- *)

(* Produce a function that maps a (non-start) nonterminal symbol (represented
   as an integer code) to its representation as an [xsymbol]. *)

let nonterminal () =
  assert Settings.inspection;
  let nt = "nt" in
  def "nonterminal" @@
  EFun ([ PVar nt ],
    EMatch (EVar nt,
      Nonterminal.foldx (fun nt branches ->
        branch
          (pint (Nonterminal.encode nt))
          (xsymbol (Symbol.N nt))
        :: branches
      ) [
        branch
          PWildcard
          (EComment ("This nonterminal symbol does not exist.",
                     eassertfalse))
      ]
    )
  )

(* -------------------------------------------------------------------------- *)

(* Produce a mapping of every LR(0) state to its incoming symbol (encoded as
   an integer value). (Note that the initial states do not have one.) *)

let lr0_incoming () =
  assert Settings.inspection;
  marshal_1D_array "incoming symbol" "lr0_incoming" @@
  Lr0.init @@ fun node ->
  encode_symbol_option (Lr0.incoming_symbol node)

(* -------------------------------------------------------------------------- *)

(* A table that maps a production (i.e., an integer index) to the production's
   right-hand side. In principle, we use this table for ordinary productions
   only, as opposed to the start productions, whose existence is not exposed
   to the user. However, it is simpler (and not really costly) to include all
   productions in this table. *)

let rhs () =
  assert Settings.inspection;
  marshal_irregular_2D_array "right-hand side" "rhs" @@
  Production.init @@ fun prod ->
  Array.map encode_symbol (Production.rhs prod)

(* -------------------------------------------------------------------------- *)

(* A table that maps an LR(1) state to its LR(0) core. *)

let lr0_core () =
  assert Settings.inspection;
  marshal_1D_array "LR(0) core" "lr0_core" @@
  Lr1.init @@ fun node ->
  Lr0.encode (Lr0.ALR1.core (Lr1.state node))

(* A table that maps an LR(0) state to a set of LR(0) items. *)

let lr0_items () =
  assert Settings.inspection;
  marshal_irregular_2D_array "LR(0) items" "lr0_items" @@
  Lr0.init @@ fun node ->
  Array.map Item.marshal (Array.of_list (Item.Set.elements (Lr0.items node)))

(* -------------------------------------------------------------------------- *)

(* A table that tells which nonterminal symbols are nullable.
   (For simplicity, this table includes the start symbols.) *)

let nullable () =
  assert Settings.inspection;
  marshal_1D_array "nullable" "nullable" @@
  Nonterminal.init @@ fun nt ->
  encode_bool (Analysis.nullable nt)

(* -------------------------------------------------------------------------- *)

(* A two-dimensional bitmap, indexed first by nonterminal symbols, then by
   terminal symbols, encodes the FIRST sets. *)

let first () =
  assert Settings.inspection;
  marshal_2D_matrix "first" "first" @@
  Nonterminal.init @@ fun nt ->
  Terminal.initx @@ fun t ->
  encode_bool (TerminalSet.mem t (Analysis.first nt))

(* -------------------------------------------------------------------------- *)

(* A reference to [MenhirLib.StaticVersion.require_XXXXXXXX], where [XXXXXXXX]
   is our 8-digit version number. This ensures that the generated code can be
   linked only with an appropriate version of MenhirLib. This is important
   because we use unsafe casts, and a version mismatch could cause a crash. *)

let versiondef =
  pdef PUnit @@
  EVar (staticVersion ^ ".require_" ^ Version.version)

(* -------------------------------------------------------------------------- *)

(* Let's put everything together. *)

let grammar =
  Front.grammar

(* -------------------------------------------------------------------------- *)

(* Generated code for the inspection API. *)

let inspection_API () =

  (* Check that the type of every nonterminal symbol is known. *)

  Nonterminal.check_every_symbol_has_ocaml_type "inspection API";

  (* Define the internal sub-module [symbols], which contains type
     definitions. Then, include this sub-module. This sub-module is used
     again below, as part of the application of the functor
     [TableInterpreter.MakeInspection]. *)

  SIModuleDef (symbols, MStruct (
    interface_to_structure (
      tokengadtdef grammar @
      nonterminalgadtdef grammar
    )
  )) ::

  SIInclude (MVar symbols) ::

  (* Apply the functor [InspectionTableInterpreter.Make], which expects
     four arguments. *)
  SIInclude (mapp (MVar make_inspection) [
    (* Argument 1, of type [TableFormat.TABLES]. *)
    MVar tables;
    (* Argument 2, of type [InspectionTableFormat.TABLES]. *)
    MStruct (
      (* [lr1state] *)
      SIInclude (MVar ti) ::
      (* [terminal], [nonterminal]. *)
      SIInclude (MVar symbols) ::
      (* This functor application builds the types [symbol] and [xsymbol]
         in terms of the types [terminal] and [nonterminal]. This saves
         us the trouble of generating these definitions. *)
      SIInclude (MApp (MVar make_symbol, MVar symbols)) ::
      List.map valdef (
        terminal() ::
        nonterminal() ::
        lr0_incoming() @
        rhs() @
        lr0_core() @
        lr0_items() @
        nullable() @
        first() @
        []
      )
    );
    (* Argument 3, of type [EngineTypes.TABLE]. *)
    MVar et;
    (* Argument 4, of type [EngineTypes.ENGINE with ...]. *)
    MVar ti;
  ]) ::

  []

(* -------------------------------------------------------------------------- *)

(* The (optional) unparsing API. *)

let unparsing_API () : structure =
  let module A = struct
    (* A list of the start symbols and start states. *)
    let entry =
      fold_entry (fun _prod state nt _ty accu ->
        (nt, Lr1.encode state) :: accu
      ) []
  end in
  let module N = struct
    (* The internal name of the module that contains the parse tables. *)
    let tables = interpreter_submodule_name ^ "." ^ et
  end in
  let module C = UnparsingAPI.Code(Grammar)(A)(N)(Settings) in
  C.unparsing_API()

(* -------------------------------------------------------------------------- *)

(* All of the generated code (the parser, plus the optional APIs). *)

let program =

  [ SIFunctor (grammar.parameters,

    (* Make a reference to [MenhirLib.StaticVersion.require_XXXXXXXX], where
       [XXXXXXXX] is our 8-digit version number. This ensures that the
       generated code can be linked only with an appropriate version of
       MenhirLib. This is important because we use unsafe casts, and a
       version mismatch could cause a crash. *)

    SIComment "This generated code requires the following version of MenhirLib:" ::
    valdef versiondef ::

    (* Define the internal sub-module [Basics], which contains the definitions
       of the exception [Error] and of the type [token]. Then, include this
       sub-module. This sub-module is used again below, as part of the
       application of the functor [TableInterpreter.Make]. *)

    basics_submodule_def grammar @

    (* In order to avoid hiding user-defined identifiers, only the
       exception [Error] and the type [token] should be defined (at
       top level, with non-mangled names) above this line. We also
       define the value [_eRR] above this line so that we do not
       have a problem if a user prelude hides the name [Error]. *)

    SIFragment grammar.preludes ::

    (* Define the tables. *)

    SIModuleDef (tables,
      MStruct (
        (* The internal sub-module [Basics] contains the definitions of the
           exception [Error] and of the type [token]. *)
        SIInclude (MVar basics_submodule_name) ::

        (* This is a cascade of non-recursive definitions. An accessor
           function may need to access the table that is defined above it. The
           semantic actions come first so as to avoid a name collision. *)
        List.map valdef (
          action_defs @
          stack_action ::
          flat_action ::
          semantic_action ::
          def "terminal_count" (EIntConst (Terminal.n - 1)) ::
          token2terminal ::
          def "error_terminal" (EIntConst (Terminal.encode Terminal.error)) ::
          token2value ::
          default_reduction @
          error @
          start_def ::
          action @
          lhs @
          goto @
          packed_length ::
          packed_token_has_value ::
          needs_positions ::
          trace ::
          []
        )
      )
    ) ::

    SIModuleDef (interpreter_submodule_name, MStruct (

      (* Apply the functor [TableInterpreter.Make] to the tables to obtain
         an engine. Including it defines (among other things) the sub-module
         [ET], a view of the tables as an [EngineTypes.TABLE]. *)
      SIModuleDef (ti, MApp (MVar make_engine, MVar tables)) ::
      SIInclude (MVar ti) ::

      (* Optionally generate the inspection API. *)
      provided Settings.inspection inspection_API @

      []
    )) ::

    SIValDefs (false, monolithic_api) ::

    SIModuleDef (incremental_submodule_name, MStruct [
      SIValDefs (false, incremental_api)
    ]) ::

    (* Optionally generate the unparsing API. *)
    provided Settings.unparsing unparsing_API @

    SIFragment grammar.postludes ::

  [])]

let () =
  Time.stop start_time "Producing tables and abstract syntax"

end (* Run *)
