(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

open Printf
open Channels
let map, concat = List.(map, concat)
let if1 = MList.if1
let provided = MList.provided

(* Our source language: *)
open Grammar
open StackLang
let mem, elements = Reg.Set.(mem, elements)
let state = EmitStackLang.state

(* Our target language: *)
open IL
open ILConstruction
module TokenType  = TokenType.Make(Settings)
module ILTokens   = ILTokens.Make(Grammar)(Settings)
open ILTokens
module Basics     = Interface.Basics(Settings)
open Basics
module Conventions = Conventions.Make(Grammar)(Settings)
let prefix, dataprefix, tvprefix, semvtypes =
  Conventions.(prefix, dataprefix, tvprefix, semvtypes)
let exvar (r : register) = EVar (Reg.export r)
let pxvar (r : register) = PVar (Reg.export r)
let exvars rs = map exvar rs
let pxvars rs = map pxvar rs
let exlab (l : label) = EVar (Label.export l)

(* -------------------------------------------------------------------------- *)

(* Naming conventions. *)

(* The local variable that holds the stack. *)

let stack =
  "stack" |> prefix |> Reg.import

(* The name of the state GADT. *)

let tcstate =
  prefix "state"

(* The base name of the types for stack cells. *)

let tccell =
  prefix "cell"

let dccell =
  dataprefix "Cell"

(* The base name of the nominal boxes for final types. *)

let tcbox =
  prefix "box"

let dcbox =
  dataprefix "Box"

(* The data constructor associated with a state (or tag). *)

(* Because a tag can be mentioned in many places, the name of its data
   constructor is memoized. *)

module IntTable =
  Hashtbl.Make(struct
    type t = int
    let equal (x : int) (y : int) = (x = y)
    let hash (x : int) = x
  end)

let statecon : tag -> string =
  let table = IntTable.create 1023 in
  fun s ->
    let i = Tag.encode s in
    try
      IntTable.find table i
    with Not_found ->
      let name = dataprefix (sprintf "State%s" (Tag.print s)) in
      IntTable.add table i name;
      name

let estatecon s =
  EData (statecon s, [])

let pstatecon s =
  PData (statecon s, [])

let tag_branch tag body =
  branch (pstatecon tag) body

(* The name of the semantic action function for production [prod]. *)

let actionname prod =
  let prod = MString.padded_index Production.n (Production.encode prod) in
  prefix (sprintf "action_%s" prod)

(* A type scheme for the type [token], qualified with the module name
   [MenhirBasics], so as to avoid the risk of a capture. *)

let stoken =
  let tctoken = sprintf "%s.%s" basics_submodule_name TokenType.tctoken in
  type2scheme (IL.TypApp (tctoken, []))

(* -------------------------------------------------------------------------- *)

(* Dynamic performance counters. *)

(* We measure the number of lexer calls,
   the number of PUSH instructions,
   the total size of the stack cells involved in PUSH instructions,
   the number of CASEtag instructions,
   the number of CASEtok instructions. *)

(* This is done only when --profiling is enabled at parser compile time. *)

let profiling =
  Settings.profiling <> None

let c_lexer, c_push, c_words, c_casetag, c_casetok =
  prefix "c_lexer",
  prefix "c_push",
  prefix "c_words",
  prefix "c_casetag",
  prefix "c_casetok"

let counters =
  if profiling then [ c_lexer; c_push; c_words; c_casetag; c_casetok ] else []

let counterdefs =
  counters |> List.map begin fun counter ->
    def counter (EApp (EVar "Stdlib.ref", [EIntConst 0]))
  end

let seq e1 e2 =
  blet [PUnit, e1] e2

let deref counter =
  EApp (EVar "Stdlib.(!)", [EVar counter])

let assign counter v =
  EApp (EVar "Stdlib.(:=)", [EVar counter; v])

let add v1 v2 =
  EApp (EVar "Stdlib.(+)", [v1; v2])

let increment counter delta e =
  if profiling then
    seq (assign counter (add (deref counter) (EIntConst delta))) e
  else
    e

let sizeof cell =
  let open Invariant in
  2 +
  (if holds_semv cell then 1 else 0) +
  (if holds_state cell then 1 else 0) +
  (if holds_startp cell then 1 else 0) +
  (if holds_endp cell then 1 else 0)

let access field e =
  ERecordAccess (e, field)

let dump e =
  assert profiling;
  let name = EStringConst (Option.get Settings.profiling) in
  (* We append one line to the file [name]. *)
  let create = EData ("Open_creat", [])
  and append = EData ("Open_append", [])
  and nil = EData ("[]", [])
  and cons x xs = EData ("(::)", [ x; xs ]) in
  let flags = cons create (cons append nil)
  and perm = EIntConst 0o666 in
  (* The expression [e] is expected to denote [lexbuf]. Its presence
     allows us to extract the name of the file that is being parsed. *)
  blet [
    PVar "f", EApp (EVar "Stdlib.open_out_gen", [flags; perm; name]);
    PUnit, EApp (
      EVar "Printf.fprintf",
      EVar "f" ::
      (* We print the name of the grammar,
         followed with the name of the file that is being parsed,
         followed with the performance counters. *)
      EStringConst "%s, %s, %d, %d, %d, %d, %d\n%!" ::
      EStringConst Settings.base ::
      (e
        |> access "Lexing.lex_curr_p"
        |> access "Lexing.pos_fname") ::
      List.map deref counters
    );
  ]
  (EApp (EVar "Stdlib.close_out", [EVar "f"]))

(* ------------------------------------------------------------------------ *)

(* If [Settings.trace] is [true] then [trace format args] expands to a
   local definition [() = eprintf format args]. If [Settings.trace] is
   [false] then [trace format args] expands to nothing at all. *)

let trace (format : string) (args : expr list) : (pattern * expr) list =
  if Settings.trace then
    [ PUnit, eprintf format args ]
  else
    []

(* -------------------------------------------------------------------------- *)

(* The function [assertfalse] represents a fatal dynamic failure. Defining
   such a function allows us to have just one copy of [assert false] in the
   generated code. I believe that this reduces the code size. *)

(* The name of this function. *)

let assertfalse =
  prefix "fail"

(* The definition of this function. *)

let internal_failure =
  "Internal failure -- please contact the parser generator's developers."

let assertfalsedef =
  def assertfalse @@
  EAnnot (
    EFun ([ PUnit ],
      blet
        [ PUnit, eprintf internal_failure []]
        eassertfalse
    ),
    scheme [ "a" ] (arrow tunit (tvar "a"))
  )

(* A call to the function [assertfalse]. *)

let call_assertfalse =
  EApp (EVar assertfalse, [ EUnit ])

(* -------------------------------------------------------------------------- *)

(* The function [print_token] is used in [--trace] mode. *)

(* The name of this function. *)

let print_token =
  prefix "print_token"

(* The definition of this function. *)

let printtokendef =
  Conventions.destruct_token_def
    print_token
    tstring
    false
    (fun tok -> EStringConst (Terminal.print tok))

(* -------------------------------------------------------------------------- *)

(* The function [discard] takes a token off the input stream and
   queries the lexer for a new one.

   fun lexer lexbuf ->
     let token = lexer lexbuf in
     trace "Lookahead token is now...";
     token *)

let tposition =
  match Front.grammar.PlainSyntax.position with
  | None ->
      tposition
  | Some m ->
      tname (Located.value m ^ ".t")

let pos_cnum e =
  match Front.grammar.PlainSyntax.position with
  | None ->
      ERecordAccess (e, "Lexing.pos_cnum")
  | Some m ->
      EApp (EVar (Located.value m ^ ".offset"), [ e ])

let lex_start_p e =
  match Front.grammar.PlainSyntax.position with
  | None ->
      ERecordAccess (e, "Lexing.lex_start_p")
  | Some m ->
      EApp (EVar (Located.value m ^ ".start_pos"), [ e ])

let lex_curr_p e =
  match Front.grammar.PlainSyntax.position with
  | None ->
      ERecordAccess (e, "Lexing.lex_curr_p")
  | Some m ->
      EApp (EVar (Located.value m ^ ".curr_pos"), [ e ])

(* The auxiliary function [discard] invokes the lexer. If [Settings.trace] is
   set, it also prints a trace message. When [Settings.trace] is unset, we
   bypass [discard] and invoke the lexer directly. *)

let discard =
  prefix "discard"

let discarddef =
  def discard @@
  let lexer, lexbuf, token = "lexer", "lexbuf", "token" in
  efun [ PVar lexer; PVar lexbuf ] @@
  let lexer, lexbuf = EVar lexer, EVar lexbuf in
  blet [ (PVar token, EApp (lexer, [ lexbuf ])) ] @@
  let token = EVar token in
  blet (
    trace
      "Lookahead token is now %s (%d-%d)"
      [ EApp (EVar print_token, [ token ]);
        lexbuf |> lex_start_p |> pos_cnum;
        lexbuf |> lex_curr_p  |> pos_cnum ]
  )
  token

(* -------------------------------------------------------------------------- *)

(* Make everything a functor, so that the source [program] is available
   everywhere, and so that we can maintain mutable state if needed. We
   have a little bit of mutable state: see [used] below. *)

module Run (P : sig val program : StackLang.program end) = struct open P

(* -------------------------------------------------------------------------- *)

(* Generating the [state] GADT requires that the type of every nonterminal
   symbol be known. *)

let () =
  Nonterminal.check_every_symbol_has_ocaml_type "code back-end"

(* -------------------------------------------------------------------------- *)

(* Types for stack cells. *)

(* This table keeps track of which cells are used. It maps each of them to
   the name of its type and to the name of its data constructor. (Because
   these names are requested many times, they are computed just once.) *)

module CellMap =
  Map.Make(struct
    open Invariant
    type t = cell
    let compare cell1 cell2 =
      let symbol1, symbol2 = symbol cell1, symbol cell2 in
      let c = Symbol.compare symbol1 symbol2 in
      if c <> 0 then c else
      let holds_state1, holds_state2 = holds_state cell1, holds_state cell2 in
      compare holds_state1 holds_state2
  end)

let used : (string * string) CellMap.t ref =
  ref CellMap.empty

(* The symbol [cell.symbol] determines the presence and type of the fields
   [semv], [startp], [endp]. It does not determine the presence of the [state]
   field. Thus, for every non-terminal symbol, we need two types. *)

(* These types are defined as algebraic data types with one constructor (or,
   roughly speaking, tuple types). It is desirable that the cell types
   associated with distinct symbols be distinct (even if these symbols happen
   to have the same semantic value type): this allows the OCaml type-checker
   to prove that certain branches are dead, exactly in the same way as the
   StackLang type-checker. *)

(* These cell types have up to two type parameters:
   - [tvtail],  the type of the tail of the stack;
   - [tvfinal], the final type that appears in the type
                of the state field (if present). *)

let bool2bit b =
  if b then "1" else "0"

(* [cellnames cell] records the fact that the cell [cell] is used and returns
   the name of its type and the name of its data constructor. *)

let cellnames cell : string * string =
  try
    CellMap.find cell !used
  with Not_found ->
    let symbol = Invariant.symbol cell
    and holds_state = Invariant.holds_state cell in
    let suffix =
      sprintf "%s_%s" (bool2bit holds_state) (Symbol.print true symbol)
    in
    let names = (tccell ^ suffix, dccell ^ suffix) in
    used := CellMap.add cell names !used;
    names

let celltypename cell =
  fst (cellnames cell)

let celldataname cell =
  snd (cellnames cell)

let celltypedef cell =
  let symbol = Invariant.symbol cell
  and holds_state = Invariant.holds_state cell
  and holds_semv = Invariant.holds_semv cell
  and holds_startp = Invariant.holds_startp cell
  and holds_endp = Invariant.holds_endp cell in
  (* Names for type variables. *)
  let tvtail, tvfinal = "s", "r" in
  (* The data constructor definition. *)
  let datadef = {
    dataname =
      celldataname cell;
    datavalparams =
      tvar tvtail ::
      if1 holds_state (TypApp (tcstate, [ tvar tvtail; tvar tvfinal ])) @
      provided holds_semv (fun () -> semvtypes symbol) @
      if1 holds_startp tposition @
      if1 holds_endp tposition ;
    datatypeparams = None;
    comment = None;
    unboxed = false;
  } in
  (* The type definition. *)
  { typename       = celltypename cell;
    typeparams     = [ tvtail ] @ if1 holds_state tvfinal;
    typerhs        = TDefSum [datadef];
    typeconstraint = None }

(* [tcell tfinal ttail cell] constructs an instance of the type associated with
   the cell [cell]. It also records the fact that this type has been used. *)

let tcell tfinal ttail cell =
  assert (Invariant.present cell);
  TypApp (
    celltypename cell,
    ttail :: if1 (Invariant.holds_state cell) tfinal
  )

(* [tstack tfinal ttail cells] constructs a stack type based on the sequence
   of cells [cells]. This type contains references to [ttail], the type of
   the remainder of the stack, and [tfinal], the final type. *)

let tstack tfinal ttail cells =
  Invariant.fold_left (tcell tfinal) ttail cells

(* -------------------------------------------------------------------------- *)

(* We also need nominal types (algebraic data types) for final types. This
   allows the OCaml type-checker to recognize the final types for two distinct
   sybmols as distinct, even if these symbols happen to have the same semantic
   value type. *)

(* There is one such type for each start symbol [nt]. *)

let finaltypename nt =
  sprintf "%s_%s" tcbox (Nonterminal.print true nt)

let finaldataname nt =
  sprintf "%s_%s" dcbox (Nonterminal.print true nt)

let finaldatadef nt =
  (* The data constructor definition. *)
  let datadef = {
    dataname       = finaldataname nt;
    datavalparams  = semvtypes (Symbol.N nt);
    datatypeparams = None;
    comment        = None;
    unboxed        = true;
  } in
  (* The type definition. *)
  { typename       = finaltypename nt;
    typeparams     = [];
    typerhs        = TDefSum [datadef];
    typeconstraint = None }

let finaldatadef (nt : string) _label defs =
  let nt = Nonterminal.lookup nt in
  finaldatadef nt :: defs

let finaldatadefs =
  StringMap.fold finaldatadef program.entry []

(* -------------------------------------------------------------------------- *)

(* [compile_final tfinal final] compiles the final type [final]. If [final] is
   [Some nt], then a monomorphic final type is obtained, namely the boxed
   final type associated with the start symbol [nt]. If [final] is [None],
   which means that we are inside a polymorphic function, then the placeholder
   [final] is used. It is typically a universally quantified type variable. *)

let compile_final tfinal final =
  match final with
  | None ->
      tfinal
  | Some nt ->
      TypApp (finaltypename nt, [])

(* -------------------------------------------------------------------------- *)

(* The definition of the type [state]. *)

(* This is a GADT with two type parameters, [tvstack] and [tvfinal]. *)

let statetypedef =

  (* Names for type variables. *)
  let tvstack, tvfinal = "s", "r" in

  (* Construct the data constructors. *)
  let datadefs =
    Tag.Map.bindings program.states |>
    List.map begin fun (tag, { stack; final }) ->
      let tfinal = compile_final (tvar tvfinal) final in
      {
        dataname =
          statecon tag;
        datavalparams =
          [];
        datatypeparams =
          Some [
            tstack tfinal (tvar tvstack) stack;
            tfinal
          ];
        comment =
          Some (sprintf
            "State %s.\n        Stack shape :%s.\n        Start symbol: %s."
            (Tag.print tag)
            (Invariant.show_shape stack)
            (StackLangPrinter.ToString.final final)
          );
        unboxed =
          false;
      }
    end
  in

  (* Construct the type definition. *)
  {
    typename =
      tcstate;
    typeparams =
      [ tvstack; tvfinal ];
    typerhs =
      TDefSum datadefs;
    typeconstraint =
      None
  }

(* -------------------------------------------------------------------------- *)

(* Two helpers for generating a call to a labeled block. *)

(* The stack is the first argument. The other arguments, listed in the set
   [needed], come in the order determined by [elements]. *)

(* A routine can be the target of many jumps, so the list of the registers
   that it needs and the expression [jump label] are computed at most once
   per label. *)

let find =
  StackLang.index program

let needed_registers : label -> register list =
  let table = LabelTable.create 1023 in
  fun label ->
    try
      LabelTable.find table label
    with Not_found ->
      let rs = elements (find label).needed in
      LabelTable.add table label rs;
      rs

let jump : label -> expr =
  let table = LabelTable.create 1023 in
  fun label ->
    try
      LabelTable.find table label
    with Not_found ->
      let rs = needed_registers label in
      let e = EApp (exlab label, exvar stack :: exvars rs) in
      LabelTable.add table label e;
      e

(* -------------------------------------------------------------------------- *)

(* The entry point associated with a nonterminal symbol [nt]. This is a public
   definition. The code initializes an empty stack and invokes a suitable
   [run] function, whose label is [label]. The set of registers needed by
   [label] should contain just [lexer] and [lexbuf]. The stack is implicit in
   StackLang and is not part of this set. *)

(* The function call [jump label] produces a semantic value at a boxed final
   type; we must unbox it by pattern matching on it. *)

let entrydef (nt : string) label defs =
  let lexer, lexbuf = EmitStackLang.(lexer, lexbuf) in
  let data = finaldataname (Nonterminal.lookup nt) in
  let semv = "v" in
  let def =
    def nt @@
    efun [ pxvar lexer; pxvar lexbuf ] @@
    blet [ pxvar stack, EUnit ] @@
    blet [ PData (data, [pvar semv]), jump label ] @@
    evar semv
  in
  def :: defs

(* -------------------------------------------------------------------------- *)

(* We generate one OCaml function for each semantic action, so as to avoid
   duplicating semantic actions. The OCaml compiler is free to inline these
   functions if it so desires. *)

(* It is preferable to declare the type of the semantic action (even though
   one might think that OCaml can infer it) because this allows type-directed
   disambiguation to take place. In 20211230, no type annotation was produced.
   As of 20220103, we annotate just the body of the semantic action with its
   result type. In principle, we could also annotate the parameters with their
   type, but that would be somewhat messy (see the function [actiondef] in the
   module Infer) and my gut feeling is that most of the time, this should not
   be necessary. *)

(* The list of all productions cannot be easily extracted from the StackLang
   program, so we obtain it by calling [Production.mapx] directly. This could
   be remedied if desired. *)

let actionparams action =
  action |> Action.vars |> StringSet.elements

(* Catch: if the semantic action takes zero parameters, then we must introduce
   one, a unit parameter. The semantic action could be an impure expression,
   so we cannot execute it unprotected. *)

let pactionparams action =
  let xs = actionparams action in
  match xs with [] -> [PUnit] | _ -> pvars xs

let eactionparams action =
  let xs = actionparams action in
  match xs with [] -> [EUnit] | _ -> evars xs

let annotate nt e =
  match Nonterminal.ocamltype nt with
  | Some ty ->
      ILConstruction.annotate (TypTextual ty) e
  | None ->
      e
      (* In principle, this won't happen. We check at the beginning of [Run]
         that every nonterminal symbol has a known OCaml type. *)

let actionbody prod =
  let action = Production.action prod
  and nt = Production.nt prod in
  annotate nt @@
  EComment (
    Production.print prod,
    Action.expr action
  )

(* [must_not_return e msg] has the same semantics as [e] if [e] raises
   an exception or aborts the program. If [e] returns a value, then
   [must_not_return e msg] prints the message [msg] and causes a
   dynamic assertion failure. *)

let must_not_return e msg =
  ELet (
    [
      PWildcard, e;
      PUnit, EApp (EVar "prerr_string", [EStringConst msg]);
    ],
    eassertfalse
  )

(* In the simplified strategy, a production that contains the [error] token
   is not allowed to terminate normally: it must abort the parser by raising
   an exception. We check this at runtime, and if this check fails, we blame
   the user. *)

(* For the moment, this is done only here, in the code back-end, but it
   could in principle be done uniformly for every back-end. *)

let blame prod =
  sprintf
    "Menhir: misuse: the semantic action associated with the production\n\
     %s\n\
     is expected to abort the parser, but does not do so.\n"
    (Production.print prod)

(* [sites.(Production.encode prod)] is the number of places where the
   semantic action of the production [prod] is invoked in the StackLang
   program. A semantic action can be invoked in several places, because a
   [reduce] routine can be inlined (that is, duplicated). *)

let sites : int array =
  let sites = Array.make Production.n 0 in
  let rec visit block =
    begin match block with
    | IPrim (_, PrimOCamlAction (_, prod, _), _) ->
        let i = Production.encode prod in
        sites.(i) <- sites.(i) + 1
    | _ ->
        ()
    end;
    Block.iter visit block
  in
  Label.Map.iter (fun _label tblock -> visit tblock.block) program.cfg;
  sites

(* If a semantic action is invoked in exactly one place, then we mark its
   definition [@inline]. Inlining it there duplicates no code, and saves a
   function call per reduction, as well as the moves that are required to
   set up this call and to save the live registers across it. (Without this
   attribute, ocamlopt inlines a semantic action only if it is very small.)
   A semantic action that is invoked in several places is not marked: we let
   the OCaml compiler decide, so as to avoid an increase in code size. *)

let actiondef prod =
  let action = Production.action prod in
  let def =
    if sites.(Production.encode prod) = 1 then def_inline else def
  in
  def (actionname prod) (
    EFun (
      pactionparams action,
      if Production.error_free prod then
        (* The usual case. *)
        actionbody prod
      else
        (* An error production is not allowed to terminate normally. *)
        must_not_return (actionbody prod) (blame prod)
  ))

let call_action prod action =
  EApp (
    evar (actionname prod),
    eactionparams action
  )

(* -------------------------------------------------------------------------- *)

(* From here on, the types that we produce are type annotations carried by
   function definitions. These functions are polymorphic in (one or) two
   types, namely [tctail] and [tcfinal]. We use OCaml's "locally abstract"
   syntax, like this:

     let id : type a . a -> a = ...

   so [tctail] and [tcfinal] are types, not type variables. *)

(* Every function is polymorphic in [tctail]. The functions that are
   reachable from only one entry point have a monomorphic result type, while
   those that are reachable from multiple entry points are polymorphic in
   [tcfinal]. *)

let tctail, tcfinal =
  tvprefix "stack", tvprefix "result"

let compile_final final =
  compile_final (tname tcfinal) final

(* [function_type tblock] produces a type scheme for the block [tblock].
   We explicitly declare the type of the stack and the type of the [state]
   register, where the universally quantified types [tctail] and [tcfinal]
   appear. We let the OCaml type-checker infer the types of the other
   arguments (which must be semantic values and positions). *)

(* The stack is the first argument. The other arguments, listed in the set
   [needed], come in the order determined by [Reg.Set.elements]. *)

(* In a naive approach, the type of the stack can be duplicated, because
   it appears both as the type of the stack itself and as a type argument
   inside the type of the current state. If [bty.stack] has length 0, then
   the type of the stack is a variable anyway, so this is not a problem.
   Otherwise, we avoid this duplication by using an OCaml [as] construct. *)

let function_type tblock : typescheme =
  let needed, bty = tblock.needed, tblock.block_type in
  let polymorphic = (bty.final = None)
  and tfinal = compile_final bty.final in
  (* The type of the stack, in its simplest form. *)
  let tstack = tstack tfinal (tname tctail) bty.stack in
  (* The first and second occurrences of the type of the stack. *)
  let tstack1, tstack2 =
    if Invariant.length bty.stack > 0 && mem state needed then
      let tvstack = "stack" in
      TypAs (tstack, tvstack),
      tvar tvstack
    else
      tstack,
      tstack
  in
  (* We declare the type of the [state] register, and let OCaml infer the
     types of all other registers. *)
  let reg r =
    if r = state then TypApp (tcstate, [ tstack2; tfinal ]) else tvar "_"
  in
  (* Construct the type scheme. *)
  local_scheme
    ([ tctail ] @ if1 polymorphic tcfinal)
    (marrow (tstack1 :: map reg (elements needed)) tfinal)

(* -------------------------------------------------------------------------- *)

(* [exhaustive_tags branches] determines whether the branches [branches] of
   a [casetag] instruction cover every tag in [program.states]. It could be
   defined as [Tag.Set.cardinal (covered branches) = Tag.Map.cardinal
   program.states], provided every tag that appears in [branches] exists;
   but it is invoked for every [casetag] instruction, whose branches can be
   numerous, so we avoid building a set, and use an array of marks instead.
   (No tag is marked outside of this function.) *)

let exhaustive_tags : tagbranch list -> bool =
  let n =
    match Tag.Map.max_binding_opt program.states with
    | None ->
        0
    | Some (tag, _) ->
        Tag.encode tag + 1
  in
  let total_states = Tag.Map.cardinal program.states in
  let state_mark = Bytes.make n '\000' in
  Tag.Map.iter (fun tag _bty ->
    Bytes.unsafe_set state_mark (Tag.encode tag) '\001'
  ) program.states;
  fun branches ->
    let count = ref 0 in
    List.iter (fun (TagSingle tag, _) ->
      let i = Tag.encode tag in
      if i >= 0 && i < n && Bytes.unsafe_get state_mark i = '\001' then begin
        Bytes.unsafe_set state_mark i '\002';
        incr count
      end
    ) branches;
    let exhaustive = (!count = total_states) in
    List.iter (fun (TagSingle tag, _) ->
      let i = Tag.encode tag in
      if i >= 0 && i < n && Bytes.unsafe_get state_mark i = '\002' then
        Bytes.unsafe_set state_mark i '\001'
    ) branches;
    exhaustive

(* -------------------------------------------------------------------------- *)

(* Code production. *)

let rec compile_value v =
  match v with
  | VTag tag ->
      estatecon tag
  | VReg r ->
      exvar r
  | VUnit ->
      EUnit

and compile_values vs =
  map compile_value vs

let rec compile_pattern p =
  match p with
  | StackLang.PWildcard ->
      PWildcard
  | PReg r ->
      pxvar r

and compile_patterns ps =
  map compile_pattern ps

let compile_binding (r, v) =
  pxvar r, compile_value v

let compile_bindings bs (e : IL.expr) =
  eletand (
    map compile_binding (Bindings.to_list bs),
    e
  )

let compile_prim prim =
  match prim with
  | PrimLexerCall vs ->
      if Settings.trace then
        (* [discard lexer lexbuf] *)
        EApp (EVar discard, compile_values vs)
      else begin
        (* When [Settings.trace] is unset, [discard lexer lexbuf] boils
           down to [lexer lexbuf]. *)
        match vs with
        | [ lexer; lexbuf ] ->
            EApp (compile_value lexer, [compile_value lexbuf])
        | _ ->
            assert false
      end
  | PrimOCamlFieldAccess (v, field) ->
      let e = compile_value v in
      begin match Front.grammar.PlainSyntax.position with
      | None ->
          ERecordAccess (e, field)
      | Some m ->
          let m = Located.value m in
          match field with
          | "Lexing.lex_start_p" ->
              EApp (EVar (m ^ ".start_pos"), [ e ])
          | "Lexing.lex_curr_p" ->
              EApp (EVar (m ^ ".curr_pos"), [ e ])
          | _ ->
              ERecordAccess (e, field)
      end
  | PrimOCamlAction (bs, prod, action) ->
      compile_bindings bs (call_action prod action)
  | PrimDump v ->
      dump (compile_value v)

let rec compile_block block =
  match block with

  | IPush (vs, cell, block) ->
      assert (vs <> []);
      let data =
        EData (
          celldataname cell,
          exvar stack :: compile_values vs
        )
      in
      blet [ pxvar stack, data ] (compile_block block)
      |> increment c_push 1
      |> increment c_words (sizeof cell)

  | IPop (ps, cell, block) ->
      assert (ps <> []);
      let data =
        PData (
          celldataname cell,
          pxvar stack :: compile_patterns ps
        )
      in
      blet [ data, exvar stack ] (compile_block block)

  | IPeek (ps, cell, block) ->
      assert (ps <> []);
      let data =
        PData (
          celldataname cell,
          PWildcard :: compile_patterns ps
        )
      in
      blet [ data, exvar stack ] (compile_block block)

  | IDef (bs, IJump label) ->
      (* We identify the pattern [IDef (_, IJump _)], that is, a set of
         bindings followed with a jump. We compile it nicely to OCaml by
         applying the bindings to the arguments of the function call.
         This improves readability only, not efficiency. It is optional;
         everything would still work if we did not do this. *)
      def_jump bs label

  | IDef (bs, block) ->
      compile_bindings bs (compile_block block)

  | IPrim (p, (PrimLexerCall _ as prim), block) ->
      blet
        [ compile_pattern p, compile_prim prim ]
        (compile_block block)
      |> increment c_lexer 1

  | IPrim (p, prim, block) ->
      blet
        [ compile_pattern p, compile_prim prim ]
        (compile_block block)

  | ITrace (message, block) ->
      (* An [ITrace] instruction is compiled to either an [eprintf]
         instruction or a comment. *)
      if Settings.trace then
        blet
          (trace message [])
          (compile_block block)
      else
        EComment (message, compile_block block)

  | IComment (comment, block) ->
      EComment (comment, compile_block block)

  | IDead `Static ->
      (* This instruction should never be encountered. *)
      assert false

  | IDead `Dynamic ->
      call_assertfalse

  | IStop s ->
      call_stop s

  | IReturn (nt, v) ->
      (* Box the return value in a data type. This is done for type-checking
         purposes only; this data type is marked @@unboxed, so no boxing
         actually takes place at runtime. *)
      EData (finaldataname nt, [compile_value v])

  | IJump label ->
      jump label

  | ICaseToken (r, branches, odefault) ->
      compile_casetoken r branches odefault
      |> increment c_casetok 1

  | ICaseTag (r, branches) ->
      compile_casetag r branches
      |> increment c_casetag 1

and def_reg bs r =
  compile_value (Bindings.apply bs (VReg r))

and def_regs bs rs =
  map (def_reg bs) rs

and def_jump bs label =
  EApp (exlab label, exvar stack :: def_regs bs (needed_registers label))

(* In a [match] construct on a token, we run a risk that the data constructors
   of the type [token] be hidden by the user's prologue. (This has happened in
   practice.) Indeed, the type [token] is defined before the prologue appears,
   and I don't think we should change that. So, to work around this problem,
   we have two solutions: either (1) qualify every data constructor with the
   name [MenhirBasics]; or (2) annotate the scrutinee with its type, namely
   [MenhirBasics.token]; this lets OCaml perform type-based disambiguation.
   This feature has been present since OCaml 4.01, so we can rely on it. We
   choose option (2) because it is less verbose. *)

and compile_casetoken r branches odefault =
  EMatch (
    EAnnot (exvar r, stoken),
    map compile_case_token_branch branches @
    compile_default_branch odefault
  )

and compile_case_token_branch (pat, block) =
  match pat with
  | TokSingle (tok, r) ->
      branch
        (tokpat tok (pxvar r))
        (tok_bind_unit tok (pxvar r) (compile_block block))
  | TokMultiple toks ->
      branch
        (tokspat toks)
        (compile_block block)

and compile_default_branch odefault =
  match odefault with
  | None ->
      []
  | Some block ->
      [ branch PWildcard (compile_block block) ]

(* The translation of [ICaseTag] instructions into OCaml is somewhat subtle,
   because the OCaml type-checker is very fussy about dead branches. Provided
   all of the live branches are explicitly listed, OCaml allows providing an
   explicit default branch of the form [_ -> .], and it also allows omitting
   this default branch. However, it does *not* allow replacing the wildcard
   pattern in this default branch with an explicit disjunction of tags!

   I believe that we *could* in principle proceed as follows:

   1. the branches whose body is a normal instruction are listed first;
   2. the branches whose body is [IDead `Dynamic] come next;
      they are grouped as a single branch, guarded by a disjunction pattern;
   3. the branches whose body is [IDead `Static] come last,
      and can in fact remain implicit.

   However, this seems complex, verbose, fragile. It seems simpler and more
   robust to intentionally confuse [IDead `Static] and [IDead `Dynamic] and
   compile all branches in categories 2 and 3 as a single branch that is
   guarded by a wildcard pattern and causes a runtime failure. (Except in
   the case where category is empty, because in that case, such a default
   branch would be provably dead and would trigger warning 56. In that case,
   the default branch can be omitted.) *)

and compile_casetag r branches =
  (* Test if there is any branch whose body is [IDead `Dynamic]. Such a
     branch can be explicit or implicit: a tag that is not covered by
     [branches] corresponds to an implicit branch whose body is
     [IDead `Dynamic]. *)
  let dead_dynamic (_, body) =
    match body with IDead `Dynamic -> true | _ -> false
  in
  (* If there is, then create a default branch, whose body is a runtime
     failure instruction. The branches whose body is [IDead `Static] are
     also covered by this default branch; this is a loss of precision. *)
  (* If there is not, then create no default branch. This is equivalent
     to stating that every unlisted tag is provably dead. *)
  let default =
    if List.exists dead_dynamic branches || not (exhaustive_tags branches) then
      [branch PWildcard call_assertfalse]
    else
      []
  in
  (* Keep the branches whose body is not [IDead _]. *)
  let live (_, body) = match body with IDead _ -> false | _ -> true in
  let branches = List.filter live branches in
  (* Compile these branches. *)
  let branches = concat (map compile_casetag_branch branches) in
  (* Build the [match] construct. *)
  EMatch (exvar r, branches @ default)

and compile_casetag_branch (TagSingle tag, block) =
  [ tag_branch tag (compile_block block) ]

and compile_function tblock =
  EAnnot (
    EFun (
      pxvar stack :: pxvars (elements tblock.needed),
      compile_block tblock.block
    ),
    function_type tblock
  )

let def_block label =
  let tblock = find label in
  def (Label.export label) (compile_function tblock)

(* -------------------------------------------------------------------------- *)

(* Arrange the blocks in strongly connected components. We do not have to do
   this (we could produce just one huge [let rec] definition), but this speeds
   up type-checking and compilation (by OCaml) by about 20%. It can also help
   produce more understandable code. *)

module G = struct
  type node = label
  (* The labels are numbered in increasing order. *)
  let n = Label.Map.cardinal program.cfg
  let index : int LabelTable.t =
    let index = LabelTable.create n in
    let count = ref 0 in
    Label.Map.iter (fun label _block ->
      LabelTable.add index label (MInt.postincrement count)
    ) program.cfg;
    index
  let index label =
    LabelTable.find index label
  let find = find
  let successors yield label =
    Block.successors yield (find label).block
  let iter yield =
    Label.Map.iter (fun label _block -> yield label) program.cfg
end

let start_time =
  Time.start()

module S =
  Fix.SCC.Run(G)

let () =
  Time.stop start_time "StackLang: computing the mutually recursive groups"

(* [recursive labels] determines whether the strongly connected component
   [labels] needs a [rec] flag. *)

let recursive labels =
  match labels with
  | [] ->
      assert false
  | _ :: _ :: _ ->
      (* There are at least two functions in this component, so a [rec]
         flag is required. *)
      true
  | [label] ->
      (* There is one only one function in this component. A [rec] flag
         is required if and only if this function is recursive. *)
      MRef.with_state false @@ fun recursive ->
      let yield label' = if Label.equal label label' then recursive := true in
      G.successors yield label

(* Build the toplevel definitions. *)

let blocks : structure_item list =
  List.rev (S.map (fun _representative labels ->
    let valdefs = List.map def_block labels in
    SIValDefs (recursive labels, valdefs)
  ))

let () =
  Report.log (getC 1)
    "The StackLang code comprises %d mutually recursive groups."
    (List.length blocks)

(* -------------------------------------------------------------------------- *)

(* Find out which type declarations we need. This code must be executed
   after the [state] type and the type of every function have been built,
   since this construction process affects the table [used]. Thus, this
   definition must occur after [statetypedef] and after [blocks] above. *)

let celltypedefs =
  CellMap.fold (fun cell _names accu -> celltypedef cell :: accu) !used []

(* -------------------------------------------------------------------------- *)

(* The main program. This is the complete generated parser. *)

(* We disable the following OCaml warnings in the heart of the parser, that is,
   in the [blocks] that correspond to the StackLang program:

     "fragile match" (4)
     "unused data constructor" (37)

   This does not affect the OCaml code fragments written by the user;
   the prelude, postlude, and semantic actions lie outside of this area.
   We could disable other warnings as well if desired. *)

open PlainSyntax

let grammar =
  Front.grammar

let check_position_def =
  match grammar.position with
  | None ->
      []
  | Some m ->
      let m = Located.value m in
      let tpos = tname (m ^ ".t") in
      let check =
        EFun ([ PUnit ],
          EApp (
            EVar "ignore",
            [ ETuple [
                ILConstruction.annotate tpos (EVar (m ^ ".dummy"));
                ILConstruction.annotate (arrow tlexbuf tpos) (EVar (m ^ ".start_pos"));
                ILConstruction.annotate (arrow tlexbuf tpos) (EVar (m ^ ".curr_pos"));
                ILConstruction.annotate (arrow tpos tint) (EVar (m ^ ".offset"));
              ]
            ]
          )
        )
      in
      valdefs [ pdef PWildcard check ]

let program =
  [ SIFunctor (grammar.parameters,

      basics_submodule_def grammar @

      SIFragment grammar.preludes ::

      check_position_def @

      SITypeDefs (`Rec, statetypedef :: celltypedefs @ finaldatadefs) ::

      valdefs (Production.mapx actiondef) @

      valdefs [ printtokendef; assertfalsedef ] @

      if1 Settings.trace (valdef discarddef) @

      valdefs counterdefs @

      SIInclude (MStruct (
        SIAttribute ("ocaml.warning", "-4-37") ::
        blocks
      )) ::

      valdefs (StringMap.fold entrydef program.entry []) @

      SIFragment grammar.postludes ::

      []

  )]

end (* Run *)

(* -------------------------------------------------------------------------- *)

(* Wrap up. *)

let compile program =
  Time.time "StackLang: compiling down to IL" @@ fun () ->
  let module R = Run (struct let program = program end) in
  R.program
