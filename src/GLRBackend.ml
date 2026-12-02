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
open ILConstruction
open Grammar
let grammar = Front.grammar
open IL
open Channels
open PlainSyntax

module TokenType =
  TokenType.Make(Settings)
open TokenType

module Basics =
  Interface.Basics(Settings)
open Basics

module Conventions =
  Conventions.Make(Grammar)(Settings)
open Conventions

let runtimelib =
  "MenhirGLR"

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

let runtimelib_module m =
  runtimelib ^ "." ^ m

let qualified m x =
  runtimelib_module m ^ "." ^ x

let glr_make_packed =
  qualified "GLR" "MakePacked"

let input_create =
  qualified "Input" "create"

let input_create_nopos =
  qualified "Input" "create_nopos"

let lookahead_terminal =
  qualified "Input" "lookahead_terminal"

let fsemv =
  qualified "GSS" "semv"

let fnode =
  qualified "GSS" "node"

let fdate =
  qualified "GSS" "date"

let c_path_cons =
  qualified "Path" "Edge"

let c_path_nil =
  qualified "Path" "Empty"

let start_position =
  qualified "Input" "start_position"

let end_position =
  qualified "Input" "end_position"

let tinput ty =
  TypApp (qualified "Input" "input", [ty])

let entry =
  interpreter_submodule_name ^ ".start"

let staticVersion =
  runtimelib ^ ".StaticVersion"

(* The following are names of internal sub-modules. *)

let tables =
  "Tables"

(* Date variables and position variables. *)

let date_var i =
  prefix (sprintf "date_%d" i)

(* The following function calls invoke [MenhirGLR.Input.start_position] or
   [MenhirGLR.Input.end_position] to convert the date variable [date_var i]
   into a position. *)

let convert_startp (input : var) (i : int) : expr =
  eapp (EVar start_position) [ EVar input; EVar (date_var i)]

let convert_endp (input : var) (i : int) : expr =
  eapp (EVar end_position) [ EVar input; EVar (date_var i)]

(* -------------------------------------------------------------------------- *)

(* Code generation for semantic actions. *)

(* [edge_pattern prod i] constructs a pattern that matches a GSS edge.
   This edge corresponds to the [i]-th element in the right-hand side
   of the production [prod]. The pattern binds the semantic-value
   variable [ids.(i)] and/or the date variable [date_var i] as needed. *)

let edge_pattern prod i ~need_semv ~need_date : pattern =
  let ids = Production.identifiers prod in
  match need_semv, need_date with
  | true, true ->
      PRecord [ (* edge *)
        fsemv, PVar ids.(i);
        fnode, PRecord [ (* node *)
          fdate, PVar (date_var i)
        ]
      ]
  | true, false ->
      PRecord [ (* edge *)
        fsemv, PVar ids.(i)
      ]
  | false, true ->
      PRecord [ (* edge *)
        fnode, PRecord [ (* node *)
          fdate, PVar (date_var i)
        ]
      ]
  | false, false ->
      PWildcard

(* [path_cons_pattern prod i tail] constructs a pattern that matches a
   subpath. This subpath corresponds to the production suffix defined by
   [prod] and [i]. It is assumed that [tail] is the pattern that corresponds
   to the suffix defined by [prod] and [i+1]. *)

let path_cons_pattern prod i ~need_semv ~need_date (tail : pattern) : pattern =
  PData (c_path_cons, [
    edge_pattern prod i ~need_semv ~need_date;
    tail
  ])

(* [path_nil_pattern n] constructs a pattern that matches an empty subpath.
   This subpath corresponds to an empty production suffix. *)

let path_nil_pattern n ~need_date : pattern =
  if need_date then
    PData (c_path_nil, [
      PRecord [ (* node *)
        fdate, PVar (date_var n)
      ]
    ])
  else
    PData (c_path_nil, [ PWildcard ])

(* [filter action posbindings] filters the list [posbindings] by keeping only
   the bindings (of position variables) that the semantic action [action]
   actually needs. *)

(* This lets us save the expensive function calls that convert dates to
   positions, and save also the cost of reading the dates from memory,
   as the OCaml compiler will see that the date variables are unused. *)

let filter action (posbindings : (var * expr) list) : (pattern * expr) list =
  let needed = Action.posvars action in
  let needed (x, _e) = StringSet.mem x needed in
  posbindings
  |> List.filter needed
  |> List.map (fun (x, e) -> (PVar x, e))

let action_helper_name prod =
  prefix (sprintf "action_%d" (Production.encode prod))

let production_action_info prod =
  assert (not (Production.is_start prod));
  let nt, rhs = Production.def prod
  and ids = Production.identifiers prod
  and n = Production.length prod
  and action = Production.action prod in
  let vars = Action.vars action
  and posvars = Action.posvars action in
  let need_semv i = StringSet.mem ids.(i) vars in
  let need_date j =
    if n = 0 then
      StringSet.mem beforeendp posvars
    else if j = 0 then
      StringSet.mem beforeendp posvars || StringSet.mem (startpos ids 0) posvars
    else if j = n then
      StringSet.mem (endpos ids (n - 1)) posvars
    else
      StringSet.mem (endpos ids (j - 1)) posvars || StringSet.mem (startpos ids j) posvars
  in
  let semv_params =
    List.filter need_semv (List.init n (fun i -> i))
  and date_params =
    List.filter need_date (List.init (n + 1) (fun j -> j))
  in
  let input = prefix "input" in
  let posbindings : (var * expr) list =
    (beforeendp, convert_endp input 0) ::
    List.init n (fun i -> startpos ids i, convert_startp input i) @
    List.init n (fun i -> endpos ids i,   convert_endp input (i+1))
  in
  let needed_posbindings = filter action posbindings in
  let has_pos = needed_posbindings <> [] in
  nt, rhs, ids, n, action, need_semv, need_date,
  semv_params, date_params, input, needed_posbindings, has_pos

(* [action_helper prod] defines [_menhir_action_<prod>], factoring the
   production's semantic action body so [semantic_action] and [flat_action]
   share one copy without code duplication. *)

let action_helper prod : valdef =
  let nt, rhs, ids, _n, action, _need_semv, _need_date,
      semv_params, date_params, input, needed_posbindings, has_pos =
    production_action_info prod
  in
  let casts =
    List.map (fun i -> bcast ids.(i) (semvtype1 rhs.(i))) semv_params
  in
  let semv_pats = List.map (fun i -> PVar ids.(i)) semv_params in
  let pos_pats =
    if has_pos then PVar input :: List.map (fun j -> PVar (date_var j)) date_params
    else []
  in
  let params =
    match semv_pats @ pos_pats with
    | [] -> [ PUnit ]
    | ps -> ps
  in
  def (action_helper_name prod) @@
  efun params @@
  ecomment (Production.print prod) @@
  blet (
    casts @
    needed_posbindings @
    [ PVar semv, annotate (semvtype nt) (Action.expr action) ]
  ) @@
  ERepr (EVar semv)

(* [semantic_action prod] is the semantic action function for the production
   [prod]. Its parameters are [input], which offers access to the input
   stream, and [path], which offers access to the reduction path, a sequence
   of GSS edges. See [MenhirGLR.GLRAPI]. *)

let semantic_action prod : expr =
  let _nt, rhs, ids, n, _action, need_semv, need_date,
      semv_params, date_params, input, _needed_posbindings, has_pos =
    production_action_info prod
  in
  let path = prefix "path" in

  (* Build a pattern that extracts the desired data out of a GLR path. A path
     is a list of edges, where the head of the list represents the deepest
     edge, that is, the edge that corresponds to the leftmost symbol in the
     right-hand side of the production [prod]. *)

  let (_ : int), pat =
    Array.fold_right (fun _symbol (i, pat) ->
      i - 1,
      path_cons_pattern prod i
        ~need_semv:(need_semv i) ~need_date:(need_date i) pat
    ) rhs (n - 1, path_nil_pattern n ~need_date:(need_date n))
  in

  let semv_args = List.map (fun i -> EVar ids.(i)) semv_params in
  let pos_args =
    if has_pos then EVar input :: List.map (fun j -> EVar (date_var j)) date_params
    else []
  in
  let args =
    match semv_args @ pos_args with
    | [] -> [ EUnit ]
    | es -> es
  in

  (* This is the complete semantic action function. *)
  efun [ PVar input; PVar path ] @@
  ecomment (Production.print prod) @@
  (* Destructure the path. *)
  non_exhaustive_let pat (EVar path) @@
  eapp (EVar (action_helper_name prod)) args

(* [flat_action prod] is the flat-array semantic action function for [prod],
   with signature [token input -> Obj.t array -> int array -> int -> Obj.t]. *)

let flat_action prod : expr =
  let _nt, _rhs, _ids, n, _action, _need_semv, _need_date,
      semv_params, date_params, input, _needed_posbindings, has_pos =
    production_action_info prod
  in
  let semvs = prefix "semvs"
  and dates = prefix "dates"
  and sp = prefix "sp"
  and base = prefix "base" in
  let eadd e1 e2 = eapp (EVar "(+)") [ e1; e2 ]
  and esub e1 e2 = eapp (EVar "(-)") [ e1; e2 ]
  and eunsafe_get arr idx = eapp (EVar "Array.unsafe_get") [ EVar arr; idx ] in
  let offset k =
    if k = 0 then EVar base else eadd (EVar base) (EIntConst k)
  in
  let semv_args =
    List.map (fun i -> eunsafe_get semvs (offset i)) semv_params
  in
  let pos_args =
    if has_pos then
      EVar input :: List.map (fun j -> eunsafe_get dates (offset j)) date_params
    else []
  in
  let body =
    match semv_args @ pos_args with
    | [] ->
        eapp (EVar (action_helper_name prod)) [ EUnit ]
    | args ->
        blet [ PVar base, if n = 0 then EVar sp else esub (EVar sp) (EIntConst n) ] @@
        eapp (EVar (action_helper_name prod)) args
  in
  efun [ PVar input; PVar semvs; PVar dates; PVar sp ] @@
  ecomment (Production.print prod) @@
  body

(* -------------------------------------------------------------------------- *)

(* Table encodings. *)

(* Encodings of entries in the unique action table. *)

let ua_Reduce prod =            (* prod | 01 *)
  ((Production.encode prod) lsl 2) lor 0b01

let ua_Shift s =                (*    s | 10 *)
  ((Lr1.encode s) lsl 2) lor 0b10

let ua_Fork =                   (*        11 *)
  0b11

let ua_Fail =                   (*        00 *)
  0b00

(* Encodings of entries in the default reduction table. *)

(* A default reduction is encoded in the same way as a reduction action in
   the unique action table. Thus, the function [unique_action_code], which is
   generated below, can return an entry of either table without decoding and
   re-encoding it. *)

let dr_DefRed prod =            (* prod | 01 *)
  ua_Reduce prod

let dr_NoDefRed =               (* 0 *)
  0

(* Encodings of entries in the unique action bitmap. A bit is set where the
   unique action table has a significant entry. *)

let uab_Fail = 0

(* Encodings of entries in the shift table. *)

(* The absence of a transition, [s_Fail], is encoded as 0. Such an entry is
   insignificant; it does not appear in the sparse rows that we build. *)

let s_Shift s =                 (* 1 + s *)
  1 + Lr1.encode s

(* Encodings of entries in the shift bitmap. A bit is set, [sb_DoNotFail],
   where the shift table has a significant entry; otherwise, [sb_Fail], the
   bit is 0. *)

(* Encodings of entries in the goto table. *)

(* The absence of a transition, [encode_NoGoto], is encoded as 0. Such an
   entry is insignificant; it does not appear in the sparse rows that we
   build. *)

let encode_Goto node =              (* 1 + node *)
  1 + Lr1.encode node

(* -------------------------------------------------------------------------- *)

(* Table generation. *)

(* The tables whose columns are indexed by terminal symbols do not have a
   column for the special terminal symbol [#], which is never looked up. This
   does not create a gap, because this is the right-most column. For sanity,
   we check this fact here. *)

let width =
  assert (Terminal.encode Terminal.sharp = Terminal.n - 1);
  Terminal.n - 1

(* Instead of evaluating every cell of every two-dimensional table, which
   costs a lookup in the transitions and reductions of a state for each of
   its [width] columns, we enumerate the transitions and reductions of each
   state. This yields the rows of the tables in a sparse form: a row is a
   list of the pairs [(j, v)] such that the entry in column [j] is the
   significant value [v], sorted by increasing column. The entries that do
   not appear in this list are insignificant. *)

type row =
  (int * int) list

let by_column (j1, _) (j2, _) =
  compare (j1 : int) j2

(* [fold_shifts f node accu] enumerates the transitions of the state [node]
   that are labeled with a terminal symbol other than [#]. *)

let fold_shifts f node accu =
  SymbolMap.fold (fun symbol target accu ->
    match symbol with
    | Symbol.T t when not (Terminal.equal t Terminal.sharp) ->
        f t target accu
    | Symbol.T _
    | Symbol.N _ ->
        accu
  ) (Lr1.transitions node) accu

(* [reductions node t] is the list of the productions that the state [node]
   can reduce when the lookahead symbol is [t]. *)

let reductions node t : Production.t list =
  try TerminalMap.find t (Lr1.reductions node) with Not_found -> []

(* The unique action table. *)

(* This table is used by the GLR parser when it runs in deterministic mode.
   It proposes a (shift or reduce) action only when there is a unique such
   action. Otherwise, it proposes nothing; this is encoded by [Fail]. *)

(* This table is essentially identical to the [action] table of the (LR)
   table back-end. *)

(* The entry for the state [node] and the terminal symbol [t] is:

   - [ua_Fail], an insignificant entry, if [node] has a default reduction
     (then this row is never looked up) or if there is no action at all;
   - [ua_Shift target] if there is a transition and no reduction;
   - [ua_Reduce prod] if there is no transition and one reduction;
   - [ua_Fork] if there are several actions. *)

(* [action_row node] is the list of the triples [(j, action, prods)] such
   that the entry in column [j] of the row of the unique action table for the
   state [node] is the significant value [action], and such that [prods] is
   the list of the productions that can be reduced in this state when the
   lookahead symbol is the terminal symbol whose code is [j]. This list is
   sorted by increasing column. *)

let action_row node : (int * int * Production.t list) list =
  if Lr1.has_default_reduction node then
    []
  else
    (* First, the columns where there is a transition. *)
    let row =
      fold_shifts (fun t target row ->
        let prods = reductions node t in
        let action =
          match prods with
          | [] -> ua_Shift target
          | _ :: _ -> ua_Fork
        in
        (Terminal.encode t, action, prods) :: row
      ) node []
    in
    (* Then, the columns where there is no transition. *)
    let transitions = Lr1.transitions node in
    let row =
      TerminalMap.fold (fun t prods row ->
        if Terminal.equal t Terminal.sharp
        || SymbolMap.mem (Symbol.T t) transitions then
          row
        else
          match prods with
          | [] -> row
          | [prod] -> (Terminal.encode t, ua_Reduce prod, prods) :: row
          | _ :: _ :: _ -> (Terminal.encode t, ua_Fork, prods) :: row
      ) (Lr1.reductions node) row
    in
    List.sort (fun (j1, _, _) (j2, _, _) -> compare (j1 : int) j2) row

(* The unique action bitmap reflects which entries in the [unique_action]
   table are significant: a bit is set if and only if the corresponding
   entry is not [ua_Fail]. This justifies that the value [ua_Fail] in the
   unique action table can be considered insignificant. *)

(* The shift table. *)

(* This table proposes a shift action, if there is one; otherwise, it proposes
   nothing. If there is a default reduction, then the row is irrelevant. *)

let shift_row node : row =
  if Lr1.has_default_reduction node then
    []
  else
    fold_shifts (fun t target row ->
      (Terminal.encode t, s_Shift target) :: row
    ) node []
    |> List.sort by_column

(* The shift bitmap reflects which entries in the [shift] table are
   significant: a bit is set if and only if there is a transition. *)

(* The reductions table. *)

(* This table maps a state and a terminal symbol to a list of productions.
   Most of its entries are the empty list, and few distinct lists exist, so
   this table is represented in two parts:

   - the pool is an array of all distinct lists of productions;
   - a sparse table, [reductions_index], maps a state and a terminal symbol to
     an index into the pool. Its significant entries are those of the unique
     action table: indeed, where there is no action at all, there is no
     reduction. Thus, the unique action bitmap also tells which entries of
     this table are significant.

   In the pool, the list at index 0 is empty. This index cannot appear in the
   sparse table, where 0 denotes an insignificant entry; instead, the accessor
   function [reductions], which is defined below, uses it when the bitmap
   indicates that there is no action. The list at index 1 is empty as well;
   it is used where there is an action, but no reduction. *)

(* If there is a default reduction, then this table is not looked up; the
   row of the unique action table is then empty, so an empty list is found. *)

let build_reductions_data action_rows =
  let pool = ref [ [||]; [||] ]
  and size = ref 2
  and indices : (int list, int) Hashtbl.t = Hashtbl.create 1023 in
  (* The indices are assigned in the order in which the lists are discovered,
     which is fixed by the numbering of the states and terminal symbols. *)
  let index (prods : Production.t list) : int =
    match prods with
    | [] ->
        1
    | _ :: _ ->
        let prods = List.map Production.encode prods in
        try
          Hashtbl.find indices prods
        with Not_found ->
          let i = !size in
          size := i + 1;
          pool := Array.of_list prods :: !pool;
          Hashtbl.add indices prods i;
          i
  in
  let rows = Array.make (Array.length action_rows) [] in
  Array.iteri (fun i row ->
    rows.(i) <-
      List.rev (
        List.fold_left (fun accu (j, _action, prods) ->
          (j, index prods) :: accu
        ) [] row
      )
  ) action_rows;
  rows, Array.of_list (List.rev !pool)

(* The goto table. *)

let goto_row node : row =
  SymbolMap.fold (fun symbol target row ->
    match symbol with
    | Symbol.N nt ->
        (Nonterminal.encode nt, encode_Goto target) :: row
    | Symbol.T _ ->
        row
  ) (Lr1.transitions node) []
  |> List.sort by_column

(* The default reductions table. *)

let default_reduction node =
  match Lr1.test_default_reduction node with
  | Some (prod, _) ->
      dr_DefRed prod
  | None ->
      dr_NoDefRed

(* Generate the table definitions. *)

(* The tables that the GLR engine consults are exposed: that is, in addition
   to an accessor function, the packed array itself is published. This
   yields a module that has signature [TableFormat.PACKED_TABLES]. *)

let expose =
  true

(* Build [unique_action_bitmap], [unique_action], and [reductions] inside
   helper functions so that the large intermediate row arrays ([action_rows],
   [unique_action_rows], [reductions_index_rows]) are reclaimed by the GC
   before building [shift] and [goto]. *)

let build_unique_actions action_rows =
  let unique_action_rows : row array =
    Array.map (List.map (fun (j, action, _prods) -> (j, action))) action_rows
  in
  let bitmap =
    prepare_2D_bitmap ~expose "unique action bit" "unique_action_bitmap" ~width
      unique_action_rows ()
  in
  let table =
    marshal_2D_sparse_rows ~expose "unique action" "unique_action" ~width
      unique_action_rows
  in
  bitmap, table

let build_action_tables () =
  let action_rows = Lr1.init action_row in
  let unique_action_bitmap, unique_action = build_unique_actions action_rows in
  let reductions_data = build_reductions_data action_rows in
  unique_action_bitmap, unique_action, reductions_data

(* The accessor function for the reductions table is:

     fun s t ->
       match unique_action_bitmap s t with
       | 0 -> reductions_pool 0
       | _ -> reductions_pool (reductions_index s t)                          *)

let build_reductions (reductions_index_rows, reductions_pool) =
  let index =
    marshal_2D_sparse_rows ~expose "reductions index" "reductions_index" ~width
      reductions_index_rows
  in
  let pool =
    marshal_irregular_2D_array ~expose "reductions" "reductions_pool"
      reductions_pool
  in
  let s, t = "s", "t" in
  index @ pool @ [
    def "reductions" @@
    efun [ PVar s; PVar t ] @@
    ematch (eapp (EVar "unique_action_bitmap") [ EVar s; EVar t ]) [
      branch (PIntConst uab_Fail) (
        eapp (EVar "reductions_pool") [ EIntConst 0 ]
      );
      branch PWildcard (
        eapp (EVar "reductions_pool") [
          eapp (EVar "reductions_index") [ EVar s; EVar t ]
        ]
      )
    ]
  ]

(* The order in which the tables are marshaled determines the order of the
   information messages about their sizes. *)

let unique_action_bitmap, unique_action, reductions =
  let unique_action_bitmap, unique_action, reductions_data =
    build_action_tables ()
  in
  let reductions = build_reductions reductions_data in
  unique_action_bitmap, unique_action, reductions

let shift_bitmap, shift =
  let rows = Lr1.init shift_row in
  let bitmap = prepare_2D_bitmap ~expose "shift bit" "shift_bitmap" ~width rows () in
  let table = marshal_2D_sparse_rows ~expose "shift" "shift" ~width rows in
  bitmap, table

let goto =
  marshal_2D_sparse_rows ~expose "goto" "goto" ~width:Nonterminal.n @@
  Lr1.init goto_row

let default_reduction =
  marshal_1D_array ~expose "default reduction" "default_reduction" @@
  Lr1.init @@ fun node ->
  default_reduction node

let lhs =
  marshal_1D_array ~expose "left-hand side" "lhs" @@
  Production.init @@ fun prod ->
  Nonterminal.encode (Production.nt prod)

let length =
  marshal_1D_array ~expose "length" "length" @@
  Production.init @@ fun prod ->
  Production.length prod

let action_helpers =
  (* Non-start productions only. *)
  Production.mapx action_helper

let semantic_action =
  def "semantic_action" @@
  (* Non-start productions only. *)
  EArray (Production.mapx semantic_action)

let flat_action =
  def "flat_action" @@
  (* Non-start productions only. *)
  EArray (Production.mapx flat_action)

let packed_token_has_value =
  let data =
    Terminal.initx @@ fun tok ->
    match Terminal.ocamltype tok with
    | None -> 0
    | Some _ -> 1
  in
  let bits, text = MenhirLib.PackedIntArray.pack data in
  define_and_measure "packed_token_has_value"
    (ETuple [ EIntConst bits; EStringConst text ])

let needs_positions =
  Production.foldx (fun prod acc ->
    acc || not (StringSet.is_empty (Action.posvars (Production.action prod)))
  ) false
  ||
  Nonterminal.foldx (fun nt acc ->
    match Nonterminal.merge_function nt with
    | Some action -> acc || not (StringSet.is_empty (Action.posvars action))
    | None -> acc
  ) false
  ||
  (match grammar.default_merge with
   | Some mfl -> not (StringSet.is_empty (Action.posvars (Located.value mfl)))
   | None -> false)

(* -------------------------------------------------------------------------- *)

(* Composite accessor functions. *)

(* The GLR engine is a functor, so each access to a table costs an indirect
   function call. The following two functions, which the engine calls at every
   step in deterministic mode, combine several table accesses, so that one
   indirect call suffices; the accessor functions that they refer to are
   known and can be inlined by the OCaml compiler. *)

(* These functions return table entries without decoding them. To avoid any
   dependency on the meaning of arithmetic or comparison operators in the
   scope where the tables are defined, which follows the user's prelude, they
   use only function calls and pattern matching. *)

(* [unique_action_code s input] returns the unique action in the state [s].
   If there is a default reduction, the input stream is not consulted.
   Otherwise the result depends on the lookahead token.

     fun s input ->
       match default_reduction s with
       | 0 ->
           let t = Input.lookahead_terminal input token2terminal in
           begin match unique_action_bitmap s t with
           | 0 -> 0
           | _ -> unique_action s t
           end
       | c ->
           c                                                                  *)

let unique_action_code =
  let s, input, t, c = "s", "input", "t", "c" in
  def "unique_action_code" @@
  efun [ PVar s; PVar input ] @@
  ematch (eapp (EVar "default_reduction") [ EVar s ]) [
    branch (PIntConst dr_NoDefRed) (
      blet [
        PVar t,
        eapp (EVar lookahead_terminal) [ EVar input; EVar "token2terminal" ]
      ] @@
      ematch (eapp (EVar "unique_action_bitmap") [ EVar s; EVar t ]) [
        branch (PIntConst uab_Fail) (EIntConst ua_Fail);
        branch PWildcard (
          eapp (EVar "unique_action") [ EVar s; EVar t ]
        )
      ]
    );
    branch (PVar c) (EVar c)
  ]

(* [goto_prod s prod] returns the entry of the goto table for the state [s]
   and for the left-hand side of the production [prod].

     fun s prod -> goto s (lhs prod)                                          *)

let goto_prod =
  let s, prod = "s", "prod" in
  def "goto_prod" @@
  efun [ PVar s; PVar prod ] @@
  eapp (EVar "goto") [ EVar s; eapp (EVar "lhs") [ EVar prod ] ]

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

(* Generate a mapping of nonterminal symbols to their names. *)

(* This mapping is looked up when the default merge function is invoked. *)

let nt_name =
  prefix "nt_name"

let nt_name_def =
  def nt_name @@
  EArray (
    Nonterminal.map @@ fun nt ->
    EStringConst (Nonterminal.print false nt)
  )

let nt_name_lookup nt =
  EArrayAccess (EVar nt_name, EVar nt)

(* -------------------------------------------------------------------------- *)

(* Generate the main [merge] function. *)

(* The function [merge] has type
   [int -> Obj.t -> Obj.t -> token input -> int -> int Obj.t].

   Its first parameter is (the integer number of) a nonterminal symbol [nt].

   The next two parameters are two semantic values [_v1] and [_v2]
   whose type depends on [nt].

   The next three parameters are the input stream [input] and the start date
   and end date of the input fragment associated with this merge event.

   The result is a semantic value of the same type as [_v1] and [_v2]. *)

module Merge = struct

  (* The parameters of the function [merge]. *)

  let nt, v1, v2, input, date0, date1 =
    prefix "nt", prefix "_v1", prefix "_v2",
    prefix "input", date_var 0, date_var 1

  (* Inside each branch, [date0] and [date1] are used to define [$startpos]
     and [$endpos], as follows. These bindings are emitted only if the merge
     function actually uses the keywords [$startpos] and [$endpos]. *)

  (* In a semantic action, KeywordExpansion expands away [$startpos] and
     [$endpos]. However, KeywordExpansion does not affect %merge functions. *)

  let posbindings : (var * expr) list =
    let open Keyword in
    [ posvar Left WhereStart FlavorPosition, convert_startp input 0;
      posvar Left WhereEnd   FlavorPosition, convert_endp   input 1 ]

  let rec merge () =
    def "merge" @@
    annotate (marrow [ tint; tobj; tobj; tinput ttoken; tint; tint ] tobj) @@
    efun [ PVar nt; PVar v1; PVar v2; PVar input; PVar date0; PVar date1 ] @@
    ematch (EVar nt) @@
    Nonterminal.foldx (fun nt branches ->
      match Nonterminal.merge_function nt with
      | Some action ->
          let branch =
            (* If the symbol [nt] has a %merge function, then generate a
               branch for this symbol. *)
            branch (PIntConst (Nonterminal.encode nt)) @@
            ecomment (Nonterminal.print false nt) @@
            let v = "_v" and ty = semvtype nt in
            blet (
              filter action posbindings @ [
              (* Cast [v1] and [v2] to the type [semvtype nt]. *)
              bcast v1 ty;
              bcast v2 ty;
              (* Apply the user-provided %merge function to [v1] and [v2]. *)
              PVar v, eapp (Action.expr action) [ EVar v1; EVar v2 ]
            ]) @@
            (* Cast the result back from [semvtype nt] to [Obj.t]. *)
            ERepr (annotate (semvtype nt) (EVar v))
          in
          branch :: branches
      | None ->
          branches
    )
    (* In the default branch, call the default merge function. *)
    [ branch PWildcard @@ default_branch() ]

  (* The default branch of the [merge] function. *)

  and default_branch () : expr =
    if CheckMergeFunctions.every_rule_has_merge_fun grammar then
      (* The default branch is dead. *)
      eassertfalse
    else
      match grammar.default_merge with
      | None ->
          (* The default branch is not dead, but the user has not provided
             a default merge function. We warn against this situation, but
             the user can ignore this warning, so we must generate code. *)
          let format =
            "Error: the symbol %s is ambiguous,\n\
             yet no merge function for this symbol has been defined."
          in
          blet [ PUnit, eprintf format [nt_name_lookup nt]] @@
          eassertfalse
      | Some mfl ->
          let action = Located.value mfl in
          (* Apply the user-provided default %merge function to [nt],
             [v1] and [v2]. *)
          blet (filter action posbindings) @@
          eapp (Action.expr action) [ nt_name_lookup nt; EVar v1; EVar v2 ]

end (* Merge *)

(* -------------------------------------------------------------------------- *)

(* The client APIs invoke the interpreter with an appropriate start state. The
   monolithic API uses the function [entry], which performs the entire parsing
   process. *)

(* An entry point to the monolithic API. *)

let monolithic_entry_point state nt ty =
  def (Nonterminal.print true nt) @@
  let lexer, lexbuf, input = "lexer", "lexbuf", "input" in
  let create_fn = if needs_positions then input_create else input_create_nopos in
  efun [ PVar lexer; PVar lexbuf ] @@
  blet [ PVar input, EApp (EVar create_fn, [ EVar lexer; EVar lexbuf ]) ] @@
  annotate (TypTextual ty) @@
  emagic @@
  eapp (EVar entry) [
    EIntConst (Lr1.encode state);
    EVar input
  ]

(* The whole monolithic API. *)

let monolithic_api : IL.valdef list =
  fold_entry (fun _prod state nt t api ->
    monolithic_entry_point state nt t ::
    api
  ) []

(* -------------------------------------------------------------------------- *)

(* A reference to [MenhirGLR.StaticVersion.require_XXXXXXXX]. *)

let versiondef =
  pdef PUnit @@
  EVar (staticVersion ^ ".require_" ^ Version.version)

(* -------------------------------------------------------------------------- *)

(* The generated code. *)

let program =

  [ SIFunctor (grammar.parameters,

    SIComment "This generated code requires the following version of MenhirGLR:" ::
    valdef versiondef ::

    (* Define the internal sub-module [Basics], which contains the definitions
       of the exception [Error] and of the type [token]. Then, include this
       sub-module. This sub-module is used again below, as part of the
       application of the functor [TableInterpreter.Make]. *)

    basics_submodule_def grammar @

    (* In order to avoid hiding user-defined identifiers, only the type
       [token] should be defined above this line. *)

    SIFragment grammar.preludes ::

    (* Define the tables. *)

    SIModuleDef (tables, (* see [TableFormat] *)
      MStruct (

        (* The internal sub-module [Basics] contains the definitions of the
           exception [Error] and of the type [token]. *)
        SIInclude (MVar basics_submodule_name) ::

        (* This is a cascade of non-recursive definitions. An accessor
           function may need to access the table that is defined above it. The
           semantic actions come first so as to avoid a name collision. *)
        List.map valdef (
          action_helpers @
          semantic_action ::
          flat_action ::
          nt_name_def ::
          Merge.merge() ::
          token2terminal ::
          token2value ::
          packed_token_has_value ::
          def "needs_positions"
            (EData ((if needs_positions then "true" else "false"), [])) ::
          def "start" (EIntConst Production.start) ::
          lhs @
          length @
          def "n" (EIntConst Lr1.n) ::
          def "terminal_count" (EIntConst width) ::
          default_reduction @
          unique_action_bitmap @
          unique_action @
          shift_bitmap @
          shift @
          reductions @
          goto @
          unique_action_code ::
          goto_prod ::
          []
        )
      )
    ) ::

    SIModuleDef (interpreter_submodule_name,
      (* Apply the functor [GLR.MakePacked] to the tables. *)
      MApp (MVar glr_make_packed, MVar tables)
    ) ::

    SIValDefs (false, monolithic_api) ::

    SIFragment grammar.postludes ::

  [])]

let () =
  Time.stop start_time "Producing tables and abstract syntax"

end (* Run *)
