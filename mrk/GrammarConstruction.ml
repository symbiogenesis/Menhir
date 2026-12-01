(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

open PureSyntax

module Make
(G : sig
  val grammar: grammar
end)
(X : sig
  val topological_numbering: bool
end)
() = struct

open G

(* -------------------------------------------------------------------------- *)

(* [index] indexes a list of (distinct) strings, that is, assigns an
   integer index to each string and builds mappings both ways between
   strings and indices. *)

(* The order of the list is respected: the [i]-th element of the list
   [strings] receives the index [i]. *)

let index (strings : string list) : int * string array * int StringMap.t =
  let name = Array.of_list strings
  and n, map = List.fold_left (fun (n, map) s ->
    n+1, StringMap.add s n map
  ) (0, StringMap.empty) strings in
  assert (StringMap.cardinal map = n);
  n, name, map

(* -------------------------------------------------------------------------- *)

(* Nonterminal symbols. *)

module Nonterminal = struct

  type t = int

  (* Determine how many nonterminals we have, and build mappings both ways
     between names and indices. For each user start symbol [S], an internal
     start symbol [S'] is created. No name collision is possible because the
     quote character ['] cannot occur in the name of a symbol. *)

  let new_start_nonterminals =
    StringSet.fold (fun symbol ss -> (symbol ^ "'") :: ss) grammar.start_symbols []

  let original_nonterminals =
    nonterminals grammar

  let start =
    List.length new_start_nonterminals

  let (n : int), (name : string array), (map : int StringMap.t) =
    index (new_start_nonterminals @ original_nonterminals)

  let is_internal_start nt =
    nt < start

  let is_user_start nt =
    StringSet.mem name.(nt) grammar.start_symbols

  let lookup symbol =
    StringMap.find symbol map

  let print normalize nt =
    if normalize then
      MString.normalize name.(nt)
    else
      name.(nt)

  include Fix.Numbering.OperationsForIntSegment(struct let n = n end)

  let[@inline] iterx f =
    MInt.iterij start n f

  let[@inline] foldx f accu =
    MInt.foldij start n f accu

  let[@inline] mapx f =
    MInt.mapij start n f

  let positions : t -> Range.ranges =
    tabulate @@ fun nt ->
    if is_internal_start nt then []
    else (StringMap.find name.(nt) grammar.rules).positions

  let[@inline] iter_internal_start f =
    MInt.iteri start f

  (* Build a list of the user start symbols and sort it, so that
     elements appear in the correct order. *)

  let user_start_symbols =
    grammar.start_symbols
    |> StringSet.elements
    |> List.map lookup
    |> List.sort Int.compare

end (* Nonterminal *)

(* Sets and maps of nonterminal symbols. *)

module NonterminalMap =
  IntMap.Make(Nonterminal)()

module NonterminalSet =
  NonterminalMap.Domain

(* -------------------------------------------------------------------------- *)

(* Terminal symbols. *)

module Terminal = struct

  type t = int

  (* Determine how many terminals we have and build mappings
     both ways between names and indices. A new terminal "#"
     is created. A new terminal "error" is created. The fact
     that the integer code assigned to the terminal "#"
     is the last one is exploited in the table-based back-end.
     (The right-most row of the action table is not created.)

     Pseudo-tokens (used in %prec declarations, but never
     declared using %token) are filtered out. *)

  (* In principle, the number of the [error] token is irrelevant.
     It is currently 0, but we do not rely on that. *)

  let (n : int), (name : string array), (map : int StringMap.t) =
    index ("error" :: tokens grammar @ [ "#" ])

  let lookup name =
    StringMap.find name map

  include Fix.Numbering.OperationsForIntSegment(struct let n = n end)

  let print t =
    name.(t)

  let sharp =
    lookup "#"

  let error =
    lookup "error"

  let special t =
    t = sharp || t = error

  let real t =
    t <> sharp && t <> error

  let eof =
    try
      Some (lookup "EOF")
    with Not_found ->
      None

  let default = (* applicable to [error] and [#] *)
    {
      tk_precedence    = UndefinedPrecedence;
      tk_associativity = UndefinedAssoc;
      tk_is_declared   = true;
    }

  let properties =
    Array.init n @@ fun t ->
    try
      StringMap.find name.(t) grammar.tokens
    with Not_found ->
      assert (special t);
      default

  let associativity t =
    properties.(t).tk_associativity

  let () =
    assert (sharp = n - 1)

  let[@inline] iterx f =
    MInt.iteri sharp f

  let[@inline] foldx f accu =
    MInt.foldi sharp f accu

  let[@inline] mapx f =
    MInt.mapi sharp f

  let[@inline] initx f =
    MInt.initi sharp f

  let () =
    assert (error = 0)

  let[@inline] iter_real f =
    MInt.iterij 1 sharp f

  let[@inline] fold_real f accu =
    MInt.foldij 1 sharp f accu

  let[@inline] map_real f =
    MInt.mapij 1 sharp f

end (* Terminal *)

let associativity = Terminal.associativity

(* -------------------------------------------------------------------------- *)

(* Maps of terminal symbols. *)

module TerminalMap =
  IntMap.Make(Terminal)()

(* Sets of terminal symbols are used intensively in the LR(1) construction,
   so it is important that they be as efficient as possible. *)

module TerminalSet = struct

  include TerminalMap.Domain

  let universe =
    Terminal.fold_real add empty

  (* The signature [Bitsets.API.SET] does not offer [of_list],
     so we implement this function here in a naive way. *)

  let of_list ts =
    List.fold_right add ts empty

  let pick f ts =
    let exception Found of Terminal.t in
    match
      iter (fun x -> if f x then raise (Found x)) ts
    with
    | exception Found x -> Some x
    | ()                -> None

  let print ts =
    MString.separated_iter Terminal.print " " (fun f -> iter f ts)

  (* The following definitions aim to define [identify]. *)

  (* [big_max f ts] computes the maximum of the function [f] over the
     set of terminal symbols [ts]. *)

  let big_max (f : elt -> int) (ts : t) : int =
    fold (fun t accu -> max (f t) accu) ts 0

  (* [separator] is a run of underscore characters '_' that is long
     enough so as to guarantee that no terminal symbol contains such
     a run in its name. *)

  let separator : string Lazy.t =
    lazy begin
      let longest_run t = MString.longest_run '_' (Terminal.print t) in
      let k = big_max longest_run universe in
      String.make (k+1) '_'
    end

  (* [identify ts] converts the set of terminal symbols [ts] into
     a valid OCaml identifier. The cardinal of the set is mentioned
     (for informative purposes; it is not required for disambiguation)
     and the symbols are separated using [separator]. *)

  let identify ts =
    String.concat (Lazy.force separator) (
      (* The cardinal: *)
      Printf.sprintf "c%d" (cardinal ts) ::
      (* The symbols: *)
      List.map Terminal.print (elements ts)
    )

  (* The following definitions are used in the computation of FIRST sets
     below. They are not exported outside of this file. *)

  type property =
    t

  let bottom =
    empty

  let is_maximal _ =
    false

  let leq_join =
    union

end (* TerminalSet *)

(* -------------------------------------------------------------------------- *)

(* Symbols. *)

module Symbol = struct

  type t =
    | N of Nonterminal.t
    | T of Terminal.t

  let compare sym1 sym2 =
    match sym1, sym2 with
    | N nt1, N nt2 ->
        Nonterminal.compare nt1 nt2
    | T t1, T t2 ->
        Terminal.compare t1 t2
    | N _, T _ ->
        1
    | T _, N _ ->
        -1

  let[@inline] equal sym1 sym2 =
    compare sym1 sym2 = 0

  let[@inline] is_terminal sym =
    match sym with N _ -> false | T _ -> true

  let[@inline] is_nonterminal sym =
    match sym with T _ -> false | N _ -> true

  let lookup name =
    try
      T (Terminal.lookup name)
    with Not_found ->
      try
        N (Nonterminal.lookup name)
      with Not_found ->
        assert false

  let iter f =
    Terminal.iter (fun t -> f (T t));
    Nonterminal.iter (fun nt -> f (N nt))

  let print normalize sym =
    match sym with
    | N nt ->
        Nonterminal.print normalize nt
    | T t ->
        Terminal.print t

  let non_error sym =
    match sym with
    | T t ->
        t <> Terminal.error
    | N _ ->
        true

  let print_array' normalize symbols =
    MString.with_buffer 64 @@ fun b ->
    symbols |> Array.iter @@ fun symbol ->
    Printf.bprintf b " %s" (print normalize symbol)

  let print_array_bullet normalize dot symbols =
    MString.subarray_bullet (print normalize) " " 0 dot "." symbols

  let print_subarray normalize start symbols =
    MString.subarray_bullet (print normalize) " " start (-1) "." symbols

  let print_array normalize symbols =
    print_subarray normalize 0 symbols

  let print_list normalize symbols =
    print_array normalize (Array.of_list symbols)

end (* Symbol *)

(* -------------------------------------------------------------------------- *)

(* Sets of symbols. *)

module SymbolSet = struct

  include Set.Make(Symbol)

  let print normalize symbols =
    Symbol.print_list normalize (elements symbols)

  (* The following definitions are used in the computation of symbolic FOLLOW
     sets below. They are not exported outside of this file. *)

  type property =
    t

  let bottom =
    empty

  let leq =
    subset

  let join =
    union

end (* SymbolSet *)

(* -------------------------------------------------------------------------- *)

(* Maps of symbols. *)

module SymbolMap = struct

  include Map.Make(Symbol)

  let terminals m =
    fold (fun symbol _ ts ->
      match symbol with
      | Symbol.T t -> TerminalSet.add t ts
      | Symbol.N _ -> ts
    ) m TerminalSet.empty

end (* SymbolMap *)

(* -------------------------------------------------------------------------- *)

(* Productions. *)

module Production = struct

  type t =
    int

  (* For every start symbol [S], a new production S' -> S is created.
     It is known as a start production. *)

  (* Count how many productions we have, including the start productions.
     This is [n]. *)

  let n : int =
    let n = StringMap.fold (fun _ rule n ->
      n + List.length rule.branches
    ) grammar.rules 0 in
    n + StringSet.cardinal grammar.start_symbols

  include Fix.Numbering.OperationsForIntSegment(struct let n = n end)

  (* Create a number of uninitialized tables that map a production index to
     information about this production. *)

  let table : (Nonterminal.t * Symbol.t array) array =
    Array.make n (-1, [||])

  let positions : Range.range list array =
    Array.make n []

  let prec_decl : prec_annotation array =
    Array.make n None

  let production_level : production_level array =
    (* The start productions receive a level that pretends that they
       originate in a fictitious "builtin" scope (-1). So, a reduce/reduce
       conflict that involves a start production will not be solved. *)
    let dummy = ProductionLevel (-1, 0) in
    Array.make n dummy

  (* [ntprods] maps a nonterminal symbol to the interval of its productions. *)

  let ntprods : (int * int) array =
    Array.make Nonterminal.n (-1, -1)

  (* Create the start productions, populating the above arrays as appropriate.
     [start] is the number of start productions, therefore also the index of
     the first non-start production. [startprods] is a mapping of the start
     symbols to the corresponding start productions. *)

  let (start : int), (startprods : t NonterminalMap.t) =
    StringSet.fold (fun nonterminal (k, startprods) ->
      let nt = Nonterminal.lookup nonterminal
      and nt' = Nonterminal.lookup (nonterminal ^ "'") in
      table.(k) <- (nt', [| Symbol.N nt |]);
      ntprods.(nt') <- (k, k+1);
      positions.(k) <- Nonterminal.positions nt;
      k+1,
      NonterminalMap.add nt k startprods
    ) grammar.start_symbols (0, NonterminalMap.empty)

  let[@inline] is_start prod =
    prod < start

  let start_production nt =
    try
      NonterminalMap.find nt startprods
    with Not_found ->
      assert false (* [nt] is not a start symbol *)

  (* We are now about to enumerate and number the non-start productions. *)

  let foreach_rule : (string -> rule -> 's -> 's) -> 's -> 's =
    (* An arbitrary ordering. *)
    fun yield s -> StringMap.fold yield grammar.rules s

  let foreach_rule : (string -> rule -> 's -> 's) -> 's -> 's =
    if X.topological_numbering then
      match PureSyntax.topological_ordering grammar with
      | None ->
          (* The grammar is cyclic. Abandon silently. *)
          foreach_rule
      | Some nts ->
          (* A topological ordering. *)
          fun yield s ->
            List.fold_left (fun s nt ->
              let rule = StringMap.find nt grammar.rules in
              yield nt rule s
            ) s nts
    else
      foreach_rule

  (* Create the non-start productions, populating the above arrays. *)

  let (_ : int) = foreach_rule (fun nonterminal rule k ->
    let nt = Nonterminal.lookup nonterminal in
    let k' = MList.accumulate k rule.branches @@ fun k branch ->
      let rhs = Array.map Symbol.lookup (Array.of_list branch.rhs) in
      table.(k) <- (nt, rhs);
      production_level.(k) <- branch.production_level;
      prec_decl.(k) <- branch.prec_annotation;
      positions.(k) <- [ branch.branch_position ];
      k+1
    in
    ntprods.(nt) <- (k, k');
    k'
  ) start

  (* Accessors. *)

  let[@inline] def prod =
    table.(prod)

  let[@inline] nt prod =
    let nt, _ = table.(prod) in
    nt

  let[@inline] rhs prod =
    let _, rhs = table.(prod) in
    rhs

  let[@inline] length prod =
    Array.length (rhs prod)

  let[@inline] positions prod =
    positions.(prod)

  let[@inline] prec_decl k =
    prec_decl.(k)

  let[@inline] production_level k =
    production_level.(k)

  let get_start prod =
    assert (is_start prod);
    match (rhs prod).(0) with
    | Symbol.N nt ->
        nt
    | Symbol.T _ ->
        assert false

  let test_start prod =
    if is_start prod then Some (get_start prod) else None

  let error_free prod =
    MArray.for_all Symbol.non_error (rhs prod)

  (* Printing a production. *)

  let print prod =
    assert (not (is_start prod));
    let nt, rhs = table.(prod) in
    let nt = Nonterminal.print false nt in
    if Array.length rhs = 0 then
      (* Avoid producing a trailing space. *)
      Printf.sprintf "%s ->" nt
    else
      Printf.sprintf "%s -> %s" nt
        (Symbol.print_subarray false 0 rhs)

  let describe gerund prod =
    match test_start prod with
    | Some nt ->
        let ending = if gerund then "ing" else "" in
        Printf.sprintf "accept%s %s" ending (Nonterminal.print false nt)
    | None ->
        let ending = if gerund then "ing" else "e" in
        Printf.sprintf "reduc%s production %s" ending (print prod)

  (* Iteration. *)

  let[@inline] iterx f =
    MInt.iterij start n f

  let[@inline] foldx f accu =
    MInt.foldij start n f accu

  let[@inline] mapx f =
    MInt.mapij start n f

  let[@inline] productions nt =
    let k, k' = ntprods.(nt) in
    MInt.interval k k'

  let[@inline] iternt nt f =
    let k, k' = ntprods.(nt) in
    MInt.iterij k k' f

  let[@inline] foldnt nt f accu =
    let k, k' = ntprods.(nt) in
    MInt.foldij k k' f accu

  let[@inline] mapnt nt f =
    let k, k' = ntprods.(nt) in
    MInt.mapij k k' f

end (* Production *)

let prec_decl = Production.prec_decl
let production_level = Production.production_level

(* -------------------------------------------------------------------------- *)

(* Maps of productions. *)

module ProductionMap = struct

  include Patricia

  (* Iteration over the start productions only. *)

  let[@inline] start f =
    MInt.foldi Production.start (fun prod m ->
      add prod (f prod) m
    ) empty

end (* ProductionMap *)

(* -------------------------------------------------------------------------- *)

(* Reduction tables. *)

module Reductions = struct

  type t =
    Production.t list TerminalMap.t

  type reverse =
    TerminalSet.t ProductionMap.t

  (* In [reverse], the terminal symbols are enumerated by decreasing order,
     so that each of them is inserted at the front of a set of terminal
     symbols. For sparse bit sets, this is the cheapest order of insertion
     (see [IntMap.Make.domain]). The result does not depend on this order. *)

  let reverse (reductions : t) : reverse =
    TerminalMap.fold_rev (fun t prods accu ->
      List.fold_left (fun accu prod ->
        let ts =
          try
            ProductionMap.find prod accu
          with Not_found ->
            TerminalSet.empty
        in
        ProductionMap.add prod (TerminalSet.add t ts) accu
      ) accu prods
    ) reductions ProductionMap.empty

  let add_reduction prod t reductions =
    TerminalMap.add_cons t prod reductions

  let add_reductions prod ts reductions =
    TerminalSet.fold (add_reduction prod) ts reductions

  let flip (reductions : reverse) : t =
    ProductionMap.fold add_reductions reductions TerminalMap.empty

  let nonempty ts =
    not (TerminalSet.is_empty ts)

  let shift_reduce_conflict_symbols transitions reductions =
    TerminalSet.inter
      (SymbolMap.terminals transitions)
      (TerminalMap.domain reductions)

  let more_than_one _t prods =
    match prods with
    | [] | [_] -> false | _ :: _ :: _ -> true

  let reduce_reduce_conflict_symbols reductions =
    TerminalMap.filter more_than_one reductions
    |> TerminalMap.domain

  let conflict_symbols transitions reductions =
    TerminalSet.union
      (shift_reduce_conflict_symbols transitions reductions)
      (reduce_reduce_conflict_symbols reductions)

  let has_shift_reduce_conflict transitions reductions =
    nonempty (shift_reduce_conflict_symbols transitions reductions)

  let has_reduce_reduce_conflict reductions =
    nonempty (reduce_reduce_conflict_symbols reductions)

  let has_conflict transitions reductions =
    nonempty (conflict_symbols transitions reductions)

  let has_eos_conflict transitions reductions =
    match TerminalMap.find_and_remove Terminal.sharp reductions with
    | exception Not_found ->
        false
    | prods, reductions ->
        assert (prods <> []);
        not (TerminalMap.is_empty reductions) ||
        SymbolMap.exists (fun symbol _ -> Symbol.is_terminal symbol)
          transitions

end (* Reductions *)

(* -------------------------------------------------------------------------- *)

(* Items. *)

module Item = struct

  (* WARNING WARNING WARNING WARNING WARNING WARNING WARNING WARNING *)

  (* The constants [low_bits], [low_limit] and the function [export] are
     duplicated in [lib/InspectionTableInterpreter.ml] and in
     [front/CheckGrammar.ml]. Do not modify them at all, or modify them
     everywhere in a consistent manner. *)

  type t = int

  let low_bits =
    10 (* have you read the above warning? *)

  let low_limit =
    1 lsl low_bits

  let equal =
    Int.equal

  let[@inline] import (prod, pos) =
    assert (0 <= pos && pos <= Production.length prod);
    assert (pos < low_limit);
    (Production.encode prod) lsl low_bits + pos

  let[@inline] export item =
    Production.decode (item lsr low_bits),
    item mod low_limit

  let[@inline] marshal item =
    item

  let is_start item =
    let prod, pos = export item in
    Production.is_start prod && pos = 0

  let test_start item =
    let prod, _pos = export item in
    Production.test_start prod

  let get_start item =
    let prod, _pos = export item in
    Production.get_start prod

  let print item =
    let prod, pos = export item in
    let nt = Production.nt prod in
    let rhs = Production.rhs prod in
    Printf.sprintf "%s -> %s"
      (Nonterminal.print false nt)
      (Symbol.print_array_bullet false pos rhs)

  type kind =
    | Shift of Symbol.t * t
    | Reduce of Production.t

  let classify item =
    let prod, pos = export item in
    let rhs = Production.rhs prod in
    let n = Array.length rhs in
    if pos = n then
      Reduce prod
    else
      Shift (rhs.(pos), import (prod, pos + 1))

  module Map =
    IntMap.Unbounded

  module Set =
    Map.Domain

end (* Item *)

(* -------------------------------------------------------------------------- *)

(* Operations on states. *)

module AbstractState = struct

  type 'lookahead t =
    'lookahead Item.Map.t

  let transitions (state : 'a Item.Map.t) : 'a Item.Map.t SymbolMap.t =
    Item.Map.fold (fun item ts transitions ->
      match Item.classify item with
      | Item.Shift (symbol, item') ->
          let items : 'a Item.Map.t =
            try
              SymbolMap.find symbol transitions
            with Not_found ->
              Item.Map.empty
          in
          SymbolMap.add symbol (Item.Map.add item' ts items) transitions
      | Item.Reduce _ ->
          transitions
    ) state SymbolMap.empty

  let reverse_reductions (state : 'a Item.Map.t) : 'a ProductionMap.t =
    Item.Map.fold (fun item ts accu ->
      match Item.classify item with
      | Item.Reduce prod ->
          assert (not (ProductionMap.mem prod accu));
          ProductionMap.add prod ts accu
      | Item.Shift _ ->
          accu
    ) state ProductionMap.empty

end (* AbstractState *)

(* -------------------------------------------------------------------------- *)

(* Concrete syntax trees. *)

module CST = struct

  type cst =
    | CstTerminal of Terminal.t
    | CstNonTerminal of Production.t * cst array
    | CstError
    | CstDisj of Nonterminal.t * cst list

  let unNT (cst : cst) : Nonterminal.t =
    match cst with
    | CstNonTerminal (prod, _) ->
        Production.nt prod
    | CstDisj (nt, _) ->
        nt
    | CstTerminal _
    | CstError ->
        assert false

  let asDisj (cst : cst) : cst list =
    match cst with
    | CstNonTerminal _ ->
        [cst]
    | CstDisj (_, disjuncts) ->
        disjuncts
    | CstTerminal _
    | CstError ->
        assert false

  let notDisj (cst : cst) : bool =
    match cst with CstDisj _ -> false | _ -> true

  let disj nt cst1 cst2 =
    assert (unNT cst1 = nt);
    assert (unNT cst2 = nt);
    let disjuncts1 = asDisj cst1 in
    assert (notDisj cst2);
    CstDisj (nt, cst2 :: disjuncts1)

  open PPrint

  let rec build : cst -> document = function
    | CstTerminal tok ->
        string (Terminal.print tok)
    | CstNonTerminal (prod, csts) ->
        brackets (
          group (
            string (Nonterminal.print false (Production.nt prod)) ^^
            colon ^^
            group (
              nest 2 (
                Array.fold_left (fun doc cst ->
                  doc ^/^ build cst
                ) empty csts
              )
            ) ^^
            break 0
          )
        )
    | CstError ->
        string "error"
    | CstDisj (_nt, csts) ->
        braces (group (nest 2 (
          concat_map (fun cst -> build cst ^^ break 0) csts
        )))

  let show f cst =
    ToChannel.pretty 0.8 80 f (build cst)

end (* CST *)

(* -------------------------------------------------------------------------- *)

(* Properties of the grammar. *)

let grammar_uses_error_token () =
  MRef.with_state false @@ fun used ->
  Production.iterx @@ fun prod ->
  if not (Production.error_free prod) then
    used := true

(* -------------------------------------------------------------------------- *)

(* Grammar analyses. *)

module G = struct
  type nonterminal = Nonterminal.t
  type terminal = Terminal.t
  type symbol = Symbol.t
  type production = Production.t
  let classify symbol =
    match symbol with Symbol.N nt -> `N nt | Symbol.T t -> `T t
  let rhs = Production.rhs
  let productions = Production.productions
  let ignore _prod = false
end

module G_WithoutErrorProductions = struct
  include G
  let ignore prod = not (Production.error_free prod)
end

module NONEMPTY =
  GenericAnalysis.Make
    (Fix.Glue.ArraysAsImperativeMaps(Nonterminal))
    (Fix.Prop.Boolean)
    (G)
    (struct
      let shortcut _nt = None
      let terminal _ = true
      let disjunction p q = p || q()
      let conjunction _ p q = p && q()
      let epsilon = true
    end)

module NULLABLE =
  GenericAnalysis.Make
    (Fix.Glue.ArraysAsImperativeMaps(Nonterminal))
    (Fix.Prop.Boolean)
    (G)
    (struct
      let shortcut _nt = None
      let terminal _ = false
      let disjunction p q = p || q()
      let conjunction _ p q = p && q()
      let epsilon = true
    end)

module FIRST =
  GenericAnalysis.Make
    (Fix.Glue.ArraysAsImperativeMaps(Nonterminal))
    (TerminalSet)
    (G)
    (struct
      let shortcut _nt = None
      let terminal = TerminalSet.singleton
      let disjunction p q = TerminalSet.union p (q())
      let conjunction symbol p q =
        if NULLABLE.symbol symbol then
          TerminalSet.union p (q())
        else
          p
      let epsilon = TerminalSet.empty
    end)

module MINIMAL =
  GenericAnalysis.Make
    (Fix.Glue.ArraysAsImperativeMaps(Nonterminal))
    (struct
      include CompletedNatWitness
      type property = Terminal.t t
    end)
    (G_WithoutErrorProductions)
    (struct
      let shortcut _nt = None
      open CompletedNatWitness
      let terminal = singleton
      let disjunction = min_lazy
      let conjunction _ = add_lazy
      let epsilon = epsilon
    end)

module GENERATES_NONEMPTY_WORD =
  GenericAnalysis.Make
    (Fix.Glue.ArraysAsImperativeMaps(Nonterminal))
    (Fix.Prop.Boolean)
    (G_WithoutErrorProductions)
    (struct
      let shortcut _nt = None
      let terminal _t = true
      let disjunction p q = p || q()
      let conjunction _ p q = p || q()
      let epsilon = false
    end)

let generates_nonempty_word symbol : bool =
  GENERATES_NONEMPTY_WORD.symbol symbol

module Graph = struct
  type node = Nonterminal.t
  let n = Nonterminal.n
  let index nt = nt
  let iter = Nonterminal.iter
  let labeled_successors yield nt =
    Production.iternt nt @@ fun prod ->
    let rhs = Production.rhs prod in
    rhs |> Array.iteri @@ fun i symbol ->
    match symbol with
    | Symbol.T _   -> ()
    | Symbol.N nt' ->
        let gnw =
          rhs |> MArray.existsi @@ fun j symbol ->
          i <> j && generates_nonempty_word symbol
        in
        yield gnw nt'
  let successors yield nt =
    labeled_successors (fun _gnw nt' -> yield nt') nt
end

let unbounded : bool array Lazy.t =
  lazy (
    let unbounded = Array.make Nonterminal.n false in
    let module T = Fix.SCC.Run(Graph) in
    let () =
      Graph.iter @@ fun nt ->
      nt |> Graph.labeled_successors @@ fun gnw nt' ->
      if gnw && T.representative nt = T.representative nt' then
        T.scc (T.representative nt) |> List.iter @@ fun nt ->
        unbounded.(nt) <- true
    in
    unbounded
  )

let unbounded nt : bool =
  (Lazy.force unbounded).(nt)

module MAXIMAL =
  GenericAnalysis.Make
    (Fix.Glue.ArraysAsImperativeMaps(Nonterminal))
    (NatInfinityMax)
    (G_WithoutErrorProductions)
    (struct
      open NatInfinityMax
      let shortcut nt = if unbounded nt then Some infinity else None
      let terminal _t = finite 1
      let disjunction = max_lazy
      let conjunction _ = add_lazy
      let epsilon = bottom
    end)

module FOLLOW (P : sig
  include Fix.MINIMAL_SEMI_LATTICE
  val bottom: property
  val terminal: Terminal.t -> property
  val first: Production.t -> int -> property
end) = struct

  module M =
    Fix.Glue.ArraysAsImperativeMaps(Nonterminal)

  module C =
    LatticeInequalities.Make(M)(P)()

  let () =
    let sharp = P.terminal Terminal.sharp in
    Nonterminal.iter_internal_start @@ fun nt ->
    C.source sharp nt

  let () =
    Production.iter @@ fun prod ->
    let nt1, rhs = Production.def prod in
    rhs |> Array.iteri @@ fun i symbol ->
    match symbol with
    | Symbol.T _ ->
        ()
    | Symbol.N nt2 ->
        let nullable = NULLABLE.production_suffix prod (i+1)
        and first = P.first prod (i+1) in
        C.source first nt2;
        if nullable then
          C.edge nt1 nt2

  module S =
    C.Solve()

  let follow (nt : Nonterminal.t) : P.property =
    Option.value (S.solution nt) ~default:P.bottom

end (* FOLLOW *)

let follow : (Nonterminal.t -> TerminalSet.t) Lazy.t =
  lazy (
    let module F = FOLLOW(struct
      include TerminalSet
      let terminal = singleton
      let first = FIRST.production_suffix
    end) in
    F.follow
  )

let follow (nt : Nonterminal.t) : TerminalSet.t =
  (Lazy.force follow) nt

let tfollow : TerminalSet.t array Lazy.t =
  lazy (
    let tfollow = Array.make Terminal.n TerminalSet.empty in
    let () =
      Production.iter @@ fun prod ->
      let nt1, rhs = Production.def prod in
      rhs |> Array.iteri @@ fun i symbol ->
      match symbol with
      | Symbol.N _ ->
          ()
      | Symbol.T t2 ->
          let nullable = NULLABLE.production_suffix prod (i+1)
          and first = FIRST.production_suffix prod (i+1) in
          tfollow.(t2) <- TerminalSet.union first tfollow.(t2);
          if nullable then
            tfollow.(t2) <- TerminalSet.union (follow nt1) tfollow.(t2)
    in
    tfollow
  )

let tfollow t =
  (Lazy.force tfollow).(t)

let sfirst prod i =
  let rhs = Production.rhs prod in
  let n = Array.length rhs in
  let rec loop i =
    if i = n then
      SymbolSet.empty
    else
      let sym = rhs.(i) in
      SymbolSet.union
        (SymbolSet.singleton sym)
        (if NULLABLE.symbol sym then loop (i + 1) else SymbolSet.empty)
  in
  loop i

let sfollow : (Nonterminal.t -> SymbolSet.t) Lazy.t =
  lazy (
    let module F = FOLLOW(struct
      let bottom = SymbolSet.bottom
      include Fix.Glue.MinimalSemiLattice(SymbolSet)
      let terminal t = SymbolSet.singleton (Symbol.T t)
      let first = sfirst
    end) in
    F.follow
  )

let sfollow (nt : Nonterminal.t) : SymbolSet.t =
  (Lazy.force sfollow) nt

type explanation =
  | EObvious
  | EFirst of Terminal.t * Nonterminal.t
  | ENullable of Symbol.t list * explanation

let explain (t : Terminal.t) (rhs : Symbol.t array) (i : int) =
  let n = Array.length rhs in
  let rec loop i =
    assert (i < n);
    let symbol = rhs.(i) in
    match symbol with
    | Symbol.T t' ->
        assert (Terminal.equal t t');
        EObvious
    | Symbol.N nt ->
        if TerminalSet.mem t (FIRST.nonterminal nt) then
          EFirst (t, nt)
        else begin
          assert (NULLABLE.nonterminal nt);
          match loop (i + 1) with
          | ENullable (symbols, e) ->
              ENullable (symbol :: symbols, e)
          | e ->
              ENullable ([ symbol ], e)
        end
  in
  loop i

let rec convert (e : explanation) : string =
  match e with
  | EObvious ->
      ""
  | EFirst (t, nt) ->
      Printf.sprintf "%s can begin with %s"
        (Nonterminal.print false nt)
        (Terminal.print t)
  | ENullable (symbols, e) ->
      let e = convert e in
      Printf.sprintf "%s can vanish%s%s"
        (Symbol.print_list false symbols)
        (if e = "" then "" else " and ")
        e

module Analysis = struct

  let nonempty = NONEMPTY.nonterminal
  let nullable = NULLABLE.nonterminal
  let nullable_symbol = NULLABLE.symbol
  let first = FIRST.nonterminal
  let first_symbol = FIRST.symbol

  let nullable_first prod i =
    NULLABLE.production_suffix prod i,
    FIRST.production_suffix prod i

  let nullable_first =
    Production.tabulate @@ fun prod ->
    MArray.tabulate (Production.length prod + 1) @@ fun i ->
    nullable_first prod i

  let explain_first t prod i =
    convert (explain t (Production.rhs prod) i)

  let follow = follow
  let tfollow = tfollow
  let sfollow = sfollow

  let minimal' nt =
    MINIMAL.nonterminal nt

  let minimal nt =
    CompletedNatWitness.to_int (MINIMAL.nonterminal nt)

  let minimal_prod prod i =
    assert (0 <= i && i <= Production.length prod);
    CompletedNatWitness.to_int (MINIMAL.production_suffix prod i)

  let maximal nt =
    NatInfinityMax.to_int (MAXIMAL.nonterminal nt)

  let maximal_prod prod i =
    assert (0 <= i && i <= Production.length prod);
    NatInfinityMax.to_int (MAXIMAL.production_suffix prod i)

end (* Analysis *)

(* -------------------------------------------------------------------------- *)

(* %on_error_reduce declarations. *)

module OnErrorReduce = struct

  let declarations : on_error_reduce_level StringMap.t =
    grammar.on_error_reduce

  let print (nt : Nonterminal.t) : string =
    Nonterminal.print false nt

  let lookup (nt : string) : Nonterminal.t =
    try
      Nonterminal.lookup nt
    with Not_found ->
      assert false

  let reduce prod =
    let nt = Production.nt prod in
    StringMap.mem (print nt) declarations

  let iter f =
    declarations |> StringMap.iter @@ fun nt _prec ->
    f (lookup nt)

  let preferable prod1 prod2 =
    assert (prod1 <> prod2);
    let nt1 = Production.nt prod1
    and nt2 = Production.nt prod2 in
    nt1 <> nt2 &&
    let prec1, prec2 =
      try
        StringMap.find (print nt1) declarations,
        StringMap.find (print nt2) declarations
      with Not_found ->
        assert false
    in
    match production_order prec1 prec2 with
    | Gt -> true
    | Lt -> false
    | Eq | Incomparable -> false

end (* OnErrorReduce *)

(* -------------------------------------------------------------------------- *)

(* Pure sentence facilities. *)

module Sentence = struct

  type sentence =
    Nonterminal.t option * Terminal.t list

  let start (nto, _terminals) =
    Option.get nto

  open Printf

  let print_abstract (nto, terminals) : string =
    MString.with_buffer 128 @@ fun b ->
    Option.iter (fun nt ->
      bprintf b "%s: " (Nonterminal.print false nt)
    ) nto;
    let separator = MString.this_then_that "" " " in
    List.iter (fun t ->
      bprintf b "%s%s" (separator()) (Terminal.print t)
    ) terminals;
    bprintf b "\n"

end (* Sentence *)

(* -------------------------------------------------------------------------- *)

(* Information messages. *)

let info c =
  Report.log c
    "Grammar has %d nonterminal symbols, among which %d start symbols."
    (Nonterminal.n - Production.start) Production.start;
  Report.log c
    "Grammar has %d terminal symbols."
    (Terminal.n - 2);
  Report.log c
    "Grammar has %d productions."
    (Production.n - Production.start)

(* -------------------------------------------------------------------------- *)

(* Errors and warnings. *)

let check_start_symbol c =
  Nonterminal.user_start_symbols |> List.iter @@ fun nt ->
  if not (Analysis.nonempty nt) then
    Report.signal c (Nonterminal.positions nt)
      "%s generates the empty language."
      (Nonterminal.print false nt);
  if TerminalSet.is_empty (Analysis.first nt) then
    Report.signal c (Nonterminal.positions nt)
      "%s generates the language {epsilon}."
      (Nonterminal.print false nt)

let warn_empty_symbol c =
  Nonterminal.iterx @@ fun nt ->
  if not (Analysis.nonempty nt) then
    Report.warning c (Nonterminal.positions nt)
      "%s generates the empty language."
      (Nonterminal.print false nt)

(* -------------------------------------------------------------------------- *)

(* Dumping the results of the analyses. *)

let dump_nullable c =
  if Report.live c then
    Nonterminal.iterx @@ fun nt ->
    Report.log c "nullable(%s) = %b"
      (Nonterminal.print false nt)
      (Analysis.nullable nt)

let dump_first c =
  if Report.live c then
    Nonterminal.iterx @@ fun nt ->
    Report.log c "first(%s) = %s"
      (Nonterminal.print false nt)
      (TerminalSet.print (Analysis.first nt))

let dump_minimal c =
  if Report.live c then
    Nonterminal.iterx @@ fun nt ->
    Report.log c "minimal(%s) = %s"
      (Nonterminal.print false nt)
      (CompletedNatWitness.print Terminal.print (Analysis.minimal' nt))

let dump_maximal c =
  if Report.live c then
    Nonterminal.iterx @@ fun nt ->
    let p = Analysis.maximal nt in
    Report.log c "maximal(%s) = %s"
      (Nonterminal.print false nt)
      (if p = max_int then "infinity" else string_of_int p)

let dump_follow c =
  if Report.live c then
    Nonterminal.iterx @@ fun nt ->
    Report.log c "follow(%s) = %s"
      (Nonterminal.print false nt)
      (TerminalSet.print (Analysis.follow nt))

let dump_tfollow c =
  if Report.live c then
    Terminal.iter @@ fun t ->
    Report.log c "follow(%s) = %s"
      (Terminal.print t)
      (TerminalSet.print (Analysis.tfollow t))

let dump_sfollow c =
  if Report.live c then
    Nonterminal.iterx @@ fun nt ->
    Report.log c "sfollow(%s) = %s"
      (Nonterminal.print false nt)
      (SymbolSet.print false (Analysis.sfollow nt))

(* -------------------------------------------------------------------------- *)

end (* Make *)
