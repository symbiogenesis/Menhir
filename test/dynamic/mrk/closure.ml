open MenhirMrk

(* This test compares the closure computations of [LR0Construction], which
   take place in a graph of nonterminal symbols and (during the construction
   of the LR(0) automaton) with symbolic lookahead sets, against a naive
   reference implementation, which follows the textbook definition of the
   closure of a set of LR(1) items, one item at a time. *)

module Check (X : sig
  val name : string
  val grammar : PureSyntax.grammar
end) () = struct

  module G =
    GrammarConstruction.Make
      (struct let grammar = X.grammar end)
      (struct let topological_numbering = false end)
      ()
  open G

  let () =
    let module L = LoopDetection.Make(G) in
    L.detect_cycle MrkAPI.Channel.null

  module Lr0 =
    LR0Construction.Make(G)

  type state =
    TerminalSet.t Item.Map.t

  let equal (s1 : state) (s2 : state) =
    Item.Map.cardinal s1 = Item.Map.cardinal s2 &&
    Item.Map.fold (fun item ts1 accu ->
      accu &&
      match Item.Map.find item s2 with
      | ts2 ->
          TerminalSet.equal ts1 ts2
      | exception Not_found ->
          false
    ) s1 true

  let equal_reductions (r1 : Reductions.reverse) (r2 : Reductions.reverse) =
    ProductionMap.cardinal r1 = ProductionMap.cardinal r2 &&
    ProductionMap.fold (fun prod ts1 accu ->
      accu &&
      match ProductionMap.find prod r2 with
      | ts2 ->
          TerminalSet.equal ts1 ts2
      | exception Not_found ->
          false
    ) r1 true

  let fail what =
    Printf.eprintf "closure test: grammar %s: %s\n%!" X.name what;
    exit 1

  (* [first_nullable rhs i] computes the FIRST set and the nullability of
     the suffix of [rhs] that begins at offset [i], out of the FIRST sets
     and of the nullability of the symbols. *)

  let first_nullable rhs i =
    let first = ref TerminalSet.empty
    and nullable = ref true in
    for j = i to Array.length rhs - 1 do
      if !nullable then begin
        first := TerminalSet.union (Analysis.first_symbol rhs.(j)) !first;
        nullable := Analysis.nullable_symbol rhs.(j)
      end
    done;
    !first, !nullable

  (* [reference state] is the least set of LR(1) items that contains [state]
     and such that if the item [A -> alpha . C beta] is present, with
     lookahead set [ts], then, for every production [C -> gamma], the item
     [C -> . gamma] is present, and its lookahead set contains FIRST(beta),
     and also contains [ts] if [beta] is nullable. *)

  let reference (state : state) : state =
    let current = ref state
    and changed = ref true in
    let add item ts =
      match Item.Map.find item !current with
      | ts' ->
          let ts'' = TerminalSet.union ts ts' in
          if not (TerminalSet.equal ts' ts'') then begin
            current := Item.Map.add item ts'' !current;
            changed := true
          end
      | exception Not_found ->
          current := Item.Map.add item ts !current;
          changed := true
    in
    while !changed do
      changed := false;
      !current |> Item.Map.iter @@ fun item ts ->
      let prod, pos = Item.export item in
      let rhs = Production.rhs prod in
      if pos < Array.length rhs then
        match rhs.(pos) with
        | Symbol.T _ ->
            ()
        | Symbol.N nt ->
            let first, nullable = first_nullable rhs (pos + 1) in
            let ts = if nullable then TerminalSet.union ts first else first in
            Production.iternt nt (fun prod -> add (Item.import (prod, 0)) ts)
    done;
    !current

  let check what (state : state) =
    if not (equal (Lr0.CLR1.closure state) (reference state)) then
      fail what

  (* A supply of distinct lookahead sets. *)

  let terminals =
    Array.of_list (Terminal.fold (fun t ts -> t :: ts) [])

  let lookahead i =
    if i mod 5 = 4 then
      TerminalSet.empty
    else
      let t1 = terminals.(i mod Array.length terminals)
      and t2 = terminals.(i * 7 mod Array.length terminals) in
      TerminalSet.add t1 (TerminalSet.singleton t2)

  let all_items : Item.t list =
    Production.fold (fun prod items ->
      let n = Production.length prod in
      let rec loop pos items =
        if pos > n then items else loop (pos + 1) (Item.import (prod, pos) :: items)
      in
      loop 0 items
    ) []

  (* 1. The kernel of every LR(0) state, with a distinct lookahead set at
        each item. *)

  let () =
    Lr0.iter @@ fun node ->
    let i = ref 0 in
    let state =
      Item.Set.fold (fun item state ->
        incr i;
        Item.Map.add item (lookahead (Lr0.encode node + !i)) state
      ) (Lr0.items node) Item.Map.empty
    in
    check "kernel of an LR(0) state" state

  (* 2. Every singleton state. Many of these items are not kernel items: in
        particular, this includes the items where the bullet is at the
        beginning, which can be reached again through epsilon transitions. *)

  let () =
    all_items |> List.iteri @@ fun i item ->
    check "singleton state" (Item.Map.singleton item (lookahead i))

  (* 3. A few larger arbitrary states, including the state that contains
        every item. *)

  let () =
    for k = 1 to 4 do
      let state, _ =
        List.fold_left (fun (state, i) item ->
          (if i mod k = 0 then Item.Map.add item (lookahead (i + k)) state
           else state),
          i + 1
        ) (Item.Map.empty, 0) all_items
      in
      check "arbitrary state" state
    done

  (* 4. The states of the canonical LR(1) automaton. The transitions and
        reductions of a state, which are obtained by instantiating the
        symbolic closure that was computed while building the LR(0)
        automaton, must coincide with those that are obtained by inspecting
        the reference closure of this state. *)

  module A =
    LR1Construction.Make(Lr0)(struct let construction_mode = `Canonical end)()

  let () =
    for i = 0 to A.n - 1 do
      let s : Lr0.ALR1.t = A.state (A.decode i) in
      let closed = reference (Lr0.ALR1.export s) in
      let transitions =
        SymbolMap.map Lr0.ALR1.export (Lr0.ALR1.transitions s)
      and reductions =
        Lr0.ALR1.reverse_reductions s
      in
      if not (SymbolMap.equal equal transitions (AbstractState.transitions closed)) then
        fail "transitions of an LR(1) state";
      if not (equal_reductions
                reductions (AbstractState.reverse_reductions closed)) then
        fail "reductions of an LR(1) state"
    done

  (* 5. [Lr0.ALR1.error_compatible] must agree with its definition: two
        core-equivalent states are error-compatible if and only if, for
        every item, the [error] token is a member of both lookahead sets or
        of neither. In particular, if the grammar does not use the [error]
        token, then this token must not appear in any lookahead set. *)

  let has_error (s : Lr0.ALR1.t) : bool list =
    Item.Map.fold (fun _item ts accu ->
      TerminalSet.mem Terminal.error ts :: accu
    ) (Lr0.ALR1.export s) []

  let () =
    for i = 0 to A.n - 1 do
      let s1 = A.state (A.decode i) in
      if not (grammar_uses_error_token()) && List.mem true (has_error s1) then
        fail "the error token appears in a lookahead set";
      for j = 0 to A.n - 1 do
        let s2 = A.state (A.decode j) in
        if Lr0.encode (Lr0.ALR1.core s1) = Lr0.encode (Lr0.ALR1.core s2) then
          if Lr0.ALR1.error_compatible s1 s2 <> (has_error s1 = has_error s2) then
            fail "error compatibility"
      done
    done

end

(* -------------------------------------------------------------------------- *)

(* Sample grammars. *)

let run name grammar =
  let module C = Check(struct let name = name let grammar = grammar end)() in
  ()

open PureSyntax

let tokens names grammar =
  List.fold_left (fun grammar name -> add_token name grammar) grammar names

(* A grammar of arithmetic expressions, with left recursion and unit
   productions. *)

let () =
  empty
  |> add_start_symbol "main"
  |> tokens [ "INT"; "PLUS"; "TIMES"; "LPAR"; "RPAR"; "EOF" ]
  |> add_production "main" [ "expr"; "EOF" ]
  |> add_production "expr" [ "expr"; "PLUS"; "term" ]
  |> add_production "expr" [ "term" ]
  |> add_production "term" [ "term"; "TIMES"; "factor" ]
  |> add_production "term" [ "factor" ]
  |> add_production "factor" [ "INT" ]
  |> add_production "factor" [ "LPAR"; "expr"; "RPAR" ]
  |> run "expr"

(* A grammar with nullable symbols. Several productions of a nonterminal
   symbol begin with the same nonterminal symbol and are followed with
   suffixes that have different FIRST sets and different nullability, so
   lookahead sets are sometimes produced, sometimes inherited, and sometimes
   both. A nonterminal symbol is reached along several paths. *)

let () =
  empty
  |> add_start_symbol "main"
  |> tokens [ "A"; "B"; "C"; "D"; "E"; "EOF" ]
  |> add_production "main" [ "s"; "EOF" ]
  |> add_production "s" [ "x"; "opt_a"; "opt_b" ]
  |> add_production "s" [ "x"; "C" ]
  |> add_production "s" [ "y"; "opt_a" ]
  |> add_production "s" [ "opt_b"; "D"; "s" ]
  |> add_production "x" [ "y"; "opt_b" ]
  |> add_production "x" [ "y"; "E"; "x" ]
  |> add_production "x" [ "D" ]
  |> add_production "y" [ "opt_a"; "E" ]
  |> add_production "y" [ "y"; "A" ]
  |> add_production "opt_a" []
  |> add_production "opt_a" [ "A" ]
  |> add_production "opt_b" []
  |> add_production "opt_b" [ "B"; "opt_b" ]
  |> run "nullable"

(* A grammar with several start symbols, a nonterminal symbol all of whose
   productions are epsilon productions, and a chain of unit productions
   along which a lookahead set is inherited. *)

let () =
  empty
  |> add_start_symbol "main"
  |> add_start_symbol "other"
  |> tokens [ "A"; "B"; "C"; "EOF" ]
  |> add_production "main" [ "a"; "EOF" ]
  |> add_production "other" [ "c"; "nothing"; "a"; "EOF" ]
  |> add_production "a" [ "b" ]
  |> add_production "a" [ "A"; "a" ]
  |> add_production "b" [ "c" ]
  |> add_production "b" [ "b"; "B" ]
  |> add_production "c" [ "nothing"; "C" ]
  |> add_production "c" [ "nothing"; "nothing" ]
  |> add_production "nothing" []
  |> run "chain"

(* A grammar that uses the [error] token. In its canonical automaton, some
   core-equivalent states are error-compatible and some are not. *)

let () =
  empty
  |> add_start_symbol "main"
  |> tokens [ "A"; "B"; "SEMI"; "LPAR"; "RPAR"; "EOF" ]
  |> add_production "main" [ "stmts"; "EOF" ]
  |> add_production "stmts" []
  |> add_production "stmts" [ "stmts"; "stmt" ]
  |> add_production "stmt" [ "expr"; "SEMI" ]
  |> add_production "stmt" [ "error"; "SEMI" ]
  |> add_production "expr" [ "A" ]
  |> add_production "expr" [ "LPAR"; "expr"; "RPAR" ]
  |> add_production "expr" [ "LPAR"; "expr"; "error" ]
  |> add_production "expr" [ "B"; "expr"; "A" ]
  |> run "error"
