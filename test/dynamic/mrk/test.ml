open MenhirMrk

let test_expr_grammar () =
  let open PureSyntax in
  let p1 = make_precedence_level 1 in
  let p2 = make_precedence_level 2 in
  let g =
    empty
    |> add_start_symbol "main"
    |> add_token "INT"
    |> add_token "EOF"
    |> add_token ~associativity:LeftAssoc ~precedence:p1 "PLUS"
    |> add_token ~associativity:LeftAssoc ~precedence:p2 "TIMES"
    |> add_production "main" [ "expr"; "EOF" ]
    |> add_production "expr" [ "INT" ]
    |> add_production "expr" [ "expr"; "PLUS"; "expr" ]
    |> add_production "expr" [ "expr"; "TIMES"; "expr" ]
  in
  let module G =
    GrammarConstruction.Make
      (struct let grammar = g end)
      (struct let topological_numbering = false end)
      ()
  in
  assert (G.Nonterminal.n = 3);
  assert (G.Terminal.n = 6);
  assert (G.Production.start = 1);
  assert (G.Production.n = 5);
  let module L = LoopDetection.Make(G) in
  L.detect_cycle MrkAPI.Channel.null;
  L.detect_hidden_left_recursion MrkAPI.Channel.null;
  let module Lr0 = LR0Construction.Make(G) in
  assert (Lr0.n = 9);
  let module A0 =
    LR1Construction.Make(Lr0)(struct let construction_mode = `Pager end)()
  in
  assert (A0.n = 9);
  let module P = Precedence.Make(struct let grammar = g end)(G) in
  let module A1 = SilentConflictResolution.Run(A0)(P) in
  let module A2 = Renumber.Run(A1) in
  let module A3 =
    SevereConflictResolution.Run(A2)(P)(struct let main = MrkAPI.Channel.null end)
  in
  let module A4 = DefaultReductionIntroduction.Run(A3) in
  assert (A2.n = 9);
  assert (A4.n = 9);
  let total_transitions = ref 0 in
  let total_reductions = ref 0 in
  let default_reductions = ref 0 in
  let silent_removed_reductions = ref 0 in
  let silent_removed_transitions = ref 0 in
  for i = 0 to A4.n - 1 do
    let node = A4.decode i in
    let trans = A4.transitions node in
    let reds = A4.reductions node in
    assert (not (G.Reductions.has_conflict trans reds));
    assert (not (G.Reductions.has_eos_conflict trans reds));
    total_transitions := !total_transitions + G.SymbolMap.cardinal trans;
    G.TerminalMap.iter (fun _ prods ->
      total_reductions := !total_reductions + List.length prods
    ) reds;
    if Option.is_some (A4.test_default_reduction node) then
      incr default_reductions;
    silent_removed_reductions :=
      !silent_removed_reductions + List.length (A2.removed_reductions node);
    silent_removed_transitions :=
      !silent_removed_transitions + List.length (A2.removed_transitions node)
  done;
  assert (!total_transitions = 11);
  assert (!total_reductions = 10);
  assert (!default_reductions = 4);
  assert (!silent_removed_reductions = 1);
  assert (!silent_removed_transitions = 3)

let test_dangling_else () =
  let open PureSyntax in
  let g =
    empty
    |> add_start_symbol "main"
    |> add_token "IF"
    |> add_token "THEN"
    |> add_token "ELSE"
    |> add_token "ID"
    |> add_token "OTHER"
    |> add_token "EOF"
    |> add_production "main" [ "stmt"; "EOF" ]
    |> add_production "stmt" [ "IF"; "expr"; "THEN"; "stmt" ]
    |> add_production "stmt" [ "IF"; "expr"; "THEN"; "stmt"; "ELSE"; "stmt" ]
    |> add_production "stmt" [ "OTHER" ]
    |> add_production "expr" [ "ID" ]
  in
  let module G =
    GrammarConstruction.Make
      (struct let grammar = g end)
      (struct let topological_numbering = false end)
      ()
  in
  let module Lr0 = LR0Construction.Make(G) in
  assert (Lr0.n = 12);
  let module A0 =
    LR1Construction.Make(Lr0)(struct let construction_mode = `Canonical end)()
  in
  assert (A0.n = 19);
  let module P = Precedence.Make(struct let grammar = g end)(G) in
  let module A1 = SilentConflictResolution.Run(A0)(P) in
  let module A2 = Renumber.Run(A1) in
  let module A3 =
    SevereConflictResolution.Run(A2)(P)(struct let main = MrkAPI.Channel.null end)
  in
  let module A4 = DefaultReductionIntroduction.Run(A3) in
  assert (A4.n = 19);
  let severe_removed = ref 0 in
  let total_transitions = ref 0 in
  let total_reductions = ref 0 in
  let default_reductions = ref 0 in
  for i = 0 to A4.n - 1 do
    let node = A4.decode i in
    let trans = A4.transitions node in
    let reds = A4.reductions node in
    assert (not (G.Reductions.has_conflict trans reds));
    assert (not (G.Reductions.has_eos_conflict trans reds));
    total_transitions := !total_transitions + G.SymbolMap.cardinal trans;
    G.TerminalMap.iter (fun _ prods ->
      total_reductions := !total_reductions + List.length prods
    ) reds;
    if Option.is_some (A4.test_default_reduction node) then
      incr default_reductions;
    severe_removed := !severe_removed + List.length (A3.removed_reductions node)
  done;
  assert (!severe_removed = 1);
  assert (!total_transitions = 25);
  assert (!total_reductions = 11);
  assert (!default_reductions = 7)

let () =
  test_expr_grammar ();
  test_dangling_else ()
