module I = Parser.MenhirInterpreter

let rec exec_action env = function
  | Recovery.Abort -> failwith "recovery aborted"
  | Recovery.R prod_idx -> I.force_reduction (I.find_production prod_idx) env
  | Recovery.S sym ->
      let pos = fst (I.positions env) in
      I.feed sym pos (Recovery.default_value sym) pos env
  | Recovery.Sub actions -> exec_actions env actions

and exec_actions env actions = List.fold_left exec_action env actions

let recover_actions env =
  let st = I.current_state_number env in
  match Recovery.recover st with
  | Recovery.Nothing -> None
  | Recovery.One actions -> Some actions
  | Recovery.Select fn ->
      let idx =
        match I.pop_many Recovery.depth.(st) env with
        | None -> -1
        | Some env' -> I.current_state_number env'
      in
      Some (fn idx)

let parse_with_recovery input =
  let lexbuf = Lexing.from_string input in
  let supplier = I.lexer_lexbuf_to_supplier Lexer.token lexbuf in
  let errors = ref 0 in
  let rec drive last_tok cp =
    match cp with
    | I.InputNeeded _ ->
        let tok =
          match last_tok with
          | Some t -> t
          | None -> supplier ()
        in
        drive (Some tok) (I.offer cp tok)
    | I.Shifting _ -> drive None (I.resume cp)
    | I.AboutToReduce _ -> drive last_tok (I.resume cp)
    | I.Accepted v -> (!errors, v)
    | I.Rejected -> failwith "parser rejected input"
    | I.HandlingError env ->
        incr errors;
        let next_tok, env' =
          match recover_actions env with
          | Some actions ->
              let env' = exec_actions env actions in
              let next_tok =
                match last_tok with
                | Some (Parser.EOF, _, _) ->
                    if I.equal env env' then
                      failwith "recovery stuck at EOF"
                    else last_tok
                | _ -> if I.equal env env' then None else last_tok
              in
              (next_tok, env')
          | None -> (
              match last_tok with
              | Some (Parser.EOF, _, _) ->
                  failwith "no recovery action at EOF"
              | _ -> (None, env))
        in
        drive next_tok (I.input_needed env')
  in
  drive None (Parser.Incremental.main lexbuf.lex_curr_p)

let () =
  (* 1. Valid input *)
  let errs, prog = parse_with_recovery "x := 1 + 2 * 3; y := (x);" in
  assert (errs = 0);
  assert (
    prog
    = [
        Ast.Assign ("x", Ast.Add (Ast.Lit 1, Ast.Mul (Ast.Lit 2, Ast.Lit 3)));
        Ast.Assign ("y", Ast.Var "x");
      ]);

  (* 2. Missing RHS + missing semicolon: `x := 1 + ; y := 2` *)
  let errs, prog = parse_with_recovery "x := 1 + ; y := 2" in
  Printf.printf "case2 errs=%d prog=%s\n" errs (Ast.show_prog prog);
  assert (errs = 2);
  assert (
    prog
    = [
        Ast.Assign ("x", Ast.Add (Ast.Lit 1, Ast.Lit 0));
        Ast.Assign ("y", Ast.Lit 2);
      ]);

  (* 3. Missing closing paren and missing RHS before EOF: `a := (1 + 2; b := ` *)
  let errs, prog = parse_with_recovery "a := (1 + 2; b := " in
  Printf.printf "case3 errs=%d prog=%s\n" errs (Ast.show_prog prog);
  assert (errs >= 2);
  assert (List.length prog = 2);
  match prog with
  | [ Ast.Assign ("a", Ast.Add (Ast.Lit 1, Ast.Lit 2));
      Ast.Assign ("b", Ast.Lit 0) ] -> ()
  | _ -> failwith ("unexpected case3 prog: " ^ Ast.show_prog prog)
