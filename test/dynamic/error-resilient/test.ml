open Lexing
module I = Parser.MenhirInterpreter

let show_token = function
  | Parser.TIMES -> "*"
  | THEN -> "then"
  | SEMICOLON -> ";"
  | RPAREN -> ")"
  | PLUS -> "+"
  | LPAREN -> "("
  | INT n -> Printf.sprintf "INT(%d)" n
  | IF -> "if"
  | IDENT s -> Printf.sprintf "IDENT(%s)" s
  | FUN -> "fun"
  | ERROR_TOKEN tok ->
      "ERROR_TOKEN(" ^ MenhirResilient.ErrorToken.show (MenhirResilient.Error.unloc tok) ^ ")"
  | EOF -> "eof"
  | ELSE -> "else"
  | ASSIGN -> ":="

let show_terminal : type a. a I.terminal -> string = function
  | I.T_error -> "err"
  | T_TIMES -> "*"
  | T_RPAREN -> ")"
  | T_PLUS -> "+"
  | T_LPAREN -> "("
  | T_EOF -> "eof"
  | T_INT -> "int"
  | T_ERROR_TOKEN -> "perr"
  | T_THEN -> "then"
  | T_IF -> "if"
  | T_ELSE -> "else"
  | T_IDENT -> "ident"
  | T_SEMICOLON -> ";"
  | T_ASSIGN -> ":="
  | T_FUN -> "fun"

let show_symbol : type a. a option -> a I.symbol -> string =
 fun x -> function
  | I.N I.N_func -> Option.fold ~none:"<func>" ~some:Ast.Func.show x
  | I.N I.N_cmd -> Option.fold ~none:"<cmd>" ~some:Ast.Cmd.show x
  | I.N I.N_expr -> Option.fold ~none:"<expr>" ~some:Ast.Expr.show x
  | I.N I.N_main -> Option.fold ~none:"<main>" ~some:Ast.Prog.show x
  | I.N I.N_list_expr_ ->
      Option.fold ~none:"<list expr>"
        ~some:(fun l -> String.concat " " (List.map Ast.Expr.show l))
        x
  | I.N I.N_list_func_ ->
      Option.fold ~none:"<list func>"
        ~some:(fun l -> String.concat " " (List.map Ast.Func.show l))
        x
  | I.N I.N_loption_separated_nonempty_list_SEMICOLON_cmd__ ->
      Option.fold ~none:"<opt_nelist cmd>"
        ~some:(fun l -> String.concat " " (List.map Ast.Cmd.show l))
        x
  | I.N I.N_separated_nonempty_list_SEMICOLON_cmd_ ->
      Option.fold ~none:"<nelist cmd>"
        ~some:(fun l -> String.concat " " (List.map Ast.Cmd.show l))
        x
  | I.T I.T_INT -> Option.fold ~none:"<int>" ~some:string_of_int x
  | I.T I.T_IDENT -> Option.fold ~none:"<ident>" ~some:(fun s -> s) x
  | I.T t -> show_terminal t

module Main = struct
  type 'a checkpoint = 'a I.checkpoint
  type ast = Ast.Prog.t

  let main = Parser.Incremental.main

  type token = I.token

  let token = Lexer.token
end

module Recovery = struct
  type token = I.token

  let show_token = show_token

  type 'a symbol = 'a I.symbol

  let show_symbol = show_symbol

  type 'a terminal = 'a I.terminal
  type 'a env = 'a I.env
  type production = I.production

  let token_of_terminal : type a. a terminal -> (string * token) option =
    function
    | I.T_RPAREN -> Some (")", Parser.RPAREN)
    | I.T_ASSIGN -> Some (":=", Parser.ASSIGN)
    | T_TIMES -> Some ("*", Parser.TIMES)
    | T_THEN -> Some ("then", Parser.THEN)
    | T_SEMICOLON -> Some (";", Parser.SEMICOLON)
    | T_PLUS -> Some ("+", Parser.PLUS)
    | T_LPAREN -> Some ("(", Parser.LPAREN)
    | T_INT -> Some ("int", Parser.INT 0)
    | T_IF -> Some ("if", Parser.IF)
    | T_IDENT -> Some ("ident", Parser.IDENT "_")
    | T_FUN -> Some ("fun", Parser.FUN)
    | T_ERROR_TOKEN -> None
    | T_EOF -> Some ("eof", Parser.EOF)
    | T_ELSE -> Some ("else", Parser.ELSE)
    | T_error -> None

  let match_error_token = function
    | Parser.ERROR_TOKEN x -> Some x
    | _ -> None

  let hacks = ref 0

  let hack () =
    decr hacks;
    if !hacks < 0 then failwith "Injecting too many tokens"

  let handle_unexpected_token _env tok toks prods next current_production =
    let open MenhirResilient.ErrorResilientParser in
    let to_error (s, (_, b, e)) =
      let next_tok =
        (s, (Parser.ERROR_TOKEN (MenhirResilient.ErrorToken.mkLexError s b e), b, e))
      in
      (TurnInto next_tok, next_tok :: toks)
    in
    let generate_dummy (_, (_, b, _e)) =
      hack ();
      let next_tok =
        ("_", (Parser.ERROR_TOKEN (MenhirResilient.ErrorToken.mkLexError "_" b b), b, b))
      in
      (Generate next_tok, next_tok :: tok :: toks)
    in
    match tok with
    | _, (Parser.(FUN | EOF | SEMICOLON | RPAREN | THEN | ELSE), b, e) -> (
        match prods with
        | (p, _) :: _ -> (Reduce p, tok :: toks)
        | [] -> (
            match next with
            | (s, (c, _, _)) :: _ ->
                let next_tok = (s, (c, b, e)) in
                (Generate next_tok, next_tok :: tok :: toks)
            | [] -> (
                match current_production with
                | Some p when I.lhs p = I.X (I.N I.N_list_func_) -> to_error tok
                | _ -> generate_dummy tok)))
    | _ -> to_error tok

  let reduce_as_parse_error :
      type a. a -> a I.symbol -> position -> position -> token =
   fun x tx b e ->
    match tx with
    | I.N I.N_main -> assert false
    | I.N I.N_loption_separated_nonempty_list_SEMICOLON_cmd__ -> assert false
    | I.N I.N_separated_nonempty_list_SEMICOLON_cmd_ -> assert false
    | I.N I.N_cmd -> ERROR_TOKEN (MenhirResilient.Error.loc (Ast.Cmd.Cmd x) b e)
    | I.N I.N_func -> assert false
    | I.N I.N_list_func_ -> assert false
    | I.N I.N_expr ->
        ERROR_TOKEN (MenhirResilient.Error.loc (Ast.Expr.Expr x) b e)
    | I.N I.N_list_expr_ -> assert false
    | I.T I.T_INT ->
        ERROR_TOKEN
          (MenhirResilient.ErrorToken.mkLexError (string_of_int x) b e)
    | I.T I.T_ERROR_TOKEN -> assert false
    | I.T I.T_IDENT ->
        ERROR_TOKEN (MenhirResilient.ErrorToken.mkLexError x b e)
    | I.T y ->
        ERROR_TOKEN (MenhirResilient.ErrorToken.mkLexError (show_terminal y) b e)

  let is_error : type a. a -> a I.symbol -> bool =
   fun x tx ->
    match tx with
    | I.N I.N_main -> Ast.Prog.is_err x
    | I.N I.N_cmd -> Ast.Cmd.is_err x
    | I.N I.N_func -> Ast.Func.is_err x
    | I.N I.N_expr -> Ast.Expr.is_err x
    | _ -> false

  let merge_parse_error x y =
    match x, y with
    | Parser.ERROR_TOKEN x, Parser.ERROR_TOKEN y ->
        Parser.ERROR_TOKEN (MenhirResilient.ErrorToken.merge x y)
    | _ -> assert false
end

module ERParser = MenhirResilient.ErrorResilientParser.Make (I) (Main) (Recovery)

let rec collect_prog_errors acc = function
  | Ast.Prog.P l -> List.fold_left collect_func_errors acc l
  | Err e -> MenhirResilient.Error.span e :: acc

and collect_func_errors acc = function
  | Ast.Func.Fun (_, l) -> List.fold_left collect_cmd_errors acc l
  | Err e -> MenhirResilient.Error.span e :: acc

and collect_cmd_errors acc = function
  | Ast.Cmd.Assign (_, v) -> collect_expr_errors acc v
  | Ast.Cmd.If (v, t, None) ->
      let acc = collect_expr_errors acc v in
      collect_cmd_errors acc t
  | Ast.Cmd.If (v, t, Some e) ->
      let acc = collect_expr_errors acc v in
      let acc = collect_cmd_errors acc t in
      collect_cmd_errors acc e
  | Err e -> MenhirResilient.Error.span e :: acc

and collect_expr_errors acc = function
  | Ast.Expr.Add (e1, e2) | Ast.Expr.Mul (e1, e2) ->
      let acc = collect_expr_errors acc e1 in
      collect_expr_errors acc e2
  | Ast.Expr.Call (_, l) -> List.fold_left collect_expr_errors acc l
  | Ast.Expr.Lit _ -> acc
  | Err e -> MenhirResilient.Error.span e :: acc

let parse_string s =
  Recovery.hacks := max 10 (String.length s);
  let lexbuf = Lexing.from_string s in
  ERParser.parse lexbuf

let () =
  (* 1. Valid multi-function input: zero errors, zero generated tokens. *)
  let completions, ast =
    parse_string "fun f(x := 1 + 2 * 3; if x then y := (4)) fun g(z := 5)"
  in
  assert (completions = []);
  assert (collect_prog_errors [] ast = []);
  (match ast with
  | Ast.Prog.P [ Ast.Func.Fun ("f", [ _; _ ]); Ast.Func.Fun ("g", [ _ ]) ] -> ()
  | _ -> failwith ("unexpected valid AST: " ^ Ast.Prog.show ast));

  (* 2. Multi-error input:
        - missing RHS in `x := 1 +` (generates `_` error token)
        - unexpected `$` lexical error in `y := $` (produces Expr.Err)
        - missing closing `)` at EOF / next function (generates `)`)
        - invalid command inside second function `if 1 then := 2` *)
  let completions, ast =
    parse_string "fun f(x := 1 + ; y := $ ; z := (2 + 3 fun g(if 1 then := 2)"
  in
  let error_spans = collect_prog_errors [] ast in
  List.iter (fun (b, e) -> assert (b.pos_cnum <= e.pos_cnum)) error_spans;
  assert (List.exists (fun (_, s) -> s = ")") completions);
  assert (List.exists (fun (_, s) -> s = "_") completions);
  assert (List.length completions >= 2);
  assert (List.length error_spans = 3);
  (match ast with
  | Ast.Prog.P [ Ast.Func.Fun ("f", cmds_f); Ast.Func.Fun ("g", cmds_g) ] ->
      assert (List.length cmds_f = 3);
      assert (List.length cmds_g = 1);
      (match cmds_f with
      | [ Ast.Cmd.Assign ("x", Ast.Expr.Add (Ast.Expr.Lit 1, Ast.Expr.Err _));
          Ast.Cmd.Assign ("y", Ast.Expr.Err _);
          Ast.Cmd.Assign ("z", Ast.Expr.Add (Ast.Expr.Lit 2, Ast.Expr.Lit 3)) ] -> ()
      | _ -> failwith ("unexpected f AST: " ^ Ast.Prog.show ast));
      (match cmds_g with
      | [ Ast.Cmd.If (Ast.Expr.Lit 1, Ast.Cmd.Err _, None) ] -> ()
      | _ -> failwith ("unexpected g AST: " ^ Ast.Prog.show ast))
  | _ -> failwith ("unexpected multi-error AST: " ^ Ast.Prog.show ast))
