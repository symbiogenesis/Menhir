let debug = ref false

let debugf fmt =
  if !debug then Printf.eprintf fmt else Printf.ifprintf stderr fmt

type 'token tok = string * ('token * Lexing.position * Lexing.position)

type ('token, 'production) recovery_action =
  | TurnInto of 'token tok
  | Generate of 'token tok
  | Reduce of 'production

module type Recovery = sig
  type token

  val show_token : token -> string

  type 'a symbol

  val show_symbol : 'a option -> 'a symbol -> string

  type 'a terminal
  type 'a env
  type production

  val token_of_terminal : 'a terminal -> (string * token) option
  val match_error_token : token -> ErrorToken.t Error.located option

  val handle_unexpected_token :
    'a env ->
    token tok ->
    token tok list ->
    (production * int) list ->
    token tok list ->
    production option ->
    (token, production) recovery_action * token tok list

  val reduce_as_parse_error :
    'a -> 'a symbol -> Lexing.position -> Lexing.position -> token

  val merge_parse_error : token -> token -> token
  val is_error : 'a -> 'a symbol -> bool
end

module type Main = sig
  type ast
  type 'a checkpoint

  val main : Lexing.position -> ast checkpoint

  type token

  val token : Lexing.lexbuf -> token
end

module Make
    (I : MenhirLib.IncrementalEngine.EVERYTHING)
    (M : Main
           with type 'a checkpoint = 'a I.checkpoint
            and type token = I.token)
    (R : Recovery
           with type token = I.token
            and type 'a symbol = 'a I.symbol
            and type 'a terminal = 'a I.terminal
            and type 'a env = 'a I.env
            and type production = I.production) =
struct
  open I
  open M
  open R
  open Lexing

  let concat_map f l = List.flatten (List.map f l)
  let try_pop env = match pop env with Some x -> x | None -> env

  type _ two_errors =
    | Empty
    | ZeroErr : token * 'x env -> 'x two_errors
    | OneErr : token * 'x env * token * 'x env -> 'x two_errors

  let two_err env =
    match top env with
    | None -> Empty
    | Some (Element (tx, x, b, e)) -> (
        let tx = incoming_symbol tx in
        let ex = is_error x tx in
        if not ex then ZeroErr (reduce_as_parse_error x tx b e, try_pop env)
        else
          match pop env with
          | None -> assert false
          | Some env' -> (
              match top env' with
              | Some (Element (ty, y, b1, e1)) ->
                  let ty = incoming_symbol ty in
                  OneErr
                    ( reduce_as_parse_error x tx b e,
                      env',
                      reduce_as_parse_error y ty b1 e1,
                      try_pop env' )
              | _ -> failwith "the grammar must include an atom for parse error 1"
              ))

  let tail = function [] -> [] | _ :: xs -> xs

  let rec drop n l = if n = 0 then l else drop (n - 1) (List.tl l)

  let toplevel env =
    match top env with
    | None -> None
    | Some (Element (st, _, _, _)) -> (
        match items st with [ (x, _) ] -> Some x | _ -> None)

  let o2l o = Option.fold ~none:[] ~some:(fun x -> [ `Generate x ]) o

  let rec next_of ~last_nullable (prod, pos) =
    match drop pos (rhs prod) with
    | [] -> if last_nullable then [] else [ `Reduce (prod, pos) ]
    | X (T _) :: next :: [] when compare_symbols (lhs prod) next = 0 -> []
    | X (T x) :: _ -> token_of_terminal x |> o2l
    | X (N nt) :: _ when nullable nt ->
        next_of ~last_nullable:true (prod, pos + 1)
    | _ -> []

  let next_symbols env =
    match top env with
    | None -> []
    | Some (Element (st, _, _, _)) ->
        concat_map (next_of ~last_nullable:false) (items st)

  let next_symbols env b =
    let tok (s, t) = (s, (t, b, b)) in
    let l = next_symbols env in
    let gen =
      List.filter_map (function `Generate x -> Some (tok x) | _ -> None) l
    in
    let red =
      List.filter_map (function `Reduce x -> Some x | _ -> None) l
    in
    (gen, red)

  let valid t =
    match match_error_token t with
    | None -> assert false
    | Some x -> (t, Error.bloc x, Error.eloc x)

  let pi1 (x, _, _) = x
  let pi2 (_, x, _) = x
  let is_error_token x = match match_error_token x with None -> false | _ -> true

  let show_element = function
    | Element (st, x, _, _) -> show_symbol (Some x) (incoming_symbol st)

  let show_env env =
    let rec to_list env =
      match top env with
      | None -> []
      | Some x -> (
          x :: (match pop env with None -> [] | Some x -> to_list x))
    in
    let stack = List.rev (to_list env) in
    String.concat "; " (List.map show_element stack)

  let show_gens l = List.map fst l |> String.concat " "
  let show_xsymbol = function X s -> show_symbol None s

  let show_prod (x, n) =
    Printf.sprintf "[%s]%s"
      (String.concat " " (List.map show_xsymbol (rhs x)))
      (if n = -1 then "" else "@" ^ string_of_int n)

  let show_prods l = String.concat " " (List.map show_prod l)

  let rec loop lexbuf errbuf (checkpoint : ast checkpoint)
      (last_tok : token tok list) =
    match checkpoint with
    | InputNeeded _env ->
        let token, last_tok =
          match last_tok with
          | t :: _ -> (snd t, last_tok)
          | [] ->
              let tok = token lexbuf in
              let toks = Lexing.lexeme lexbuf in
              let toks = if toks = "" then show_token tok else toks in
              let startp = lexbuf.lex_start_p and endp = lexbuf.lex_curr_p in
              let tok = (tok, startp, endp) in
              let last_tok = (toks, tok) in
              (tok, [ last_tok ])
        in
        debugf "READ %s\n" (show_token (pi1 token));
        let checkpoint = offer checkpoint token in
        loop lexbuf errbuf checkpoint last_tok
    | Shifting (_, s, _) ->
        debugf "SHIFT [%s]\n" (show_env s);
        let checkpoint = resume checkpoint in
        loop lexbuf errbuf checkpoint (tail last_tok)
    | AboutToReduce (s, p) ->
        let n = List.length (rhs p) in
        debugf "RED %d [%s]\n" n (show_env s);
        let checkpoint = resume checkpoint in
        loop lexbuf errbuf checkpoint last_tok
    | Accepted v -> (errbuf, v)
    | Rejected -> assert false
    | HandlingError env -> (
        debugf "* ERROR: stack [%s]\n" (show_env env);
        match last_tok with
        | (s, (t, b, e)) :: last_tok when is_error_token t -> (
            debugf "  LOOKAHEAD: %s\n" (show_token t);
            match two_err env with
            | Empty ->
                failwith
                  "the grammar start symbol must include an atom for parse error"
            | ZeroErr (t0, env) | OneErr (t0, env, _, _) ->
                let t = merge_parse_error t0 t in
                debugf "  RECOVERY: push (squashed) %s on [%s]\n"
                  (show_token t) (show_env env);
                let checkpoint = offer (input_needed env) (valid t) in
                loop lexbuf errbuf checkpoint ((s, (t, b, e)) :: last_tok))
        | tok :: toks -> (
            debugf "  LOOKAHEAD: %s\n" (show_token (snd tok |> pi1));
            let gens, prods = next_symbols env (snd tok |> pi2) in
            let toplevel = toplevel env in
            debugf "    PROPOSE: reductions: %s\n" (show_prods prods);
            debugf "    PROPOSE: tokens: %s\n" (show_gens gens);
            debugf "    PROPOSE: current production: %s\n"
              (Option.fold ~none:"none" ~some:(fun x -> show_prod (x, -1)) toplevel);
            match
              handle_unexpected_token env tok toks prods gens toplevel
            with
            | TurnInto t, last_tok ->
                debugf "  RECOVERY: turn to %s and push\n"
                  (show_token (snd t |> pi1));
                let checkpoint = offer (input_needed env) (snd t) in
                loop lexbuf errbuf checkpoint last_tok
            | Generate t, last_tok ->
                debugf "  RECOVERY: generate %s and push\n" (fst t);
                let checkpoint = offer (input_needed env) (snd t) in
                let errbuf = (snd t |> pi2, fst t) :: errbuf in
                loop lexbuf errbuf checkpoint last_tok
            | Reduce p, last_tok ->
                debugf "  RECOVERY: reduce %s\n" (show_prod (p, -1));
                let checkpoint = input_needed (force_reduction p env) in
                loop lexbuf errbuf checkpoint last_tok)
        | [] -> (
            debugf "  STUCK\n";
            match two_err env with
            | Empty -> assert false
            | ZeroErr (t, env) ->
                debugf "  RECOVERY: push %s on [%s]\n" (show_token t)
                  (show_env env);
                let checkpoint = offer (input_needed env) (valid t) in
                loop lexbuf errbuf checkpoint last_tok
            | OneErr (t0, _, t, env) ->
                let t = merge_parse_error t0 t in
                debugf "  RECOVERY: push (squashed) %s on [%s]\n"
                  (show_token t) (show_env env);
                let checkpoint = offer (input_needed env) (valid t) in
                loop lexbuf errbuf checkpoint last_tok))

  let parse lexbuf =
    let checkpoint = main lexbuf.lex_curr_p in
    loop lexbuf [] checkpoint []
end
