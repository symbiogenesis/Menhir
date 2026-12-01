open Ast

let assert_span name expected_start expected_end expected_symstart (s : span) =
  let check label actual expected =
    if actual <> expected then
      failwith (Printf.sprintf "%s.%s: expected %d, got %d" name label expected actual)
  in
  check "start_pos" (SpanPos.offset s.start_pos) expected_start;
  check "end_pos" (SpanPos.offset s.end_pos) expected_end;
  check "start_ofs" s.start_ofs expected_start;
  check "end_ofs" s.end_ofs expected_end;
  check "symbol_start_pos" (SpanPos.offset s.symbol_start_pos) expected_symstart;
  check "loc.fst" (SpanPos.offset (fst s.loc)) expected_start;
  check "loc.snd" (SpanPos.offset (snd s.loc)) expected_end;
  check "sloc.fst" (SpanPos.offset (fst s.sloc)) expected_symstart;
  check "sloc.snd" (SpanPos.offset (snd s.sloc)) expected_end;
  (* SpanPos.t is int, so direct equality with offsets also holds. *)
  assert (s.start_pos = expected_start);
  assert (s.end_pos = expected_end);
  assert (s.symbol_start_pos = expected_symstart)

let parse_with ~zero_lexing_pos input =
  let lexbuf = Lexing.from_string ~with_positions:(not zero_lexing_pos) input in
  let ast = Parser.main Lexer.token lexbuf in
  if zero_lexing_pos then begin
    assert (lexbuf.Lexing.lex_start_p == Lexing.dummy_pos);
    assert (lexbuf.Lexing.lex_curr_p == Lexing.dummy_pos)
  end;
  ast

let test_expr ~zero_lexing_pos =
  (* Input offsets:
     0123456789012345678
       -(12 + 34) * 56
     2..17 is the full expression; empty prefix is 0..0. *)
  let input = "  -(12 + 34) * 56" in
  match parse_with ~zero_lexing_pos input with
  | Prefixed ((p_s, p_e, p_so, p_eo), e, top_span) ->
      assert (p_s = 0 && p_e = 0 && p_so = 0 && p_eo = 0);
      assert_span "top" 0 17 2 top_span;
      begin match e with
      | BinOp ("*", Neg (Paren (BinOp ("+", Int (12, s12), Int (34, s34), s_add), s_paren, (is, ie, iso, ieo)), s_neg), Int (56, s56), s_mul) ->
          assert_span "mul" 2 17 2 s_mul;
          assert_span "neg" 2 12 2 s_neg;
          assert_span "paren" 3 12 3 s_paren;
          assert (is = 4 && ie = 11 && iso = 4 && ieo = 11);
          assert_span "add" 4 11 4 s_add;
          assert_span "12" 4 6 4 s12;
          assert_span "34" 9 11 9 s34;
          assert_span "56" 15 17 15 s56
      | _ ->
          failwith "unexpected AST for test_expr"
      end
  | _ ->
      failwith "expected Prefixed"

let test_semicolon_prefix ~zero_lexing_pos =
  (* Input offsets:
     0123456789
     ; 7 + 89
  *)
  let input = "; 7 + 89" in
  match parse_with ~zero_lexing_pos input with
  | Prefixed ((p_s, p_e, p_so, p_eo), e, top_span) ->
      assert (p_s = 0 && p_e = 1 && p_so = 0 && p_eo = 1);
      assert_span "semi_top" 0 8 0 top_span;
      begin match e with
      | BinOp ("+", Int (7, s7), Int (89, s89), s_add) ->
          assert_span "semi_add" 2 8 2 s_add;
          assert_span "7" 2 3 2 s7;
          assert_span "89" 6 8 6 s89
      | _ ->
          failwith "unexpected AST for test_semicolon_prefix"
      end
  | _ ->
      failwith "expected Prefixed"

let test_joined () =
  let joined_lexer lexbuf =
    match Lexer.token lexbuf with
    | Parser.INT n -> Joined.INT n
    | Parser.PLUS -> Joined.PLUS
    | Parser.EOF -> Joined.EOF
    | _ -> failwith "unexpected token in joined_lexer"
  in
  let lexbuf = Lexing.from_string " 10 + 200 " in
  lexbuf.Lexing.lex_start_p <- Lexing.dummy_pos;
  lexbuf.Lexing.lex_curr_p <- Lexing.dummy_pos;
  match Joined.main joined_lexer lexbuf with
  | BinOp ("+", Int (10, s10), Int (200, s200), s_add) ->
      assert (lexbuf.Lexing.lex_start_p == Lexing.dummy_pos);
      assert (lexbuf.Lexing.lex_curr_p == Lexing.dummy_pos);
      assert_span "joined_add" 1 9 1 s_add;
      assert_span "joined_10" 1 3 1 s10;
      assert_span "joined_200" 6 9 6 s200
  | _ ->
      failwith "unexpected AST for test_joined"

let () =
  assert (SpanPos.dummy = -1);
  test_expr ~zero_lexing_pos:false;
  test_expr ~zero_lexing_pos:true;
  test_semicolon_prefix ~zero_lexing_pos:false;
  test_semicolon_prefix ~zero_lexing_pos:true;
  test_joined ()
