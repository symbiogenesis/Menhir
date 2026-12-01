(* The incremental API of the table back-end, driven by [loop_handle]. The
   failure continuation reads the positions of the offending token in the
   parser's environment, not in the lexer's buffer. *)

module I = Parser.MenhirInterpreter

let succeed v =
  Bench.Accepted v

let fail checkpoint =
  match checkpoint with
  | I.HandlingError env ->
      let startp, endp = I.positions env in
      Bench.Rejected (startp, endp)
  | _ ->
      assert false

let parse lexer lexbuf =
  let supplier = I.lexer_lexbuf_to_supplier lexer lexbuf in
  I.loop_handle succeed fail supplier
    (Parser.Incremental.main lexbuf.Lexing.lex_curr_p)
