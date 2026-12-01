(* A benchmark driver for the end-to-end workload: the input is JSON text,
   read by a lexer produced by ocamllex, and the semantic actions record
   source locations.

   Usage: [main.exe <text> <expectations> <repeats>]. *)

open Bench

let read_file name =
  let channel = open_in_bin name in
  let contents = really_input_string channel (in_channel_length channel) in
  close_in channel;
  contents

let text = read_file Sys.argv.(1)

let expectations =
  String.split_on_char '\n' (read_file Sys.argv.(2))
  |> List.filter (fun line -> line <> "")
  |> List.map (fun line -> Scanf.sscanf line "%s %d" (fun name n -> (name, n)))

let repeats = int_of_string Sys.argv.(3)

(* [parse lexer] parses the text and checks that it was read entirely. *)

let parse lexer : Ast.value =
  let lexbuf = Lexing.from_string text in
  match Api.parse lexer lexbuf with
  | Accepted v ->
      if lexbuf.Lexing.lex_curr_p.Lexing.pos_cnum <> String.length text then
        fail "accepted at offset %d of %d"
          lexbuf.Lexing.lex_curr_p.Lexing.pos_cnum (String.length text);
      v
  | Rejected (startp, _) ->
      fail "syntax error at offset %d" startp.Lexing.pos_cnum
  | exception Lexer.Error offset ->
      fail "lexical error at offset %d" offset

(* The reference result is obtained with a lexer that counts the tokens,
   and is verified independently. *)

let tokens = ref 0

let reference =
  parse (fun lexbuf -> incr tokens; Lexer.token lexbuf)

let tokens = !tokens

let () =
  Check.verify text expectations ~tokens reference

let () =
  measure ~repeats ~units:1 ~tokens ~rejected:0
    ~digest:(Check.digest reference)
    ~run:(fun _ -> parse Lexer.token)
    ~check:(fun _ v ->
      if v <> reference then fail "the result differs from the reference")
