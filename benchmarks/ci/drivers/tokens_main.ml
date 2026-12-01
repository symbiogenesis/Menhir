(* A benchmark driver for parsers whose input is a file of symbolic token
   names, one sentence per line, in the format of [benchmarks/parsers].

   The modules [Lexer] and [Parser] come from the workload. [Api] selects
   the API under test and [Check] provides an independent oracle for the
   grammar. Usage: [main.exe <sentences> <repeats>]. *)

open Bench

(* Read the sentences. This phase is not timed. *)

let sentences : Parser.token array array =
  let channel = open_in Sys.argv.(1) in
  let tokens line =
    let lexbuf = Lexing.from_string line in
    let rec loop accu =
      match Lexer.token lexbuf with
      | token -> loop (token :: accu)
      | exception Lexer.ExnEOF -> Array.of_list (List.rev accu)
    in
    loop []
  in
  let rec loop accu =
    match input_line channel with
    | line ->
        let sentence = tokens line in
        loop (if Array.length sentence = 0 then accu else sentence :: accu)
    | exception End_of_file -> Array.of_list (List.rev accu)
  in
  let sentences = loop [] in
  close_in channel;
  sentences

let units = Array.length sentences
let repeats = int_of_string Sys.argv.(2)

(* A lexer that reads tokens from an array. The field [lex_curr_pos] counts
   the tokens that the parser has requested. A request past the end of the
   sentence fails the bounds check and is reported as an error.

   The located lexer also gives token [i] the positions [i] and [i+1]. It
   is used once, to verify the positions that the parser propagates. The
   timed parses use the plain lexer, which leaves the positions alone, so
   that they measure the parser and little else. *)

let longest =
  Array.fold_left (fun n sentence -> max n (Array.length sentence)) 0 sentences

let positions =
  Array.init (longest + 1) (fun i ->
    { Lexing.pos_fname = ""; pos_lnum = 1; pos_bol = 0; pos_cnum = i })

let plain (tokens : Parser.token array) lexbuf =
  let i = lexbuf.Lexing.lex_curr_pos in
  let token = tokens.(i) in
  lexbuf.Lexing.lex_curr_pos <- i + 1;
  token

let located (tokens : Parser.token array) lexbuf =
  let i = lexbuf.Lexing.lex_curr_pos in
  let token = tokens.(i) in
  lexbuf.Lexing.lex_curr_pos <- i + 1;
  lexbuf.Lexing.lex_start_p <- positions.(i);
  lexbuf.Lexing.lex_curr_p <- positions.(i + 1);
  token

(* [parse ~verify_positions lexer i] parses sentence [i] and checks how
   much input was consumed: an accepted sentence must have been read
   entirely, and a rejection must be reported at the last token read. *)

let parse ~verify_positions lexer i : Check.value outcome =
  let tokens = sentences.(i) in
  let lexbuf = Lexing.from_string "" in
  match Api.parse (lexer tokens) lexbuf with
  | Accepted v ->
      if lexbuf.Lexing.lex_curr_pos <> Array.length tokens then
        fail "sentence %d: accepted after %d of %d tokens"
          i lexbuf.Lexing.lex_curr_pos (Array.length tokens);
      Value v
  | Rejected (startp, endp) ->
      let offending = lexbuf.Lexing.lex_curr_pos - 1 in
      if verify_positions
      && (startp <> positions.(offending) || endp <> positions.(offending + 1))
      then
        fail "sentence %d: wrong error position at token %d" i offending;
      Syntax_error offending
  | exception Invalid_argument _ ->
      fail "sentence %d: the parser read past the end of the input" i

(* The reference results. They are computed twice, with and without
   positions, and compared with the independent oracle. *)

let digest (outcomes : Check.value outcome array) =
  let buffer = Buffer.create 1024 in
  Array.iter (function
    | Value v -> Buffer.add_string buffer (Check.digest v)
    | Syntax_error i -> Printf.bprintf buffer "<error at %d>" i
  ) outcomes;
  Digest.to_hex (Digest.string (Buffer.contents buffer))

let verify reference =
  Array.iteri (fun i tokens ->
    match Check.expected tokens with
    | None -> ()
    | Some expected ->
        if reference.(i) <> expected then
          fail "sentence %d: the result differs from the oracle's" i
  ) sentences

let reference_located =
  Array.init units (parse ~verify_positions:true located)

let reference =
  Array.init units (parse ~verify_positions:false plain)

let () =
  verify reference_located;
  verify reference

(* The number of tokens that one pass consumes, and the number of sentences
   that it rejects. A rejected sentence is read up to the offending token. *)

let tokens, rejected =
  let tokens = ref 0 and rejected = ref 0 in
  Array.iteri (fun i outcome ->
    match outcome with
    | Value _ ->
        tokens := !tokens + Array.length sentences.(i)
    | Syntax_error offending ->
        tokens := !tokens + offending + 1;
        incr rejected
  ) reference;
  !tokens, !rejected

let () =
  measure ~repeats ~units ~tokens ~rejected
    ~digest:(digest reference_located ^ digest reference)
    ~run:(parse ~verify_positions:false plain)
    ~check:(fun i outcome ->
      if outcome <> reference.(i) then
        fail "sentence %d: the result differs from the reference" i)
