(* A benchmark driver for the synthetic GLR workloads. The grammar is
   written by the harness; see [write_synthetic_grammar] in [inputs.py].

   Usage: [main.exe <workload> <batch> <repeats>]. A timed pass performs
   [batch] parses of the same input, each of which is verified. *)

open Parser
open Bench

(* [deterministic count] is a sentence of [count] tokens [A], which is
   parsed without ever forking. Its value is [count]. *)

let deterministic count =
  Array.init (count + 1) (fun i -> if i < count then A else EOF), count

(* [catalan operands] is the number of binary trees over [operands]
   operands, modulo the range of OCaml's integers, like the arithmetic
   in the semantic actions. *)

let catalan operands =
  let counts = Array.make (operands + 1) 1 in
  for n = 2 to operands do
    counts.(n) <- 0;
    for k = 1 to n - 1 do
      counts.(n) <- counts.(n) + counts.(k) * counts.(n - k)
    done
  done;
  counts.(operands)

(* [ambiguous operands padding] is an expression where every operator is
   followed by [padding] tokens [P], and every bracketing is a valid parse.
   Its value is the number of its parses. *)

let ambiguous operands padding =
  let length = operands + (operands - 1) * (1 + padding) + 2 in
  let tokens = Array.init length (fun i ->
    if i = 0 then AMB
    else if i = length - 1 then EOF
    else
      match (i - 1) mod (2 + padding) with
      | 0 -> A
      | 1 -> PLUS
      | _ -> P
  ) in
  tokens, catalan operands

(* [islands count run operands] alternates [count] times between a
   deterministic run of [run] tokens [A] and a parenthesized ambiguous
   expression of [operands] operands, so the parser moves into and out of
   nondeterministic mode [count] times. *)

let islands count run operands =
  let island =
    [LP] @ List.concat (List.init operands (fun i ->
      if i = 0 then [A] else [PLUS; A])) @ [RP]
  in
  let period = List.init run (fun _ -> A) @ island in
  let tokens = [ISL] @ List.concat (List.init count (fun _ -> period)) @ [EOF] in
  Array.of_list tokens, count * (run + catalan operands)

let tokens, expected =
  match Sys.argv.(1) with
  | "short" -> deterministic 1
  | "long" -> deterministic 100_000
  | "fork" -> ambiguous 100 0
  | "fork-long" -> ambiguous 100 16
  | "islands" -> islands 2_000 20 5
  | _ -> invalid_arg "unknown GLR workload"

let batch = int_of_string Sys.argv.(2)
let repeats = int_of_string Sys.argv.(3)

let lexer lexbuf =
  let offset = lexbuf.Lexing.lex_curr_pos in
  lexbuf.Lexing.lex_curr_pos <- offset + 1;
  tokens.(offset)

let parse () =
  let lexbuf = Lexing.from_string "" in
  match Parser.main lexer lexbuf with
  | actual ->
      if actual <> expected then
        fail "the semantic value is %d, not %d" actual expected;
      if lexbuf.Lexing.lex_curr_pos <> Array.length tokens then
        fail "accepted after %d of %d tokens"
          lexbuf.Lexing.lex_curr_pos (Array.length tokens)
  | exception Parser.Error _ ->
      fail "syntax error at token %d" (lexbuf.Lexing.lex_curr_pos - 1)
  | exception Invalid_argument _ ->
      fail "the parser read past the end of the input"

let () =
  parse ();
  measure ~repeats ~units:1 ~tokens:(batch * Array.length tokens) ~rejected:0
    ~digest:(string_of_int expected)
    ~run:(fun _ -> for _ = 1 to batch do parse () done)
    ~check:(fun _ () -> ())
