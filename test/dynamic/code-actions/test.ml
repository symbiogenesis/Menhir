(* This test runs several parsers, generated from the same grammar, on the
   same inputs, and checks that they cannot be told apart. The parsers are
   produced by the code back-end at every optimization level and by the
   table back-end. A real [ocamllex]-generated lexer is used.

   Everything that can be observed is compared: the outcome (a semantic value,
   positions included; or a syntax error; or an exception raised by a semantic
   action), the order in which the semantic actions are executed, the number
   of tokens that are requested from the lexer, and the state of the lexing
   buffer when the parser stops. *)

open Printf

(* -------------------------------------------------------------------------- *)

(* Observing a parser. *)

type outcome =
  | Accepted of Ast.program
  | Rejected
      (* the parser has raised its exception [Error] *)
  | Aborted of Ast.loc
      (* the semantic action of an error production has raised an exception *)
  | Lexical of int
      (* the lexer has raised an exception *)

type observation = {
  outcome : outcome;
  trace : string list;
  requested : int;
  consumed : int;
  start_p : Lexing.position;
  curr_p : Lexing.position;
}

type parser =
  (Lexing.lexbuf -> Tokens.token) -> Lexing.lexbuf -> outcome

let observe (parse : parser) (input : string) : observation =
  Ast.trace := [];
  let lexbuf = Lexing.from_string input in
  let requested = ref 0 in
  let lexer lexbuf = incr requested; Lexer.token lexbuf in
  let outcome =
    try
      parse lexer lexbuf
    with
    | Ast.Syntax_error loc ->
        Aborted loc
    | Lexer.Error ofs ->
        Lexical ofs
  in
  {
    outcome;
    trace = List.rev !Ast.trace;
    requested = !requested;
    consumed = lexbuf.Lexing.lex_curr_pos;
    start_p = lexbuf.Lexing.lex_start_p;
    curr_p = lexbuf.Lexing.lex_curr_p;
  }

(* -------------------------------------------------------------------------- *)

(* The parsers. *)

let code_O0 : parser = fun lexer lexbuf ->
  try Accepted (Parser_code_O0.main lexer lexbuf)
  with Parser_code_O0.Error -> Rejected

let code_O1 : parser = fun lexer lexbuf ->
  try Accepted (Parser_code_O1.main lexer lexbuf)
  with Parser_code_O1.Error -> Rejected

let code_O2 : parser = fun lexer lexbuf ->
  try Accepted (Parser_code_O2.main lexer lexbuf)
  with Parser_code_O2.Error -> Rejected

let code_O2_st : parser = fun lexer lexbuf ->
  try Accepted (Parser_code_O2_st.main lexer lexbuf)
  with Parser_code_O2_st.Error -> Rejected

let table : parser = fun lexer lexbuf ->
  try Accepted (Parser_table.main lexer lexbuf)
  with Parser_table.Error -> Rejected

(* The table back-end serves as the reference. *)

let reference =
  table

let candidates = [
  "code -O 0", code_O0;
  "code -O 1", code_O1;
  "code -O 2", code_O2;
  "code -O 2 --specialize-token", code_O2_st;
]

(* The code back-end supports only the simplified error-handling strategy,
   so the table back-end is instructed to use this strategy as well; see the
   file [dune]. *)

(* -------------------------------------------------------------------------- *)

(* Comparing observations. *)

let show_position (p : Lexing.position) =
  sprintf "%d:%d" p.Lexing.pos_lnum (p.Lexing.pos_cnum - p.Lexing.pos_bol)

let show_outcome outcome =
  match outcome with
  | Accepted program ->
      sprintf "accepted (%d statements)" (List.length program)
  | Rejected ->
      "rejected"
  | Aborted (p1, p2) ->
      sprintf "aborted at %s-%s" (show_position p1) (show_position p2)
  | Lexical ofs ->
      sprintf "lexical error at offset %d" ofs

let show o =
  sprintf
    "%s; %d actions executed (last: %s); %d tokens requested; \
     %d characters consumed; last token at %s-%s"
    (show_outcome o.outcome)
    (List.length o.trace)
    (match List.rev o.trace with [] -> "none" | p :: _ -> p)
    o.requested o.consumed
    (show_position o.start_p) (show_position o.curr_p)

let accepted, rejected, aborted, lexical =
  ref 0, ref 0, ref 0, ref 0

let check (input : string) =
  let expected = observe reference input in
  begin match expected.outcome with
  | Accepted _ -> incr accepted
  | Rejected -> incr rejected
  | Aborted _ -> incr aborted
  | Lexical _ -> incr lexical
  end;
  candidates |> List.iter (fun (name, candidate) ->
    let actual = observe candidate input in
    if actual <> expected then begin
      printf "Mismatch on the following input:\n%s\n" input;
      printf "table: %s\n" (show expected);
      printf "%s: %s\n" name (show actual);
      exit 1
    end
  )

(* -------------------------------------------------------------------------- *)

(* A deterministic pseudo-random number generator. *)

let seed =
  ref 42

let random bound =
  seed := (!seed * 1103515245 + 12345) land 0x3fffffff;
  (!seed lsr 8) mod bound

let pick (xs : 'a array) : 'a =
  xs.(random (Array.length xs))

(* A generator of well-formed programs. *)

let names =
  [| "x"; "y"; "f"; "acc"; "tmp_1" |]

let operators =
  [| "+"; "-"; "*"; "/"; "<"; "==" |]

let separated n sep f =
  String.concat sep (List.init n (fun _ -> f ()))

let rec expr d =
  match if d <= 0 then random 3 else random 14 with
  | 0 -> string_of_int (random 1000)
  | 1 -> pick names
  | 2 -> "()"
  | 3 | 4 | 5 -> sprintf "%s %s %s" (expr (d - 1)) (pick operators) (expr (d - 1))
  | 6 -> sprintf "(%s)" (expr (d - 1))
  | 7 -> sprintf "-%s" (expr (d - 1))
  | 8 -> sprintf "%s(%s)" (pick names) (separated (random 4) ", " (fun () -> expr (d - 2)))
  | 9 -> sprintf "[%s]" (separated (random 4) "; " (fun () -> expr (d - 2)))
  | 10 -> sprintf "(let %s = %s in\n  %s)" (pick names) (expr (d - 1)) (expr (d - 1))
  | 11 -> sprintf "(if %s then %s else %s)" (expr (d - 2)) (expr (d - 1)) (expr (d - 1))
  | 12 -> sprintf "(if -%s then %s else %s)" (expr (d - 2)) (expr (d - 1)) (expr (d - 1))
  | _ -> sprintf "(fun %s -> %s)" (separated (1 + random 3) " " (fun () -> pick names)) (expr (d - 1))

let stmt () =
  if random 3 = 0 then
    sprintf "let %s = %s;\n" (pick names) (expr 4)
  else
    sprintf "%s;\n" (expr 4)

let program () =
  separated (random 6) "" stmt

(* A generator of ill-formed programs: a well-formed program is damaged by
   removing, inserting, or replacing a few characters, or by truncating it. *)

let fragments =
  [| ";"; ","; "("; ")"; "["; "]"; "+"; "-"; "*"; "<"; "="; "=="; "->"; " ";
     "let "; " in "; "if "; " then "; " else "; "fun "; "x"; "1"; "#" |]

let damage (s : string) : string =
  let n = String.length s in
  if n = 0 then
    pick fragments
  else
    let i = random n in
    match random 4 with
    | 0 ->
        (* Truncate. *)
        String.sub s 0 i
    | 1 ->
        (* Remove a few characters. *)
        let k = min (1 + random 3) (n - i) in
        String.sub s 0 i ^ String.sub s (i + k) (n - i - k)
    | 2 ->
        (* Insert a fragment. *)
        String.sub s 0 i ^ pick fragments ^ String.sub s i (n - i)
    | _ ->
        (* Replace one character with a fragment. *)
        String.sub s 0 i ^ pick fragments ^ String.sub s (i + 1) (n - i - 1)

(* -------------------------------------------------------------------------- *)

(* The inputs. *)

let fixed = [
  "";
  ";";
  "1;";
  "x";
  "x;;";
  "let";
  "let x = 1; x + 2 * 3 - -4;";
  "let x = ;";
  "f(1, 2, g(), [1; 2; []]);\n(fun x y -> x < y == 0);";
  "(); (());";
  "if 0 then 1 else 2; if -x then 1 else 2;";
  "if 0 then 1;";
  "1 + ;";
  "1 +\n  2 *\n    (3\n;";
  "f(1,;";
  "[1; 2;";
  "let x = 1 in x;";
  "(let x = 1 in x) ) ;";
  "1; 2; 3 3;";
  "1 # 2;";
]

let () =
  List.iter check fixed;
  for _ = 1 to 400 do
    let p = program () in
    check p;
    check (damage p);
    check (damage (damage p))
  done;
  (* Check that this test is not vacuous. *)
  assert (!accepted >= 300);
  assert (!rejected >= 100);
  assert (!aborted >= 20);
  assert (!lexical >= 5);
  printf "%d inputs: %d accepted, %d rejected, %d aborted, %d lexical errors.\n"
    (!accepted + !rejected + !aborted + !lexical)
    !accepted !rejected !aborted !lexical
