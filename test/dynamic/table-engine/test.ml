(* This test checks that the engine that the table back-end uses, namely
   [MenhirLib.TableInterpreter.Make], which reads the packed tables directly,
   behaves exactly like the reference engine, [MenhirLib.Engine.Make], applied
   to the very same tables. This is the specification of the former.

   The two engines are run side by side on valid and invalid inputs. Every
   checkpoint is compared (current state, lookahead positions, and the whole
   stack, including semantic values and positions), under both error-handling
   strategies. The drivers [loop], [loop_handle], and [loop_handle_undo] are
   entered from every kind of checkpoint, in normal mode and while an error is
   being handled, and are compared with textbook loops that drive the
   reference engine one step at a time. The monolithic entry point is
   compared in the same way, down to the number of tokens that are requested
   from the lexer. *)

open Printf
open Tokens

(* -------------------------------------------------------------------------- *)

(* Input generation. *)

(* A linear congruential generator, so that the test is deterministic and
   does not depend on the version of the OCaml standard library. *)

let seed = ref 0

let reseed s =
  seed := (s * 7919 + 17) land 0x3FFFFFFF

let random n =
  seed := (!seed * 1103515245 + 12345) land 0x3FFFFFFF;
  (!seed lsr 7) mod n

let idents = [| "x"; "y"; "foo"; "f"; "g" |]

let ident () = IDENT idents.(random (Array.length idents))

(* These functions prepend the tokens of a random expression or statement in
   front of the list [acc], in reverse order. *)

let rec expr d acc =
  match if d <= 0 then random 2 else random 14 with
  | 0 -> INT (random 1000) :: acc
  | 1 -> ident() :: acc
  | 2 -> RPAREN :: expr (d - 1) (LPAREN :: acc)
  | 3 | 4 | 5 | 6 as k ->
      let op = [| PLUS; MINUS; TIMES; DIV |].(k - 3) in
      expr (d - 1) (op :: expr (d - 1) acc)
  | 7 -> expr (d - 1) (MINUS :: acc)
  | 8 -> RPAREN :: exprs (d - 1) (random 4) (LPAREN :: ident() :: acc)
  | 9 -> RBRACKET :: exprs (d - 1) (random 3) (LBRACKET :: acc)
  | 10 -> RBRACKET :: expr (d - 1) (LBRACKET :: expr (d - 1) acc)
  | 11 -> ident() :: DOT :: expr (d - 1) acc
  | _ -> INT (random 10) :: acc

and exprs d n acc =
  if n = 0 then acc
  else if n = 1 then expr d acc
  else exprs d (n - 1) (COMMA :: expr d acc)

let rec stmt d acc =
  match if d <= 0 then 9 else random 10 with
  | 0 -> SEMI :: expr 3 (EQ :: ident() :: LET :: acc)
  | 1 ->
      let acc = RBRACE :: stmts (d - 1) (random 4) (LBRACE :: acc) in
      if random 2 = 0 then SEMI :: acc else acc
  | 2 -> stmt (d - 1) (ELSE :: stmt (d - 1) (THEN :: expr 2 (IF :: acc)))
  | 3 -> stmt (d - 1) (DO :: expr 2 (WHILE :: acc))
  | _ -> SEMI :: expr 3 acc

and stmts d n acc =
  if n = 0 then acc else stmts d (n - 1) (stmt d acc)

let garbage =
  [| RPAREN; LPAREN; PLUS; SEMI; LET; EQ; RBRACE; LBRACE; COMMA; IDENT "x";
     INT 7; TIMES; ELSE; THEN; DO; RBRACKET; LBRACKET; DOT; EOF |]

(* [mutate tokens] removes, replaces, or inserts one token. *)

let mutate (tokens : token list) : token list =
  let n = List.length tokens in
  if n = 0 then [ garbage.(random (Array.length garbage)) ] else
  let i = random n in
  let g = garbage.(random (Array.length garbage)) in
  let kind = random 3 in
  List.concat (List.mapi (fun j token ->
    if j <> i then [ token ]
    else match kind with
    | 0 -> []
    | 1 -> [ g ]
    | _ -> [ g; token ]
  ) tokens)

(* Each token receives distinct, made-up positions. *)

let position line offset =
  { Lexing.pos_fname = "input"; pos_lnum = line; pos_bol = 21 * (line - 1);
    pos_cnum = offset }

let initial =
  position 1 0

let triples (tokens : token list) =
  Array.of_list (List.mapi (fun k token ->
    let line = 1 + k / 7 in
    (token, position line (3 * k + 1), position line (3 * k + 3))
  ) (tokens @ [ EOF ]))

(* The inputs. Some are valid; others have been mutated up to three times. *)

let inputs : (token * Lexing.position * Lexing.position) array list =
  let inputs = ref [] in
  for i = 1 to 150 do
    reseed i;
    let tokens = List.rev (stmts 2 (1 + i mod 4) []) in
    inputs := triples tokens :: !inputs;
    let tokens = ref tokens in
    for _ = 1 to 3 do
      tokens := mutate !tokens;
      inputs := triples !tokens :: !inputs
    done
  done;
  (* A few special cases. *)
  List.iter (fun tokens -> inputs := triples tokens :: !inputs) [
    [];
    [ SEMI ];
    [ INT 1 ];
    [ INT 1; SEMI ];
    [ RPAREN; RPAREN; SEMI; LPAREN; SEMI; PLUS ];
    [ LBRACE; LBRACE; INT 1; SEMI; RBRACE ];
    [ INT 1; SEMI; EOF; INT 2; SEMI ];
    List.init 60 (fun _ -> LPAREN) @ [ INT 1 ] @ List.init 60 (fun _ -> RPAREN) @ [ SEMI ];
    List.init 60 (fun _ -> LBRACKET) @ [ INT 1 ] @ List.init 59 (fun _ -> RBRACKET) @ [ SEMI ];
  ];
  List.rev !inputs

(* -------------------------------------------------------------------------- *)

(* Token suppliers. *)

(* Requesting a token beyond the end of the input raises [End_of_input]. This
   can happen under the legacy strategy, where the parser can keep requesting
   tokens while it attempts to recover from an error at the end of the input.
   The two engines must then fail in the same way at the same time. *)

exception End_of_input

(* [supplier input i] is a supplier that begins reading at index [i], paired
   with a function that tells how many tokens have been requested so far. *)

let supplier input i =
  let next = ref i in
  let read () =
    let k = !next in
    incr next;
    if k < Array.length input then input.(k) else raise End_of_input
  in
  read, (fun () -> !next - i)

(* [lexer input] is a lexer that updates the positions in the lexing buffer,
   as a lexer produced by [ocamllex] does, paired with a lexing buffer. *)

let lexer input =
  let read, count = supplier input 0 in
  let lexbuf = Lexing.from_string "" in
  lexbuf.Lexing.lex_curr_p <- initial;
  let lexer lexbuf =
    let (token, startp, endp) = read() in
    lexbuf.Lexing.lex_start_p <- startp;
    lexbuf.Lexing.lex_curr_p <- endp;
    token
  in
  lexer, lexbuf, count

(* -------------------------------------------------------------------------- *)

(* Descriptions of environments and checkpoints. A description contains only
   data, so two descriptions can be compared using OCaml's generic equality.
   A description is obtained through the public API, which both engines
   implement. *)

type env = {
  current: int;
  lookahead: Lexing.position * Lexing.position;
  has_default_reduction: bool;
  (* For each stack cell: a state, a semantic value, two positions. *)
  stack: (int * Obj.t * Lexing.position * Lexing.position) list;
}

type checkpoint =
  | InputNeeded of env
  | Shifting of env * env * bool
  | AboutToReduce of env * int
  | HandlingError of env
  | Accepted of Obj.t
  | Rejected

(* The outcome of running a piece of code. *)

type 'a outcome =
  | Returned of 'a
  | Raised of exn

(* An assertion failure carries a location in the source code of the engine,
   which is not the same for the two engines, so it is replaced with the
   exception [Assertion]. (An assertion can fail in the function [shifts],
   in both engines, when [input_needed] has been used to request a token in
   a state where the parser normally does not need one.) *)

exception Assertion

let outcome f =
  match f() with
  | v -> Returned v
  | exception (Assert_failure _) -> Raised Assertion
  | exception e -> Raised e

module type PARSER = sig
  exception Error
  val main: (Lexing.lexbuf -> token) -> Lexing.lexbuf -> Ast.program
  module MenhirInterpreter : MenhirLib.IncrementalEngine.INCREMENTAL_ENGINE
    with type token = token
  module Incremental : sig
    val main: Lexing.position -> Ast.program MenhirInterpreter.checkpoint
  end
  module Tables : MenhirLib.TableFormat.TABLES
    with type token = token
end


(* [Describe] builds descriptions for an arbitrary engine. *)

module Describe (E : MenhirLib.IncrementalEngine.INCREMENTAL_ENGINE) = struct

  let rec stack env accu =
    match E.top env, E.pop env with
    | None, None ->
        List.rev accu
    | Some (E.Element (s, v, startp, endp)), Some env ->
        stack env ((E.number s, Obj.repr v, startp, endp) :: accu)
    | _, _ ->
        assert false

  let env env = {
    current = E.current_state_number env;
    lookahead = E.positions env;
    has_default_reduction = E.env_has_default_reduction env;
    stack = stack env [];
  }

  let describe (checkpoint : 'a E.checkpoint) : checkpoint =
    match checkpoint with
    | E.InputNeeded e -> InputNeeded (env e)
    | E.Shifting (e1, e2, b) -> Shifting (env e1, env e2, b)
    | E.AboutToReduce (e, prod) -> AboutToReduce (env e, E.production_index prod)
    | E.HandlingError e -> HandlingError (env e)
    | E.Accepted v -> Accepted (Obj.repr v)
    | E.Rejected -> Rejected

end

(* -------------------------------------------------------------------------- *)

(* Statistics, used to check that the test exercises what it claims. *)

let checkpoints = ref 0
let errors = ref 0
let accepted = ref 0
let rejected = ref 0
let aborted = ref 0
let exhausted = ref 0
let driver_runs = ref 0
let driver_failures = ref 0

(* -------------------------------------------------------------------------- *)

module Compare (P : PARSER) (S : sig

  (* The name of this parser. *)
  val name: string

  (* The error-handling strategy that this parser was compiled with. It
     determines the behavior of the monolithic API. *)
  val strategy: [ `Legacy | `Simplified ]

end) = struct

  (* [I] is the engine under test. [R] is the reference engine. *)

  module I = P.MenhirInterpreter
  module R = MenhirLib.Engine.Make (MenhirLib.TableInterpreter.MakeEngineTable (P.Tables))
  module DI = Describe (I)
  module DR = Describe (R)

  let fail input_number where =
    failwith (sprintf "%s: input %d: the two engines disagree: %s"
                S.name input_number where)

  (* The start state. *)

  let start_state =
    match P.Incremental.main initial with
    | I.InputNeeded env -> I.current_state_number env
    | _ -> assert false

  (* Textbook drivers for the reference engine. They take one step at a time,
     by calling [offer] or [resume], so they involve none of the optimized
     loops. *)

  let rec ref_loop strategy read checkpoint =
    match checkpoint with
    | R.InputNeeded _ ->
        ref_loop strategy read (R.offer checkpoint (read()))
    | R.Shifting _ | R.AboutToReduce _ | R.HandlingError _ ->
        ref_loop strategy read (R.resume ~strategy checkpoint)
    | R.Accepted v ->
        v
    | R.Rejected ->
        raise R.Error

  let rec ref_loop_handle succeed fail read checkpoint =
    match checkpoint with
    | R.InputNeeded _ ->
        ref_loop_handle succeed fail read (R.offer checkpoint (read()))
    | R.Shifting _ | R.AboutToReduce _ ->
        ref_loop_handle succeed fail read (R.resume checkpoint)
    | R.HandlingError _ | R.Rejected ->
        fail checkpoint
    | R.Accepted v ->
        succeed v

  let rec ref_loop_handle_undo succeed fail read (inputneeded, checkpoint) =
    match checkpoint with
    | R.InputNeeded _ ->
        ref_loop_handle_undo succeed fail read
          (checkpoint, R.offer checkpoint (read()))
    | R.Shifting _ | R.AboutToReduce _ ->
        ref_loop_handle_undo succeed fail read
          (inputneeded, R.resume checkpoint)
    | R.HandlingError _ | R.Rejected ->
        fail inputneeded checkpoint
    | R.Accepted v ->
        succeed v

  (* The outcome of a driver that stops at the first error. *)

  type handled =
    | Succeeded of Obj.t
    | Failed of checkpoint
    | Undone of bool * checkpoint * checkpoint

  (* [drivers n input k strategy ci cr] enters every driver from the pair of
     checkpoints [ci] and [cr], which the two engines have reached after
     reading [k] tokens, and compares the outcomes and the number of tokens
     that have been requested. A checkpoint is persistent, so this does not
     disturb the caller. *)

  let drivers n input k strategy (ci : Ast.program I.checkpoint) (cr : Obj.t R.checkpoint) =
    let run where fi fr =
      let read, count_i = supplier input k in
      let oi = outcome (fun () -> fi read) in
      let read, count_r = supplier input k in
      let or_ = outcome (fun () -> fr read) in
      incr driver_runs;
      (match oi with Returned _ -> () | Raised _ -> incr driver_failures);
      if oi <> or_ || count_i() <> count_r() then fail n where
    in
    (* [loop], against the textbook loop and against the reference engine's
       own loop. *)
    run "loop"
      (fun read -> Obj.repr (I.loop ~strategy read ci))
      (fun read -> ref_loop strategy read cr);
    run "loop (reference)"
      (fun read -> R.loop ~strategy read cr)
      (fun read -> ref_loop strategy read cr);
    (* [loop_handle]. *)
    run "loop_handle"
      (fun read ->
        I.loop_handle
          (fun v -> Succeeded (Obj.repr v))
          (fun c -> Failed (DI.describe c))
          read ci)
      (fun read ->
        ref_loop_handle
          (fun v -> Succeeded v)
          (fun c -> Failed (DR.describe c))
          read cr);
    run "loop_handle (reference)"
      (fun read ->
        R.loop_handle
          (fun v -> Succeeded v)
          (fun c -> Failed (DR.describe c))
          read cr)
      (fun read ->
        ref_loop_handle
          (fun v -> Succeeded v)
          (fun c -> Failed (DR.describe c))
          read cr);
    (* [loop_handle_undo] and [acceptable] require an [InputNeeded]
       checkpoint. *)
    match ci, cr with
    | I.InputNeeded _, R.InputNeeded _ ->
        run "loop_handle_undo"
          (fun read ->
            I.loop_handle_undo
              (fun v -> Succeeded (Obj.repr v))
              (fun c0 c -> Undone (c0 == ci, DI.describe c0, DI.describe c))
              read ci)
          (fun read ->
            ref_loop_handle_undo
              (fun v -> Succeeded v)
              (fun c0 c -> Undone (c0 == cr, DR.describe c0, DR.describe c))
              read (cr, cr));
        Array.iter (fun token ->
          let ai = outcome (fun () -> I.acceptable ci token initial)
          and ar = outcome (fun () -> R.acceptable cr token initial) in
          if ai <> ar then fail n "acceptable";
          let si =
            outcome (fun () ->
              match I.shifts (I.offer ci (token, initial, initial)) with
              | None -> None
              | Some env -> Some (DI.env env))
          and sr =
            outcome (fun () ->
              match R.shifts (R.offer cr (token, initial, initial)) with
              | None -> None
              | Some env -> Some (DR.env env))
          in
          if si <> sr then fail n "shifts"
        ) garbage
    | I.InputNeeded _, _ | _, R.InputNeeded _ ->
        assert false
    | _, _ ->
        ()

  (* [input_needed n input k strategy ci cr] turns the environment found in
     the checkpoints [ci] and [cr] into an [InputNeeded] checkpoint, and
     enters the drivers from there. If an error is being handled, then the
     [error] flag of this environment is set, which is unusual. *)

  let input_needed n input k strategy ci cr =
    match ci, cr with
    | I.Shifting (_, ei, _), R.Shifting (_, er, _)
    | I.AboutToReduce (ei, _), R.AboutToReduce (er, _)
    | I.HandlingError ei, R.HandlingError er ->
        drivers n input k strategy (I.input_needed ei) (R.input_needed er)
    | _, _ ->
        ()

  (* [stepwise n input strategy] runs the two engines side by side, one step
     at a time, and compares every checkpoint. *)

  let stepwise n input strategy =
    let read_i, count_i = supplier input 0
    and read_r, count_r = supplier input 0 in
    let rec loop steps (ci : Ast.program I.checkpoint) (cr : Obj.t R.checkpoint) =
      incr checkpoints;
      if DI.describe ci <> DR.describe cr then
        fail n (sprintf "checkpoint %d" steps);
      if count_i() <> count_r() then
        fail n (sprintf "tokens requested at checkpoint %d" steps);
      (* Enter the drivers from this checkpoint, every so often. *)
      let probe = (steps + n) mod 4 = 0 in
      match ci, cr with
      | I.Accepted _, _ ->
          incr accepted
      | I.Rejected, _ ->
          incr rejected
      | I.InputNeeded _, _ ->
          if probe then drivers n input (count_i()) strategy ci cr;
          next steps
            (outcome (fun () -> I.offer ci (read_i())))
            (outcome (fun () -> R.offer cr (read_r())))
      | (I.Shifting _ | I.AboutToReduce _ | I.HandlingError _), _ ->
          (match ci with I.HandlingError _ -> incr errors | _ -> ());
          if probe then begin
            drivers n input (count_i()) strategy ci cr;
            input_needed n input (count_i()) strategy ci cr
          end;
          next steps
            (outcome (fun () -> I.resume ~strategy ci))
            (outcome (fun () -> R.resume ~strategy cr))
    and next steps oi or_ =
      match oi, or_ with
      | Returned ci, Returned cr ->
          loop (steps + 1) ci cr
      | Raised ei, Raised er ->
          (* A semantic action has aborted the parser, or the parser has
             requested a token beyond the end of the input. *)
          (match ei with
           | Ast.Abort _ -> incr aborted
           | End_of_input -> incr exhausted
           | _ -> ());
          if ei <> er || count_i() <> count_r() then
            fail n (sprintf "exception after checkpoint %d" steps)
      | Returned _, Raised _ | Raised _, Returned _ ->
          fail n (sprintf "exception after checkpoint %d" steps)
    in
    loop 0 (P.Incremental.main initial) (R.start start_state initial)

  (* [monolithic n input] compares the monolithic entry point of the generated
     parser with the textbook loop and with the reference engine's entry
     point. The result, the number of tokens requested, and the final state
     of the lexing buffer must agree. *)

  let monolithic n input =
    let observe (f : (Lexing.lexbuf -> token) -> Lexing.lexbuf -> Obj.t) =
      let lexer, lexbuf, count = lexer input in
      let o = outcome (fun () -> f lexer lexbuf) in
      o, count(), lexbuf.Lexing.lex_start_p, lexbuf.Lexing.lex_curr_p
    in
    let actual =
      observe (fun lexer lexbuf -> Obj.repr (P.main lexer lexbuf))
    and expected =
      observe (fun lexer lexbuf ->
        let initial = lexbuf.Lexing.lex_curr_p in
        ref_loop S.strategy
          (R.lexer_lexbuf_to_supplier lexer lexbuf)
          (R.start start_state initial))
    and reference =
      observe (fun lexer lexbuf ->
        R.entry S.strategy start_state lexer lexbuf)
    in
    if actual <> expected then fail n "monolithic entry point";
    if reference <> expected then fail n "monolithic entry point (reference)"

  let () =
    List.iteri (fun n input ->
      stepwise n input `Legacy;
      stepwise n input `Simplified;
      monolithic n input
    ) inputs

end

(* -------------------------------------------------------------------------- *)

module L =
  Compare (Legacy) (struct let name = "legacy" let strategy = `Legacy end)

module S =
  Compare (Simplified) (struct let name = "simplified" let strategy = `Simplified end)

(* Check that the inputs have exercised every kind of event, a significant
   number of times. *)

let () =
  let check name count threshold =
    if count < threshold then
      failwith (sprintf "only %d %s (at least %d expected)" count name threshold)
  in
  check "checkpoints" !checkpoints 100000;
  check "error-handling checkpoints" !errors 5000;
  check "accepted runs" !accepted 500;
  check "rejected runs" !rejected 500;
  check "aborted runs" !aborted 100;
  check "runs that have exhausted the input" !exhausted 50;
  check "driver runs" !driver_runs 200000;
  check "failed driver runs" !driver_failures 30000
