(* This program runs the GLR parsers of this directory on pseudo-random
   sentences, valid and invalid, and prints what can be observed of each run:
   the semantic value (a DAG, where every node carries a serial number that
   reflects the order in which semantic actions and merge functions were
   executed, and carries the positions that it has received), or the content
   of the exception [Error], or another exception; and the number of tokens
   that have been requested from the lexer.

   By default, one summary line is printed per group of sentences; its
   checksum covers the description of every run in this group. With [-v],
   the description of every run is printed. With [--internal], the fields
   [ddepth] and [locked] of the graph-structured stack, which a client should
   not rely upon, are taken into account in the description of [Error]. *)

open Printf
open Sentences

let verbose =
  ref false

let internal =
  ref false

let scale =
  ref 1

let only =
  ref ""

(* -------------------------------------------------------------------------- *)

(* Describing the content of the exception [Error]. *)

(* The exception carries a list of nodes of the graph-structured stack. We
   print the state and date of these nodes, in order, followed by a checksum
   of the part of the graph-structured stack that is accessible from them. *)

type gnode =
  (int, Obj.t) MenhirGLR.GSS.node

let describe_gss (b : Buffer.t) (nodes : gnode list) =
  let open MenhirGLR.GSS in
  let visited = Hashtbl.create 64 in
  let rec visit (node : gnode) =
    let key = (node.state, node.date) in
    if not (Hashtbl.mem visited key) then begin
      Hashtbl.add visited key ();
      bprintf b "%d/%d" node.state node.date;
      if !internal then bprintf b "~%d" node.ddepth;
      Buffer.add_char b ':';
      MenhirGLR.MiniBabySet.iter (fun edge ->
        bprintf b " %d/%d" edge.node.state edge.node.date;
        if !internal then bprintf b "~%b" edge.locked
      ) node.edges;
      Buffer.add_char b ';';
      MenhirGLR.MiniBabySet.iter (fun edge -> visit edge.node) node.edges
    end
  in
  List.iter visit nodes

let describe_error (nodes : gnode list) : string =
  let open MenhirGLR.GSS in
  let b = Buffer.create 128 in
  describe_gss b nodes;
  sprintf "ERROR tops=[%s] gss=%s"
    (String.concat ";" (List.map (fun (node : gnode) ->
       sprintf "%d/%d" node.state node.date) nodes))
    (Digest.to_hex (Digest.string (Buffer.contents b)))

(* -------------------------------------------------------------------------- *)

(* Running a parser on a sentence. *)

(* The sentence is an array of tokens. The token at index [i] begins at
   offset [4 * i + 1] and ends at offset [4 * i + 3], so its start position
   differs from the end position of the previous token. The initial position
   of the lexing buffer is recognizable, too. Past the end of the array, the
   lexer produces the token [eof] forever. *)

let position cnum =
  { Lexing.pos_fname = ""; pos_lnum = 1; pos_bol = 0; pos_cnum = cnum }

let run
  (parse : (Lexing.lexbuf -> 'tok) -> Lexing.lexbuf -> Tree.t)
  (error : exn -> gnode list option)
  (eof : 'tok)
  (toks : 'tok array)
: string =
  let n = Array.length toks in
  let startp = Array.init (n + 1) (fun i -> position (4 * i + 1))
  and endp = Array.init (n + 1) (fun i -> position (4 * i + 3)) in
  let calls = ref 0 in
  let lexer lexbuf =
    let i = !calls in
    calls := i + 1;
    let j = if i < n then i else n in
    lexbuf.Lexing.lex_start_p <- startp.(j);
    lexbuf.Lexing.lex_curr_p <- endp.(j);
    if i < n then toks.(i) else eof
  in
  let lexbuf = Lexing.from_string "" in
  lexbuf.Lexing.lex_curr_p <- position (-7);
  Tree.reset();
  let outcome =
    match parse lexer lexbuf with
    | tree ->
        let b = Buffer.create 1024 in
        let size = Tree.serialize b tree in
        sprintf "ACCEPT size=%d dag=%s"
          size (Digest.to_hex (Digest.string (Buffer.contents b)))
    | exception e ->
        match error e with
        | Some nodes ->
            describe_error nodes
        | None ->
            sprintf "EXN %s" (Printexc.to_string e)
  in
  sprintf "len=%d %s actions=%d rejects=%d calls=%d"
    n outcome !Tree.counter !Tree.rejects !calls

(* -------------------------------------------------------------------------- *)

(* Running a group of sentences. *)

(* [group name count sentence run] runs the parser on the sentences
   [sentence 0], ..., [sentence (count-1)]. *)

let selected name =
  !only = "" || !only = name

let group name count (sentence : int -> 'tok array) (run : 'tok array -> string) =
  if selected name then begin
    let count = count * !scale in
    let b = Buffer.create 4096 in
    let accepted = ref 0 and errors = ref 0 and exns = ref 0 in
    for seed = 0 to count - 1 do
      let line = run (sentence seed) in
      let has prefix =
        (* The outcome follows the first space. *)
        let i = String.index line ' ' + 1 in
        String.length line >= i + String.length prefix &&
        String.sub line i (String.length prefix) = prefix
      in
      if has "ACCEPT" then incr accepted
      else if has "ERROR" then incr errors
      else incr exns;
      bprintf b "%s %d: %s\n" name seed line;
      if !verbose then printf "%s %d: %s\n" name seed line
    done;
    printf "%s: %d sentences, %d accepted, %d errors, %d exceptions, checksum %s\n%!"
      name count !accepted !errors !exns
      (Digest.to_hex (Digest.string (Buffer.contents b)))
  end

(* -------------------------------------------------------------------------- *)

(* The groups. *)

let amb_error = function Amb.Error nodes -> Some nodes | _ -> None
let clike_error = function Clike.Error nodes -> Some nodes | _ -> None
let json_error = function Json.Error nodes -> Some nodes | _ -> None
let wide_error = function Wide.Error nodes -> Some nodes | _ -> None

let () =
  Arg.parse [
    "-v", Arg.Set verbose, " print a description of every run";
    "--internal", Arg.Set internal, " take ddepth and locked into account";
    "--scale", Arg.Set_int scale, "<n> multiply the number of sentences";
    "--only", Arg.Set_string only, "<group> run only this group";
  ] (fun _ -> ()) "test [options]";

  (* Ambiguous expressions. *)
  group "expr" 400
    (fun seed ->
      let r = rng seed in
      maybe_mutate r AmbGen.alphabet (AmbGen.expr_sentence r (1 + seed mod 12)))
    (run Amb.expr_main amb_error Amb.EOL);
  group "sum" 24
    (fun seed -> AmbGen.sum (1 + seed))
    (run Amb.expr_main amb_error Amb.EOL);
  group "nested" 40
    (fun seed -> AmbGen.nested (1 + seed) (1 + seed mod 5))
    (run Amb.expr_main amb_error Amb.EOL);

  (* S -> S S | a. *)
  group "ss" 24
    (fun seed -> AmbGen.ss_sentence seed)
    (run Amb.ss_main amb_error Amb.EOL);
  group "ss-damaged" 100
    (fun seed ->
      let r = rng seed in
      mutate r AmbGen.alphabet (AmbGen.ss_sentence (1 + seed mod 10)))
    (run Amb.ss_main amb_error Amb.EOL);

  (* Epsilon productions. *)
  group "eps" 400
    (fun seed ->
      let r = rng seed in
      maybe_mutate r AmbGen.alphabet (AmbGen.eps_sentence r (1 + seed mod 10)))
    (run Amb.eps_main amb_error Amb.EOL);

  (* Rejections. *)
  group "rej" 400
    (fun seed ->
      let r = rng seed in
      maybe_mutate r AmbGen.alphabet (AmbGen.rej_sentence r (1 + seed mod 12)))
    (run Amb.rej_main amb_error Amb.EOL);

  (* A mostly deterministic grammar with local ambiguities. *)
  group "clike" 400
    (fun seed ->
      let r = rng seed in
      maybe_mutate r ClikeGen.alphabet (ClikeGen.program r (seed mod 8)))
    (run Clike.program clike_error Clike.EOF);
  group "clike-long" 4
    (fun seed ->
      let r = rng seed in
      ClikeGen.program r (200 * (1 + seed)))
    (run Clike.program clike_error Clike.EOF);

  (* A long program whose last statement is ambiguous. The reduction of the
     whole list of statements then takes place in nondeterministic mode, so a
     reduction task whose extent exceeds 2^16 tokens travels through the
     reduction queue, together with tasks whose extent is small. *)
  group "clike-wide-extent" 1
    (fun seed ->
      let r = rng seed in
      let toks = ClikeGen.program r 7000 in
      let n = Array.length toks in
      assert (n > 0x10000 && toks.(n - 1) = Clike.EOF);
      Array.append (Array.sub toks 0 (n - 1))
        Clike.[| ID 0; STAR; ID 1; SEMI; EOF |])
    (run Clike.program clike_error Clike.EOF);

  (* A deterministic grammar. *)
  group "json" 400
    (fun seed ->
      let r = rng seed in
      maybe_mutate r JsonGen.alphabet (JsonGen.json r (1 + seed mod 40)))
    (run Json.json json_error Json.EOF);
  group "json-long" 4
    (fun seed ->
      let r = rng seed in
      JsonGen.json r (3000 * (1 + seed)))
    (run Json.json json_error Json.EOF);

  (* A grammar with a large automaton. *)
  group "wide" 300
    (fun seed ->
      let r = rng seed in
      maybe_mutate r WideGen.alphabet (WideGen.sentence r (1 + seed mod 12)))
    (run Wide.main wide_error Wide.EOF);
  group "wide-long" 4
    (fun seed -> WideGen.run (5000 * (1 + seed)))
    (run Wide.main wide_error Wide.EOF)
