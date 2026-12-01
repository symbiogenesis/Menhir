(* An independent verification of the abstract syntax trees built by the
   JSON parser: every location is checked against the source text, and a
   summary of the tree is compared with the one that the generator of the
   input computed while it wrote the text. *)

open Ast

type value = Ast.value

type summary = {
  mutable objects : int;
  mutable arrays : int;
  mutable strings : int;
  mutable ints : int;
  mutable floats : int;
  mutable bools : int;
  mutable nulls : int;
  mutable fields : int;
  mutable int_sum : int;
  mutable string_bytes : int;
}

(* [line_starts text] is the sorted array of the offsets where a line
   begins. *)

let line_starts text =
  let starts = ref [0] in
  String.iteri (fun i c -> if c = '\n' then starts := (i + 1) :: !starts) text;
  Array.of_list (List.rev !starts)

(* [unescape s] decodes the body of a string literal. *)

let unescape s =
  let b = Buffer.create (String.length s) in
  let rec loop i =
    if i < String.length s then
      if s.[i] = '\\' then begin
        Buffer.add_char b
          (match s.[i + 1] with 'n' -> '\n' | 't' -> '\t' | c -> c);
        loop (i + 2)
      end
      else begin
        Buffer.add_char b s.[i];
        loop (i + 1)
      end
  in
  loop 0;
  Buffer.contents b

(* [summarize text v] checks the locations found in [v] and returns the
   summary of [v]. *)

let summarize text (v : value) : summary =
  let starts = line_starts text in
  let s = {
    objects = 0; arrays = 0; strings = 0; ints = 0; floats = 0; bools = 0;
    nulls = 0; fields = 0; int_sum = 0; string_bytes = 0;
  } in
  (* A position must carry the offset, the line number and the offset of
     the beginning of the line that correspond to its offset. *)
  let position what (p : Lexing.position) =
    let rec search lo hi =
      (* The line that contains [p] is in the interval [lo, hi). *)
      if lo + 1 = hi then lo
      else
        let mid = (lo + hi) / 2 in
        if starts.(mid) <= p.pos_cnum then search mid hi else search lo mid
    in
    let line = search 0 (Array.length starts) in
    if p.pos_fname <> "" || p.pos_lnum <> line + 1 || p.pos_bol <> starts.(line)
    then
      Bench.fail "%s at offset %d: wrong line information" what p.pos_cnum
  in
  let lexeme ((startp, endp) : location) =
    position "start" startp;
    position "end" endp;
    if startp.pos_cnum >= endp.pos_cnum then
      Bench.fail "empty location at offset %d" startp.pos_cnum;
    String.sub text startp.pos_cnum (endp.pos_cnum - startp.pos_cnum)
  in
  let literal location =
    let lexeme = lexeme location in
    let n = String.length lexeme in
    if n < 2 || lexeme.[0] <> '"' || lexeme.[n - 1] <> '"' then
      Bench.fail "bad location of a string at offset %d"
        (fst location).pos_cnum;
    unescape (String.sub lexeme 1 (n - 2))
  in
  let expect location what ok =
    if not ok then
      Bench.fail "bad location of %s at offset %d"
        what (fst location).Lexing.pos_cnum
  in
  (* [value floor v] checks [v], whose location must begin at or after
     the offset [floor], and returns the offset where [v] ends. *)
  let rec value floor (v : value) : int =
    let lexeme = lexeme v.location in
    let startp, endp = v.location in
    expect v.location "a value" (floor <= startp.pos_cnum);
    let first = lexeme.[0] and last = lexeme.[String.length lexeme - 1] in
    begin match v.desc with
    | Assoc fields ->
        s.objects <- s.objects + 1;
        expect v.location "an object" (first = '{' && last = '}');
        let inside =
          List.fold_left (fun floor (key, location, v) ->
            s.fields <- s.fields + 1;
            s.string_bytes <- s.string_bytes + String.length key;
            expect location "a key"
              (floor <= (fst location).pos_cnum && literal location = key);
            value (snd location).pos_cnum v
          ) (startp.pos_cnum + 1) fields
        in
        expect v.location "an object" (inside < endp.pos_cnum)
    | List values ->
        s.arrays <- s.arrays + 1;
        expect v.location "an array" (first = '[' && last = ']');
        let inside = List.fold_left value (startp.pos_cnum + 1) values in
        expect v.location "an array" (inside < endp.pos_cnum)
    | String contents ->
        s.strings <- s.strings + 1;
        s.string_bytes <- s.string_bytes + String.length contents;
        expect v.location "a string" (literal v.location = contents)
    | Int i ->
        s.ints <- s.ints + 1;
        s.int_sum <- s.int_sum + i;
        expect v.location "an integer" (int_of_string_opt lexeme = Some i)
    | Float x ->
        s.floats <- s.floats + 1;
        expect v.location "a number" (float_of_string_opt lexeme = Some x)
    | Bool b ->
        s.bools <- s.bools + 1;
        expect v.location "a Boolean" (lexeme = string_of_bool b)
    | Null ->
        s.nulls <- s.nulls + 1;
        expect v.location "null" (lexeme = "null")
    end;
    endp.pos_cnum
  in
  ignore (value 0 v);
  s

(* [verify text expectations ~tokens v] compares the summary of [v] and the
   number of tokens that were read with the generator's expectations, a
   list of lines of the form [name count]. *)

let verify text expectations ~tokens (v : value) =
  let s = summarize text v in
  let actual = [
    "tokens", tokens; "objects", s.objects; "arrays", s.arrays;
    "strings", s.strings; "ints", s.ints; "floats", s.floats;
    "bools", s.bools; "nulls", s.nulls; "fields", s.fields;
    "int_sum", s.int_sum; "string_bytes", s.string_bytes;
  ] in
  if List.sort compare expectations <> List.sort compare actual then begin
    List.iter (fun (name, count) ->
      Printf.eprintf "  %s: %d\n" name count) actual;
    Bench.fail "the syntax tree does not match the generator's summary"
  end

let digest (v : value) =
  Bench.digest_of_value v
