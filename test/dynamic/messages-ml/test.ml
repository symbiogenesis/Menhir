module I = Parser.MenhirInterpreter

let read_all filename =
  let ic = open_in_bin filename in
  let len = in_channel_length ic in
  let s = really_input_string ic len in
  close_in ic;
  s

let contains haystack needle =
  let hlen = String.length haystack and nlen = String.length needle in
  let rec loop i =
    if i + nlen > hlen then false
    else if String.sub haystack i nlen = needle then true
    else loop (i + 1)
  in
  loop 0

let count_occurrences haystack needle =
  let hlen = String.length haystack and nlen = String.length needle in
  let rec loop i acc =
    if i + nlen > hlen then acc
    else if String.sub haystack i nlen = needle then loop (i + nlen) (acc + 1)
    else loop (i + 1) acc
  in
  loop 0 0

let failing_state tokens =
  let pos = Lexing.dummy_pos in
  let rec feed cp ts =
    match cp with
    | I.InputNeeded _ ->
        begin match ts with
        | [] -> assert false
        | tok :: rest -> feed (I.offer cp (tok, pos, pos)) rest
        end
    | I.Shifting _ | I.AboutToReduce _ ->
        feed (I.resume cp) ts
    | I.HandlingError env ->
        I.current_state_number env
    | I.Accepted _ | I.Rejected ->
        assert false
  in
  feed (Parser.Incremental.main pos) tokens

let () =
  let s_eof = failing_state [ Parser.EOF ] in
  let s_plus_eof = failing_state [ Parser.INT 1; Parser.PLUS; Parser.EOF ] in
  let s_int_int = failing_state [ Parser.INT 1; Parser.INT 2 ] in

  assert (Errors.message s_eof = Errors.Unexpected_eof);
  assert (Errors.message s_plus_eof = Errors.Expected_rhs "expression after '+'");
  assert (Errors.message s_int_int = Errors.Unexpected_token);

  assert (Updated_errors.message s_eof = Updated_errors.Unexpected_eof);
  assert (Updated_errors.message s_plus_eof = Updated_errors.Expected_rhs "expression after '+'");
  assert (Updated_errors.message s_int_int = Updated_errors.Unexpected_token);

  assert (Merged_errors.message s_eof = Merged_errors.Unexpected_eof);
  assert (Merged_errors.message s_plus_eof = Merged_errors.Expected_rhs "expression after '+'");
  assert (Merged_errors.message s_int_int = Merged_errors.Unexpected_token);

  let compiled = read_all "errors.ml" in
  assert (contains compiled "errors.messages_ml\"");

  let updated = read_all "updated.messages_ml" in
  assert (contains updated "type syntax_error =");

  let merged = read_all "merged.messages_ml" in
  assert (count_occurrences merged "type syntax_error =" = 1);
  assert (not (contains merged "#@ WARNING:"));

  let cmp = read_all "compare.out" in
  assert (cmp = "")
