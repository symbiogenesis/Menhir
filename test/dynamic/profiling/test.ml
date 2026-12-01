let read_lines filename =
  let ic = open_in filename in
  let rec loop acc =
    match input_line ic with
    | line -> loop (line :: acc)
    | exception End_of_file ->
        close_in ic;
        List.rev acc
  in
  loop []

let () =
  let profile_file = "profile.out" in
  if Sys.file_exists profile_file then
    Sys.remove profile_file;
  let lexbuf = Lexing.from_string "(1 + 2) * (3 + 4) - 5\n" in
  Lexing.set_filename lexbuf "sample.calc";
  let result = Parser.main Lexer.token lexbuf in
  assert (result = 16);
  assert (Sys.file_exists profile_file);
  match read_lines profile_file with
  | [ line ] ->
      begin match List.map String.trim (String.split_on_char ',' line) with
      | [ base; fname; s_lexer; s_push; s_words; s_casetag; s_casetok ] ->
          assert (Filename.basename base = "parser");
          assert (fname = "sample.calc");
          let c_lexer = int_of_string s_lexer
          and c_push = int_of_string s_push
          and c_words = int_of_string s_words
          and c_casetag = int_of_string s_casetag
          and c_casetok = int_of_string s_casetok in
          assert (c_lexer > 0);
          assert (c_push > 0);
          assert (c_words >= 2 * c_push);
          assert (c_casetag > 0);
          assert (c_casetok > 0)
      | _ ->
          failwith ("unexpected profile line format: " ^ line)
      end
  | lines ->
      failwith (Printf.sprintf "expected 1 line in %s, got %d" profile_file (List.length lines))
