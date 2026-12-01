let read_file filename =
  let ic = open_in_bin filename in
  Fun.protect
    ~finally:(fun () -> close_in_noerr ic)
    (fun () ->
      let len = in_channel_length ic in
      really_input_string ic len)

let contains ~needle haystack =
  let nlen = String.length needle in
  let hlen = String.length haystack in
  let rec loop i =
    if i + nlen > hlen then false
    else if String.sub haystack i nlen = needle then true
    else loop (i + 1)
  in
  loop 0

let count ~needle haystack =
  let nlen = String.length needle in
  let hlen = String.length haystack in
  let rec loop i acc =
    if i + nlen > hlen then acc
    else if String.sub haystack i nlen = needle then loop (i + nlen) (acc + 1)
    else loop (i + 1) acc
  in
  loop 0 0

let assert_contains filename needle =
  let content = read_file filename in
  if not (contains ~needle content) then begin
    Printf.eprintf "Expected %S in %s, got:\n%s\n" needle filename content;
    exit 1
  end

let assert_count filename needle expected =
  let content = read_file filename in
  let actual = count ~needle content in
  if actual <> expected then begin
    Printf.eprintf
      "Expected %d occurrences of %S in %s, got %d:\n%s\n"
      expected needle filename actual content;
    exit 1
  end

let assert_empty filename =
  let content = read_file filename in
  if content <> "" then begin
    Printf.eprintf "Expected empty %s, got:\n%s\n" filename content;
    exit 1
  end

let () =
  (* 1. $symbolstartpos / $sloc on symbols starting with a nullable prefix
        stays silent without --warn-nullable-positions (even under --strict),
        emits warnings under --warn-nullable-positions (4 cases: direct,
        transitive single-symbol wrap, transitive non-nullable wrap, and
        preceded by an epsilon symbol), and fails under --strict
        --warn-nullable-positions. *)
  assert_empty "unsafe_symbolstartpos_default.err";
  assert_count "unsafe_symbolstartpos.err" "Warning:" 4;
  assert_contains "unsafe_symbolstartpos.err" "inspects symbol nullable_pair";
  assert_contains "unsafe_symbolstartpos.err" "inspects symbol wrap";
  assert_contains "unsafe_symbolstartpos.err" "inspects symbol nonnull_wrap";
  assert_contains "unsafe_symbolstartpos.err" "nullable symbol opt_kw";

  assert_count "unsafe_symbolstartpos_strict.err" "Error:" 4;
  assert_contains "unsafe_symbolstartpos_strict.err" "inspects symbol nullable_pair";
  assert_contains "unsafe_symbolstartpos_strict.err" "nullable symbol opt_kw";

  (* 2. Safe productions using $symbolstartpos/$sloc emit no warning even
        under --strict. *)
  assert_empty "safe_symbolstartpos.err";

  (* 3. $startpos/$loc/$startofs on a production starting with a nullable
        symbol stays silent without --warn-nullable-positions (even under
        --strict), emits warnings under --warn-nullable-positions (4 total:
        $startpos, $loc, $startofs, and epsilon prefix; not on the empty
        production), and fails under --strict --warn-nullable-positions. *)
  assert_empty "nullable_startpos_default.err";

  assert_count "nullable_startpos_warn.err" "Warning:" 4;
  assert_contains "nullable_startpos_warn.err" "first symbol (opt_a) is nullable";
  assert_contains "nullable_startpos_warn.err" "first symbol (emp) is nullable";
  assert_contains "nullable_startpos_warn.err" "consider using $symbolstartpos or $sloc";

  assert_count "nullable_startpos_strict.err" "Error:" 4;
  assert_contains "nullable_startpos_strict.err" "first symbol (opt_a) is nullable"
