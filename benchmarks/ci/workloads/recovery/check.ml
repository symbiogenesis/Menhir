(* An independent oracle for the grammar [recovery].

   The input is cut into lines at the [EOL] tokens, and every line is
   evaluated by a recursive-descent evaluator. A line where this evaluator
   gets stuck is a line that the parser must skip.

   This model of error recovery is exact as long as no error is detected at
   an [EOL] token: under the legacy strategy, the parser discards the token
   where it detects an error, so an error at [EOL] would make it skip the
   next line as well. The benchmark's inputs are constructed so that this
   never happens, and the oracle refuses any input where it does. *)

open Parser

type value = int * int * int

exception Stuck of int

(* [line tokens first] evaluates the line that begins at index [first] and
   returns its value, if it is valid, and the index of its [EOL] token. *)

let line (tokens : token array) first : int option * int =
  let next = ref first in
  let peek () = tokens.(!next) in
  let stuck () = raise (Stuck !next) in
  let rec expr () =
    let accu = ref (term ()) in
    let rec loop () =
      match peek () with
      | PLUS -> incr next; accu := !accu + term (); loop ()
      | MINUS -> incr next; accu := !accu - term (); loop ()
      | _ -> !accu
    in
    loop ()
  and term () =
    let accu = ref (sfactor ()) in
    let rec loop () =
      match peek () with
      | TIMES -> incr next; accu := !accu * sfactor (); loop ()
      | DIV ->
          incr next;
          let f = sfactor () in
          accu := if f = 0 then Int.max_int else !accu / f;
          loop ()
      | _ -> !accu
    in
    loop ()
  and sfactor () =
    match peek () with
    | MINUS -> incr next; - (sfactor ())
    | _ -> factor ()
  and factor () =
    match peek () with
    | INT i -> incr next; i
    | LPAREN ->
        incr next;
        let v = expr () in
        (match peek () with RPAREN -> incr next; v | _ -> stuck ())
    | _ -> stuck ()
  in
  match
    let v = expr () in
    match peek () with EOL -> v | _ -> stuck ()
  with
  | v -> Some v, !next
  | exception Stuck i ->
      if tokens.(i) = EOL || tokens.(i) = EOF then
        Bench.fail "unsuitable input: an error is detected at the end of a line";
      let rec skip i = if tokens.(i) = EOL then i else skip (i + 1) in
      None, skip i

let expected (tokens : token array) : value Bench.outcome option =
  let rec lines first ((checksum, valid, recovered) as accu) =
    if tokens.(first) = EOF then accu
    else
      match line tokens first with
      | Some v, eol -> lines (eol + 1) (31 * checksum + v, valid + 1, recovered)
      | None, eol -> lines (eol + 1) (31 * checksum + 7, valid, recovered + 1)
  in
  Some (Bench.Value (lines 0 (0, 0, 0)))

let digest ((checksum, valid, recovered) : value) =
  Printf.sprintf "%d/%d/%d" checksum valid recovered
