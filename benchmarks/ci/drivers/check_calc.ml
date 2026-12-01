(* An independent oracle for the grammars [calc] and [calc-stratified],
   which define the same language and the same semantics.

   This recursive-descent evaluator reads the tokens from left to right and
   stops at the first token that cannot continue a valid sentence, so the
   index where it stops is the index of the token that an LR parser must
   reject. *)

open Parser

type value = int

exception Stuck of int

let expected (tokens : token array) : value Bench.outcome option =
  let n = Array.length tokens in
  let next = ref 0 in
  let peek () = if !next < n then Some tokens.(!next) else None in
  let stuck () = raise (Stuck !next) in
  let rec expr () =
    let accu = ref (term ()) in
    let rec loop () =
      match peek () with
      | Some PLUS -> incr next; accu := !accu + term (); loop ()
      | Some MINUS -> incr next; accu := !accu - term (); loop ()
      | _ -> !accu
    in
    loop ()
  and term () =
    let accu = ref (sfactor ()) in
    let rec loop () =
      match peek () with
      | Some TIMES -> incr next; accu := !accu * sfactor (); loop ()
      | Some DIV ->
          incr next;
          let f = sfactor () in
          accu := if f = 0 then Int.max_int else !accu / f;
          loop ()
      | _ -> !accu
    in
    loop ()
  and sfactor () =
    match peek () with
    | Some MINUS -> incr next; - (sfactor ())
    | _ -> factor ()
  and factor () =
    match peek () with
    | Some (INT i) -> incr next; i
    | Some LPAREN ->
        incr next;
        let v = expr () in
        (match peek () with Some RPAREN -> incr next; v | _ -> stuck ())
    | _ -> stuck ()
  in
  match
    let v = expr () in
    match peek () with Some EOL -> incr next; v | _ -> stuck ()
  with
  | v -> Some (Bench.Value v)
  | exception Stuck i -> Some (Bench.Syntax_error i)

let digest (v : value) =
  string_of_int v
