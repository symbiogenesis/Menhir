(* An independent oracle for the grammar [json]: a recursive-descent parser
   that builds the same abstract syntax tree. It stops at the first token
   that cannot continue a valid sentence, so the index where it stops is
   the index of the token that an LR parser must reject. *)

open Parser

type value = Ast.value

exception Stuck of int

let expected (tokens : token array) : value Bench.outcome option =
  let n = Array.length tokens in
  let next = ref 0 in
  let peek () = if !next < n then Some tokens.(!next) else None in
  let stuck () = raise (Stuck !next) in
  let expect token = if peek () = Some token then incr next else stuck () in
  (* [separated closing element] parses a possibly empty list of elements
     separated by commas, up to the closing delimiter, which is not read. *)
  let separated closing element =
    if peek () = Some closing then []
    else
      let rec loop accu =
        let accu = element () :: accu in
        if peek () = Some COMMA then (incr next; loop accu) else List.rev accu
      in
      loop []
  in
  let rec value () : value =
    match peek () with
    | Some LEFT_BRACE ->
        incr next;
        let fields = separated RIGHT_BRACE field in
        expect RIGHT_BRACE;
        `Assoc fields
    | Some LEFT_BRACK ->
        incr next;
        let values = separated RIGHT_BRACK value in
        expect RIGHT_BRACK;
        `List values
    | Some (STRING s) -> incr next; `String s
    | Some (INT i) -> incr next; `Int i
    | Some (FLOAT x) -> incr next; `Float x
    | Some TRUE -> incr next; `Bool true
    | Some FALSE -> incr next; `Bool false
    | Some NULL -> incr next; `Null
    | _ -> stuck ()
  and field () =
    match peek () with
    | Some (ID k) -> incr next; expect COLON; let v = value () in (k, v)
    | _ -> stuck ()
  in
  match let v = value () in expect EOF; v with
  | v -> Some (Bench.Value v)
  | exception Stuck i -> Some (Bench.Syntax_error i)

let digest (v : value) =
  Bench.digest_of_value v
