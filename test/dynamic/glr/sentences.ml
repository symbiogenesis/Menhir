(* Pseudo-random sentence generators for the grammars of this directory. *)

(* -------------------------------------------------------------------------- *)

(* A small pseudo-random number generator. We do not use [Stdlib.Random]
   because its output depends on the version of OCaml, whereas the expected
   output of this test must not. All intermediate results fit in 31 bits. *)

type rng =
  { mutable state : int }

let rng seed =
  { state = (seed * 7919 + 104729) land 0x3FFFFFF }

let next r =
  (* A 26-bit linear congruential generator; 5 * 2^26 < 2^30. *)
  r.state <- (r.state * 5 + 12345) land 0x3FFFFFF;
  (* Scramble a little and drop the low-order bits, whose period is short. *)
  let x = r.state in
  ((x lxor (x lsr 11)) lsr 4) land 0xFFFF

(* [int r n] is a number in the range [0, n). [n] must be at most 2^16. *)

let int r n =
  next r mod n

(* [split r n] splits [n] as a sum of two positive numbers. *)

let split r n =
  assert (n >= 2);
  let k = 1 + int r (n - 1) in
  k, n - k

(* -------------------------------------------------------------------------- *)

(* A sentence is built in reverse order in an accumulator. *)

type 'tok acc =
  'tok list ref

let push (acc : 'tok acc) (tok : 'tok) =
  acc := tok :: !acc

let finish (acc : 'tok acc) : 'tok array =
  Array.of_list (List.rev !acc)

(* [mutate r alphabet toks] damages the sentence [toks] by deleting,
   inserting, replacing, duplicating one token, or by truncating the
   sentence. The result may or may not be a valid sentence. *)

let mutate r (alphabet : 'tok array) (toks : 'tok array) : 'tok array =
  let n = Array.length toks in
  if n = 0 then toks else
  let i = int r n in
  let random () = alphabet.(int r (Array.length alphabet)) in
  match int r 5 with
  | 0 ->
      (* Delete the token at index [i]. *)
      Array.init (n - 1) (fun j -> if j < i then toks.(j) else toks.(j + 1))
  | 1 ->
      (* Insert a random token at index [i]. *)
      let tok = random() in
      Array.init (n + 1) (fun j ->
        if j < i then toks.(j) else if j = i then tok else toks.(j - 1))
  | 2 ->
      (* Replace the token at index [i]. *)
      let tok = random() in
      Array.init n (fun j -> if j = i then tok else toks.(j))
  | 3 ->
      (* Duplicate the token at index [i]. *)
      Array.init (n + 1) (fun j -> if j <= i then toks.(j) else toks.(j - 1))
  | _ ->
      (* Truncate the sentence at index [i]. *)
      Array.sub toks 0 i

(* [maybe_mutate r alphabet toks] mutates about two sentences out of five,
   and mutates some of them twice. *)

let maybe_mutate r alphabet toks =
  match int r 5 with
  | 0 ->
      mutate r alphabet toks
  | 1 ->
      mutate r alphabet (mutate r alphabet toks)
  | _ ->
      toks

(* -------------------------------------------------------------------------- *)

(* Sentences for the grammars in [amb.mly]. *)

module AmbGen = struct

  open Amb

  let alphabet =
    [| A; B; C; PLUS; STAR; MINUS; LPAREN; RPAREN; EOL |]

  (* An expression with [n] leaves. *)

  let rec expr r acc n =
    if n <= 1 then
      match int r 12 with
      | 0 ->
          push acc LPAREN; expr r acc n; push acc RPAREN
      | 1 ->
          push acc MINUS; expr r acc n
      | 2 | 3 | 4 ->
          push acc B
      | _ ->
          push acc A
    else
      match int r 12 with
      | 0 | 1 ->
          push acc LPAREN; expr r acc n; push acc RPAREN
      | 2 ->
          push acc MINUS; expr r acc n
      | 3 | 4 | 5 | 6 | 7 ->
          let n1, n2 = split r n in
          expr r acc n1; push acc PLUS; expr r acc n2
      | _ ->
          let n1, n2 = split r n in
          expr r acc n1; push acc STAR; expr r acc n2

  let expr_sentence r size =
    let acc = ref [] in
    expr r acc (1 + int r size);
    push acc EOL;
    finish acc

  (* A flat sum of [n] leaves. Parsing it requires cubic time and space. *)

  let sum n =
    let acc = ref [] in
    for i = 0 to n - 1 do
      if i > 0 then push acc PLUS;
      push acc A
    done;
    push acc EOL;
    finish acc

  (* [nested groups n] is the sentence [g * (g * (g * ... g))] where each
     group [g] is a parenthesized flat sum of [n] leaves. Outside of the
     groups, this sentence is unambiguous, so the parser repeatedly enters
     and leaves the deterministic mode, with a stack that keeps growing. *)

  let nested groups n =
    let acc = ref [] in
    for g = 1 to groups do
      if g > 1 then begin push acc STAR; push acc LPAREN end;
      push acc LPAREN;
      for i = 0 to n - 1 do
        if i > 0 then push acc PLUS;
        push acc A
      done;
      push acc RPAREN
    done;
    for _ = 2 to groups do push acc RPAREN done;
    push acc EOL;
    finish acc

  (* A sequence of [n] tokens [A]. *)

  let ss_sentence n =
    Array.init (n + 1) (fun i -> if i < n then A else EOL)

  (* A sentence for [eps_main]. *)

  let eps_sentence r size =
    let acc = ref [] in
    for _ = 0 to int r size do push acc A done;
    if int r 2 = 0 then push acc B;
    if int r 3 > 0 then begin
      push acc MINUS;
      for _ = 1 to int r size do
        push acc C;
        if int r 3 = 0 then push acc B
      done
    end;
    push acc EOL;
    finish acc

  (* A sentence for [rej_main]. *)

  let rec rexpr r acc n =
    if n <= 1 then
      match int r 16 with
      | 0 ->
          push acc LPAREN; rexpr r acc n; push acc RPAREN
      | 1 ->
          push acc C
      | _ ->
          push acc A
    else
      match int r 12 with
      | 0 | 1 ->
          push acc LPAREN; rexpr r acc n; push acc RPAREN
      | 2 | 3 | 4 | 5 | 6 | 7 ->
          let n1, n2 = split r n in
          rexpr r acc n1; push acc PLUS; rexpr r acc n2
      | _ ->
          let n1, n2 = split r n in
          rexpr r acc n1; push acc STAR; rexpr r acc n2

  let rej_sentence r size =
    let acc = ref [] in
    rexpr r acc (1 + int r size);
    push acc EOL;
    finish acc

end

(* -------------------------------------------------------------------------- *)

(* Sentences for the grammar in [clike.mly]. *)

module ClikeGen = struct

  open Clike

  let alphabet =
    [| ID 0; ID 1; INT 7; PLUS; MINUS; STAR; SLASH; ASSIGN; EQ; LT;
       LPAREN; RPAREN; LBRACE; RBRACE; SEMI; COMMA; IF; ELSE; WHILE;
       RETURN; EOF |]

  let id r =
    ID (int r 4)

  let binops =
    [| PLUS; MINUS; STAR; SLASH; EQ; LT |]

  let rec expr r acc n =
    if n <= 1 then
      match int r 4 with
      | 0 ->
          push acc (INT (int r 100))
      | _ ->
          push acc (id r)
    else
      match int r 16 with
      | 0 ->
          push acc LPAREN; expr r acc (n - 1); push acc RPAREN
      | 1 ->
          push acc (id r); push acc ASSIGN; expr r acc (n - 1)
      | 2 ->
          push acc MINUS; expr r acc (n - 1)
      | 3 ->
          push acc STAR; expr r acc (n - 1)
      | 4 ->
          (* A cast, or something that looks like one. *)
          push acc LPAREN; push acc (id r); push acc RPAREN;
          expr r acc (n - 1)
      | 5 | 6 ->
          (* A function call with up to three arguments. *)
          let n1, n2 = split r n in
          expr r acc n1;
          push acc LPAREN;
          let k = int r 4 in
          for i = 1 to k do
            if i > 1 then push acc COMMA;
            expr r acc (1 + n2 / k)
          done;
          push acc RPAREN
      | _ ->
          let n1, n2 = split r n in
          expr r acc n1;
          push acc binops.(int r (Array.length binops));
          expr r acc n2

  let rec stmt r acc depth =
    match int r 14 with
    | 0 ->
        push acc (id r); push acc STAR; push acc (id r); push acc SEMI
    | 1 ->
        push acc (id r); push acc (id r); push acc SEMI
    | 2 ->
        push acc (id r); push acc LPAREN; push acc (id r); push acc RPAREN;
        push acc SEMI
    | 3 | 4 when depth > 0 ->
        push acc IF; push acc LPAREN; expr r acc (1 + int r 4);
        push acc RPAREN;
        stmt r acc (depth - 1);
        if int r 2 = 0 then begin
          push acc ELSE;
          stmt r acc (depth - 1)
        end
    | 5 when depth > 0 ->
        push acc WHILE; push acc LPAREN; expr r acc (1 + int r 4);
        push acc RPAREN;
        stmt r acc (depth - 1)
    | 6 when depth > 0 ->
        push acc LBRACE;
        for _ = 1 to int r 4 do stmt r acc (depth - 1) done;
        push acc RBRACE
    | 7 ->
        push acc RETURN; expr r acc (1 + int r 6); push acc SEMI
    | _ ->
        expr r acc (1 + int r 8); push acc SEMI

  (* A program made of [n] statements. *)

  let program r n =
    let acc = ref [] in
    for _ = 1 to n do stmt r acc 3 done;
    push acc EOF;
    finish acc

end

(* -------------------------------------------------------------------------- *)

(* Sentences for the grammar in [json.mly]. *)

module JsonGen = struct

  open Json

  let alphabet =
    [| LBRACE; RBRACE; LBRACK; RBRACK; COLON; COMMA; TRUE; FALSE; NULL;
       NUM 0; STR 0; EOF |]

  (* The number of components of an object or array that must have [n]
     leaves. A large container cannot be empty. *)

  let arity r n =
    if n > 8 then 2 + int r 3 else int r 5

  let rec value r acc n =
    if n <= 1 then
      match int r 6 with
      | 0 -> push acc TRUE
      | 1 -> push acc FALSE
      | 2 -> push acc NULL
      | 3 -> push acc (STR (int r 10))
      | _ -> push acc (NUM (int r 1000))
    else if int r 2 = 0 then begin
      push acc LBRACE;
      let k = arity r n in
      for i = 1 to k do
        if i > 1 then push acc COMMA;
        push acc (STR (int r 10)); push acc COLON;
        value r acc (n / k)
      done;
      push acc RBRACE
    end
    else begin
      push acc LBRACK;
      let k = arity r n in
      for i = 1 to k do
        if i > 1 then push acc COMMA;
        value r acc (n / k)
      done;
      push acc RBRACK
    end

  let json r size =
    let acc = ref [] in
    value r acc (1 + int r size);
    push acc EOF;
    finish acc

end

(* -------------------------------------------------------------------------- *)

(* Sentences for the grammar produced by [gen_wide.ml]. *)

module WideGen = struct

  open Wide

  let alphabet =
    [| A; PLUS; P; EOF; AMB; B0; B7; B299 |]

  (* A deterministic run of [n] tokens. *)

  let run n =
    Array.init (n + 1) (fun i -> if i < n then A else EOF)

  (* An ambiguous sum of [n] operands, where the long operator is used
     when [long] is true. *)

  let sum r n long =
    let acc = ref [] in
    push acc AMB;
    for i = 0 to n - 1 do
      if i > 0 then begin
        push acc PLUS;
        if long r then for _ = 1 to 8 do push acc P done
      end;
      push acc A
    done;
    push acc EOF;
    finish acc

  let sentence r size =
    match int r 4 with
    | 0 ->
        run (1 + int r (8 * size))
    | 1 ->
        [| B7; EOF |]
    | _ ->
        sum r (1 + int r size) (fun r -> int r 3 = 0)

end
