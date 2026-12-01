(* A calculator that reads a sequence of lines and recovers from syntax
   errors: a line that contains an error is skipped up to its end. This
   relies on the [error] token and on the legacy error-handling strategy,
   which only the table back-end offers. *)

%token <int> INT
%token PLUS MINUS TIMES DIV
%token LPAREN RPAREN
%token EOL EOF

(* The result is a checksum that depends on the outcome of every line and on
   the order of the lines, the number of valid lines, and the number of
   lines where an error was recovered. *)

%start <int * int * int> main

%%

main:
| ls = lines EOF
    { ls }

lines:
| (* nothing *)
    { (0, 0, 0) }
| ls = lines l = line
    { let (checksum, valid, recovered) = ls in
      match l with
      | Some v -> (31 * checksum + v, valid + 1, recovered)
      | None -> (31 * checksum + 7, valid, recovered + 1) }

line:
| e = expr EOL
    { Some e }
| error EOL
    { None }

factor:
| i = INT
    { i }
| LPAREN e = expr RPAREN
    { e }

sfactor:
| f = factor
    { f }
| MINUS f = sfactor
    { -f }

term:
| f = sfactor
    { f }
| t = term TIMES f = sfactor
    { t * f }
| t = term DIV f = sfactor
    { if f = 0 then Int.max_int else t / f }

expr:
| t = term
    { t }
| e = expr PLUS t = term
    { e + t }
| e = expr MINUS t = term
    { e - t }
