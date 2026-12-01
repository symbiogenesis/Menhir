(* A small expression language whose semantic actions have side effects and
   use every kind of position keyword. This grammar is compiled by the code
   back-end at every optimization level and by the table back-end; see the
   file [dune]. All of the resulting parsers must behave in the same way. *)

(* Some semantic actions are tiny; some are larger; some are executed at a
   single site in the generated code, whereas others (for instance, those of
   the epsilon productions and unit productions) end up being duplicated by
   the code back-end. Thus, this grammar exercises the various manners in
   which the code back-end invokes or inlines a semantic action. *)

%{ open Ast %}

%token <int> INT
%token <string> ID
%token PLUS MINUS TIMES DIV LT EQEQ
%token LPAREN RPAREN LBRACK RBRACK
%token LET EQ IN IF THEN ELSE FUN ARROW
%token SEMI COMMA EOF

%nonassoc IN ELSE ARROW
%left LT EQEQ
%left PLUS MINUS
%left TIMES DIV
%nonassoc UMINUS

%start <Ast.program> main

%%

main:
  l = list(stmt) EOF
    { note "main"; l }

stmt:
  e = expr SEMI
    { note "stmt"; { s = e; sloc = $loc } }
| LET x = ID EQ e = expr SEMI
    { note "def";
      { s = mk (Let (x, e, mk (Var x) $loc(x))) $loc(e); sloc = $sloc } }
| error
    { note "error"; raise (Syntax_error $loc) }

expr:
  a = atom
    { a }
| e1 = expr op = binop e2 = expr
    { note "bin"; mk (Bin (op, e1, e2)) $loc }
| MINUS e = expr %prec UMINUS
    { note "neg"; mk (Neg e) ($symbolstartpos, $endpos(e)) }
| LET x = ID EQ e1 = expr IN e2 = expr
    { note "let"; mk (Let (x, e1, e2)) ($startpos, $endpos(e2)) }
| IF c = expr THEN e1 = expr ELSE e2 = expr
    { note "if";
      (* A larger semantic action. *)
      let c =
        match c.desc with
        | Neg c' -> mk (Bin (Eq, c', mk (Int 0) c'.loc)) c.loc
        | _ -> c
      in
      let e1, e2 =
        match c.desc with
        | Int 0 -> e2, e1
        | _ -> e1, e2
      in
      mk (If (c, e1, e2)) $loc }
| FUN xs = nonempty_list(located(ID)) ARROW e = expr
    { note "fun"; mk (Fun (xs, e)) $loc }

atom:
  i = INT
    { note "int"; mk (Int i) $loc }
| x = ID
    { note "var"; mk (Var x) $loc }
| LPAREN e = expr RPAREN
    { note "paren"; mk e.desc $loc }
| LPAREN u = unit RPAREN
    { note "unit";
      (* The positions of a symbol that generates the empty word. *)
      mk (List [ mk (Unit u) ($startpos(u), $endpos(u)) ]) $loc }
| f = ID LPAREN args = separated_list(COMMA, expr) RPAREN
    { note "call"; mk (Call (f, args)) ($startpos(f), $endpos) }
| LBRACK elems = separated_list(SEMI, expr) RBRACK
    { note "list"; mk (List elems) $loc }

(* An epsilon production whose semantic action uses [$endpos($0)]. *)

unit:
  /* epsilon */
    { note "epsilon"; $endpos($0) }

%inline binop:
  PLUS  { Add }
| MINUS { Sub }
| TIMES { Mul }
| DIV   { Div }
| LT    { Lt }
| EQEQ  { Eq }

located(X):
  x = X
    { note "located"; (x, $startofs, $endofs) }
