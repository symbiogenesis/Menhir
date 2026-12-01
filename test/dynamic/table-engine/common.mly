(* The grammar of a small imperative language. It is large enough for the
   action table to need 16-bit entries, and it uses positions in most of its
   semantic actions, including in an epsilon production. *)

%token <int> INT
%token <string> IDENT
%token PLUS MINUS TIMES DIV LPAREN RPAREN SEMI EQ LET COMMA LBRACE RBRACE
%token IF THEN ELSE WHILE DO LBRACKET RBRACKET DOT EOF

%left PLUS MINUS
%left TIMES DIV
%nonassoc UMINUS
%nonassoc LBRACKET DOT

%start <Ast.program> main

%{ open Ast %}

%%

main:
  ss = list(stmt) EOF
    { ss }

%public stmt:
| e = expr SEMI
    { Expr (e, $loc) }
| LET m = mark x = IDENT EQ e = expr SEMI
    { Let (x, m, e, $loc) }
| LBRACE ss = list(stmt) RBRACE semi = boption(SEMI)
    { Block (ss, semi, ($startpos, $endpos)) }
| IF e = expr THEN s1 = stmt ELSE s2 = stmt
    { If (e, s1, s2, $loc) }
| WHILE e = expr DO s = stmt
    { While (e, s, ($startpos(e), $endpos(s))) }

(* An epsilon production. Its positions are computed out of the end position
   of the top stack cell. *)

mark:
  /* epsilon */
    { ($startpos, $endpos, $endpos($0)) }

%public expr:
| i = INT
    { Int (i, $startpos) }
| x = IDENT
    { Var (x, $loc) }
| LPAREN e = expr RPAREN
    { Paren (e, $startpos($1), $endpos($3)) }
| e1 = expr PLUS e2 = expr
    { Bin (Add, e1, e2, $loc) }
| e1 = expr MINUS e2 = expr
    { Bin (Sub, e1, e2, $loc) }
| e1 = expr TIMES e2 = expr
    { Bin (Mul, e1, e2, ($startpos(e1), $endpos(e2))) }
| e1 = expr DIV e2 = expr
    { Bin (Div, e1, e2, $loc) }
| MINUS e = expr %prec UMINUS
    { Neg (e, $symbolstartpos, $endpos) }
| f = IDENT LPAREN args = separated_list(COMMA, expr) RPAREN
    { Call (f, args, $loc(args), $startofs, $endofs) }
| LBRACKET es = separated_list(COMMA, expr) RBRACKET
    { Array (es, $loc) }
| e1 = expr LBRACKET e2 = expr RBRACKET
    { Index (e1, e2, $loc) }
| e = expr DOT x = IDENT
    { Field (e, x, $loc) }
