(* A small C-like language. Most of this grammar is deterministic, thanks to
   its priority declarations, but it has a few genuine ambiguities, which are
   left to the GLR runtime and to the merge functions:

   - [t * x;] is a declaration of a pointer or a multiplication;
   - [t (x);] is a declaration or a function call;
   - [(t) (x)], [(t) * x] and [(t) - x] are casts or binary operations;
   - the dangling [else].

   With this grammar, the parser runs in deterministic mode most of the
   time and enters and leaves the nondeterministic mode at these places. *)

%token <int> ID
%token <int> INT
%token PLUS MINUS STAR SLASH ASSIGN EQ LT
%token LPAREN RPAREN LBRACE RBRACE SEMI COMMA
%token IF ELSE WHILE RETURN EOF

%right ASSIGN
%left EQ LT
%left PLUS MINUS
%left STAR SLASH
%nonassoc UNARY
%nonassoc LPAREN

%start <Tree.t> program

%merge { fun nt _ _ -> failwith ("unexpected merge at " ^ nt) }

%{ open Tree %}

%%

program:
  ss = stmts EOF
    { node "program" (List.rev ss) $startpos $endpos }

stmts:
| (* epsilon *)
    { [] }
| ss = stmts s = stmt
    { s :: ss }

stmt:
| e = expr SEMI
    { node "expr;" [e] $startpos $endpos }
| d = decl SEMI
    { node "decl;" [d] $startpos $endpos }
| IF LPAREN c = expr RPAREN s = stmt
    { node "if" [c; s] $startpos $endpos }
| IF LPAREN c = expr RPAREN s1 = stmt ELSE s2 = stmt
    { node "ifelse" [c; s1; s2] $startpos $endpos }
| WHILE LPAREN c = expr RPAREN s = stmt
    { node "while" [c; s] $startpos(c) $endpos(s) }
| LBRACE ss = stmts RBRACE
    { node "block" (List.rev ss) $startpos $endpos }
| RETURN e = expr SEMI
    { plain "return" [e] }
%merge
    { fun s1 s2 -> merge "stmt" s1 s2 $startpos $endpos }

decl:
| t = ID STAR x = ID
    { leaf (Printf.sprintf "ptr %d %d" t x) $startpos $endpos }
| t = ID x = ID
    { leaf (Printf.sprintf "var %d %d" t x) $startpos $endpos }
| t = ID LPAREN x = ID RPAREN
    { leaf (Printf.sprintf "pvar %d %d" t x) $startpos $endpos }

expr:
| x = ID
    { leaf (Printf.sprintf "id%d" x) $startpos $endpos }
| i = INT
    { leaf (string_of_int i) $startpos $endpos }
| LPAREN e = expr RPAREN
    { node "paren" [e] $startpos $endpos }
| e1 = expr op = binop e2 = expr
    { node op [e1; e2] $startpos $endpos }
| x = ID ASSIGN e = expr
    { node (Printf.sprintf "set%d" x) [e] $startpos $endpos }
| MINUS e = expr %prec UNARY
    { node "neg" [e] $startpos $endpos }
| STAR e = expr %prec UNARY
    { node "deref" [e] $startpos $endpos }
| LPAREN t = ID RPAREN e = expr %prec UNARY
    { node (Printf.sprintf "cast%d" t) [e] $startpos $endpos }
| f = expr LPAREN args = separated_list(COMMA, expr) RPAREN
    { node "call" (f :: args) $startpos(f) $endpos }
%merge
    { fun e1 e2 -> merge "expr" e1 e2 $startpos $endpos }

%inline binop:
| PLUS  { "+" }
| MINUS { "-" }
| STAR  { "*" }
| SLASH { "/" }
| EQ    { "==" }
| LT    { "<" }
