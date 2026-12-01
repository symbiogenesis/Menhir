%{ open Ast %}

%[@recover.prelude
  let default_ident = "<missing>"
]

%token <int> INT [@recover.expr 0] [@recover.cost 1.0]
%token <string> IDENT [@recover.expr default_ident] [@recover.cost 2.0]
%token PLUS [@recover.cost 1.0]
%token TIMES [@recover.cost 2.0]
%token LPAREN [@recover.cost 1.0]
%token RPAREN [@recover.cost 0.5]
%token ASSIGN [@recover.cost 1.0]
%token SEMI [@recover.cost 0.5]
%token EOF

%left PLUS
%left TIMES

%start <Ast.prog> main
%type <Ast.stmt list> list(stmt)
%type <Ast.stmt> stmt
%type <Ast.expr> expr

%%

main:
| stmts = list(stmt); EOF { stmts }
;

stmt [@recover.expr Assign ("<error>", Lit 0)] [@recover.cost 5.0]:
| id = IDENT; ASSIGN; e = expr; SEMI { Assign (id, e) }
;

expr [@recover.expr Lit 0] [@recover.cost 3.0]:
| n = INT { Lit n }
| id = IDENT { Var id }
| LPAREN; e = expr; RPAREN { e }
| e1 = expr; PLUS [@recover.cost 0.5]; e2 = expr { Add (e1, e2) }
| e1 = expr; TIMES [@recover.cost 10.0]; e2 = expr { Mul (e1, e2) }
;
