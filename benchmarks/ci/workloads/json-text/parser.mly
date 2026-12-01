(* A JSON parser whose semantic actions record source locations. *)

%token <int> INT
%token <float> FLOAT
%token <string> STRING
%token TRUE FALSE NULL
%token LEFT_BRACE RIGHT_BRACE LEFT_BRACK RIGHT_BRACK
%token COLON COMMA
%token EOF

%start <Ast.value> main

%%

main:
| v = value EOF
    { v }

value:
| d = desc
    { { Ast.desc = d; location = $loc } }

desc:
| LEFT_BRACE fields = separated_list(COMMA, field) RIGHT_BRACE
    { Ast.Assoc fields }
| LEFT_BRACK values = separated_list(COMMA, value) RIGHT_BRACK
    { Ast.List values }
| s = STRING
    { Ast.String s }
| i = INT
    { Ast.Int i }
| x = FLOAT
    { Ast.Float x }
| TRUE
    { Ast.Bool true }
| FALSE
    { Ast.Bool false }
| NULL
    { Ast.Null }

field:
| key = STRING COLON v = value
    { (key, ($startpos(key), $endpos(key)), v) }
