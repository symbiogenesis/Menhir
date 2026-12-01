%position <SpanPos>

%token <int> INT
%token PLUS MINUS TIMES DIV
%token LPAREN RPAREN SEMI
%token EOF

%left PLUS MINUS
%left TIMES DIV
%nonassoc UMINUS

%start <Ast.expr> main
%type <Ast.expr> expr

%{
open Ast

let mk_span start_pos end_pos loc symbol_start_pos start_ofs end_ofs sloc =
  { start_pos; end_pos; loc; symbol_start_pos; start_ofs; end_ofs; sloc }
%}

%%

main:
| p = empty_prefix e = expr EOF
    { Prefixed (p, e, mk_span $startpos $endpos $loc $symbolstartpos $startofs $endofs $sloc) }

empty_prefix:
| /* empty */
    { ($startpos, $endpos, $startofs, $endofs) }
| SEMI
    { ($startpos, $endpos, $startofs, $endofs) }

%inline paren_inner:
| e = expr
    { (e, $startpos, $endpos, $startofs, $endofs) }

expr:
| n = INT
    { Int (n, mk_span $startpos $endpos $loc $symbolstartpos $startofs $endofs $sloc) }
| MINUS e = expr %prec UMINUS
    { Neg (e, mk_span $startpos $endpos $loc $symbolstartpos $startofs $endofs $sloc) }
| LPAREN inner = paren_inner RPAREN
    {
      let e, inner_start, inner_end, inner_so, inner_eo = inner in
      let inner_info = (inner_start, inner_end, inner_so, inner_eo) in
      Paren (e, mk_span $startpos $endpos $loc $symbolstartpos $startofs $endofs $sloc, inner_info)
    }
| e1 = expr PLUS e2 = expr
    { BinOp ("+", e1, e2, mk_span $startpos $endpos $loc $symbolstartpos $startofs $endofs $sloc) }
| e1 = expr MINUS e2 = expr
    { BinOp ("-", e1, e2, mk_span $startpos $endpos $loc $symbolstartpos $startofs $endofs $sloc) }
| e1 = expr TIMES e2 = expr
    { BinOp ("*", e1, e2, mk_span $startpos $endpos $loc $symbolstartpos $startofs $endofs $sloc) }
| e1 = expr DIV e2 = expr
    { BinOp ("/", e1, e2, mk_span $startpos $endpos $loc $symbolstartpos $startofs $endofs $sloc) }
