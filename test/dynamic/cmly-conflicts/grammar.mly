%token INT PLUS STAR SEMI IF THEN ELSE A C HIGH EOF
%left PLUS
%left STAR
%left A
%left HIGH
%on_error_reduce atom
%start <int> main
%type <int> atom expr pruned_prefix pruned_demo
%%

%inline binop:
| PLUS { (+) }
| STAR { ( * ) }
;

atom:
| INT { 1 }
;

expr:
| atom { $1 }
| expr PLUS expr { $1 + $3 }
| expr STAR expr { $1 * $3 }
| IF expr THEN expr { $2 + $4 }
| IF expr THEN expr ELSE expr { $2 + $4 }
;

pruned_prefix:
| INT %prec HIGH { 0 }
;

pruned_demo:
| pruned_prefix A INT { $3 }
| INT A C { 0 }
;

main:
| expr EOF { $1 }
| expr SEMI binop expr EOF { $3 $1 $4 }
| pruned_demo EOF { $1 }
;
