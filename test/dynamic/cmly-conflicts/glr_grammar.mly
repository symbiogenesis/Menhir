%token INT EOF
%start <int> main
%type <int> a b
%%

a:
| INT { 1 }
;

b:
| INT { 2 }
;

main:
| a EOF { $1 }
| b EOF { $1 }
;
