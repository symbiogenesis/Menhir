%token A B C D E
%start<Lexing.position * (Lexing.position * Lexing.position) * int * Lexing.position> main
%%

main:
| e = safe_empty p = use_startpos l = use_loc o = use_startofs ep = use_emp_prefix
  { ignore e; (p, l, o, ep) }

use_startpos:
| opt_a B { $startpos }

use_loc:
| opt_a C { $loc }

use_startofs:
| opt_a D { $startofs }

use_emp_prefix:
| emp E { $startpos }

safe_empty:
| { $startpos }

opt_a:
| { () }
| A { () }

emp:
| { () }
