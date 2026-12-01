%token A B C D
%start<Lexing.position * Lexing.position> main
%%

main:
| A s1 = pair_ok s2 = safe_after_nullable s3 = emp_pair_prefix s4 = emp_prefix
  { ignore (s1, s2, s3, s4); $sloc }

pair_ok:
| opt_a B { $symbolstartpos }

safe_after_nullable:
| single_nullable C { $symbolstartpos }

single_nullable:
| opt_a { $symbolstartpos }

emp_prefix:
| nothing D { $symbolstartpos }

emp_pair_prefix:
| emp_pair D { $symbolstartpos }

emp_pair:
| nothing nothing { () }

opt_a:
| { () }
| A { () }

nothing:
| { () }
