%token A B C D E F
%start<unit> main
%%

main:
| A p1 { () }
| B p2 { () }
| C p3 { () }
| D p4 { () }

p1:
| nullable_pair { ignore $symbolstartpos }

p2:
| wrap { ignore $sloc }

p3:
| nonnull_wrap { ignore $symbolstartpos }

p4:
| emp nullable_pair { ignore $symbolstartpos }

nonnull_wrap:
| nullable_pair E { () }

wrap:
| nullable_pair { () }

nullable_pair:
| opt_kw F { () }

opt_kw:
| { () }
| E { () }

emp:
| { () }
