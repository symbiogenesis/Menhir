%token A B C EOF
%start<nat> parse_a parse_b
%type<nat> count_a count_c

%%

parse_a : count_a EOF           { $1 }
parse_b : count_a B count_c EOF { $1 + $3 }

count_a :
|                              { 0 }
| A count_a                    { S $2 }

count_c :
|                              { 0 }
| C count_c                    { S $2 }
