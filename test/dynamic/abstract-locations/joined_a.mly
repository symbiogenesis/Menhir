%position <SpanPos>

%token <int> INT
%token PLUS
%token EOF

%left PLUS

%start <Ast.expr> main

%%
