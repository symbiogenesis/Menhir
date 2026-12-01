%position <SpanPos>

%{
open Ast
%}

%%

main:
| e = expr EOF
    { e }

expr:
| n = INT
    { Int (n, {
        start_pos = $startpos;
        end_pos = $endpos;
        loc = $loc;
        symbol_start_pos = $symbolstartpos;
        start_ofs = $startofs;
        end_ofs = $endofs;
        sloc = $sloc;
      }) }
| e1 = expr PLUS e2 = expr
    { BinOp ("+", e1, e2, {
        start_pos = $startpos;
        end_pos = $endpos;
        loc = $loc;
        symbol_start_pos = $symbolstartpos;
        start_ofs = $startofs;
        end_ofs = $endofs;
        sloc = $sloc;
      }) }
