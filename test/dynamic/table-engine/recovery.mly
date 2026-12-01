(* An error production that allows the parser to resynchronize. It is
   meaningful only under the legacy error-handling strategy. *)

%%

%public stmt:
| error SEMI
    { Ast.Bad $loc }