(* An error production whose semantic action aborts the parser. It is
   permitted under both error-handling strategies. *)

%%

%public expr:
| LPAREN error
    { raise (Ast.Abort $loc) }