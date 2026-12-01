(* A deterministic (LR(1)) grammar. With this grammar, the GLR runtime never
   leaves its deterministic mode, so no merge function is ever called. *)

%token LBRACE RBRACE LBRACK RBRACK COLON COMMA TRUE FALSE NULL EOF
%token <int> NUM
%token <int> STR

%start <Tree.t> json

%merge { fun nt _ _ -> failwith ("unexpected merge at " ^ nt) }

%{ open Tree %}

%%

json:
  v = value EOF
    { node "json" [v] $startpos $endpos }

value:
| LBRACE ms = separated_list(COMMA, member) RBRACE
    { node "obj" ms $startpos $endpos }
| LBRACK vs = separated_list(COMMA, value) RBRACK
    { node "arr" vs $startpos $endpos }
| n = NUM
    { leaf (Printf.sprintf "num%d" n) $startpos $endpos }
| s = STR
    { leaf (Printf.sprintf "str%d" s) $startpos $endpos }
| TRUE
    { plain "true" [] }
| FALSE
    { plain "false" [] }
| NULL
    { leaf "null" $startpos $endpos }

member:
  k = STR COLON v = value
    { node (Printf.sprintf "member%d" k) [v] $startpos(k) $endpos(v) }
