(* Several small ambiguous grammars, which share one type of tokens. They are
   meant to exercise the GLR runtime in its nondeterministic mode: many
   simultaneous stack tops, merges, rejections, epsilon productions, and
   repeated transitions between the deterministic and nondeterministic modes. *)

%token A B C PLUS STAR MINUS LPAREN RPAREN EOL

%start <Tree.t> expr_main
%start <Tree.t> ss_main
%start <Tree.t> eps_main
%start <Tree.t> rej_main

(* The default merge function must never be called: every ambiguous symbol
   in this file has its own merge function. *)

%merge { fun nt _ _ -> failwith ("unexpected merge at " ^ nt) }

%{ open Tree %}

%%

(* -------------------------------------------------------------------------- *)

(* Arithmetic expressions without any priority declarations. *)

expr_main:
  e = expr EOL
    { node "main" [e] $startpos $endpos }

expr:
| A
    { leaf "A" $startpos $endpos }
| B
    { plain "B" [] }
| LPAREN e = expr RPAREN
    { node "paren" [e] $startpos $endpos }
| e1 = expr PLUS e2 = expr
    { node "+" [e1; e2] $startpos(e1) $endpos(e2) }
| e1 = expr STAR e2 = expr
    { node "*" [e1; e2] $startpos $endpos }
| MINUS e = expr
    { node "neg" [e] $startpos $endpos(e) }
%merge
    { fun e1 e2 -> merge "expr" e1 e2 $startpos $endpos }

(* -------------------------------------------------------------------------- *)

(* The grammar S -> S S | a, whose ambiguity is as high as it gets. *)

ss_main:
  s = ss EOL
    { node "main" [s] $startpos $endpos }

ss:
| A
    { leaf "a" $startpos $endpos }
| s1 = ss s2 = ss
    { node "ss" [s1; s2] $startpos $endpos }
%merge
    { fun s1 s2 -> merge "ss" s1 s2 $startpos $endpos }

(* -------------------------------------------------------------------------- *)

(* A grammar with epsilon productions, nullable symbols, a right-recursive
   list (which requires quadratic work, as in the grammar Gamma5 by Scott and
   Johnstone) and a left-recursive list. Several nodes of the graph-structured
   stack can then inhabit the same generation. *)

eps_main:
  xs = rl x = a o = opt_b t = tail EOL
    { node "eps" [xs; x; o; t] $startpos $endpos }

rl:
| (* epsilon *)
    { leaf "nil" $startpos $endpos }
| x = a xs = rl
    { node "cons" [x; xs] $startpos $endpos }

a:
  A
    { leaf "a" $startpos $endpos }

opt_b:
| (* epsilon *)
    { leaf "nob" $startpos $endpos }
| B
    { leaf "b" $startpos $endpos }

tail:
| (* epsilon *)
    { leaf "notail" $startpos $endpos }
| MINUS cs = cs
    { node "tail" [cs] $startpos $endpos }

cs:
| (* epsilon *)
    { leaf "nocs" $startpos $endpos }
| cs = cs c = c
    { node "snoc" [cs; c] $startpos(cs) $endpos(c) }

c:
  C o = opt_b
    { node "c" [o] $startpos $endpos }

(* -------------------------------------------------------------------------- *)

(* Arithmetic expressions where some of the ambiguity is eliminated by
   rejecting reductions, and where the token [C] is always rejected. *)

rej_main:
  e = rexpr EOL
    { node "main" [e] $startpos $endpos }

rexpr:
| A
    { leaf "A" $startpos $endpos }
| C
    { reject() }
| LPAREN e = rexpr RPAREN
    { node "paren" [e] $startpos $endpos }
| e1 = rexpr PLUS e2 = rexpr
    { binop "+" e1 e2 $startpos $endpos }
| e1 = rexpr STAR e2 = rexpr
    { binop "*" e1 e2 $startpos $endpos }
%merge
    { fun e1 e2 -> merge "rexpr" e1 e2 $startpos $endpos }
