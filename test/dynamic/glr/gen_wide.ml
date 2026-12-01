(* This script prints a grammar whose automaton has many states, so that the
   packed tables of the generated parser use 16-bit entries. The branches
   [Bi EOF] are never taken by our test sentences; they just inflate the
   automaton. The symbol [run] is deterministic; the symbol [expr] is
   ambiguous, and comes in two flavours, with a short and a long operator. *)

let () =
  let n = 300 in
  let p = Printf.printf in
  p "%%token A PLUS P EOF AMB\n";
  for i = 0 to n - 1 do p "%%token B%d\n" i done;
  p "%%start <Tree.t> main\n";
  p "%%merge { fun nt _ _ -> failwith (\"unexpected merge at \" ^ nt) }\n";
  p "%%{ open Tree %%}\n";
  p "%%%%\n";
  p "main:\n";
  p "| r = run EOF { node \"run\" [r] $startpos $endpos }\n";
  p "| AMB e = expr EOF { node \"amb\" [e] $startpos $endpos }\n";
  for i = 0 to n - 1 do
    p "| B%d EOF { leaf \"b%d\" $startpos $endpos }\n" i i
  done;
  p "run:\n";
  p "| A { leaf \"a\" $startpos $endpos }\n";
  p "| r = run A { node \"snoc\" [r] $startpos $endpos }\n";
  p "expr:\n";
  p "| A { leaf \"a\" $startpos $endpos }\n";
  p "| l = expr PLUS r = expr { node \"+\" [l; r] $startpos $endpos }\n";
  p "| l = expr PLUS P P P P P P P P r = expr\n";
  p "    { node \"+P\" [l; r] $startpos(l) $endpos(r) }\n";
  p "%%merge { fun e1 e2 -> merge \"expr\" e1 e2 $startpos $endpos }\n"
