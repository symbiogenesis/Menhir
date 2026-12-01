{
  open Parser
}

rule token = parse
| [' ' '\t']+ { token lexbuf }
| ['0'-'9']+ as i { INT (int_of_string i) }
| '+' { PLUS }
| '-' { MINUS }
| '*' { TIMES }
| '/' { DIV }
| '(' { LPAREN }
| ')' { RPAREN }
| '\n' { EOL }
