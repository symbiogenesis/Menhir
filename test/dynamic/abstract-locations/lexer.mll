{
open Parser
}

let digit = ['0'-'9']
let ws = [' ' '\t' '\r' '\n']+

rule token = parse
| ws              { token lexbuf }
| digit+ as s     { INT (int_of_string s) }
| '+'             { PLUS }
| '-'             { MINUS }
| '*'             { TIMES }
| '/'             { DIV }
| '('             { LPAREN }
| ')'             { RPAREN }
| ';'             { SEMI }
| eof             { EOF }
