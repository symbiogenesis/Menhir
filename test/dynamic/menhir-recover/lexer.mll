{
  open Parser
}

rule token = parse
| [' ' '\t' '\r' '\n']+
    { token lexbuf }
| ":="
    { ASSIGN }
| ';'
    { SEMI }
| '+'
    { PLUS }
| '*'
    { TIMES }
| '('
    { LPAREN }
| ')'
    { RPAREN }
| ['0'-'9']+ as i
    { INT (int_of_string i) }
| ['a'-'z' 'A'-'Z' '_']['a'-'z' 'A'-'Z' '0'-'9' '_']* as id
    { IDENT id }
| eof
    { EOF }
