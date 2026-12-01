{
  open Parser
}

rule token = parse
| [' ' '\t' '\r' '\n']+
    { token lexbuf }
| "fun"
    { FUN }
| "if"
    { IF }
| "then"
    { THEN }
| "else"
    { ELSE }
| ":="
    { ASSIGN }
| ';'
    { SEMICOLON }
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
| _ as c
    {
      ERROR_TOKEN
        (MenhirResilient.ErrorToken.mkLexError (String.make 1 c)
           lexbuf.lex_start_p lexbuf.lex_curr_p)
    }
| eof
    { EOF }
