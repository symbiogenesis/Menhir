{
  open Tokens
  exception Error of int (* offset *)
}

let newline = ('\010' | '\013' | "\013\010")
let blank   = [' ' '\009' '\012']
let digit   = ['0'-'9']
let ident   = ['a'-'z' '_'] ['a'-'z' 'A'-'Z' '0'-'9' '_']*

rule token = parse
  | newline  { Lexing.new_line lexbuf; token lexbuf }
  | blank+   { token lexbuf }
  | digit+ as s { INT (int_of_string s) }
  | "let"    { LET }
  | "in"     { IN }
  | "if"     { IF }
  | "then"   { THEN }
  | "else"   { ELSE }
  | "fun"    { FUN }
  | ident as s { ID s }
  | "->"     { ARROW }
  | "=="     { EQEQ }
  | '+'      { PLUS }
  | '-'      { MINUS }
  | '*'      { TIMES }
  | '/'      { DIV }
  | '<'      { LT }
  | '='      { EQ }
  | '('      { LPAREN }
  | ')'      { RPAREN }
  | '['      { LBRACK }
  | ']'      { RBRACK }
  | ';'      { SEMI }
  | ','      { COMMA }
  | eof      { EOF }
  | _        { raise (Error (Lexing.lexeme_start lexbuf)) }
