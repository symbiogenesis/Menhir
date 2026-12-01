{
  open Parser

  exception Error of int

  let buffer = Buffer.create 256
}

let digit = ['0'-'9']
let int = '-'? digit+
let float = '-'? digit+ '.' digit+ (['e' 'E'] ['+' '-']? digit+)?

rule token = parse
  | [' ' '\t' '\r']+ { token lexbuf }
  | '\n'              { Lexing.new_line lexbuf; token lexbuf }
  | int as s           { INT (int_of_string s) }
  | float as s         { FLOAT (float_of_string s) }
  | "true"             { TRUE }
  | "false"            { FALSE }
  | "null"             { NULL }
  | '{'                { LEFT_BRACE }
  | '}'                { RIGHT_BRACE }
  | '['                { LEFT_BRACK }
  | ']'                { RIGHT_BRACK }
  | ':'                { COLON }
  | ','                { COMMA }
  | '"'
      { (* The token begins at the opening quote, not at the last fragment
           matched by the rule [string]. *)
        let startp = lexbuf.Lexing.lex_start_p in
        Buffer.clear buffer;
        string lexbuf;
        lexbuf.Lexing.lex_start_p <- startp;
        STRING (Buffer.contents buffer) }
  | eof                { EOF }
  | _                  { raise (Error (Lexing.lexeme_start lexbuf)) }

and string = parse
  | '"'                     { () }
  | '\\' (['"' '\\' '/'] as c) { Buffer.add_char buffer c; string lexbuf }
  | "\\n"                   { Buffer.add_char buffer '\n'; string lexbuf }
  | "\\t"                   { Buffer.add_char buffer '\t'; string lexbuf }
  | [^ '"' '\\' '\n']+ as s  { Buffer.add_string buffer s; string lexbuf }
  | eof | _                 { raise (Error (Lexing.lexeme_start lexbuf)) }
