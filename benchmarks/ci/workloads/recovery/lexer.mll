{
  open Parser

  exception ExnEOF

  (* The payload of the integer literals: a fixed sequence of small numbers. *)

  let literals = ref 0

  let literal () =
    incr literals;
    !literals * 7919 mod 1000
}

rule token = parse
  | [' ' '\009' '\010' '\012' '\013']+ { token lexbuf }
  | "INT"    { INT (literal ()) }
  | "LPAREN" { LPAREN }
  | "RPAREN" { RPAREN }
  | "PLUS"   { PLUS   }
  | "MINUS"  { MINUS  }
  | "TIMES"  { TIMES  }
  | "DIV"    { DIV    }
  | "EOL"    { EOL    }
  | "EOF"    { EOF    }
  | eof      { raise ExnEOF }
  | _        { assert false }
