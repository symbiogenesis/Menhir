type span = {
  start_pos : SpanPos.t;
  end_pos : SpanPos.t;
  loc : SpanPos.t * SpanPos.t;
  symbol_start_pos : SpanPos.t;
  start_ofs : int;
  end_ofs : int;
  sloc : SpanPos.t * SpanPos.t;
}

type expr =
  | Int of int * span
  | Neg of expr * span
  | BinOp of string * expr * expr * span
  | Paren of expr * span * (SpanPos.t * SpanPos.t * int * int)
  | Prefixed of (SpanPos.t * SpanPos.t * int * int) * expr * span
