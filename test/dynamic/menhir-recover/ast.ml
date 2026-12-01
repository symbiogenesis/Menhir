type expr =
  | Lit of int
  | Var of string
  | Add of expr * expr
  | Mul of expr * expr

type stmt = Assign of string * expr

type prog = stmt list

let rec show_expr = function
  | Lit n -> string_of_int n
  | Var s -> s
  | Add (a, b) -> Printf.sprintf "(%s + %s)" (show_expr a) (show_expr b)
  | Mul (a, b) -> Printf.sprintf "(%s * %s)" (show_expr a) (show_expr b)

let show_stmt = function
  | Assign (id, e) -> Printf.sprintf "%s := %s;" id (show_expr e)

let show_prog stmts = String.concat " " (List.map show_stmt stmts)
