(* The grammar [houblix] has no independent oracle. Its abstract syntax
   trees, which record the start and end positions of most nodes, are
   compared across back-ends, APIs and revisions by the harness, via the
   digest below. *)

type value = AST.t

let expected (_ : Parser.token array) : value Bench.outcome option =
  None

let digest (v : value) =
  Bench.digest_of_value v
