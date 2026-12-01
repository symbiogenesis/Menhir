(* Semantic values for the GLR runtime tests. *)

(* Every node receives a serial number when it is created. Because the serial
   numbers are part of what we print, the output of a test reflects not only
   the shape of the semantic value that the parser returns, but also the order
   in which the semantic actions and the merge functions were executed, and
   how many of them were executed. The start and end offsets of each node come
   from the positions that the parser passes to the semantic action. *)

type t = {
  id : int;
  label : string;
  kids : t list;
  sp : int;
  ep : int;
}

let counter =
  ref 0

let rejects =
  ref 0

let reset () =
  counter := 0;
  rejects := 0

let mk label kids sp ep =
  incr counter;
  { id = !counter; label; kids; sp; ep }

let node label kids (sp : Lexing.position) (ep : Lexing.position) =
  mk label kids sp.Lexing.pos_cnum ep.Lexing.pos_cnum

let leaf label sp ep =
  node label [] sp ep

(* A node that has no access to positions. *)

let plain label kids =
  mk label kids (-1) (-1)

(* [merge nt a b sp ep] is used as a %merge function. *)

let merge nt a b sp ep =
  node ("AMB:" ^ nt) [a; b] sp ep

(* [reject()] cancels the current reduction. *)

let reject () =
  incr rejects;
  MenhirGLR.GLR.reject()

(* [binop op e1 e2 sp ep] builds a binary node, but rejects the trees where
   an addition is the right child of an addition. Thus, addition is made
   left-associative by rejection, whereas the other ambiguities remain and
   must be dealt with by the merge function. *)

let binop op e1 e2 sp ep =
  if op = "+" && e2.label = "+" then reject()
  else node op [e1; e2] sp ep

(* [serialize buffer root] prints the DAG whose root is [root]. Each node
   is printed once. A shared subtree is referred to by its serial number. *)

let serialize (b : Buffer.t) (root : t) : int =
  let visited = Hashtbl.create 64 in
  let count = ref 0 in
  let rec visit t =
    if not (Hashtbl.mem visited t.id) then begin
      Hashtbl.add visited t.id ();
      incr count;
      Printf.bprintf b "%d:%s[%d,%d]" t.id t.label t.sp t.ep;
      List.iter (fun kid -> Printf.bprintf b " %d" kid.id) t.kids;
      Buffer.add_char b ';';
      List.iter visit t.kids
    end
  in
  visit root;
  !count
