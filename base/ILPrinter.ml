(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

open IL

module Printer (X : sig

  (* We assume that the following types and functions are given. This
     allows us to work both with buffers of type [Buffer.t] and with
     output channels of type [out_channel]. *)
  type channel
  val output_char: channel -> char -> unit
  val output_substring: channel -> string -> int -> int -> unit

  (* [checkpoint f] is invoked from time to time, at points where an
     arbitrary amount of text may have been written to the channel [f] since
     the previous checkpoint. It allows a channel that accumulates text in
     memory to transfer this text elsewhere. *)
  val checkpoint: channel -> unit

  (* [flush f] is invoked when printing is finished. *)
  val flush: channel -> unit

  (* The channel that is being written to. *)
  val f: channel

  (* Whether line directives should be printed. *)
  val print_line_directives: string option

  (* Whether comments should be printed. *)
  val comment: bool

end) = struct
open X

(* -------------------------------------------------------------------------- *)

(* Basic output functions. *)

(* These complement [output_char] and [output_substring], declared above. *)

let[@inline] output_string f s =
  output_substring f s 0 (String.length s)

let[@inline] output_int f (k : int) =
  output_string f (string_of_int k)

let escape_buf =
  Bytes.create 4096

let output_escaped_string f s =
  output_char f '"';
  let len = String.length s in
  let pos = ref 0 in
  let flush () =
    let p = !pos in
    if p > 0 then begin
      output_substring f (Bytes.unsafe_to_string escape_buf) 0 p;
      pos := 0;
      (* A string literal can be very long. *)
      checkpoint f
    end
  in
  let put c =
    Bytes.unsafe_set escape_buf !pos c;
    incr pos
  in
  for i = 0 to len - 1 do
    if !pos + 4 > 4096 then flush ();
    let c = String.unsafe_get s i in
    match c with
    | '"' | '\\' ->
        put '\\'; put c
    | '\n' ->
        put '\\'; put 'n'
    | '\t' ->
        put '\\'; put 't'
    | '\r' ->
        put '\\'; put 'r'
    | '\b' ->
        put '\\'; put 'b'
    | ' ' .. '~' ->
        put c
    | _ ->
        let n = Char.code c in
        put '\\';
        put (Char.unsafe_chr (48 + n / 100));
        put (Char.unsafe_chr (48 + (n / 10) mod 10));
        put (Char.unsafe_chr (48 + n mod 10))
  done;
  flush ();
  output_char f '"'

let whitespace =
  ref (String.make 80 ' ')

let output_whitespace f (n : int) =
  assert (0 <= n);
  if String.length !whitespace < n then
    whitespace := String.make n ' ';
  output_substring f !whitespace 0 n

(* -------------------------------------------------------------------------- *)

(* Dealing with newlines and indentation. *)

let indentation =
  ref 0

let line =
  ref 1

(* [rawnl] should ideally be the only place where writing a newline character
   to the output channel is permitted. This ensures that the line counter
   remains correct. However, [line] is also updated in a few other auxiliary
   functions, such as [locate] and [typ0] and [exprk] and [datadefcomment]. *)

let rawnl f =
  incr line;
  output_char f '\n';
  checkpoint f

(* [nl] emits a newline. *)

let nl f =
  rawnl f;
  output_whitespace f !indentation

(* [indent ofs producer] increases the current indentation level by [ofs],
   prints a newline, invokes [producer], then restores the previous
   indentation level. *)

let indent ofs producer f x =
  let old_indentation = !indentation in
  let new_indentation = old_indentation + ofs in
  indentation := new_indentation;
  nl f;
  producer f x;
  indentation := old_indentation

(* [block opening closing] prints material between an opening keyword and a
   closing keyword, with indentation. *)

let block opening closing body f b =
  output_string f opening;
  indent 2 body f b;
  nl f;
  output_string f closing

(* -------------------------------------------------------------------------- *)

(* Printers of atomic elements. *)

let nothing _ =
  ()

let space f =
  output_char f ' '

let comma f =
  output_string f ", "

let semi f =
  output_char f ';'

let seminl f =
  semi f;
  nl f

let times f =
  output_string f " * "

let letrec f =
  output_string f "let rec"

let letnonrec f =
  output_string f "let"

let keytyp flag f =
  match flag with
  | `Rec ->
      output_string f "type"
  | `NonRec ->
      output_string f "type nonrec"

let exc f =
  output_string f "exception"

let et f =
  output_string f "and"

let var f x =
  output_string f x

let bar f =
  output_string f " | "

(* -------------------------------------------------------------------------- *)

(* List printers. *)

(* A list with a separator in front of every element. *)

let rec list elem sep f = function
  | [] ->
      ()
  | e :: es ->
      sep f;
      elem f e;
      list elem sep f es

(* A list with a separator between elements. *)

let seplist elem sep f = function
  | [] ->
      ()
  | e :: es ->
      elem f e;
      list elem sep f es

(* OCaml type parameters. *)

let typeparams p0 p1 f = function
  | [] ->
      ()
  | [ param ] ->
      p0 f param;
      output_char f ' '
  | _ :: _ as params ->
      output_char f '(';
      seplist p1 comma f params;
      output_string f ") "

(* OCaml type parameters, for a class. *)

let classtypeparams p f = function
  | [] ->
      ()
  | _ :: _ as params ->
      output_char f '[';
      seplist p comma f params;
      output_string f "] "

(* A list of definitions, with [sep1] in front of the first definition and
   [sep2] in front of the next definitions. *)

let rec pdefs pdef sep1 sep2 f = function
  | [] ->
      ()
  | [ def ] ->
      sep1 f;
      pdef f def
  | def :: defs ->
      sep1 f;
      pdef f def;
      (* Separate two successive items with two newlines. *)
      nl f;
      nl f;
      pdefs pdef sep2 sep2 f defs

(* -------------------------------------------------------------------------- *)

(* [sharp] produces a line directive. *)

let sharp f line file =
  rawnl f;
  output_string f "# ";
  output_int f line;
  output_string f " \"";
  output_string f file;
  output_char f '"';
  rawnl f

(* [fragment f frag] prints the text fragment [frag] and optionally surrounds
   it with line number directives and with horizontal padding. Horizontal
   padding is useful in order to obtain correct column numbers in error
   messages.*)

let fragment f (frag : string located) =
  match print_line_directives with
  | Some basename ->
      let range = Located.position frag in
      (* Emit a line directive. *)
      sharp f (Range.linenum range) (Range.filename range);
      (* Emit horizontal padding. *)
      output_whitespace f (Range.column range);
      (* Print the text fragment and adjust the line counter. *)
      output_string f (Located.value frag);
      line := !line + Range.linecount range;
      (* Print a second line directive. *)
      (* The addition [_ + 2] anticipates the effect on the line
         counter of the directive that we are just about to print. *)
      sharp f (!line + 2) basename;
      (* Emit indentation. *)
      output_whitespace f !indentation
  | None ->
      output_string f (Located.value frag)

let parenthesized_fragment f frag =
  fragment f (Located.parenthesize frag)

(* -------------------------------------------------------------------------- *)

(* Expressions. *)

(* We use symbolic constants that stand for subsets of the
   expression constructors. We do not use numeric levels
   to stand for subsets, because our subsets do not form
   a linear inclusion chain. *)

type subset =
  | All
  | AllButSeq
  | AllButFunTryMatch
  | AllButFunTryMatchSeq
  | AllButLetFunTryMatch
  | AllButLetFunTryMatchSeq
  | AllButIfThenSeq
  | OnlyAppOrAtom
  | OnlyAtom

(* This computes the intersection of a subset with the
   constraint "should not be a sequence". *)

let andNotSeq = function
  | All
  | AllButSeq ->
      AllButSeq
  | AllButFunTryMatch
  | AllButFunTryMatchSeq ->
      AllButFunTryMatchSeq
  | AllButLetFunTryMatch
  | AllButLetFunTryMatchSeq ->
      AllButLetFunTryMatchSeq
  | AllButIfThenSeq ->
      AllButIfThenSeq
  | OnlyAppOrAtom ->
      OnlyAppOrAtom
  | OnlyAtom ->
      OnlyAtom

(* This defines the semantics of subsets by relating
   expressions with subsets. *)

let rec member e k =
  match e with
  | EComment (_, e) ->
      member e k
  | EFun _
  | ETry _
  | EMatch _ ->
      begin
        match k with
        | AllButFunTryMatch
        | AllButFunTryMatchSeq
        | AllButLetFunTryMatch
        | AllButLetFunTryMatchSeq
        | OnlyAppOrAtom
        | OnlyAtom ->
            false
        | _ ->
            true
      end
  | ELet ([], e) ->
      member e k
  | ELet ((PUnit, _) :: _, _) ->
      begin
        match k with
        | AllButSeq
        | AllButFunTryMatchSeq
        | AllButLetFunTryMatchSeq
        | AllButIfThenSeq
        | OnlyAppOrAtom
        | OnlyAtom ->
            false
        | _ ->
            true
      end
  | ELet (_ :: _, _) ->
      begin
        match k with
        | AllButLetFunTryMatch
        | AllButLetFunTryMatchSeq
        | OnlyAppOrAtom
        | OnlyAtom ->
            false
        | _ ->
            true
      end
  | EIfThen _ ->
      begin
        match k with
        | AllButIfThenSeq
        | OnlyAppOrAtom
        | OnlyAtom ->
            false
        | _ ->
            true
      end
  | EApp (_, _ :: _)
  | EMethodCall _
  | EData (_, _ :: _)
  | EMagic _
  | ERepr _
  | ERaise _ ->
      begin
        match k with
        | OnlyAtom ->
            false
        | _ ->
            true
      end
  | ERecordWrite _
  | EIfThenElse _ ->
      begin
        match k with
        | OnlyAppOrAtom
        | OnlyAtom ->
            false
        | _ ->
            true
      end
  | EVar _
  | EDead
  | EBottom
  | ETextual _
  | EApp (_, [])
  | EData (_, [])
  | ETuple _
  | EAnnot _
  | ERecord _
  | ERecordAccess (_, _)
  | EIntConst _
  | EStringConst _
  | EUnit
  | EArray _
  | EArrayAccess (_, _) ->
      true

let rec exprlet k pes f e2 =
  match pes with
  | [] ->
      exprk k f e2
  | (PUnit, e1) :: pes ->
      exprk AllButLetFunTryMatch f e1;
      seminl f;
      exprlet k pes f e2
  | (PVar id1, EAnnot (e1, ts1)) :: pes ->
      output_string f "let ";
      output_string f id1;
      output_string f " : ";
      scheme f ts1;
      output_string f " = ";
      expr f e1;
      output_string f " in";
      nl f;
      exprlet k pes f e2
  | (PVar id1, EFun (ps1, e1)) :: pes ->
      output_string f "let ";
      output_string f id1;
      list pat0 space f ps1;
      output_string f " = ";
      indent 2 expr f e1;
      output_string f " in";
      nl f;
      nl f;
      exprlet k pes f e2
  | (p1, (ELet _ as e1)) :: pes ->
      output_string f "let ";
      pat f p1;
      output_string f " =";
      indent 2 expr f e1;
      nl f;
      output_string f "in";
      nl f;
      exprlet k pes f e2
  | (p1, e1) :: pes ->
      output_string f "let ";
      pat f p1;
      output_string f " = ";
      expr f e1;
      output_string f " in";
      nl f;
      exprlet k pes f e2

and atom f e =
  exprk OnlyAtom f e

and app f e =
  exprk OnlyAppOrAtom f e

and expr f e =
  exprk All f e

and exprk k f e =
  if member e k then
    match e with
    | EComment (c, e) ->
        if comment then begin
          line := !line + LineCount.count 0 (Lexing.from_string c);
          output_string f "(* ";
          output_string f c;
          output_string f " *)";
          nl f;
          exprk k f e
        end
        else
          exprk k f e
    | ELet (pes, body) ->
        exprlet k pes f body
    | ERecordWrite (e1, field, e2) ->
        atom f e1;
        output_char f '.';
        output_string f field;
        output_string f " <- ";
        exprk (andNotSeq k) f e2
    | EMatch (_, []) ->
        assert false
    | EMatch (e, brs) ->
        output_string f "match ";
        expr f e;
        output_string f " with";
        branches k f brs
    | EDead ->
        output_string f ". (* a dead branch *)"
    | EBottom ->
        output_string f "(let rec diverge() = diverge() in diverge())"
    | ETry (_, []) ->
        assert false
    | ETry (e, brs) ->
        output_string f "try";
        indent 2 expr f e;
        nl f;
        output_string f "with";
        branches k f brs
    | EIfThen (e1, e2) ->
        output_string f "if ";
        expr f e1;
        output_string f " then";
        indent 2 (exprk (andNotSeq k)) f e2
    | EIfThenElse (e0, e1, e2) ->
        output_string f "if ";
        expr f e0;
        output_string f " then";
        indent 2 (exprk AllButIfThenSeq) f e1;
        nl f;
        output_string f "else";
        indent 2 (exprk (andNotSeq k)) f e2
    | EFun (ps, EAnnot (e, ts)) ->
        (* A special case for functions whose body carries a type annotation.
           In this case, the result type can be indicated before the function
           arrow [->]. This syntax was introduced in OCaml 4.03. The type
           must not be a function type, though; we introduce parentheses to
           avoid any problem. *)
        output_string f "fun";
        list pat0 space f ps;
        output_string f " : (";
        monomorphic_scheme f ts;
        output_string f ") ->";
        indent 2 (exprk k) f e
    | EFun (ps, e) ->
        output_string f "fun";
        list pat0 space f ps;
        output_string f " ->";
        indent 2 (exprk k) f e
    | EApp (EVar op, [ e1; e2 ])
      when op.[0] = '(' && op.[String.length op - 1] = ')' ->
        let op = String.sub op 1 (String.length op - 2) in
        app f e1;
        output_char f ' ';
        output_string f op;
        output_char f ' ';
        app f e2
    | EApp (e, args) ->
        app f e;
        list atom space f args
    | EMethodCall (e, m) ->
        atom f e;
        output_char f '#';
        output_string f m
    | ERaise e ->
        output_string f "raise ";
        atom f e
    | EMagic e ->
        output_string f "Obj.magic ";
        atom f e
    | ERepr e ->
        output_string f "Obj.repr ";
        atom f e
    | EData (d, []) ->
        var f d
    | EData (d, [ arg ]) ->
        output_string f d;
        output_char f ' ';
        atom f arg
    | EData ("::", [ arg1; arg2 ]) ->
        (* Special case for infix cons. *)
        atom f arg1;
        output_string f " :: ";
        atom f arg2
    | EData (d, (_ :: _ :: _ as args)) ->
        output_string f d;
        output_string f " (";
        seplist app comma f args;
        output_char f ')'
    | EVar v ->
        var f v
    | ETextual frag ->
        fragment f frag
          (* semantic actions are parenthesized by the lexer *)
    | EUnit ->
        output_string f "()"
    | EIntConst k ->
        if k >= 0 then
          output_int f k
        else begin
          output_char f '(';
          output_int f k;
          output_char f ')'
        end
    | EStringConst s ->
        output_escaped_string f s
    | ETuple [] ->
        assert false
    | ETuple [ e ] ->
        atom f e
    | ETuple (_ :: _ :: _ as es) ->
        output_char f '(';
        seplist app comma f es;
        output_char f ')'
    | EAnnot (e, s) ->
        output_char f '(';
        app f e;
        output_string f " : ";
        monomorphic_scheme f s;
        output_char f ')'
    | ERecordAccess (e, field) ->
        atom f e;
        output_char f '.';
        output_string f field
    | ERecord fs ->
        output_char f '{';
        indent 2 (seplist field nl) f fs;
        nl f;
        output_char f '}'
    | EArray fs ->
        output_string f "[|";
        indent 2 (seplist array_field nl) f fs;
        nl f;
        output_string f "|]"
    | EArrayAccess (e, i) ->
        atom f e;
        output_string f ".(";
        expr f i;
        output_char f ')'
  else begin
    output_char f '(';
    expr f e;
    output_char f ')'
  end

and branches k f = function
  | [] ->
      ()
  | [ br ] ->
      nl f;
      output_string f "| ";
      branch k f br
  | br :: brs ->
      nl f;
      output_string f "| ";
      branch AllButFunTryMatch f br;
      branches k f brs

and branch k f br =
  pat f br.branchpat;
  output_string f " ->";
  indent 4 (exprk k) f br.branchbody

and field f (label, e) =
  output_string f label;
  output_string f " = ";
  app f e;
  semi f

and fpat f (label, p) =
  output_string f label;
  output_string f " = ";
  pat f p;
  semi f

and array_field f e =
  app f e;
  semi f

and pat0 f = function
  | PUnit ->
      output_string f "()"
  | PIntConst k ->
      if k >= 0 then
        output_int f k
      else begin
        output_char f '(';
        output_int f k;
        output_char f ')'
      end
  | PWildcard ->
      output_char f '_'
  | PVar x ->
      var f x
  | PVarLocated x ->
      fragment f x
  | PData (d, []) ->
      var f d
  | PTuple [] ->
      assert false
  | PTuple [ p ] ->
      pat0 f p
  | PTuple (_ :: _ :: _ as ps) ->
      output_char f '(';
      seplist pat1 comma f ps;
      output_char f ')'
  | PAnnot (p, t) ->
      output_char f '(';
      pat f p;
      output_string f " : ";
      typ f t;
      output_char f ')'
  | PRecord fps ->
      (* 2018/10/19. In a record pattern, we used to omit bindings of the form
         [field = _]. However, this triggers OCaml's warning 9. We now print all
         bindings. *)
      output_char f '{';
      indent 2 (seplist fpat nl) f fps;
      nl f;
      output_char f '}'
  | p ->
      output_char f '(';
      pat f p;
      output_char f ')'

and pat1 f = function
  | PData (d, [ arg ]) ->
      output_string f d;
      output_char f ' ';
      pat0 f arg
  | PData ("::", [ arg1; arg2 ]) ->
      (* Special case for infix cons. *)
      pat0 f arg1;
      output_string f " :: ";
      pat0 f arg2
  | PData (d, (_ :: _ :: _ as args)) ->
      output_string f d;
      output_string f " (";
      seplist pat1 comma f args;
      output_char f ')'
  | PTuple [ p ] ->
      pat1 f p
  | p ->
      pat0 f p

and pat2 f = function
  | POr [] ->
      assert false
  | POr (_ :: _ as ps) ->
      seplist pat2 bar f ps
  | PTuple [ p ] ->
      pat2 f p
  | p ->
      pat1 f p

and pat f p =
  pat2 f p

and typevar f = function
  | "_" ->
      output_char f '_'
  | v ->
      output_char f '\'';
      output_string f v

and quote_less_typevar f = function
  | "_" ->
      output_char f '_'
  | v ->
      output_string f v

and typ0 f = function
  | TypTextual (Declared ocamltype) ->
      parenthesized_fragment f ocamltype
  | TypTextual (Inferred t) ->
      line := !line + LineCount.count 0 (Lexing.from_string t);
      output_char f '(';
      output_string f t;
      output_char f ')'
  | TypVar v ->
      typevar f v
  | TypApp (t, params) ->
      typeparams typ0 typ f params;
      output_string f t
  | t ->
      output_char f '(';
      typ f t;
      output_char f ')'

and typ1 f = function
  | TypTuple [] ->
      assert false
  | TypTuple (_ :: _ as ts) ->
      seplist typ0 times f ts
  | t ->
      typ0 f t

and typ2 f = function
  | TypArrow (t1, t2) ->
      typ1 f t1;
      output_string f " -> ";
      typ2 f t2
  | t ->
      typ1 f t

and typ3 f = function
  | TypAs (t, v) ->
      typ0 f t;
      output_string f " as ";
      typevar f v
  | t ->
      typ2 f t

and typ f =
  typ3 f

and scheme f scheme =
  match scheme.quantifiers with
  | [] ->
      typ f scheme.body
  | qs ->
      if scheme.locally_abstract then begin
        output_string f "type ";
        list quote_less_typevar space f qs;
        output_string f ". ";
        typ f scheme.body
      end
      else
        (* A bug in OCaml 4.07-4.10 creates trouble with type schemes
           whose quantifiers are type variables. For now, let us not
           print the quantifiers. Things seem to work this way. *)
        typ f scheme.body

(* [scheme_without_quantifiers] is used in places where the IL AST allows
   a type scheme, but the OCaml syntax requires a monotype. *)

and is_monomorphic scheme =
  scheme.quantifiers = []

and monomorphic_scheme f scheme =
  assert (is_monomorphic scheme);
  typ f scheme.body

(* -------------------------------------------------------------------------- *)

(* Toplevel definitions. *)

(* The tuple of the arguments of a data constructor. *)

let datavalparams f params =
  (* [typ1] because [type t = A of  int -> int ] is not allowed by OCaml *)
  (*                [type t = A of (int -> int)] is allowed *)
  seplist typ1 times f params

(* A data constructor definition. *)

let datadefcomment f ocomment =
  Option.iter (fun comment ->
    line := !line + LineCount.count 0 (Lexing.from_string comment);
    nl f;
    output_string f "    (** ";
    output_string f comment;
    output_string f " *)";
    rawnl f
      (* The trailing [rawnl] creates an empty line after the comment. *)
  ) ocomment

let datadef typename f def =
  output_string f "  | ";
  output_string f def.dataname;
  begin match def.datavalparams, def.datatypeparams with
  | [], None ->
      (* | A *)
      ()
  | _ :: _, None ->
      (* | A of t * u *)
      output_string f " of ";
      datavalparams f def.datavalparams
  | [], Some indices ->
      (* | A : (v, w) ty *)
      output_string f " : ";
      typeparams typ0 typ f indices;
      output_string f typename
  | _ :: _, Some indices ->
      (* | A : t * u -> (v, w) ty *)
      output_string f " : ";
      datavalparams f def.datavalparams;
      output_string f " -> ";
      typeparams typ0 typ f indices;
      output_string f typename
  end;
  if def.unboxed then output_string f " [@@unboxed]";
  datadefcomment f def.comment

(* A record field definition. *)

let fielddef f def =
  output_string f "  ";
  if def.modifiable then output_string f "mutable ";
  output_string f def.fieldname;
  output_string f ": ";
  scheme f def.fieldtype

(* The right-hand side of a type definition. *)

let typerhs typename f = function
  | TDefRecord [] ->
      assert false
  | TDefRecord (_ :: _ as fields) ->
      output_string f " = {";
      nl f;
      seplist fielddef seminl f fields;
      nl f;
      output_char f '}'
  | TDefSum [] ->
      ()
  | TDefSum defs ->
      output_string f " = ";
      list (datadef typename) nl f defs
  | TAbbrev t ->
      output_string f " = ";
      typ f t
  | TAbstract ->
      ()

(* A type definition. *)

let typeconstraint f = function
  | None ->
      ()
  | Some (t1, t2) ->
      nl f;
      output_string f "constraint ";
      typ f t1;
      output_string f " = ";
      typ f t2

let typedef f def =
  output_char f ' ';
  typeparams typevar typevar f def.typeparams;
  output_string f def.typename;
  typerhs def.typename f def.typerhs;
  typeconstraint f def.typeconstraint

let typedefs f flag typedefs =
  pdefs typedef (keytyp flag) et f typedefs

(* A value definition. *)

let valdef f vd =
  match vd with
  | { valpat = PVar id; valval = EAnnot (e, ts); attribute } ->
      (* A special case where the left-hand side is a variable
         and the right-hand side carries a type annotation. *)
      output_string f attribute;
      output_char f ' ';
      output_string f id;
      output_string f " : ";
      scheme f ts;
      output_string f " =";
      indent 2 expr f e
  | { valpat = p; valval = e; attribute } ->
      output_string f attribute;
      output_char f ' ';
      pat f p;
      output_string f " =";
      indent 2 expr f e

let valdefs recursive =
  pdefs valdef (if recursive then letrec else letnonrec) et

(* An exception definition. *)

let excdef in_intf f def =
  (* If we are in an interface, then the equality must not be printed. *)
  let def = if in_intf then { def with exceq = None } else def in
  output_char f ' ';
  output_string f def.excname;
  match def.exceq, def.excparams with
  | Some s, _ ->
      (* If there is an equality, then the parameters are not printed. *)
      output_string f " = ";
      output_string f s
  | None, [] ->
      (* No equality and no parameters. *)
      ()
  | None, typs ->
      (* No equality and some parameters. *)
      output_string f " of ";
      datavalparams f typs

let excdefs in_intf =
  pdefs (excdef in_intf) exc exc

let comment_item f comment =
  output_string f "(* ";
  output_string f comment;
  output_string f " *)"

(* Convention: each structure (or interface) item prints a newline before and
   after itself. *)

let rec structure_item f item =
  match item with
  | SIFunctor ([], s) ->
      structure f s
  | SIFragment fragments ->
      List.iter (fragment f) fragments
  | _ ->
    nl f;
    begin match item with
    | SIFunctor (params, s) ->
        output_string f "module Make";
        list parenthesized_fragment nl f params;
        nl f;
        output_string f "= ";
        structend f s
    | SIExcDefs defs ->
        excdefs false f defs
    | SITypeDefs (flag, defs) ->
        typedefs f flag defs
    | SIValDefs (recursive, defs) ->
        valdefs recursive f defs
    | SIFragment _ ->
        assert false (* already handled above *)
    | SIModuleDef (name, rhs) ->
        output_string f "module ";
        output_string f name;
        output_string f " = ";
        modexpr f rhs
    | SIInclude e ->
        output_string f "include ";
        modexpr f e
    | SIComment comment ->
        comment_item f comment
    | SIAttribute (attribute, payload) ->
        (* We assume that the payload does not contain newlines. *)
        output_string f "[@@@";
        output_string f attribute;
        output_string f " \"";
        output_string f payload;
        output_string f "\"]"
    | SIClass (v, params, name, oselftyp, cfs) ->
        output_string f "class ";
        virtuality f v;
        classtypeparams typevar f params;
        output_string f name;
        output_string f " = ";
        objectend oselftyp f cfs
    end;
    nl f

and structend f s =
  block "struct" "end" structure f s

and structure f s =
  list structure_item nothing f s

and modexpr f = function
  | MVar x ->
      output_string f x
  | MStruct s ->
      structend f s
  | MApp (e1, e2) ->
      modexpr f e1;
      output_string f " (";
      modexpr f e2;
      output_char f ')'

and virtuality f = function
  | NonVirtual ->
      ()
  | Virtual ->
      output_string f "virtual "

and privacy f = function
  | Public ->
      ()
  | Private ->
      output_string f "private "

and objectend oselftyp f cfs =
  objectself f oselftyp;
  indent 2 class_fields f cfs;
  nl f;
  output_string f "end"

and objectself f = function
  | None ->
      output_string f "object (self)"
  | Some ty ->
      output_string f "object (self : ";
      typ f ty;
      output_char f ')'

and class_fields f cfs =
  list class_field nothing f cfs

and class_field f cf =
  nl f;
  begin match cf with
  | CFMethod (p, name, e) ->
      output_string f "method ";
      privacy f p;
      output_string f name;
      output_string f " = ";
      expr f e
  | CFMethodVirtual (name, ts) ->
      output_string f "method virtual ";
      output_string f name;
      output_string f " : ";
      scheme f ts
  | CFComment comment ->
      comment_item f comment
  end;
  nl f

and objectendspec oselftyp f cfss =
  objectselfspec f oselftyp;
  indent 2 class_field_specs f cfss;
  nl f;
  output_string f "end"

and objectselfspec f = function
  | None ->
      output_string f "object"
  | Some ty ->
      output_string f "object (";
      typ f ty;
      output_char f ')'

and class_field_specs f cfss =
  list class_field_spec nothing f cfss

and class_field_spec f cfs =
  nl f;
  begin match cfs with
  | CFSMethod (v, name, ts) ->
      output_string f "method ";
      virtuality f v;
      output_string f name;
      output_string f " : ";
      scheme f ts
  | CFSComment comment ->
      comment_item f comment
  end;
  nl f

let valdecl f (x, ts) =
  output_string f "val ";
  output_string f x;
  output_string f ": ";
  typ f ts.body

let with_kind f = function
  | WKNonDestructive ->
      output_string f "="
  | WKDestructive ->
      output_string f ":="

let rec module_type f = function
  | MTNamedModuleType s ->
      output_string f s
  | MTWithType (mt, params, name, wk, t) ->
      module_type f mt;
      indent 2 with_type f (params, name, wk, t)
  | MTSigEnd i ->
      sigend f i

and with_type f (params, name, wk, t) =
  output_string f "with type ";
  typ f (TypApp (name, List.map (fun v -> TypVar v) params));
  output_char f ' ';
  with_kind f wk;
  output_char f ' ';
  typ f t

and interface_item f item =
  match item with
  | IIFunctor ([], i) ->
      interface f i
  | _ ->
    nl f;
    begin match item with
    | IIFunctor (params, i) ->
        output_string f "module Make";
        list parenthesized_fragment nl f params;
        nl f;
        output_string f ": ";
        sigend f i
    | IIExcDecls defs ->
        excdefs true f defs
    | IITypeDecls (flag, defs) ->
        typedefs f flag defs
    | IIValDecls decls ->
        pdefs valdecl nothing nothing f decls
    | IIInclude mt ->
        output_string f "include ";
        module_type f mt
    | IIModule (name, mt) ->
        output_string f "module ";
        output_string f name;
        output_string f " : ";
        module_type f mt
    | IIComment comment ->
        comment_item f comment
    | IIClass (v, params, name, oselftyp, cfss) ->
        output_string f "class ";
        virtuality f v;
        classtypeparams typevar f params;
        output_string f name;
        output_string f " : ";
        objectendspec oselftyp f cfss
    end;
    nl f

and sigend f i =
  block "sig" "end" interface f i

and interface f i =
  list interface_item nothing f i

let program s =
  structure X.f s;
  flush X.f

let interface i =
  interface X.f i;
  flush X.f

let expr e =
  expr X.f e;
  flush X.f

end

(* -------------------------------------------------------------------------- *)

(* Instantiation with output channels. *)

(* The text is not written directly to the output channel [X.f]. Indeed, the
   printer emits a large number of very short pieces of text, and each write
   to an output channel requires a call to a C function, which locks and
   unlocks the channel. Instead, the text is accumulated in a buffer, whose
   content is transferred to the output channel whenever, at a checkpoint,
   it is found to exceed a certain size, and when printing is finished. The
   output channel receives the same sequence of characters. Because each of
   the printing functions offered by [Make] ends with a call to [flush], the
   buffer is empty when such a function returns; so, if the client writes
   to [X.f] by other means between two calls to these functions, the order
   of the writes is respected. *)

module Make (X : sig
  val f: out_channel
  val print_line_directives: string option
  val comment: bool
end) = struct

  let threshold =
    65536

  (* The initial size of the buffer is small because some clients apply this
     functor many times, each time to print a small piece of text. *)

  let buffer =
    Buffer.create 1024

  let transfer () =
    Buffer.output_buffer X.f buffer;
    Buffer.clear buffer

  include Printer(struct
    type channel = Buffer.t
    let f = buffer
    let print_line_directives = X.print_line_directives
    let comment = X.comment
    let output_char = Buffer.add_char
    let output_substring = Buffer.add_substring
    let checkpoint buffer =
      if Buffer.length buffer >= threshold then transfer()
    let flush _buffer =
      transfer();
      flush X.f
  end)

end

(* -------------------------------------------------------------------------- *)

(* Instantiation with buffers. *)

module MakeBuffered (X : sig
  val f: Buffer.t
  val print_line_directives: string option
  val comment: bool
end) = struct
  include Printer(struct
    type channel = Buffer.t
    include X
    let output_char = Buffer.add_char
    let output_substring = Buffer.add_substring
    let checkpoint _buffer = ()
    let flush _buffer = ()
  end)
end

(* -------------------------------------------------------------------------- *)

(* Common instantiations. *)

let print_expr f e =
  let module P =
    Make (struct
      let f = f
      let print_line_directives = None
      let comment = false
    end)
  in
  P.expr e

let string_of_expr e =
  MString.with_buffer 512 @@ fun b ->
  let module P =
    MakeBuffered (struct
      let f = b
      let print_line_directives = None
      let comment = false
    end)
  in
  P.expr e
