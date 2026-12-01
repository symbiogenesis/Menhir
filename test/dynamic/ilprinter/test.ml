(* This test prints a number of IL programs, interfaces and expressions,
   which together exercise every construct of the IL abstract syntax, and
   compares the result with a reference output, [test.expected]. *)

open Base
open IL

(* -------------------------------------------------------------------------- *)

(* Positions. *)

let position line column cnum : Lexing.position =
  { pos_fname = "input.mly"; pos_lnum = line; pos_bol = cnum - column; pos_cnum = cnum }

let located line column length (s : string) : string located =
  let cnum = 100 * line + column in
  Located.locate
    (Range.make (position line column cnum, position line (column + length) (cnum + length)))
    s

let frag line column s =
  located line column (String.length s) s

(* -------------------------------------------------------------------------- *)

(* Types. *)

let tint = TypApp ("int", [])
let tlist t = TypApp ("list", [ t ])
let tmap k v = TypApp ("Map.t", [ k; v ])

let types : typ list = [
  tint;
  TypVar "a";
  TypVar "_";
  tlist (TypVar "a");
  tmap tint (tlist tint);
  TypTuple [ tint ];
  TypTuple [ tint; TypVar "b"; tlist tint ];
  TypArrow (tint, TypArrow (TypTuple [ tint; tint ], tint));
  TypArrow (TypArrow (tint, tint), tlist (TypArrow (tint, tint)));
  TypAs (tlist (TypVar "_"), "c");
  TypTextual (Inferred "(int * string) option");
  TypTuple [ TypArrow (tint, tint); TypTuple [ tint; tint ] ];
  TypApp ("t", [ TypTuple [ tint; tint ]; TypArrow (tint, tint) ]);
]

let mono body = { quantifiers = []; locally_abstract = false; body }
let poly qs body = { quantifiers = qs; locally_abstract = false; body }
let local qs body = { quantifiers = qs; locally_abstract = true; body }

(* -------------------------------------------------------------------------- *)

(* Patterns. *)

let patterns : pattern list = [
  PWildcard;
  PVar "x";
  PUnit;
  PIntConst 42;
  PIntConst (-7);
  PData ("None", []);
  PData ("Some", [ PVar "x" ]);
  PData ("Some", [ PData ("Some", [ PVar "x" ]) ]);
  PData ("::", [ PVar "x"; PVar "xs" ]);
  PData ("::", [ PData ("A", [ PVar "x" ]); PData ("::", [ PVar "y"; PWildcard ]) ]);
  PData ("Node", [ PVar "l"; PIntConst 0; PData ("Leaf", []) ]);
  PTuple [ PVar "x" ];
  PTuple [ PVar "x"; PWildcard; PData ("Some", [ PUnit ]) ];
  PRecord [ "field1", PVar "x"; "field2", PWildcard; "field3", PTuple [ PVar "a"; PVar "b" ] ];
  POr [ PIntConst 1; PIntConst 2; PData ("A", [ PVar "x" ]) ];
  PData ("Some", [ POr [ PIntConst 1; PIntConst 2 ] ]);
  PAnnot (PVar "x", tlist tint);
  PTuple [ PAnnot (PVar "x", tint); POr [ PVar "y"; PVar "z" ] ];
]

(* -------------------------------------------------------------------------- *)

(* Expressions. *)

let x = EVar "x" and y = EVar "y" and z = EVar "z"
let f = EVar "f"
let app e es = EApp (e, es)
let br p e = { branchpat = p; branchbody = e }

let atoms : expr list = [
  x;
  EUnit;
  EIntConst 0;
  EIntConst 123456;
  EIntConst (-5);
  EStringConst "";
  EStringConst "plain text";
  EStringConst "quote\" backslash\\ newline\n tab\t return\r backspace\b bell\007 del\127 high\200\255 nul\000";
  EData ("None", []);
  ETuple [ x ];
  ETuple [ x; y; z ];
  ERecord [ "a", x; "b", app f [ x ] ];
  ERecordAccess (x, "field");
  EArray [ EIntConst 1; EIntConst (-2); app f [ x ] ];
  EArray [];
  EArrayAccess (x, EIntConst 3);
  EAnnot (x, mono tint);
  EApp (f, []);
  EDead;
  EBottom;
  ETextual (frag 2 2 "(raw + code)");
]

let compound : expr list = [
  app f [ x ];
  app f [ x; app f [ y ]; EIntConst (-1); ETuple [ x; y ] ];
  app (EVar "(+)") [ x; y ];
  app (EVar "(+)") [ app (EVar "(*)") [ x; y ]; app f [ z ] ];
  app (EVar "(::)") [ x; y; z ];
  EMethodCall (x, "meth");
  EMethodCall (app f [ x ], "meth");
  ERaise (EData ("Not_found", []));
  ERaise (EData ("Failure", [ EStringConst "oops" ]));
  EMagic x;
  ERepr (app f [ x ]);
  EData ("Some", [ x ]);
  EData ("Some", [ EData ("Some", [ x ]) ]);
  EData ("::", [ x; EData ("::", [ y; EData ("[]", []) ]) ]);
  EData ("Node", [ x; app f [ y ]; EData ("Leaf", []) ]);
  ERecordWrite (x, "field", app f [ y ]);
  ERecordWrite (ERecordAccess (x, "a"), "b", ELet ([ PUnit, app f [ x ] ], y));
  ERecordAccess (app f [ x ], "field");
  EArrayAccess (app f [ x ], app (EVar "(+)") [ y; EIntConst 1 ]);
  EAnnot (app f [ x ], mono (TypArrow (tint, tint)));
  EIfThen (x, app f [ y ]);
  EIfThen (x, ELet ([ PUnit, app f [ y ] ], app f [ z ]));
  EIfThenElse (x, y, z);
  EIfThenElse (app f [ x ], EIfThen (y, z), EIfThenElse (x, y, z));
  EIfThenElse (x, ELet ([ PVar "a", y ], EVar "a"), EMatch (z, [ br PWildcard EUnit ]));
  EFun ([ PVar "a" ], app f [ EVar "a" ]);
  EFun ([ PVar "a"; PTuple [ PVar "b"; PVar "c" ]; PUnit ], EVar "a");
  EFun ([ PVar "a" ], EAnnot (app f [ EVar "a" ], mono (tlist tint)));
  EFun ([], x);
  EMatch (x, [ br (PData ("None", [])) y ]);
  EMatch (x, [
    br (PData ("Some", [ PVar "a" ])) (app f [ EVar "a" ]);
    br (PData ("None", [])) (EMatch (y, [ br PWildcard z; br PUnit EDead ]));
    br PWildcard (EFun ([ PVar "u" ], EVar "u"));
  ]);
  ETry (app f [ x ], [ br (PData ("Not_found", [])) y ]);
  ETry (app f [ x ], [
    br (PData ("Not_found", [])) (ETry (y, [ br PWildcard z ]));
    br (PData ("Exit", [])) (ERaise (EData ("Exit", [])));
  ]);
  ELet ([], x);
  ELet ([ PVar "a", x ], EVar "a");
  ELet ([ PUnit, app f [ x ]; PUnit, app f [ y ] ], z);
  ELet ([ PVar "a", EAnnot (x, local [ "t"; "u" ] (TypArrow (TypApp ("t", []), TypApp ("u", [])))) ], EVar "a");
  ELet ([ PVar "a", EAnnot (x, poly [ "t" ] (TypVar "t")) ], EVar "a");
  ELet ([ PVar "g", EFun ([ PVar "a"; PVar "b" ], app f [ EVar "a"; EVar "b" ]) ], app (EVar "g") [ x; y ]);
  ELet ([ PTuple [ PVar "a"; PVar "b" ], ELet ([ PVar "c", x ], ETuple [ EVar "c"; EVar "c" ]) ], EVar "a");
  ELet ([ PData ("Some", [ PVar "a" ]), x; PWildcard, y; PVar "b", EFun ([ PVar "c" ], EVar "c") ], EVar "a");
  app f [ ELet ([ PVar "a", x ], EVar "a"); EFun ([ PVar "a" ], EVar "a"); EIfThenElse (x, y, z) ];
  ETuple [ ELet ([ PVar "a", x ], EVar "a"); EMatch (x, [ br PWildcard y ]); app f [ x ] ];
  ERecord [ "a", EFun ([ PVar "u" ], EVar "u"); "b", EIfThen (x, y); "c", ETuple [ x; y ] ];
  EArray [ EFun ([ PVar "u" ], EVar "u"); ELet ([ PUnit, x ], y); EData ("Some", [ x ]) ];
  EComment ("a comment", app f [ x ]);
  EComment ("a comment\nthat spans\nthree lines", ELet ([ PVar "a", x ], EComment ("inner", EVar "a")));
  ELet ([ PUnit, EMatch (x, [ br PWildcard EUnit ]) ], EIfThen (y, ERaise z));
  EMatch (ETuple [ x; y ], [
    br (PTuple [ PIntConst 0; PWildcard ]) (ELet ([ PUnit, app f [ x ] ], app f [ y ]));
    br (POr [ PTuple [ PIntConst 1; PVar "a" ]; PTuple [ PVar "a"; PIntConst 1 ] ]) (EVar "a");
    br (PRecord [ "l", PVar "l"; "r", PWildcard ]) (ERecord [ "l", EVar "l"; "r", EUnit ]);
  ]);
]

(* -------------------------------------------------------------------------- *)

(* A program and an interface. *)

let all_exprs =
  atoms @ compound @
  List.map (fun t -> EAnnot (x, mono t)) types @
  List.map (fun p -> EFun ([ p ], EMatch (x, [ br p y; br PWildcard z ]))) patterns @
  List.map (fun p -> ELet ([ p, x ], y)) patterns

let valdef i e = { attribute = (if i mod 3 = 0 then "[@inline]" else ""); valpat = PVar (Printf.sprintf "v%d" i); valval = e }

let datadef ?(unboxed = false) ?comment ?indices name params =
  { dataname = name; datavalparams = params; datatypeparams = indices; comment; unboxed }

let typedefs = [
  { typename = "t"; typeparams = []; typerhs = TAbstract; typeconstraint = None };
  { typename = "u"; typeparams = [ "a" ]; typerhs = TAbbrev (tlist (TypVar "a")); typeconstraint = None };
  { typename = "v"; typeparams = [ "a"; "_" ];
    typerhs = TDefSum [
      datadef "A" [];
      datadef "B" [ tint; TypArrow (tint, tint) ] ~comment:"a comment\non two lines";
      datadef "C" [ TypVar "a" ];
    ];
    typeconstraint = Some (TypVar "a", tint) };
  { typename = "g"; typeparams = [ "_" ];
    typerhs = TDefSum [
      datadef "G0" [] ~indices:[ tint ];
      datadef "G1" [ tint; tlist tint ] ~indices:[ TypTuple [ tint; tint ] ];
    ];
    typeconstraint = None };
  { typename = "w"; typeparams = []; typerhs = TDefSum [ datadef "W" [ tint ] ~unboxed:true ]; typeconstraint = None };
  { typename = "empty"; typeparams = []; typerhs = TDefSum []; typeconstraint = None };
  { typename = "r"; typeparams = [];
    typerhs = TDefRecord [
      { modifiable = false; fieldname = "f1"; fieldtype = mono tint };
      { modifiable = true; fieldname = "f2"; fieldtype = poly [ "a" ] (TypArrow (TypVar "a", TypVar "a")) };
    ];
    typeconstraint = None };
]

let excdefs = [
  { excname = "E0"; exceq = None; excparams = [] };
  { excname = "E1"; exceq = None; excparams = [ tint; TypArrow (tint, tint) ] };
  { excname = "E2"; exceq = Some "Not_found"; excparams = [ tint ] };
]

let class_fields = [
  CFComment "a method";
  CFMethod (Public, "m1", EFun ([ PVar "a" ], EVar "a"));
  CFMethod (Private, "m2", EUnit);
  CFMethodVirtual ("m3", mono (TypArrow (tint, tint)));
]

let program fragment : program = [
  SIComment "a comment";
  SIAttribute ("ocaml.warning", "-4-39");
  SIFragment [ fragment 3 4 "open Lexing"; fragment 5 0 "let helper x = x + 1" ];
  SIExcDefs excdefs;
  SITypeDefs (`Rec, typedefs);
  SITypeDefs (`NonRec, [ List.hd typedefs ]);
  SIValDefs (false, List.mapi valdef atoms);
  SIValDefs (true, List.mapi valdef compound);
  SIValDefs (false, [
    { attribute = ""; valpat = PVar "annotated"; valval = EAnnot (x, local [ "a" ] (TypApp ("a", []))) };
    { attribute = ""; valpat = PTuple [ PVar "p"; PVar "q" ]; valval = ETuple [ x; y ] };
    { attribute = ""; valpat = PVar "action"; valval = ETextual (fragment 7 6 "(fun x ->\n      x + 1)") };
    { attribute = ""; valpat = PVarLocated (fragment 9 2 "located"); valval = EAnnot (x, mono (TypTextual (Declared (fragment 10 8 "int list")))) };
  ]);
  SIModuleDef ("M", MVar "N");
  SIModuleDef ("F", MApp (MVar "G", MApp (MVar "H", MStruct [ SIValDefs (false, [ valdef 1 x ]) ])));
  SIInclude (MStruct [ SIComment "inner"; SIValDefs (false, [ valdef 2 y ]) ]);
  SIClass (Virtual, [ "a"; "b" ], "c1", Some (TypVar "self"), class_fields);
  SIClass (NonVirtual, [], "c2", None, []);
  SIFunctor ([], [ SIComment "no functor" ]);
  SIFunctor ([ fragment 12 1 "X : sig type t end"; fragment 13 2 "Y : sig end" ], [
    SIValDefs (false, List.mapi valdef (List.map (fun p -> EFun ([ p ], x)) patterns));
  ]);
]

let interface fragment : interface = [
  IIComment "a comment";
  IIExcDecls excdefs;
  IITypeDecls (`Rec, typedefs);
  IITypeDecls (`NonRec, [ List.hd typedefs ]);
  IIValDecls (List.mapi (fun i t -> Printf.sprintf "v%d" i, mono t) types);
  IIInclude (MTNamedModuleType "S");
  IIInclude (MTWithType (MTNamedModuleType "S", [ "a"; "b" ], "t", WKNonDestructive, tmap (TypVar "a") (TypVar "b")));
  IIModule ("M", MTWithType (MTNamedModuleType "S", [], "t", WKDestructive, tint));
  IIModule ("N", MTSigEnd [ IIValDecls [ "x", mono tint ]; IIComment "inner" ]);
  IIClass (Virtual, [ "a" ], "c1", Some (TypVar "self"), [
    CFSComment "a method";
    CFSMethod (NonVirtual, "m1", mono (TypArrow (tint, tint)));
    CFSMethod (Virtual, "m2", poly [ "b" ] (TypVar "b"));
  ]);
  IIClass (NonVirtual, [], "c2", None, []);
  IIFunctor ([], [ IIComment "no functor" ]);
  IIFunctor ([ fragment 12 1 "X : sig type t end" ], [ IIValDecls [ "y", mono (TypVar "a") ] ]);
]

(* -------------------------------------------------------------------------- *)

(* Printing. *)

let section title =
  Printf.printf "\n==== %s ====\n" title

let () =
  section "expressions, as strings";
  all_exprs |> List.iter @@ fun e ->
  Printf.printf "[%s]\n" (ILPrinter.string_of_expr e)

let () =
  section "expressions, to a channel";
  all_exprs |> List.iter @@ fun e ->
  print_string "<";
  ILPrinter.print_expr stdout e;
  print_string ">\n"

let run title directives comment =
  let module P = ILPrinter.Make(struct
    let f = stdout
    let print_line_directives = directives
    let comment = comment
  end) in
  section (title ^ ": program");
  P.program (program frag);
  section (title ^ ": interface");
  P.interface (interface frag);
  section (title ^ ": expressions");
  all_exprs |> List.iter @@ fun e ->
  P.expr e;
  print_string "\n--\n"

let () =
  run "no line directives, no comments" None false;
  run "no line directives, comments" None true;
  run "line directives, comments" (Some "output.ml") true

(* A very long string literal and a very long array are printed to a file,
   and a digest of this file is displayed. Their size exceeds the size of
   any internal buffer of the printer. *)

let () =
  section "long output";
  let s = String.init 300_000 (fun i -> Char.chr ((i * 7 + i / 256) land 255)) in
  let es = List.init 50_000 (fun i -> EIntConst (i * i - 1000)) in
  let filename = Filename.temp_file "ilprinter" ".ml" in
  let c = open_out_bin filename in
  let module P = ILPrinter.Make(struct
    let f = c
    let print_line_directives = None
    let comment = false
  end) in
  P.program [
    SIValDefs (false, [ valdef 1 (EStringConst s); valdef 2 (EArray es) ]);
    SIValDefs (false, [ valdef 4 (ETuple [ EStringConst (String.sub s 0 4093); EStringConst (String.sub s 0 4096) ]) ]);
  ];
  output_string c "(* trailer *)\n";
  P.expr (EStringConst (String.sub s 1000 70_000));
  close_out c;
  Printf.printf "%s\n" (Digest.to_hex (Digest.file filename));
  Sys.remove filename
