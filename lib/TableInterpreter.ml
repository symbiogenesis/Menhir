(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU Library General Public License version 2, with a    *)
(*   special exception on linking, as described in the file LICENSE.          *)
(*                                                                            *)
(******************************************************************************)

module MakeEngineTable (T : TableFormat.TABLES) = struct

  type state =
      int

  let number s = s

  type token =
      T.token

  type terminal =
      int

  type nonterminal =
      int

  type semantic_value =
      Obj.t

  let token2terminal =
    T.token2terminal

  let token2value =
    T.token2value

  let error_terminal =
    T.error_terminal

  let error_value =
    Obj.repr ()

  (* There is similar code in [InspectionTableInterpreter]. The
     code there contains an additional conversion of the type
     [terminal] to the type [xsymbol]. *)

  let rec foldij i j f accu =
    if i = j then
      accu
    else
      foldij (i + 1) j f (f i accu)

  let foreach_terminal f accu =
    let n = T.terminal_count in
    foldij 0 n (fun i accu ->
      f i accu
    ) accu

  type production =
      int

  (* In principle, only non-start productions are exposed to the user,
     at type [production] or at type [int]. This is checked dynamically. *)
  let non_start_production i =
    assert (T.start <= i && i - T.start < Array.length T.semantic_action)

  let production_index i =
    non_start_production i;
    i

  let find_production i =
    non_start_production i;
    i

  let default_reduction state defred nodefred env =
    let code = T.default_reduction state in
    if code = 0 then
      (* no default reduction *)
      nodefred env
    else
      (* default reduction *)
      let prod = code - 1 in
      defred env prod

  let is_start prod =
    prod < T.start

  let action state terminal value shift reduce fail env =
    match T.error state terminal with
    | 1 ->
        let action = T.action state terminal in
        let opcode = action land 0b11
        and param = action lsr 2 in
        if opcode >= 0b10 then
          (* 0b10 : shift/discard *)
          (* 0b11 : shift/nodiscard *)
          let please_discard = (opcode = 0b10) in
          shift env please_discard terminal value param
        else
          (* 0b01 : reduce *)
          (* 0b00 : cannot happen *)
          reduce env param
    | c ->
        assert (c = 0);
        fail env

  let maybe_shift_t state terminal =
    match T.error state terminal with
    | 1 ->
        let action = T.action state terminal in
        let opcode = action land 0b11 in
        if opcode >= 0b10 then
          (* 0b10 : shift/discard *)
          (* 0b11 : shift/nodiscard *)
          let state' = action lsr 2 in
          Some state'
        else
          (* 0b01 : reduce *)
          (* 0b00 : cannot happen *)
          None
    | c ->
        assert (c = 0);
        None

  let may_reduce_prod state terminal prod =
    let code = T.default_reduction state in
    if code = 0 then
      (* no default reduction *)
      match T.error state terminal with
      | 1 ->
          let action = T.action state terminal in
          let opcode = action land 0b11 in
          if opcode >= 0b10 then
            (* 0b10 : shift/discard *)
            (* 0b11 : shift/nodiscard *)
            false
          else
            (* 0b01 : reduce *)
            (* 0b00 : cannot happen *)
            let prod' = action lsr 2 in
            prod = prod'
      | c ->
          assert (c = 0);
          false
    else
      (* default reduction *)
      let prod' = code - 1 in
      prod = prod'

  let goto_nt state nt =
    let code = T.goto state nt in
    (* code = 1 + state *)
    code - 1

  let[@inline] lhs prod =
    T.lhs prod

  let goto_prod state prod =
    goto_nt state (lhs prod)

  let maybe_goto_nt state nt =
    let code = T.goto state nt in
    (* If [code] is 0, there is no outgoing transition.
       If [code] is [1 + state], there is a transition towards [state]. *)
    assert (0 <= code);
    if code = 0 then None else Some (code - 1)

  exception Error =
        T.Error

  type semantic_action =
      (state, semantic_value, token) EngineTypes.env ->
      (state, semantic_value)        EngineTypes.stack

  let semantic_action prod =
    (* Indexing into the array [T.semantic_action] is off by [T.start],
       because the start productions do not have entries in this array. *)
    T.semantic_action.(prod - T.start)

  (* [may_reduce state prod] tests whether the state [state] is capable of
     reducing the production [prod]. This information could be determined
     in constant time if we were willing to create a bitmap for it, but
     that would take up a lot of space. Instead, we obtain this information
     by iterating over a line in the action table. This is costly, but this
     function is not normally used by the LR engine anyway; it is supposed
     to be used only by programmers who wish to develop error recovery
     strategies. *)

  (* In the future, if desired, we could memoize this function, so as
     to pay the cost in (memory) space only if and where this function
     is actually used. We could also replace [foreach_terminal] with a
     function [exists_terminal] which stops as soon as the accumulator
     is [true]. *)

  let may_reduce state prod =
    (* Test if there is a default reduction of [prod]. *)
    default_reduction state
      (fun () prod' -> prod = prod')
      (fun () ->
        (* If not, then for each terminal [t], ... *)
        foreach_terminal (fun t accu ->
          accu ||
          (* ... test if there is a reduction of [prod] on [t]. *)
          action state t ()
            (* shift:  *) (fun () _ _ () _ -> false)
            (* reduce: *) (fun () prod' -> prod = prod')
            (* fail:   *) (fun () -> false)
            ()
        ) false
      )
      ()

  (* If [T.trace] is [None], then the logging functions do nothing. *)

  let log =
    match T.trace with Some _ -> true | None -> false

  module Log = struct

    open Printf

    let state state =
      match T.trace with
      | Some _ ->
          fprintf stderr "State %d:\n%!" state
      | None ->
          ()

    let shift terminal state =
      match T.trace with
      | Some (terminals, _) ->
          fprintf stderr "Shifting (%s) to state %d\n%!" terminals.(terminal) state
      | None ->
          ()

    let reduce_or_accept prod =
      match T.trace with
      | Some (_, productions) ->
          fprintf stderr "%s\n%!" productions.(prod)
      | None ->
          ()

    let lookahead_token token startp endp =
      match T.trace with
      | Some (terminals, _) ->
          fprintf stderr "Lookahead token is now %s (%d-%d)\n%!"
            terminals.(token)
            startp.Lexing.pos_cnum
            endp.Lexing.pos_cnum
      | None ->
          ()

    let initiating_error_handling () =
      match T.trace with
      | Some _ ->
          fprintf stderr "Initiating error handling\n%!"
      | None ->
          ()

    let resuming_error_handling () =
      match T.trace with
      | Some _ ->
          fprintf stderr "Resuming error handling\n%!"
      | None ->
          ()

    let handling_error state =
      match T.trace with
      | Some _ ->
          fprintf stderr "Handling error in state %d\n%!" state
      | None ->
          ()

  end

end

(* -------------------------------------------------------------------------- *)

(* The generated code contains just one copy of the semantic actions, in the
   table [stack_action]. The table [semantic_action] is obtained by applying
   the following function to it. *)

let semantic_action_of_stack_action actions =
  Array.map (fun action ->
    fun (env : _ EngineTypes.env) ->
      action env.EngineTypes.stack env.EngineTypes.current
  ) actions

(* -------------------------------------------------------------------------- *)

(* The engine reads the tables at every step, so it is worth making each
   read as cheap as possible. A packed integer array whose bit width is less
   than 8 is costlier to read than a byte array (the byte must be shifted and
   masked) and, among the tables that the engine reads, such an array is
   necessarily small: its entries are less than 16, and they are numbers of
   states, productions, or nonterminal symbols, or offsets into another
   table. So, when an engine is created, [widen] converts such an array to a
   byte array, once and for all. It leaves a wider array alone. *)

(* [widen] also checks that the bit width is one that this module supports.
   The function [unpack] below relies on this check. *)

let widen ((k, s) as table : PackedIntArray.t) : PackedIntArray.t =
  if k = 8 || k = 16 || k = 32 then
    table
  else if k = 1 || k = 2 || k = 4 then
    (* The string [s] holds [8 / k] entries per character. *)
    let n = String.length s * (8 / k) in
    (8, String.init n (fun i -> Char.chr (PackedIntArray.unpack k s i)))
  else
    invalid_arg "MenhirLib.TableInterpreter.Make: unsupported bit width"

(* [unpack k s i] reads the element at index [i] in the packed integer array
   [(k, s)], which must have gone through [widen], so [k] is 8, 16, or 32.
   It is [PackedIntArray.unpack], with fewer cases. *)

let[@inline] unpack k s i =
  if k = 8 then
    PackedIntArray.get8 s i
  else if k = 16 then
    PackedIntArray.get16 s i
  else
    PackedIntArray.get32 s i

(* [unpack2 dk ds ak as_ i j] reads the element at indices [i] and [j] in the
   compressed two-dimensional table whose displacement array is [(dk, ds)]
   and whose data array is [(ak, as_)]. It is [RowDisplacementDecode.get],
   specialized for packed integer arrays. *)

let[@inline] unpack2 dk ds ak as_ (i : int) (j : int) : int =
  unpack ak as_ (RowDisplacementDecode.decode (unpack dk ds i) + j)

(* -------------------------------------------------------------------------- *)

(* The functor [Make] builds an LR engine out of the parse tables. It has the
   same observable behavior as [Engine.Make (MakeEngineTable (T))]. That is
   its specification.

   The difference lies in speed. [Engine.Make] is parameterized over an
   abstract description of the automaton, so (unless the OCaml compiler
   specializes this functor application, which only flambda can do) every
   table lookup that it performs goes through several calls to unknown
   functions: a continuation-passing-style function in [MakeEngineTable],
   which calls an accessor function in the generated code, which calls a
   continuation. Here, the tables are known to be packed integer arrays, so
   they are read in line, and the engine is written in direct style. The only
   unknown functions that remain are [token2terminal], [token2value], the
   semantic actions, and the token supplier. Furthermore, a semantic action
   is called through the table [T.stack_action], whose calling convention
   does not require an environment.

   The functions that do not participate in the main loop are inherited from
   [Engine.Make], so they are the same by construction. *)

module Make (T : TableFormat.PACKED_TABLES) = struct

  module ET = MakeEngineTable (T)

  (* The reference engine. *)

  module G = Engine.Make (ET)

  open EngineTypes

  type position = Lexing.position

  type state = int
  type token = T.token
  type semantic_value = Obj.t
  type production = int

  exception Error = T.Error

  type 'a env =
      (state, semantic_value, token) EngineTypes.env

  type 'a checkpoint =
    | InputNeeded of 'a env
    | Shifting of 'a env * 'a env * bool
    | AboutToReduce of 'a env * production
    | HandlingError of 'a env
    | Accepted of 'a
    | Rejected

  type strategy =
    [ `Legacy | `Simplified ]

  type supplier =
    unit -> token * position * position

  let log = ET.log
  module Log = ET.Log

  (* ------------------------------------------------------------------------ *)

  (* The tables. Each packed array is widened if necessary (see [widen]) and
     split, once and for all, into its bit width and its string, so that the
     functions below find them in their closure. The error bitmap is an
     exception: it is read as it stands, one bit at a time. *)

  let dr_k, dr_s = widen T.packed_default_reduction
  let error_s =
    let k, s = T.packed_error in
    if k <> 1 then
      invalid_arg "MenhirLib.TableInterpreter.Make: the error bitmap must have bit width 1";
    s
  let ad_k, ad_s = widen T.packed_action_displacement
  let aa_k, aa_s = widen T.packed_action_data
  let lhs_k, lhs_s = widen T.packed_lhs
  let gd_k, gd_s = widen T.packed_goto_displacement
  let ga_k, ga_s = widen T.packed_goto_data
  let width = T.terminal_count
  let start_productions = T.start
  let stack_action = T.stack_action
  let token2terminal = T.token2terminal
  let token2value = T.token2value
  let error_terminal = T.error_terminal
  let error_value = ET.error_value

  (* The table lookups are written in line in the functions below, as opposed
     to being wrapped in local functions, because (without flambda) the OCaml
     compiler does not inline a function that has free variables. They read
     as follows:

     - [unpack dr_k dr_s s] is [T.default_reduction s].
       It is 0 if the state [s] has no default reduction
       and [1 + prod] if it has a default reduction of production [prod].

     - [PackedIntArray.get1 error_s (width * s + t)] is [T.error s t].
       It is 1 if the state [s] has an action on the terminal symbol [t]
       and 0 if it has none.

     - [unpack2 ad_k ad_s aa_k aa_s s t] is [T.action s t].
       It can be consulted only if [T.error s t] is 1. Its two least
       significant bits are an opcode: 0b10 means shift and discard the
       current token; 0b11 means shift without discarding; 0b01 means
       reduce. The remaining bits are the target state or the production.

     - [unpack2 gd_k gd_s ga_k ga_s s (unpack lhs_k lhs_s prod) - 1] is
       [ET.goto_prod s prod], the target of the transition out of [s]
       labeled with the left-hand side of [prod].

     - [stack_action.(prod - start_productions) env.stack env.current] is
       [ET.semantic_action prod env].

     This mirrors [MakeEngineTable] above. *)

  (* ------------------------------------------------------------------------ *)

  (* The following functions are [Engine.Make]'s functions of the same names,
     in direct style. Each function produces a checkpoint. The reader is
     referred to [Engine] for explanations. *)

  (* In [Engine], these functions form one group of mutually recursive
     functions, where the three functions [run], [check_for_default_reduction]
     and [check_for_error_token] are chained by tail calls. Here, no recursion
     is needed, and the last two (as well as [initiate]) are fused, so a step
     of the parser costs fewer function calls. *)

  (* These functions are polymorphic in the type ['a] of the final semantic
     value, whereas, in [Engine], they work at type [semantic_value
     checkpoint] and are cast afterwards by [offer] and [resume]. Here, the
     only cast takes place where the semantic value of the start symbol is
     extracted out of the stack, that is, in [accept] and in its counterpart
     on the fast path. It is safe for the reason given in [Engine]: the user
     can obtain a checkpoint of type [t checkpoint] only through an entry
     point in the generated sub-module [Incremental], which assigns it the
     type [t] of the semantic value of its start symbol, or from a function
     that preserves the type parameter. *)

  let accept (env : 'a env) (prod : production) : 'a checkpoint =
    if log then
      Log.reduce_or_accept prod;
    (* This is the cast that is discussed above. *)
    Accepted (Obj.obj env.stack.semv)

  let announce_reduce (env : 'a env) (prod : production) : 'a checkpoint =
    if prod < start_productions then
      accept env prod
    else
      AboutToReduce (env, prod)

  let shift (env : 'a env) please_discard (terminal : int)
      (value : semantic_value) (s' : state) : 'a checkpoint =
    if log then
      Log.shift terminal s';
    let (_, startp, endp) = env.triple in
    let stack = {
      state = env.current;
      semv = value;
      startp;
      endp;
      next = env.stack;
    } in
    let new_env = { env with stack; current = s' } in
    Shifting (env, new_env, please_discard)

  let check_for_default_reduction (env : 'a env) : 'a checkpoint =
    let s = env.current in
    let code = unpack dr_k dr_s s in
    if code <> 0 then
      announce_reduce env (code - 1)
    (* This is [check_for_error_token]. *)
    else if env.error then begin
      if log then
        Log.resuming_error_handling();
      HandlingError env
    end
    else
      let (token, _, _) = env.triple in
      let terminal = token2terminal token in
      if PackedIntArray.get1 error_s (width * s + terminal) = 1 then
        let action = unpack2 ad_k ad_s aa_k aa_s s terminal in
        let opcode = action land 0b11
        and param = action lsr 2 in
        if opcode >= 0b10 then
          (* 0b10 : shift/discard *)
          (* 0b11 : shift/nodiscard *)
          shift env (opcode = 0b10) terminal (token2value token) param
        else
          (* 0b01 : reduce *)
          (* 0b00 : cannot happen *)
          announce_reduce env param
      else begin
        (* This is [initiate]. *)
        if log then
          Log.initiating_error_handling();
        HandlingError { env with error = true }
      end

  let run (env : 'a env) please_discard : 'a checkpoint =
    if log then
      Log.state env.current;
    if please_discard then
      InputNeeded env
    else
      check_for_default_reduction env

  let discard (env : 'a env) triple : 'a checkpoint =
    if log then begin
      let (token, startp, endp) = triple in
      Log.lookahead_token (token2terminal token) startp endp
    end;
    let env = { env with error = false; triple } in
    check_for_default_reduction env

  let reduce (env : 'a env) (prod : production) : 'a checkpoint =
    if log then
      Log.reduce_or_accept prod;
    let stack =
      stack_action.(prod - start_productions) env.stack env.current
    in
    let current =
      unpack2 gd_k gd_s ga_k ga_s stack.state (unpack lhs_k lhs_s prod) - 1
    in
    let env = { env with stack; current } in
    (* This is [run env false]. *)
    if log then
      Log.state current;
    check_for_default_reduction env

  let error (strategy : strategy) (env : 'a env) : 'a checkpoint =
    assert env.error;
    let s = env.current in
    if PackedIntArray.get1 error_s (width * s + error_terminal) = 1 then
      let action = unpack2 ad_k ad_s aa_k aa_s s error_terminal in
      let opcode = action land 0b11
      and param = action lsr 2 in
      if opcode >= 0b10 then begin
        (* This state is capable of shifting the [error] token. *)
        if log then
          Log.handling_error env.current;
        let please_discard =
          match strategy with
          | `Legacy -> (opcode = 0b10)
          | `Simplified -> false
        in
        shift env please_discard error_terminal error_value param
      end
      else begin
        (* This state is capable of performing a reduction on [error]. *)
        if log then
          Log.handling_error env.current;
        match strategy with
        | `Legacy ->
            reduce env param
        | `Simplified ->
            announce_reduce env param
      end
    else
      (* This state is unable to handle errors. *)
      match strategy with
      | `Simplified ->
          Rejected
      | `Legacy ->
          let cell = env.stack in
          let next = cell.next in
          if next == cell then
            Rejected
          else
            let env = { env with
              stack = next;
              current = cell.state
            } in
            HandlingError env

  (* ------------------------------------------------------------------------ *)

  (* The incremental interface. *)

  (* The initial checkpoint is built by the reference engine, which knows
     how to construct an initial environment. It is always [InputNeeded _].
     If logging is enabled, then [G.start] has logged the initial state. *)

  let start (s : state) (initial : position) : 'a checkpoint =
    match G.start s initial with
    | G.InputNeeded env ->
        InputNeeded env
    | _ ->
        assert false

  let offer : 'a . 'a checkpoint ->
                   token * position * position ->
                   'a checkpoint
  = fun checkpoint triple ->
    match checkpoint with
    | InputNeeded env ->
        discard env triple
    | _ ->
        invalid_arg "offer expects InputNeeded"

  let resume : 'a . ?strategy:strategy -> 'a checkpoint -> 'a checkpoint =
  fun ?(strategy=`Legacy) checkpoint ->
    match checkpoint with
    | HandlingError env ->
        error strategy env
    | Shifting (_, env, please_discard) ->
        run env please_discard
    | AboutToReduce (env, prod) ->
        reduce env prod
    | _ ->
        invalid_arg "resume expects HandlingError | Shifting | AboutToReduce"

  let lexer_lexbuf_to_supplier =
    G.lexer_lexbuf_to_supplier

  (* ------------------------------------------------------------------------ *)

  (* The fast path. *)

  (* [fast_discard read stack current] requests a token from the supplier
     [read], then runs the automaton, starting in the state [current] with
     the stack [stack], until the automaton either accepts or detects a
     syntax error. It returns the checkpoint [Accepted _] or [HandlingError
     _] that the above functions would produce at this point if they were
     driven by a loop that calls [offer] whenever it sees [InputNeeded _] and
     [resume] whenever it sees [Shifting _] or [AboutToReduce _], starting
     from a checkpoint [InputNeeded env] where [env.stack] is [stack] and
     [env.current] is [current].

     Neither the intermediate checkpoints nor the environments that they
     would contain are allocated. This is possible because, during such a
     run, the [error] flag is false, so the state of the automaton boils down
     to the triple of [triple], [stack], and [current], and because a
     semantic action needs just [stack] and [current]. An environment is
     built only when an error is detected.

     These functions do not log, so they must not be used when [log] is
     true. *)

  let rec fast_run :
    'a . supplier -> token * position * position ->
         (state, semantic_value) stack -> state -> 'a checkpoint
  = fun read triple stack current ->
      (* Determine which action must be taken. It is encoded in the same way
         as an entry in the action table, so that a default reduction and a
         reduction that is found in the action table are dealt with by the
         same code below. The code 0, which does not appear in the action
         table, indicates an error. *)
      let action =
        (* This is [check_for_default_reduction]. *)
        let code = unpack dr_k dr_s current in
        if code <> 0 then
          ((code - 1) lsl 2) lor 0b01
        else
          (* This is [check_for_error_token]. *)
          let (token, _, _) = triple in
          let terminal = token2terminal token in
          if PackedIntArray.get1 error_s (width * current + terminal) = 1 then
            unpack2 ad_k ad_s aa_k aa_s current terminal
          else
            0
      in
      let opcode = action land 0b11
      and param = action lsr 2 in
      if opcode = 0b01 then
        (* This is [announce_reduce], followed with [accept] or [reduce]. *)
        if param < start_productions then
          (* This is the cast that is discussed above. *)
          Accepted (Obj.obj stack.semv)
        else
          let stack = stack_action.(param - start_productions) stack current in
          let current =
            unpack2 gd_k gd_s ga_k ga_s stack.state (unpack lhs_k lhs_s param) - 1
          in
          fast_run read triple stack current
      else if opcode >= 0b10 then begin
        (* This is [shift], followed with [run]. *)
        let (token, startp, endp) = triple in
        let stack = {
          state = current;
          semv = token2value token;
          startp;
          endp;
          next = stack;
        } in
        if opcode = 0b10 then
          (* This is [discard]. *)
          fast_run read (read()) stack param
        else
          fast_run read triple stack param
      end
      else
        (* This is [initiate]. *)
        HandlingError { error = true; triple; stack; current }

  let fast_discard read stack current =
    fast_run read (read()) stack current

  (* ------------------------------------------------------------------------ *)

  (* The loops. *)

  (* Each of the following loops is the loop of the same name in [Engine], as
     it stood before it was optimized there: it calls [offer] and [resume]
     (here, the functions that these two functions call) until the parser
     stops. The only difference is that, when a token is needed and logging
     is disabled, the fast path is taken until the parser accepts or detects
     an error. Because every [InputNeeded] checkpoint leads there, the fast
     path is left only when an error is being handled, and is entered again
     when a token is needed. *)

  let rec loop_ strategy read checkpoint =
    match checkpoint with
    | InputNeeded env ->
        if log then
          loop_ strategy read (discard env (read()))
        else
          loop_ strategy read (fast_discard read env.stack env.current)
    | Shifting (_, env, please_discard) ->
        loop_ strategy read (run env please_discard)
    | AboutToReduce (env, prod) ->
        loop_ strategy read (reduce env prod)
    | HandlingError env ->
        loop_ strategy read (error strategy env)
    | Accepted v ->
        v
    | Rejected ->
        raise Error

  let loop : 'a . ?strategy:strategy -> supplier -> 'a checkpoint -> 'a =
    fun ?(strategy=`Legacy) read checkpoint ->
      loop_ strategy read checkpoint

  let entry strategy (s : state) lexer lexbuf : semantic_value =
    let initial = lexbuf.Lexing.lex_curr_p in
    loop_ strategy (lexer_lexbuf_to_supplier lexer lexbuf) (start s initial)

  let rec loop_handle succeed fail read checkpoint =
    match checkpoint with
    | InputNeeded env ->
        if log then
          loop_handle succeed fail read (discard env (read()))
        else
          loop_handle succeed fail read
            (fast_discard read env.stack env.current)
    | Shifting (_, env, please_discard) ->
        loop_handle succeed fail read (run env please_discard)
    | AboutToReduce (env, prod) ->
        loop_handle succeed fail read (reduce env prod)
    | HandlingError _
    | Rejected ->
        fail checkpoint
    | Accepted v ->
        succeed v

  (* [loop_handle_undo] must pass the last [InputNeeded] checkpoint to the
     failure continuation, so it does not take the fast path, where this
     checkpoint does not exist. The two checkpoints are two separate
     arguments (as opposed to a pair, as in [Engine]), which saves an
     allocation at every step. *)

  let rec loop_handle_undo_ succeed fail read inputneeded checkpoint =
    match checkpoint with
    | InputNeeded env ->
        (* Update the last recorded [InputNeeded] checkpoint. *)
        loop_handle_undo_ succeed fail read checkpoint (discard env (read()))
    | Shifting (_, env, please_discard) ->
        loop_handle_undo_ succeed fail read inputneeded (run env please_discard)
    | AboutToReduce (env, prod) ->
        loop_handle_undo_ succeed fail read inputneeded (reduce env prod)
    | HandlingError _
    | Rejected ->
        fail inputneeded checkpoint
    | Accepted v ->
        succeed v

  let loop_handle_undo succeed fail read checkpoint =
    assert (match checkpoint with InputNeeded _ -> true | _ -> false);
    loop_handle_undo_ succeed fail read checkpoint checkpoint

  (* ------------------------------------------------------------------------ *)

  let rec shifts checkpoint =
    match checkpoint with
    | Shifting (env, _, _) ->
        Some env
    | AboutToReduce (env, prod) ->
        shifts (reduce env prod)
    | HandlingError _ ->
        None
    | InputNeeded _
    | Accepted _
    | Rejected ->
        assert false

  let acceptable checkpoint token pos =
    let triple = (token, pos, pos) in
    let checkpoint = offer checkpoint triple in
    match shifts checkpoint with
    | None      -> false
    | Some _env -> true

  (* ------------------------------------------------------------------------ *)

  (* The functions that inspect or transform an environment do not depend on
     the type of checkpoints. They are inherited from the reference engine. *)

  type 'a lr1state =
      state

  type element = G.element =
    | Element: 'a lr1state * 'a * position * position -> element

  let number = G.number
  let production_index = G.production_index
  let find_production = G.find_production
  let top = G.top
  let pop_many = G.pop_many
  let get = G.get
  let current_state_number = G.current_state_number
  let equal = G.equal
  let positions = G.positions
  let env_has_default_reduction = G.env_has_default_reduction
  let state_has_default_reduction = G.state_has_default_reduction
  let pop = G.pop
  let force_reduction = G.force_reduction

  let input_needed (env : 'a env) : 'a checkpoint =
    InputNeeded env

end
