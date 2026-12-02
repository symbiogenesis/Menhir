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

let identity_action stack _ = stack

(* -------------------------------------------------------------------------- *)

(* The engine reads the tables at every step, so it is worth making each
   read as cheap as possible. A packed integer array is encoded as a compact
   string of 1-, 2-, 4-, 8-, 16-, or 32-bit integers. Reading such a string at
   every step requires dispatching on the bit width, shifting/masking or
   assembling multi-byte integers, and (for displacement tables) zigzag
   decoding. So, when an engine is created, we unpack the lookup tables (all
   except the large, compact 1-bit error bitmap) into flat [int array]s once
   and for all, folding constant decoding steps into the unpacked entries. *)

let table_length ((k, s) : PackedIntArray.t) : int =
  if k = 8 || k = 16 || k = 32 then
    String.length s / (k lsr 3)
  else if k = 1 || k = 2 || k = 4 then
    String.length s * (8 / k)
  else
    invalid_arg "MenhirLib.TableInterpreter.Make: unsupported bit width"

let unpack_array_map (f : int -> int) ((k, s) as table : PackedIntArray.t) : int array =
  let n = table_length table in
  Array.init n (fun i -> f (PackedIntArray.unpack k s i))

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

  (* The tables. Each packed array (except the compact 1-bit error bitmap) is
     unpacked into a flat [int array] once and for all, folding constant
     decoding steps (default reduction encoding, displacement zigzag decoding,
     and goto state offset) into the array entries. *)

  let dr =
    unpack_array_map
      (fun c -> if c = 0 then 0 else ((c - 1) lsl 2) lor 0b01)
      T.packed_default_reduction
  let error_s =
    let k, s = T.packed_error in
    if k <> 1 then
      invalid_arg "MenhirLib.TableInterpreter.Make: the error bitmap must have bit width 1";
    s
  let ad = unpack_array_map RowDisplacementDecode.decode T.packed_action_displacement
  let aa = unpack_array_map (fun x -> x) T.packed_action_data
  let lhs = unpack_array_map (fun x -> x) T.packed_lhs
  let gd = unpack_array_map RowDisplacementDecode.decode T.packed_goto_displacement
  let ga = unpack_array_map (fun c -> c - 1) T.packed_goto_data
  let width = T.terminal_count
  let start_productions = T.start
  let n_prods = Array.length lhs
  let stack_action_by_prod =
    let sa = T.stack_action in
    let n_sa = Array.length sa in
    Array.init n_prods (fun p ->
      let i = p - start_productions in
      if i >= 0 && i < n_sa then Array.unsafe_get sa i
      else identity_action
    )
  let is_id =
    let sa = T.stack_action in
    let n_sa = Array.length sa in
    Array.init n_prods (fun p ->
      let i = p - start_productions in
      i >= 0 && i < n_sa && Array.unsafe_get sa i == identity_action
    )
  let needs_positions = T.needs_positions
  let token2terminal = T.token2terminal
  let token2value = T.token2value
  let error_terminal = T.error_terminal
  let error_value = ET.error_value

  (* Combine default-reduction check and [s * width] row-offset computation
     into a single [row_base] table (for fast loops), and flatten the action
     table for small/medium grammars into 2-bit-tagged entries:
       - 0: error
       - 0b00 (non-zero, payload = nt + 1): identity reduce
       - 0b01 (payload = prod): non-identity reduce or accept
       - 0b10 (payload = state): shift/discard
       - 0b11 (payload = state): shift/nodiscard
     In [row_base]:
       - >= 0: [s * width] (no default reduction)
       - < 0, [(lnot base) land 1 = 0]: identity default reduction, [nt = (lnot base) lsr 1]
       - < 0, [(lnot base) land 1 = 1]: non-identity default reduction / accept, [prod = (lnot base) lsr 1] *)
  let n_states = min (Array.length dr) (Array.length ad)
  let use_flat_action =
    (width = 0 || n_states <= 65536 / width)
    && n_states * width <= String.length error_s * 8
  let row_base =
    Array.init n_states (fun s ->
      let code = Array.unsafe_get dr s in
      if code <> 0 then
        let prod = code lsr 2 in
        if Array.unsafe_get is_id prod then
          lnot ((Array.unsafe_get lhs prod) lsl 1)
        else
          lnot ((prod lsl 1) lor 1)
      else
        s * width
    )
  let flat_action_tbl =
    if not use_flat_action then [||]
    else
      let tbl = Array.make (n_states * width) 0 in
      for s = 0 to n_states - 1 do
        let base = Array.unsafe_get row_base s in
        if base >= 0 then
          let ad_s = Array.unsafe_get ad s in
          for t = 0 to width - 1 do
            if PackedIntArray.get1 error_s (base + t) = 1 then
              let action = Array.unsafe_get aa (ad_s + t) in
              let opcode = action land 0b11
              and param = action lsr 2 in
              let packed =
                if opcode = 0b01 && Array.unsafe_get is_id param then
                  (Array.unsafe_get lhs param + 1) lsl 2
                else
                  action
              in
              Array.unsafe_set tbl (base + t) packed
          done
      done;
      tbl

  (* The table lookups are written in line in the functions below, as opposed
     to being wrapped in local functions, because (without flambda) the OCaml
     compiler does not inline a function that has free variables. They read
     as follows:

     - [Array.unsafe_get dr s] is 0 if state [s] has no default reduction and
       [(prod lsl 2) lor 0b01] if it has a default reduction of [prod].

     - [PackedIntArray.get1 error_s (width * s + t)] is [T.error s t].
       It is 1 if the state [s] has an action on the terminal symbol [t]
       and 0 if it has none.

     - [Array.unsafe_get aa (Array.unsafe_get ad s + t)] is [T.action s t].
       It can be consulted only if [T.error s t] is 1. Its two least
       significant bits are an opcode: 0b10 means shift and discard the
       current token; 0b11 means shift without discarding; 0b01 means
       reduce. The remaining bits are the target state or the production.

     - [Array.unsafe_get ga (Array.unsafe_get gd s + Array.unsafe_get lhs prod)]
       is [ET.goto_prod s prod], the target of the transition out of [s]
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
    let code = Array.unsafe_get dr s in
    if code <> 0 then
      announce_reduce env (code lsr 2)
    (* This is [check_for_error_token]. *)
    else if env.error then begin
      if log then
        Log.resuming_error_handling();
      HandlingError env
    end
    else
      let (token, _, _) = env.triple in
      let terminal = token2terminal token in
      if use_flat_action then
        let action = Array.unsafe_get flat_action_tbl (s * width + terminal) in
        if action <> 0 then
          let opcode = action land 0b11
          and param = action lsr 2 in
          if opcode >= 0b10 then
            shift env (opcode = 0b10) terminal (token2value token) param
          else if opcode = 0b01 then
            announce_reduce env param
          else
            let prod =
              Array.unsafe_get aa (Array.unsafe_get ad s + terminal) lsr 2
            in
            announce_reduce env prod
        else begin
          if log then
            Log.initiating_error_handling();
          HandlingError { env with error = true }
        end
      else if PackedIntArray.get1 error_s (s * width + terminal) = 1 then
        let action = Array.unsafe_get aa (Array.unsafe_get ad s + terminal) in
        let opcode = action land 0b11
        and param = action lsr 2 in
        if opcode >= 0b10 then
          shift env (opcode = 0b10) terminal (token2value token) param
        else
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
      if Array.unsafe_get is_id prod then env.stack
      else (Array.unsafe_get stack_action_by_prod prod) env.stack env.current
    in
    let current =
      Array.unsafe_get ga
        (Array.unsafe_get gd stack.state + Array.unsafe_get lhs prod)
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
      let action = Array.unsafe_get aa (Array.unsafe_get ad s + error_terminal) in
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
     built only when an error is detected. [terminal] caches [token2terminal]
     for [triple] (-1 when not yet computed).

     These functions do not log, so they must not be used when [log] is
     true. *)

  let rec fast_run :
    'a . supplier -> token * position * position -> int ->
         (state, semantic_value) stack -> state -> 'a checkpoint
  = fun read triple terminal stack current ->
      let base = Array.unsafe_get row_base current in
      if base < 0 then
        let d = lnot base in
        if d land 1 = 0 then
          let current =
            Array.unsafe_get ga (Array.unsafe_get gd stack.state + (d lsr 1))
          in
          fast_run read triple terminal stack current
        else
          fast_reduce read triple terminal stack current (d lsr 1)
      else
        let terminal =
          if terminal >= 0 then terminal
          else
            let (token, _, _) = triple in
            token2terminal token
        in
        let action =
          if use_flat_action then
            Array.unsafe_get flat_action_tbl (base + terminal)
          else if PackedIntArray.get1 error_s (base + terminal) = 1 then
            Array.unsafe_get aa (Array.unsafe_get ad current + terminal)
          else
            0
        in
        if action <> 0 then
          let opcode = action land 0b11
          and param = action lsr 2 in
          if opcode >= 0b10 then
            let (token, startp, endp) = triple in
            let stack = {
              state = current;
              semv = token2value token;
              startp;
              endp;
              next = stack;
            } in
            if opcode = 0b10 then
              fast_run read (read ()) (-1) stack param
            else
              fast_run read triple terminal stack param
          else if opcode = 0b01 then
            fast_reduce read triple terminal stack current param
          else
            let current =
              Array.unsafe_get ga (Array.unsafe_get gd stack.state + (param - 1))
            in
            fast_run read triple terminal stack current
        else
          HandlingError { error = true; triple; stack; current }

  and fast_reduce :
    'a . supplier -> token * position * position -> int ->
         (state, semantic_value) stack -> state -> production -> 'a checkpoint
  = fun read triple terminal stack current prod ->
      if prod < start_productions then
        Accepted (Obj.obj stack.semv)
      else
        let stack =
          if Array.unsafe_get is_id prod then stack
          else (Array.unsafe_get stack_action_by_prod prod) stack current
        in
        let current =
          Array.unsafe_get ga
            (Array.unsafe_get gd stack.state + Array.unsafe_get lhs prod)
        in
        fast_run read triple terminal stack current

  let fast_discard read stack current =
    fast_run read (read ()) (-1) stack current

  (* Zero-tuple fast path for [entry]: reads tokens directly from [lexer] and
     [lexbuf] without allocating [(token, startp, endp)] triples or supplier
     closures. When [not needs_positions], [lex_start_p] and [lex_curr_p] are
     read only if a syntax error occurs. *)

  let rec loop_fast strategy read checkpoint =
    match checkpoint with
    | InputNeeded env ->
        if log then
          loop_fast strategy read (discard env (read()))
        else
          loop_fast strategy read (fast_discard read env.stack env.current)
    | Shifting (_, env, please_discard) ->
        loop_fast strategy read (run env please_discard)
    | AboutToReduce (env, prod) ->
        loop_fast strategy read (reduce env prod)
    | HandlingError env ->
        loop_fast strategy read (error strategy env)
    | Accepted v ->
        v
    | Rejected ->
        raise Error

  let loop : 'a . ?strategy:strategy -> supplier -> 'a checkpoint -> 'a =
    fun ?(strategy=`Legacy) read checkpoint ->
      loop_fast strategy read checkpoint

  let entry strategy (s : state) lexer lexbuf : semantic_value =
    let initial = lexbuf.Lexing.lex_curr_p in
    if log then
      loop_fast strategy (lexer_lexbuf_to_supplier lexer lexbuf) (start s initial)
    else
      let rec empty = {
        state = s;
        semv = error_value;
        startp = initial;
        endp = initial;
        next = empty;
      } in
      let rec fast_entry_run token startp endp terminal stack current : semantic_value =
        let base = Array.unsafe_get row_base current in
        if base < 0 then
          let d = lnot base in
          if d land 1 = 0 then
            let current =
              Array.unsafe_get ga (Array.unsafe_get gd stack.state + (d lsr 1))
            in
            fast_entry_run token startp endp terminal stack current
          else
            fast_entry_reduce token startp endp terminal stack current (d lsr 1)
        else
          let terminal =
            if terminal >= 0 then terminal else token2terminal token
          in
          let action =
            if use_flat_action then
              Array.unsafe_get flat_action_tbl (base + terminal)
            else if PackedIntArray.get1 error_s (base + terminal) = 1 then
              Array.unsafe_get aa (Array.unsafe_get ad current + terminal)
            else
              0
          in
          if action <> 0 then
            let opcode = action land 0b11
            and param = action lsr 2 in
            if opcode >= 0b10 then
              let stack = {
                state = current;
                semv = token2value token;
                startp;
                endp;
                next = stack;
              } in
              if opcode = 0b10 then
                fast_entry_discard stack param
              else
                fast_entry_run token startp endp terminal stack param
            else if opcode = 0b01 then
              fast_entry_reduce token startp endp terminal stack current param
            else
              let current =
                Array.unsafe_get ga (Array.unsafe_get gd stack.state + (param - 1))
              in
              fast_entry_run token startp endp terminal stack current
          else
            let startp, endp =
              if needs_positions then startp, endp
              else lexbuf.Lexing.lex_start_p, lexbuf.Lexing.lex_curr_p
            in
            entry_recover
              (HandlingError { error = true; triple = (token, startp, endp); stack; current })
      and fast_entry_reduce token startp endp terminal stack current prod : semantic_value =
        if prod < start_productions then
          stack.semv
        else
          let stack =
            if Array.unsafe_get is_id prod then stack
            else (Array.unsafe_get stack_action_by_prod prod) stack current
          in
          let current =
            Array.unsafe_get ga
              (Array.unsafe_get gd stack.state + Array.unsafe_get lhs prod)
          in
          fast_entry_run token startp endp terminal stack current
      and fast_entry_discard stack current : semantic_value =
        let token = lexer lexbuf in
        let startp, endp =
          if needs_positions then lexbuf.Lexing.lex_start_p, lexbuf.Lexing.lex_curr_p
          else initial, initial
        in
        fast_entry_run token startp endp (-1) stack current
      and entry_recover (checkpoint : semantic_value checkpoint) : semantic_value =
        match checkpoint with
        | InputNeeded env ->
            fast_entry_discard env.stack env.current
        | Shifting (_, env, please_discard) ->
            if please_discard then
              fast_entry_discard env.stack env.current
            else
              entry_recover (run env false)
        | AboutToReduce (env, prod) ->
            entry_recover (reduce env prod)
        | HandlingError env ->
            entry_recover (error strategy env)
        | Accepted v ->
            v
        | Rejected ->
            raise Error
      in
      fast_entry_discard empty s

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

  (* When [not log], [loop_handle_undo] runs on a zero-checkpoint fast path
     that only records the state of the most recent [InputNeeded] checkpoint
     and materializes it if an error is encountered. *)

  let rec fast_undo_run succeed fail read last_cp prev_triple last_stack last_current
      triple terminal stack current =
    let base = Array.unsafe_get row_base current in
    if base < 0 then
      let d = lnot base in
      if d land 1 = 0 then
        let current =
          Array.unsafe_get ga (Array.unsafe_get gd stack.state + (d lsr 1))
        in
        fast_undo_run succeed fail read last_cp prev_triple last_stack last_current
          triple terminal stack current
      else
        fast_undo_reduce succeed fail read last_cp prev_triple last_stack last_current
          triple terminal stack current (d lsr 1)
    else
      let terminal =
        if terminal >= 0 then terminal
        else
          let (token, _, _) = triple in
          token2terminal token
      in
      let action =
        if use_flat_action then
          Array.unsafe_get flat_action_tbl (base + terminal)
        else if PackedIntArray.get1 error_s (base + terminal) = 1 then
          Array.unsafe_get aa (Array.unsafe_get ad current + terminal)
        else
          0
      in
      if action <> 0 then
        let opcode = action land 0b11
        and param = action lsr 2 in
        if opcode >= 0b10 then
          let (token, startp, endp) = triple in
          let stack = {
            state = current;
            semv = token2value token;
            startp;
            endp;
            next = stack;
          } in
          if opcode = 0b10 then
            fast_undo_run succeed fail read Rejected triple stack param
              (read ()) (-1) stack param
          else
            fast_undo_run succeed fail read last_cp prev_triple last_stack last_current
              triple terminal stack param
        else if opcode = 0b01 then
          fast_undo_reduce succeed fail read last_cp prev_triple last_stack last_current
            triple terminal stack current param
        else
          let current =
            Array.unsafe_get ga (Array.unsafe_get gd stack.state + (param - 1))
          in
          fast_undo_run succeed fail read last_cp prev_triple last_stack last_current
            triple terminal stack current
      else
        let inputneeded =
          match last_cp with
          | Rejected ->
              InputNeeded {
                error = false;
                triple = prev_triple;
                stack = last_stack;
                current = last_current;
              }
          | _ ->
              last_cp
        in
        fail inputneeded (HandlingError { error = true; triple; stack; current })

  and fast_undo_reduce succeed fail read last_cp prev_triple last_stack last_current
      triple terminal stack current prod =
    if prod < start_productions then
      succeed (Obj.obj stack.semv)
    else
      let stack =
        if Array.unsafe_get is_id prod then stack
        else (Array.unsafe_get stack_action_by_prod prod) stack current
      in
      let current =
        Array.unsafe_get ga
          (Array.unsafe_get gd stack.state + Array.unsafe_get lhs prod)
      in
      fast_undo_run succeed fail read last_cp prev_triple last_stack last_current
        triple terminal stack current

  let rec loop_handle_undo_ succeed fail read inputneeded checkpoint =
    match checkpoint with
    | InputNeeded env ->
        if log then
          (* Update the last recorded [InputNeeded] checkpoint. *)
          loop_handle_undo_ succeed fail read checkpoint (discard env (read()))
        else
          fast_undo_run succeed fail read checkpoint env.triple env.stack env.current
            (read ()) (-1) env.stack env.current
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
