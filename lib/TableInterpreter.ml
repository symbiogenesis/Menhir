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

(* Top-level helpers with no free variables so the OCaml compiler can inline
   them inside [Make]. *)

let[@inline] lookup_action use_dense flat_action_tbl error_s ad aa current base terminal =
  if use_dense then
    Array.unsafe_get flat_action_tbl (base + terminal)
  else if PackedIntArray.get1 error_s (base + terminal) = 1 then
    Array.unsafe_get aa (Array.unsafe_get ad current + terminal)
  else
    0

let[@inline] token_semv tok_has_val token2value error_value terminal token =
  if Array.unsafe_get tok_has_val terminal then
    token2value token
  else
    error_value

let[@inline] goto_next gd ga lhs return_state prod =
  Array.unsafe_get ga (Array.unsafe_get gd return_state + Array.unsafe_get lhs prod)

let empty_pos_array : Lexing.position array = [||]

type flat_stack = {
  mutable states: int array;
  mutable semvs: Obj.t array;
  mutable startps: Lexing.position array;
  mutable endps: Lexing.position array;
  mutable cap: int;
}

type flat_stack_nopos = {
  mutable states_np: int array;
  mutable semvs_np: Obj.t array;
  mutable cap_np: int;
}

let[@inline never] grow_pos (fs : flat_stack) =
  let cap = fs.cap in
  let new_cap = cap * 2 in
  let new_states = Array.make new_cap 0 in
  Array.blit fs.states 0 new_states 0 cap;
  let new_semvs = Array.make new_cap (Obj.repr ()) in
  Array.blit fs.semvs 0 new_semvs 0 cap;
  let p0 = Array.unsafe_get fs.endps 0 in
  let new_startps = Array.make new_cap p0 in
  Array.blit fs.startps 0 new_startps 0 cap;
  let new_endps = Array.make new_cap p0 in
  Array.blit fs.endps 0 new_endps 0 cap;
  fs.states <- new_states;
  fs.semvs <- new_semvs;
  fs.startps <- new_startps;
  fs.endps <- new_endps;
  fs.cap <- new_cap

let[@inline never] grow_nopos (fs : flat_stack_nopos) =
  let cap = fs.cap_np in
  let new_cap = cap * 2 in
  let new_states = Array.make new_cap 0 in
  Array.blit fs.states_np 0 new_states 0 cap;
  let new_semvs = Array.make new_cap (Obj.repr ()) in
  Array.blit fs.semvs_np 0 new_semvs 0 cap;
  fs.states_np <- new_states;
  fs.semvs_np <- new_semvs;
  fs.cap_np <- new_cap

let rec materialize_pos_loop states semvs startps endps i sp acc =
  if i = sp then acc
  else
    let acc = EngineTypes.{
      state = Array.unsafe_get states i;
      semv = Array.unsafe_get semvs i;
      startp = Array.unsafe_get startps i;
      endp = Array.unsafe_get endps i;
      next = acc;
    } in
    materialize_pos_loop states semvs startps endps (i + 1) sp acc

let materialize_pos (fs : flat_stack) sp base =
  materialize_pos_loop fs.states fs.semvs fs.startps fs.endps 1 sp base

let rec materialize_nopos_loop states semvs initial i sp acc =
  if i = sp then acc
  else
    let acc = EngineTypes.{
      state = Array.unsafe_get states i;
      semv = Array.unsafe_get semvs i;
      startp = initial;
      endp = initial;
      next = acc;
    } in
    materialize_nopos_loop states semvs initial (i + 1) sp acc

let materialize_nopos (fs : flat_stack_nopos) initial sp base =
  materialize_nopos_loop fs.states_np fs.semvs_np initial 1 sp base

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
  let prod_len = unpack_array_map (fun x -> x) T.packed_length
  let width = T.terminal_count
  let tok_has_val =
    let k, s = T.packed_token_has_value in
    if k <> 1 then
      invalid_arg "MenhirLib.TableInterpreter.Make: token_has_value must have bit width 1";
    Array.init width (fun i -> PackedIntArray.get1 s i <> 0)
  let start_productions = T.start
  let stack_action = T.stack_action
  let flat_action = T.flat_action
  let needs_positions = T.needs_positions
  let token2terminal = T.token2terminal
  let token2value = T.token2value
  let error_terminal = T.error_terminal
  let error_value = ET.error_value

  let n_states = min (Array.length dr) (Array.length ad)
  let use_dense =
    (width = 0 || n_states <= 65536 / width)
    && n_states * width <= String.length error_s * 8
    && 0 <= error_terminal && error_terminal < width
  let flat_action_tbl =
    if use_dense then Array.make (n_states * width) 0 else [||]
  let row_base =
    let rb = Array.make n_states 0 in
    for s = 0 to n_states - 1 do
      let code = dr.(s) in
      if code <> 0 then
        rb.(s) <- lnot (code lsr 2)
      else begin
        let base = s * width in
        rb.(s) <- base;
        if use_dense then
          for t = 0 to width - 1 do
            if PackedIntArray.get1 error_s (base + t) = 1 then
              flat_action_tbl.(base + t) <- aa.(ad.(s) + t)
          done
      end
    done;
    rb

  (* The table lookups are written in line or via top-level [@inline] helpers
     with no free variables, because (without flambda) the OCaml compiler does
     not inline local functions that capture free variables. They read as
     follows:

     - [Array.unsafe_get row_base s] is negative ([lnot prod]) if state [s]
       has a default reduction of [prod], and non-negative ([s * width]) if it
       has no default reduction.

     - When [use_dense] is true, [Array.unsafe_get flat_action_tbl (base + t)]
       is [T.action s t] if [T.error s t] is 1, and [0] if it is 0.
       When [use_dense] is false, [PackedIntArray.get1 error_s (base + t)]
       and [Array.unsafe_get aa (Array.unsafe_get ad s + t)] are used instead.
       In both cases, non-zero entries carry an opcode in their two least
       significant bits: 0b10 (shift/discard), 0b11 (shift/nodiscard), or
       0b01 (reduce), with the remaining bits holding the state or production.

     - [Array.unsafe_get ga (Array.unsafe_get gd s + Array.unsafe_get lhs prod)]
       is [ET.goto_prod s prod], the target of the transition out of [s]
       labeled with the left-hand side of [prod].

     - [stack_action.(prod - start_productions) env.stack env.current] is
       [ET.semantic_action prod env]; [flat_action.(prod - start_productions)]
       is its flat-array stack counterpart.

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
    let base = Array.unsafe_get row_base s in
    if base < 0 then
      announce_reduce env (lnot base)
    (* This is [check_for_error_token]. *)
    else if env.error then begin
      if log then
        Log.resuming_error_handling();
      HandlingError env
    end
    else
      let (token, _, _) = env.triple in
      let terminal = token2terminal token in
      let action = lookup_action use_dense flat_action_tbl error_s ad aa s base terminal in
      if action <> 0 then
        let opcode = action land 0b11
        and param = action lsr 2 in
        if opcode >= 0b10 then
          (* 0b10 : shift/discard *)
          (* 0b11 : shift/nodiscard *)
          let semv = token_semv tok_has_val token2value error_value terminal token in
          shift env (opcode = 0b10) terminal semv param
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
    let current = goto_next gd ga lhs stack.state prod in
    let env = { env with stack; current } in
    (* This is [run env false]. *)
    if log then
      Log.state current;
    check_for_default_reduction env

  let error (strategy : strategy) (env : 'a env) : 'a checkpoint =
    assert env.error;
    let s = env.current in
    let base = Array.unsafe_get row_base s in
    let action =
      if base < 0 then 0
      else lookup_action use_dense flat_action_tbl error_s ad aa s base error_terminal
    in
    if action <> 0 then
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

  (* The flat-array stack fast path. *)

  (* When [not log], [loop], [loop_handle], and [entry] execute on a per-parse
     mutable flat-array stack anchored on [base_stack], avoiding stack-cell
     and checkpoint allocations on every shift and reduce. Frames [1 .. sp - 1]
     live in the flat arrays; slot [0] holds [base_stack.endp] (for
     [$endpos($0)]) and [base_stack.semv] (for accepting at [sp = 1]). On a
     syntax error, or on a reduction whose RHS reaches below [sp - 1] into
     [base_stack], the flat frames are materialized onto [base_stack]. *)

  let rec fast_flat_run :
    'a . supplier -> flat_stack -> (state, semantic_value) stack ->
         int -> state -> token * position * position -> int -> 'a checkpoint
  = fun read fs base_stack sp current triple terminal ->
      let base = Array.unsafe_get row_base current in
      if base < 0 then
        fast_flat_reduce read fs base_stack sp current triple terminal (lnot base)
      else
        let terminal =
          if terminal >= 0 then terminal
          else
            let (token, _, _) = triple in
            token2terminal token
        in
        let action = lookup_action use_dense flat_action_tbl error_s ad aa current base terminal in
        if action <> 0 then
          let opcode = action land 0b11
          and param = action lsr 2 in
          if opcode = 0b01 then
            fast_flat_reduce read fs base_stack sp current triple terminal param
          else
            let (token, startp, endp) = triple in
            if sp = fs.cap then grow_pos fs;
            Array.unsafe_set fs.states sp current;
            Array.unsafe_set fs.semvs sp
              (token_semv tok_has_val token2value error_value terminal token);
            Array.unsafe_set fs.startps sp startp;
            Array.unsafe_set fs.endps sp endp;
            let sp = sp + 1 in
            if opcode = 0b10 then
              fast_flat_run read fs base_stack sp param (read ()) (-1)
            else
              fast_flat_run read fs base_stack sp param triple terminal
        else
          let stack = materialize_pos fs sp base_stack in
          HandlingError { error = true; triple; stack; current }

  and fast_flat_reduce :
    'a . supplier -> flat_stack -> (state, semantic_value) stack ->
         int -> state -> token * position * position -> int -> production -> 'a checkpoint
  = fun read fs base_stack sp current triple terminal prod ->
      if prod < start_productions then
        Accepted (Obj.obj (Array.unsafe_get fs.semvs (sp - 1)))
      else
        let len = Array.unsafe_get prod_len prod in
        if sp > len then
          let semv =
            Array.unsafe_get flat_action (prod - start_productions)
              fs.semvs fs.startps fs.endps sp
          in
          if len = 1 then begin
            Array.unsafe_set fs.semvs (sp - 1) semv;
            let current = goto_next gd ga lhs (Array.unsafe_get fs.states (sp - 1)) prod in
            fast_flat_run read fs base_stack sp current triple terminal
          end else if len > 1 then begin
            let top = sp - len in
            Array.unsafe_set fs.semvs top semv;
            Array.unsafe_set fs.endps top (Array.unsafe_get fs.endps (sp - 1));
            let current = goto_next gd ga lhs (Array.unsafe_get fs.states top) prod in
            fast_flat_run read fs base_stack (top + 1) current triple terminal
          end else begin
            if sp = fs.cap then grow_pos fs;
            Array.unsafe_set fs.states sp current;
            Array.unsafe_set fs.semvs sp semv;
            let p = Array.unsafe_get fs.endps (sp - 1) in
            Array.unsafe_set fs.startps sp p;
            Array.unsafe_set fs.endps sp p;
            let current = goto_next gd ga lhs current prod in
            fast_flat_run read fs base_stack (sp + 1) current triple terminal
          end
        else
          let stack = materialize_pos fs sp base_stack in
          let stack = Array.unsafe_get stack_action (prod - start_productions) stack current in
          let current = goto_next gd ga lhs stack.state prod in
          Array.unsafe_set fs.semvs 0 stack.semv;
          Array.unsafe_set fs.endps 0 stack.endp;
          fast_flat_run read fs stack 1 current triple terminal

  let fast_flat_discard read fs base_stack current =
    Array.unsafe_set fs.semvs 0 base_stack.semv;
    Array.unsafe_set fs.endps 0 base_stack.endp;
    fast_flat_run read fs base_stack 1 current (read ()) (-1)

  (* ------------------------------------------------------------------------ *)

  (* The loops. *)

  let rec loop_logged strategy read checkpoint =
    match checkpoint with
    | InputNeeded env ->
        loop_logged strategy read (discard env (read()))
    | Shifting (_, env, please_discard) ->
        loop_logged strategy read (run env please_discard)
    | AboutToReduce (env, prod) ->
        loop_logged strategy read (reduce env prod)
    | HandlingError env ->
        loop_logged strategy read (error strategy env)
    | Accepted v ->
        v
    | Rejected ->
        raise Error

  let loop : 'a . ?strategy:strategy -> supplier -> 'a checkpoint -> 'a =
    fun ?(strategy=`Legacy) read checkpoint ->
      if log then
        loop_logged strategy read checkpoint
      else
        let fs = {
          states = Array.make 16 0;
          semvs = Array.make 16 error_value;
          startps = Array.make 16 Lexing.dummy_pos;
          endps = Array.make 16 Lexing.dummy_pos;
          cap = 16;
        } in
        let rec go checkpoint =
          match checkpoint with
          | InputNeeded env ->
              go (fast_flat_discard read fs env.stack env.current)
          | Shifting (_, env, please_discard) ->
              if please_discard then
                go (fast_flat_discard read fs env.stack env.current)
              else if not env.error then begin
                Array.unsafe_set fs.semvs 0 env.stack.semv;
                Array.unsafe_set fs.endps 0 env.stack.endp;
                go (fast_flat_run read fs env.stack 1 env.current env.triple (-1))
              end else
                go (run env false)
          | AboutToReduce (env, prod) ->
              go (reduce env prod)
          | HandlingError env ->
              go (error strategy env)
          | Accepted v ->
              v
          | Rejected ->
              raise Error
        in
        go checkpoint

  let entry strategy (s : state) lexer lexbuf : semantic_value =
    let initial = lexbuf.Lexing.lex_curr_p in
    if log then
      loop_logged strategy (lexer_lexbuf_to_supplier lexer lexbuf) (start s initial)
    else
      let rec empty = {
        state = s;
        semv = error_value;
        startp = initial;
        endp = initial;
        next = empty;
      } in
      if not needs_positions then
        let fs = {
          states_np = Array.make 16 0;
          semvs_np = Array.make 16 error_value;
          cap_np = 16;
        } in
        let rec run_nopos base_stack sp current token terminal : semantic_value =
          let base = Array.unsafe_get row_base current in
          if base < 0 then
            reduce_nopos base_stack sp current token terminal (lnot base)
          else
            let terminal =
              if terminal >= 0 then terminal else token2terminal token
            in
            let action = lookup_action use_dense flat_action_tbl error_s ad aa current base terminal in
            if action <> 0 then
              let opcode = action land 0b11
              and param = action lsr 2 in
              if opcode = 0b01 then
                reduce_nopos base_stack sp current token terminal param
              else begin
                if sp = fs.cap_np then grow_nopos fs;
                Array.unsafe_set fs.states_np sp current;
                Array.unsafe_set fs.semvs_np sp
                  (token_semv tok_has_val token2value error_value terminal token);
                let sp = sp + 1 in
                if opcode = 0b10 then
                  run_nopos base_stack sp param (lexer lexbuf) (-1)
                else
                  run_nopos base_stack sp param token terminal
              end
            else
              let stack = materialize_nopos fs initial sp base_stack in
              entry_loop_nopos
                (HandlingError { error = true; triple = (token, initial, initial); stack; current })
        and reduce_nopos base_stack sp current token terminal prod : semantic_value =
          if prod < start_productions then
            Obj.obj (Array.unsafe_get fs.semvs_np (sp - 1))
          else
            let len = Array.unsafe_get prod_len prod in
            if sp > len then
              let semv =
                Array.unsafe_get flat_action (prod - start_productions)
                  fs.semvs_np empty_pos_array empty_pos_array sp
              in
              if len = 1 then begin
                Array.unsafe_set fs.semvs_np (sp - 1) semv;
                let current = goto_next gd ga lhs (Array.unsafe_get fs.states_np (sp - 1)) prod in
                run_nopos base_stack sp current token terminal
              end else if len > 1 then begin
                let top = sp - len in
                Array.unsafe_set fs.semvs_np top semv;
                let current = goto_next gd ga lhs (Array.unsafe_get fs.states_np top) prod in
                run_nopos base_stack (top + 1) current token terminal
              end else begin
                if sp = fs.cap_np then grow_nopos fs;
                Array.unsafe_set fs.states_np sp current;
                Array.unsafe_set fs.semvs_np sp semv;
                let current = goto_next gd ga lhs current prod in
                run_nopos base_stack (sp + 1) current token terminal
              end
            else
              let stack = materialize_nopos fs initial sp base_stack in
              let stack = Array.unsafe_get stack_action (prod - start_productions) stack current in
              let current = goto_next gd ga lhs stack.state prod in
              Array.unsafe_set fs.semvs_np 0 stack.semv;
              run_nopos stack 1 current token terminal
        and entry_loop_nopos checkpoint : semantic_value =
          match checkpoint with
          | InputNeeded env ->
              Array.unsafe_set fs.semvs_np 0 env.stack.semv;
              run_nopos env.stack 1 env.current (lexer lexbuf) (-1)
          | Shifting (_, env, please_discard) ->
              if please_discard then begin
                Array.unsafe_set fs.semvs_np 0 env.stack.semv;
                run_nopos env.stack 1 env.current (lexer lexbuf) (-1)
              end else if not env.error then begin
                let (token, _, _) = env.triple in
                Array.unsafe_set fs.semvs_np 0 env.stack.semv;
                run_nopos env.stack 1 env.current token (-1)
              end else
                entry_loop_nopos (run env false)
          | AboutToReduce (env, prod) ->
              entry_loop_nopos (reduce env prod)
          | HandlingError env ->
              entry_loop_nopos (error strategy env)
          | Accepted v ->
              v
          | Rejected ->
              raise Error
        in
        Array.unsafe_set fs.semvs_np 0 empty.semv;
        run_nopos empty 1 s (lexer lexbuf) (-1)
      else
        let fs = {
          states = Array.make 16 0;
          semvs = Array.make 16 error_value;
          startps = Array.make 16 initial;
          endps = Array.make 16 initial;
          cap = 16;
        } in
        let rec run_pos base_stack sp current token startp endp terminal : semantic_value =
          let base = Array.unsafe_get row_base current in
          if base < 0 then
            reduce_pos base_stack sp current token startp endp terminal (lnot base)
          else
            let terminal =
              if terminal >= 0 then terminal else token2terminal token
            in
            let action = lookup_action use_dense flat_action_tbl error_s ad aa current base terminal in
            if action <> 0 then
              let opcode = action land 0b11
              and param = action lsr 2 in
              if opcode = 0b01 then
                reduce_pos base_stack sp current token startp endp terminal param
              else begin
                if sp = fs.cap then grow_pos fs;
                Array.unsafe_set fs.states sp current;
                Array.unsafe_set fs.semvs sp
                  (token_semv tok_has_val token2value error_value terminal token);
                Array.unsafe_set fs.startps sp startp;
                Array.unsafe_set fs.endps sp endp;
                let sp = sp + 1 in
                if opcode = 0b10 then
                  discard_pos base_stack sp param
                else
                  run_pos base_stack sp param token startp endp terminal
              end
            else
              let stack = materialize_pos fs sp base_stack in
              entry_loop_pos
                (HandlingError { error = true; triple = (token, startp, endp); stack; current })
        and discard_pos base_stack sp current : semantic_value =
          let token = lexer lexbuf in
          let startp = lexbuf.Lexing.lex_start_p
          and endp = lexbuf.Lexing.lex_curr_p in
          run_pos base_stack sp current token startp endp (-1)
        and reduce_pos base_stack sp current token startp endp terminal prod : semantic_value =
          if prod < start_productions then
            Obj.obj (Array.unsafe_get fs.semvs (sp - 1))
          else
            let len = Array.unsafe_get prod_len prod in
            if sp > len then
              let semv =
                Array.unsafe_get flat_action (prod - start_productions)
                  fs.semvs fs.startps fs.endps sp
              in
              if len = 1 then begin
                Array.unsafe_set fs.semvs (sp - 1) semv;
                let current = goto_next gd ga lhs (Array.unsafe_get fs.states (sp - 1)) prod in
                run_pos base_stack sp current token startp endp terminal
              end else if len > 1 then begin
                let top = sp - len in
                Array.unsafe_set fs.semvs top semv;
                Array.unsafe_set fs.endps top (Array.unsafe_get fs.endps (sp - 1));
                let current = goto_next gd ga lhs (Array.unsafe_get fs.states top) prod in
                run_pos base_stack (top + 1) current token startp endp terminal
              end else begin
                if sp = fs.cap then grow_pos fs;
                Array.unsafe_set fs.states sp current;
                Array.unsafe_set fs.semvs sp semv;
                let p = Array.unsafe_get fs.endps (sp - 1) in
                Array.unsafe_set fs.startps sp p;
                Array.unsafe_set fs.endps sp p;
                let current = goto_next gd ga lhs current prod in
                run_pos base_stack (sp + 1) current token startp endp terminal
              end
            else
              let stack = materialize_pos fs sp base_stack in
              let stack = Array.unsafe_get stack_action (prod - start_productions) stack current in
              let current = goto_next gd ga lhs stack.state prod in
              Array.unsafe_set fs.semvs 0 stack.semv;
              Array.unsafe_set fs.endps 0 stack.endp;
              run_pos stack 1 current token startp endp terminal
        and entry_loop_pos checkpoint : semantic_value =
          match checkpoint with
          | InputNeeded env ->
              Array.unsafe_set fs.semvs 0 env.stack.semv;
              Array.unsafe_set fs.endps 0 env.stack.endp;
              discard_pos env.stack 1 env.current
          | Shifting (_, env, please_discard) ->
              if please_discard then begin
                Array.unsafe_set fs.semvs 0 env.stack.semv;
                Array.unsafe_set fs.endps 0 env.stack.endp;
                discard_pos env.stack 1 env.current
              end else if not env.error then begin
                let (token, startp, endp) = env.triple in
                Array.unsafe_set fs.semvs 0 env.stack.semv;
                Array.unsafe_set fs.endps 0 env.stack.endp;
                run_pos env.stack 1 env.current token startp endp (-1)
              end else
                entry_loop_pos (run env false)
          | AboutToReduce (env, prod) ->
              entry_loop_pos (reduce env prod)
          | HandlingError env ->
              entry_loop_pos (error strategy env)
          | Accepted v ->
              v
          | Rejected ->
              raise Error
        in
        Array.unsafe_set fs.semvs 0 empty.semv;
        discard_pos empty 1 s

  let rec loop_handle_logged succeed fail read checkpoint =
    match checkpoint with
    | InputNeeded env ->
        loop_handle_logged succeed fail read (discard env (read()))
    | Shifting (_, env, please_discard) ->
        loop_handle_logged succeed fail read (run env please_discard)
    | AboutToReduce (env, prod) ->
        loop_handle_logged succeed fail read (reduce env prod)
    | HandlingError _
    | Rejected ->
        fail checkpoint
    | Accepted v ->
        succeed v

  let loop_handle succeed fail read checkpoint =
    if log then
      loop_handle_logged succeed fail read checkpoint
    else
      let fs = {
        states = Array.make 16 0;
        semvs = Array.make 16 error_value;
        startps = Array.make 16 Lexing.dummy_pos;
        endps = Array.make 16 Lexing.dummy_pos;
        cap = 16;
      } in
      let rec go checkpoint =
        match checkpoint with
        | InputNeeded env ->
            go (fast_flat_discard read fs env.stack env.current)
        | Shifting (_, env, please_discard) ->
            if please_discard then
              go (fast_flat_discard read fs env.stack env.current)
            else if not env.error then begin
              Array.unsafe_set fs.semvs 0 env.stack.semv;
              Array.unsafe_set fs.endps 0 env.stack.endp;
              go (fast_flat_run read fs env.stack 1 env.current env.triple (-1))
            end else
              go (run env false)
        | AboutToReduce (env, prod) ->
            go (reduce env prod)
        | HandlingError _
        | Rejected ->
            fail checkpoint
        | Accepted v ->
            succeed v
      in
      go checkpoint

  (* When [not log], [loop_handle_undo] runs on a zero-checkpoint fast path
     that only records the state of the most recent [InputNeeded] checkpoint
     and materializes it if an error is encountered. *)

  let rec fast_undo_run succeed fail read last_cp prev_triple last_stack last_current
      triple terminal stack current =
    let base = Array.unsafe_get row_base current in
    if base < 0 then
      fast_undo_reduce succeed fail read last_cp prev_triple last_stack last_current
        triple terminal stack current (lnot base)
    else
      let terminal =
        if terminal >= 0 then terminal
        else
          let (token, _, _) = triple in
          token2terminal token
      in
      let action = lookup_action use_dense flat_action_tbl error_s ad aa current base terminal in
      if action <> 0 then
        let opcode = action land 0b11
        and param = action lsr 2 in
        if opcode = 0b01 then
          fast_undo_reduce succeed fail read last_cp prev_triple last_stack last_current
            triple terminal stack current param
        else
          let (token, startp, endp) = triple in
          let stack = {
            state = current;
            semv = token_semv tok_has_val token2value error_value terminal token;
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
      let stack = stack_action.(prod - start_productions) stack current in
      let current = goto_next gd ga lhs stack.state prod in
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
