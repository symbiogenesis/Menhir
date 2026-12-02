(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU Library General Public License version 2, with a    *)
(*   special exception on linking, as described in the file LICENSE.          *)
(*                                                                            *)
(******************************************************************************)

(**This signature defines the format of the parse tables.
   It is used as an argument to [TableInterpreter.Make]. *)
module type TABLES = sig

  (**The type of tokens. *)
  type token

  (**[terminal_count] is the number of terminal symbols, without [#]. *)
  val terminal_count: int

  (**[token2terminal] maps a token to a terminal symbol, represented
     by its internal integer code. *)
  val token2terminal: token -> int

  (**[error_terminal] is the integer code of the special token [error]. *)
  val error_terminal: int

  (**[token2value] maps a token to its semantic value. *)
  val token2value: token -> Obj.t

  (**Traditionally, an LR automaton is described by two tables, namely, an
     action table and a goto table. See, for instance, the Dragon book.

     The action table is a two-dimensional matrix that maps a state and a
     lookahead token to an action. An action is one of: shift to a certain
     state, reduce a certain production, accept, or fail.

     The goto table is a two-dimensional matrix that maps a state and a
     non-terminal symbol to either a state or undefined. By construction, this
     table is sparse: its undefined entries are never looked up. A compression
     technique is free to overlap them with other entries.

     In Menhir, things are slightly different. If a state has a default
     reduction on token [#], then that reduction must be performed without
     consulting the lookahead token. As a result, we must first determine
     whether that is the case, before we can obtain a lookahead token and use
     it as an index in the action table.

     Thus, Menhir's tables are as follows. *)

  (**The default reduction table, a one-dimensional table, maps a state to
     either ``no default reduction'' (encoded as: 0) or ``by default, reduce
     prod'' (encoded as: 1 + prod). The action table is looked up only when
     there is no default reduction. *)
  val default_reduction: int -> int

  (**Menhir follows Dencker, Dürre and Heuft, who point out that, although the
     action table is not sparse by nature (i.e., the error entries are
     significant), it can be made sparse by first factoring out a binary error
     matrix, then replacing the error entries in the action table with
     undefined entries. Thus: *)

  (**The error bitmap, a two-dimensional table, maps a state and a terminal
     symbol to either "fail" (encoded as: 0) or "do not fail" (encoded as: 1).
     The action table is looked up only in the latter case.

     The function [error] offers read access to the error bitmap.

     The error bitmap does not contain a column for the [#] pseudo-terminal.
     Thus, its width is [terminal_count]. *)
  val error: int -> int -> int

  (**The action table, a two-dimensional table, maps a state and a terminal
     to one of ``shift to state s and discard the current token'' (encoded
     as: [s | 10]), ``shift to state s without discarding the current token''
     (encoded as: [es | 11]), or ``reduce prod'' (encoded as: [prod | 01]).

     Like the error bitmap, the action table does not contain a column for the
     [#] pseudo-terminal. *)
  val action: int -> int -> int

  (**A one-dimensional table, [lhs], maps a production to its left-hand side
     (a non-terminal symbol). *)
  val lhs: int -> int

  (**The goto table, a two-dimensional table, maps a state and a non-terminal
     symbol to either undefined (encoded as: 0) or a new state s (encoded as:
     1 + s).. *)
  val goto: int -> int -> int

  (**[start] is the number of start productions. A production [prod] is a
     start production if and only if [prod < start] holds. This is also the
     number of start symbols. A nonterminal symbol [nt] is a start symbol if
     and only if [nt < start] holds. *)
  val start: int

  (**The semantic action table, a one-dimensional table, maps productions to
     semantic actions. The calling convention for semantic actions is
     described in [EngineTypes]. This table contains ONLY NON-START
     PRODUCTIONS, so the indexing is off by [start]. Be careful. *)
  val semantic_action: ((int, Obj.t, token) EngineTypes.env ->
                        (int, Obj.t)        EngineTypes.stack) array

  (**The exception [Error] can be raised by semantic actions, caught by the
     engine, and raised again by the engine for the final user to observe. *)
  exception Error

  (**[trace] indicates whether a trace should be generated. Generating a trace
     requires two extra tables, which respectively map a terminal symbol and a
     production to a string. *)
  val trace: (string array * string array) option

end

(**This signature extends {!TABLES} with direct access to the packed
   representation of the tables that the LR engine consults at every step,
   and with a table of semantic actions whose calling convention suits the
   engine. It is used as an argument to [TableInterpreter.Make].

   Each of the values below is the packed integer array that underlies the
   accessor function of the same name in {!TABLES}. For instance,
   [default_reduction i] is the element found at index [i] in the packed
   array [packed_default_reduction], and [action i j] is found in
   [packed_action_data] at the index obtained by adding [j] to the decoded
   displacement found at index [i] in [packed_action_displacement]; see
   {!RowDisplacementDecode}. The bit width of each array is the one that
   [PackedIntArray.pack] has chosen, so it can be 1, 2, 4, 8, 16, or 32.

   Publishing the data, as opposed to just the accessor functions, allows
   the engine to read a table without calling a function that it does not
   statically know. *)
module type PACKED_TABLES = sig

  include TABLES

  (**The default reduction table. *)
  val packed_default_reduction: PackedIntArray.t

  (**The error bitmap. Its bit width is 1. Its rows have width
     [terminal_count] and are laid out one after another, so the bit that
     corresponds to state [s] and terminal [t] is found at index
     [terminal_count * s + t]. *)
  val packed_error: PackedIntArray.t

  (**The displacement table and the data table that together form the
     compressed action table. *)
  val packed_action_displacement: PackedIntArray.t
  val packed_action_data: PackedIntArray.t

  (**The table that maps a production to its left-hand side. *)
  val packed_lhs: PackedIntArray.t

  (**The displacement table and the data table that together form the
     compressed goto table. *)
  val packed_goto_displacement: PackedIntArray.t
  val packed_goto_data: PackedIntArray.t

  (**The semantic action table, again, under a different calling convention.
     A semantic action consults only two components of the environment that
     it receives, namely the stack and the current state. (It needs the
     current state only if it is the action of an epsilon production.) In
     this table, an action expects these two components as two separate
     arguments, so the engine can call it without allocating an environment.
     Thus, [semantic_action.(i) env] is [stack_action.(i) env.stack
     env.current]. The convention is otherwise as described in
     [EngineTypes]. Like [semantic_action], this table contains ONLY
     NON-START PRODUCTIONS, so the indexing is off by [start]. *)
  val stack_action: ((int, Obj.t) EngineTypes.stack ->
                     int ->
                     (int, Obj.t) EngineTypes.stack) array

  (**The semantic action table under a flat-array calling convention.
     An action receives [(semvs, startps, endps, sp)] where [sp >= 1] is the
     next free stack slot, RHS symbol [i] ([0 <= i < len]) resides at index
     [sp - len + i], and [$endpos($0)] resides at [endps.(sp - len - 1)]. It
     returns the new semantic value boxed as [Obj.t]. Like [semantic_action]
     and [stack_action], this table contains ONLY NON-START PRODUCTIONS, so
     the indexing is off by [start]. *)
  val flat_action: (Obj.t array ->
                    Lexing.position array ->
                    Lexing.position array ->
                    int ->
                    Obj.t) array

  (**The table that maps every production [0 .. n - 1] to the length of its
     right-hand side. *)
  val packed_length: PackedIntArray.t

  (**A 1-bit packed array of length [terminal_count], where entry [t] is [1]
     if and only if terminal [t] carries a semantic value. *)
  val packed_token_has_value: PackedIntArray.t

  (**[needs_positions] is [true] if and only if at least one non-start
     production's semantic action inspects source positions. *)
  val needs_positions: bool

end
