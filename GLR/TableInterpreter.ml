(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU Library General Public License version 2, with a    *)
(*   special exception on linking, as described in the file LICENSE.          *)
(*                                                                            *)
(******************************************************************************)

open TableFormat

module[@inline] Make (T : TABLES) = struct

  type state = int
  type token = T.token
  type nonterminal = int
  type semv = Obj.t
  type production = int

  exception Error = T.Error

  module Semv = struct
    let token2value = T.token2value
    let merge = T.merge
  end

  module Production = struct

    let start = T.start
    let length = T.length
    let lhs = T.lhs

    (* This function must have three parameters. If it took just [prod] and
       returned a semantic action, then a call [action prod input path] in
       the functor [GLR.Make], where the arity of [action] is unknown, would
       apply the semantic action to its two arguments one at a time, and
       would allocate a closure in the process. *)

    let action prod input path =
      (* Indexing into the array [T.semantic_action] is off by [T.start],
         because the start productions do not have entries in this array. *)
      T.semantic_action.(prod - T.start) input path

    let actions = T.semantic_action

    let print _prod =
      "<cannot show production>"

  end (* Production *)

  module State = struct

    let n = T.n

    (* Decoding the default reduction table. A default reduction is encoded
       in the same way as a reduction in the unique action table. *)

    let[@inline] decode_DefRed c = c lsr 2
    let dr_NoDefRed = 0

    (* Decoding the unique action bitmap. A bit is set where the unique
       action table has a significant entry. *)

    let uab_Fail = 0

    (* Decoding the unique action table. *)

    let ua_ReduceOpcode = 0b01
    let ua_ShiftOpcode = 0b10
    let ua_Fork = 0b11
    let ua_Fail = 0b00

    (* Decoding the shift bitmap. A bit is set where the shift table has a
       significant entry. *)

    let sb_DoNotFail = 1

    (* Decoding the shift table. *)

    let s_Fail = 0
    let[@inline] decode_Shift c = c - 1

    let foreach_shift (s : state) input yield =
      (* First determine whether the state [s] has a default reduction. *)
      (* If there is one, then there are no transitions. *)
      if T.default_reduction s = dr_NoDefRed then
      (* There is no default reduction. Request the lookahead symbol. *)
      let t = Input.lookahead_terminal input T.token2terminal in
      (* Consult the shift bitmap. *)
      if T.shift_bitmap s t = sb_DoNotFail then
      (* The shift bitmap says "go". Consult the shift table. *)
      let c = T.shift s t in
      assert (c <> s_Fail);
      let s' = decode_Shift c in
      (* Yield this transition. *)
      yield s'

    let foreach_reduction (s : state) input yield =
      (* First determine whether the state [s] has a default reduction. *)
      let c = T.default_reduction s in
      if c <> dr_NoDefRed then yield (decode_DefRed c) else
      (* There is no default reduction. Request the lookahead symbol. *)
      let t = Input.lookahead_terminal input T.token2terminal in
      (* Consult the unique action bitmap and the unique action table. By
         construction of the tables, if there is no action at all, or if the
         unique action is a shift, then there is no reduction; and if the
         unique action is the reduction of a production, then this production
         is the only one that can be reduced. In these cases, which are by
         far the most common, the reductions table is not needed, and no
         list is allocated. *)
      if T.unique_action_bitmap s t <> uab_Fail then begin
        let action = T.unique_action s t in
        if action land 0b11 = ua_ReduceOpcode then
          yield (action lsr 2)
        else if action = ua_Fork then
          (* There are several actions. Consult the reductions table. *)
          List.iter yield (T.reductions s t)
      end
    (* Decoding the goto table. *)

    let encode_NoGoto = 0
    let decode_Goto c = c - 1

    let[@inline] goto state nt =
      let c = T.goto state nt in
      assert (c > encode_NoGoto);
      decode_Goto c

    let[@inline] goto_prod state prod =
      let c = T.goto_prod state prod in
      assert (c > encode_NoGoto);
      decode_Goto c


    let unique_action (s : state) input =
      (* First determine whether the state [s] has a default reduction. *)
      let c = T.default_reduction s in
      if c <> dr_NoDefRed then `Reduce (decode_DefRed c) else
      (* There is no default reduction. Request the lookahead symbol. *)
      let t = Input.lookahead_terminal input T.token2terminal in
      (* Consult the unique action bitmap. *)
      if T.unique_action_bitmap s t = uab_Fail then `Fail else
      (* Consult the unique action table.  *)
      let action = T.unique_action s t in
      assert (action <> ua_Fail);
      if action = ua_Fork then `Fork else
      let opcode = action land 0b11
      and param = action lsr 2 in
      assert (opcode = ua_ShiftOpcode || opcode = ua_ReduceOpcode);
      if opcode = ua_ShiftOpcode then `Shift param else `Reduce param

    (* The generated code provides this function, which combines the default
       reduction table, the unique action bitmap, and the unique action
       table, and returns codes that need not be decoded; see [TableFormat].
       We export it as is, so the engine reaches it in one indirect call. *)

    let unique_action_code =
      T.unique_action_code

  end (* State *)

end
