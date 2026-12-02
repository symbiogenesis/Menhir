(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU Library General Public License version 2, with a    *)
(*   special exception on linking, as described in the file LICENSE.          *)
(*                                                                            *)
(******************************************************************************)

open Lexing

(* The positions of the tokens that have been consumed are stored in chunks.
   A chunk holds the positions of [chunk_tokens] consecutive tokens: the start
   and end positions of the token whose index in the chunk is [i] are stored
   at offsets [2 * i] and [2 * i + 1]. A spine, an array of chunks, gives
   access to the chunks. Thus, the position of an arbitrary token is found in
   constant time, and, in contrast with a pair of vectors that grow by
   doubling, positions are never copied when the input grows: only the spine,
   which is 128 times shorter than the input, is ever reallocated.

   A chunk occupies 256 words, which is the size of the largest block that
   OCaml allocates in the minor heap. Most of the time, therefore, the chunk
   that is being filled is still young, and writing a position into it is
   cheap.

   As an exception, so as to keep the cost of parsing a very short input low,
   the first chunk begins its life as a short array and is reallocated, with
   doubled length, until it reaches its full size. *)

let chunk_bits =
  7

let chunk_tokens =
  1 lsl chunk_bits

let chunk_mask =
  chunk_tokens - 1

let chunk_size =
  2 * chunk_tokens

let initial_chunk_size =
  8

(* The state of the one-place buffer that holds the lookahead token is
   described by the integer field [terminal], as follows. *)

(**No token has been read. The field [lookahead_token] is meaningless. *)
let empty =
  -2

(**A token has been read and is stored in the field [lookahead_token].
   Its integer code has not been computed yet. *)
let unknown =
  -1

(* A nonnegative value of the field [terminal] indicates that a token has been
   read and is stored in the field [lookahead_token] and that [terminal] is
   the integer code of this token. *)

type 'token input = {

  lexer: lexbuf -> 'token;
  (**The lexer. *)

  lexbuf: lexbuf;
  (**The lexing buffer. *)

  mutable lookahead_token: 'token;
  (**The first unconsumed token, if it has been obtained already from the
     lexer. This field should have type ['token option]. To avoid allocating
     an option, we rely on the field [terminal] to tell whether this field
     currently holds a token. This field must be read only if [terminal] is
     not [empty]. *)

  mutable terminal: int;
  (**The state of the lookahead buffer; see above. *)

  mutable count: int;
  (**The number of tokens that have been consumed. *)

  mutable chunk: position array;
  (**The chunk that receives the positions of the next token to be consumed,
     unless [count] is a multiple of [chunk_tokens], in which case this chunk
     does not exist yet. This chunk is also the last element of the spine. *)

  mutable spine: position array array;
  (**The chunks. The start position of the token whose index is [i], where
     [i < count], is found in the chunk [spine.(i lsr chunk_bits)], at offset
     [2 * (i land chunk_mask)]. Its end position immediately follows. The
     slots of the spine that lie beyond the last chunk contain an empty
     array. *)

  initp: position;
  (**The initial position. This position is obtained from the lexing buffer
     at the very beginning. *)

  record_positions: bool;
  (**Whether [consume] records token positions into [chunk]/[spine]. *)

}

let make_input lexer lexbuf record_positions =
  (* This dummy token is never read, because [terminal] is [empty]. *)
  let lookahead_token = Obj.magic ()
  and terminal = empty
  and count = 0
  and chunk = [||]
  and spine = [||]
  and initp = lexbuf.lex_curr_p in
  { lexer; lexbuf; lookahead_token; terminal; count; chunk; spine; initp;
    record_positions }

let create lexer lexbuf =
  make_input lexer lexbuf true

let create_nopos lexer lexbuf =
  make_input lexer lexbuf false

(* [new_chunk input c] allocates the chunk whose index is [c], installs it in
   the spine, and makes it the current chunk. The spine is reallocated if it
   is full. The slots of a chunk are initialized with the initial position;
   any position would do. *)

let[@inline never] new_chunk input c =
  let p = input.initp in
  if c = 0 then begin
    (* The first chunk and the spine are allocated here by array literals,
       not by [Array.make], which is a call to a C function: this makes a
       measurable difference when the input is just a few tokens long. The
       length of this chunk is [initial_chunk_size]. *)
    let chunk = [| p; p; p; p; p; p; p; p |] in
    assert (Array.length chunk = initial_chunk_size);
    input.spine <- [| chunk; [||]; [||]; [||] |];
    input.chunk <- chunk;
    chunk
  end
  else begin
    let chunk = Array.make chunk_size p in
    let spine = input.spine in
    let n = Array.length spine in
    let spine =
      if c < n then spine
      else begin
        let spine' = Array.make (2 * n) [||] in
        Array.blit spine 0 spine' 0 n;
        input.spine <- spine';
        spine'
      end
    in
    spine.(c) <- chunk;
    input.chunk <- chunk;
    chunk
  end

(* [grow_first_chunk input] doubles the length of the first chunk. This
   chunk is full, and has not reached its full size yet. *)

let[@inline never] grow_first_chunk input =
  let chunk = input.chunk in
  let n = Array.length chunk in
  assert (input.spine.(0) == chunk && n < chunk_size);
  let chunk' = Array.make (2 * n) input.initp in
  Array.blit chunk 0 chunk' 0 n;
  input.spine.(0) <- chunk';
  input.chunk <- chunk';
  chunk'

let[@inline] consume input =
  (* It would be surprising if the parser would consume a token without
     having examined it first. (An LR parser will never do this.) So, we
     consider this situation an error. *)
  assert (input.terminal <> empty);
  (* Store the positions of the current lookahead symbol (which we are about
     to consume) in the current chunk, if position recording is enabled. *)
  let count = input.count in
  if input.record_positions then begin
    let i = 2 * (count land chunk_mask) in
    let chunk =
      if i = 0 then new_chunk input (count lsr chunk_bits)
      else
        let chunk = input.chunk in
        (* Only the first chunk can be shorter than [chunk_size]. *)
        if i < Array.length chunk then chunk else grow_first_chunk input
    in
    let lexbuf = input.lexbuf in
    chunk.(i) <- lexbuf.lex_start_p;
    chunk.(i + 1) <- lexbuf.lex_curr_p
  end;
  input.count <- count + 1;
  (* Record the fact that we have not yet read the next token. *)
  input.terminal <- empty

let[@inline] lookahead input =
  if input.terminal <> empty then
    input.lookahead_token
  else begin
    let token = input.lexer input.lexbuf in
    input.lookahead_token <- token;
    input.terminal <- unknown;
    token
  end

let[@inline] lookahead_terminal input token2terminal =
  let t = input.terminal in
  if 0 <= t then
    t
  else begin
    let t = token2terminal (lookahead input) in
    assert (0 <= t);
    input.terminal <- t;
    t
  end

(* -------------------------------------------------------------------------- *)

(* A note on keeping track of positions. *)

(* Every node in the GSS carries a date, that is, an offset into the input,
   measured in number of tokens. A date represents a position *between* two
   tokens. *)

(* It would make sense to give the user access to dates, perhaps via new
   keywords that could be used in the semantic actions. *)

(* For the moment, for historical reasons, the user does not have access to
   dates. Instead the user has access to Menhir's traditional position
   keywords, such as [$startpos], [$endpos], [$startpos(x)], etc. *)

(* There is an unfortunate mismatch between the concept of position and the
   concept of date. Indeed, because all positions are originally produced by
   the lexer, every position must be the start position or the end position of
   some token. Thus, in between two tokens, we have *two* possible positions:
   the end position of the first token, and the start position of the second
   token. This creates a problem in the translation of a date to a position:
   which of the two positions should be used? A somewhat sensible approach,
   which we adopt, is to use the end position of the first token if the date
   is supposed to represent an end date, and to the use the start position of
   the second token if the date is supposed to represent a start date. *)

(* This approach still has a potentially surprising property. The empty date
   interval [\[i, i)] is translated to an interval [\[pos1, pos2)] where the
   position [pos2] possibly lies leftwards of the position [pos1]. To avoid
   this problem, perhaps a good rule of thumb is to avoid using the keywords
   [$startpos] and [$endpos] inside an epsilon production, and to avoid using
   the keywords [$startpos(x)] and [$endpos(x)] when the symbol denoted by [x]
   is nullable. Another idea is to just be aware of this problem and exchange
   the positions [pos1] and [pos2] in this case. *)

(* In this module, the chunks record the start position and end position of
   the input symbols that have been consumed. They serve as a basis in the
   translation of dates to positions. *)

type date =
  int

(* [get input i offset] reads the start position ([offset = 0]) or the end
   position ([offset = 1]) of the token whose index is [i].

   The two array accesses are unchecked. They are safe provided [0 <= i] and
   [i < input.count] hold, because [consume] has then written the two
   positions of the token [i] through bounds-checked accesses, at the very
   same indices, before incrementing [count]; and because, since then, the
   spine and the first chunk can only have been replaced with longer copies
   of themselves. The functions [end_position] and [start_position] check
   that [i] lies in this range before they call [get]. *)

let[@inline] get input i offset =
  let chunk = Array.unsafe_get input.spine (i lsr chunk_bits) in
  Array.unsafe_get chunk (2 * (i land chunk_mask) + offset)

let[@inline] end_position input date =
  assert input.record_positions;
  assert (0 <= date && date <= input.count);
  if 0 < date then
    get input (date - 1) 1
  else
    (* This case is problematic, but should arise only if we are asked about
       the end position of an epsilon production or of a nullable symbol. *)
    (* In this case, instead of the end position of the token at date [-1],
       which does not exist, we return the initial position of the input
       stream. *)
    input.initp

let[@inline] start_position input date =
  assert input.record_positions;
  assert (0 <= date && date <= input.count);
  if date < input.count then
    get input date 0
  else
    (* This case is problematic, but should arise only if we are asked about
       the start position of an epsilon production or of a nullable symbol. *)
    (* In this case, instead of the start position of the token at [date],
       which does not exist, we return the end position of the previous
       token. *)
    end_position input date
