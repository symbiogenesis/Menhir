(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

(**Row displacement aims to compress a two-dimensional table where some values
   are considered insignificant. *)

(* This idea reportedly appears in Aho and Ullman's "Principles of Compiler
   Design" (1977). It is evaluated in Tarjan and Yao's "Storing a Sparse
   Table" (1979) and in Dencker, Dürre, and Heuft's "Optimization of Parser
   Tables for Portable Compilers" (1984). *)

(**A displacement is a nonnegative integer, which, once decoded in a certain
   way, represents a possibly negative offset into a data array. *)
type displacement =
  int

(**A compressed table is represented as a pair of a displacement array and a
   data array. The displacement array is an array of (encoded) offsets into
   the data array. *)
type 'a table =
  displacement array * 'a array

(**[compress insignificant dummy t] turns the two-dimensional table [t] into
   a compressed table. The parameter [insignificant] determines which data
   values are insignificant, and can thus be overwritten with other values.
   The parameter [dummy] is used to fill holes in the data array. The type
   ['a] must support OCaml's polymorphic equality and hash functions. *)
val compress :
  ('a -> bool) ->
  'a ->
  'a array array ->
  'a table

(**[compress_sparse ~cols dummy rows] accepts rows whose significant entries
   are listed in order of strictly increasing column index, with each column
   index between zero (included) and [cols] (excluded). *)
val compress_sparse : cols:int -> 'a -> (int * 'a) list array -> 'a table

(**[compress_sparse_int ~cols dummy rows] is a specialization of
   {!compress_sparse} to integer entries, avoiding polymorphic hashing and
   equality. *)
val compress_sparse_int : cols:int -> int -> (int * int) list array -> int table
