(******************************************************************************)
(*                                                                            *)
(*                                    Menhir                                  *)
(*                                                                            *)
(*   Copyright Inria. All rights reserved. This file is distributed under     *)
(*   the terms of the GNU General Public License version 2, as described in   *)
(*   the file LICENSE.                                                        *)
(*                                                                            *)
(******************************************************************************)

(**This module re-exports the pure core from [MenhirMrk] together with
   Menhir's middle-end extensions and interpreters. *)

module MrkAPI = MenhirMrk.MrkAPI
module PureSyntax = MenhirMrk.PureSyntax
module AutomatonGraph = MenhirMrk.AutomatonGraph
module ConflictExplanation = MenhirMrk.ConflictExplanation
module DefaultReductionIntroduction = MenhirMrk.DefaultReductionIntroduction
module Derivation = MenhirMrk.Derivation
module Dump = MenhirMrk.Dump
module ExtraReductions = MenhirMrk.ExtraReductions
module LALR = MenhirMrk.LALR
module LoopDetection = MenhirMrk.LoopDetection
module LR0Construction = MenhirMrk.LR0Construction
module LR1Canonical = MenhirMrk.LR1Canonical
module LR1Construction = MenhirMrk.LR1Construction
module LR1Pager = MenhirMrk.LR1Pager
module LR1Partial = MenhirMrk.LR1Partial
module Origin = MenhirMrk.Origin
module Predecessors = MenhirMrk.Predecessors
module RandomSentenceGenerator = MenhirMrk.RandomSentenceGenerator
module ReductionSites = MenhirMrk.ReductionSites
module ReferenceGraph = MenhirMrk.ReferenceGraph
module Renumber = MenhirMrk.Renumber
module SevereConflictResolution = MenhirMrk.SevereConflictResolution
module SilentConflictResolution = MenhirMrk.SilentConflictResolution
module SLR = MenhirMrk.SLR
module StackStates = MenhirMrk.StackStates
module StackSymbols = MenhirMrk.StackSymbols
module TerminalStream = MenhirMrk.TerminalStream

module MiddleAPI = MiddleAPI
module PlainToPure = PlainToPure
module GrammarConstruction = GrammarConstruction
module Precedence = Precedence
module Conventions = Conventions
module StackShape = StackShape
module ReferenceInterpreter = ReferenceInterpreter
module ReferenceInterpreterGLR = ReferenceInterpreterGLR
module Interpret = Interpret
module InterpretGLR = InterpretGLR
module Messages = Messages
