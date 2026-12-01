(******************************************************************************)
(*                                                                            *)
(*                                   Menhir                                   *)
(*                                                                            *)
(*  Copyright Inria and CNRS. All rights reserved. This file is distributed   *)
(*  under the terms of the GNU Lesser General Public License as published by  *)
(*  the Free Software Foundation, either version 3 of the License, or (at     *)
(*  your option) any later version, as described in the file LICENSE.         *)
(*                                                                            *)
(******************************************************************************)

From Coq Require Import List Syntax Derive.
From Coq.ssr Require Import ssreflect.
Import ListNotations.
Require Automaton.
Require Import Alphabet Validator_classes.

From Coq Require Import Bool PArith.BinPos FSets.FMapFacts.

Module Make(Import A:Automaton.T).

(** We instantiate some sets/map. **)
Module TerminalComparableM <: ComparableM.
  Definition t := terminal.
  Global Instance tComparable : Comparable t := _.
End TerminalComparableM.
Module TerminalOrderedType := OrderedType_from_ComparableM TerminalComparableM.
Module StateProdPosComparableM <: ComparableM.
  Definition t := (state*production*nat)%type.
  Global Instance tComparable : Comparable t := _.
End StateProdPosComparableM.
Module StateProdPosOrderedType :=
  OrderedType_from_ComparableM StateProdPosComparableM.

Module TerminalSet := FSetAVL.Make TerminalOrderedType.
Module StateProdPosMap := FMapAVL.Make StateProdPosOrderedType.

(** Nullable predicate for symbols and list of symbols. **)
Definition nullable_symb (symbol:symbol) :=
  match symbol with
  | NT nt => nullable_nterm nt
  | _ => false
  end.

Definition nullable_word (word:list symbol) :=
  forallb nullable_symb word.

(** First predicate for non terminal, symbols and list of symbols, given as FSets. **)
Definition first_nterm_set (nterm:nonterminal) :=
  fold_left (fun acc t => TerminalSet.add t acc)
    (first_nterm nterm) TerminalSet.empty.

Definition first_symb_set (symbol:symbol) :=
  match symbol with
  | NT nt => first_nterm_set nt
  | T t => TerminalSet.singleton t
  end.

Fixpoint first_word_set (word:list symbol) :=
  match word with
  | [] => TerminalSet.empty
  | t::q =>
    if nullable_symb t then
      TerminalSet.union (first_symb_set t) (first_word_set q)
    else
      first_symb_set t
  end.

(** Small helper for finding the part of an item that is after the dot. **)
Local Fixpoint drop_symbols (n : nat) (lst : list symbol) : list symbol :=
  match n, lst with
  | O, _ => lst
  | S _, [] => []
  | S x, _ :: q => drop_symbols x q
  end.

Local Lemma drop_symbols_S x lst :
  drop_symbols (S x) lst =
  match drop_symbols x lst with
  | [] => []
  | _ :: q => q
  end.
Proof.
  induction x as [|x IH] in lst |- *; destruct lst as [|h q].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - apply IH.
Qed.

Definition future_of_prod prod dot_pos : list symbol :=
  drop_symbols dot_pos (rev' (prod_rhs_rev prod)).

(** We build a fast map to store all the items of all the states. **)
Definition items_map (_:unit): StateProdPosMap.t TerminalSet.t :=
  fold_left (fun acc state =>
    fold_left (fun acc item =>
      let key := (state, prod_item item, dot_pos_item item) in
        let data := fold_left (fun acc t => TerminalSet.add t acc)
          (lookaheads_item item) TerminalSet.empty
        in
        match StateProdPosMap.find key acc with
        | Some x => StateProdPosMap.add key (TerminalSet.union data x) acc
        | None => StateProdPosMap.add key data acc
        end
    ) (items_of_state state) acc
  ) all_list (StateProdPosMap.empty TerminalSet.t).

(** We need to avoid computing items_map each time we need it. To that
  purpose, we declare a typeclass specifying that some map is equal to
  items_map. *)
Class IsItemsMap m := is_items_map : m = items_map ().

(** Accessor. **)
Definition find_items_map items_map state prod dot_pos : TerminalSet.t :=
  match StateProdPosMap.find (state, prod, dot_pos) items_map with
  | None => TerminalSet.empty
  | Some x => x
  end.

Definition state_has_future state prod (fut:list symbol) (lookahead:terminal) :=
  exists dot_pos:nat,
    fut = future_of_prod prod dot_pos /\
    TerminalSet.In lookahead (find_items_map (items_map ()) state prod dot_pos).

(** Iterator over items. **)
Definition forallb_items items_map (P:state -> production -> nat -> TerminalSet.t -> bool): bool:=
  StateProdPosMap.fold (fun key set acc =>
    match key with (st, p, pos) => (acc && P st p pos set)%bool end
  ) items_map true.

(** Typeclass instances for synthetizing the validator. *)

Global Instance is_validator_subset S1 S2 :
  IsValidator (TerminalSet.Subset S1 S2) (TerminalSet.subset S1 S2).
Proof. intros ?. by apply TerminalSet.subset_2. Qed.

(* While the specification of the validator always quantify over
   possible lookahead tokens individually, the validator usually
   handles lookahead sets directly instead, for better performances.

   For instance, the validator for [state_has_future], which speaks
   about one single lookahead token is a subset operation:
*)
Lemma is_validator_state_has_future_subset st prod pos lookahead lset im fut :
  TerminalSet.In lookahead lset ->
  fut = future_of_prod prod pos ->
  IsItemsMap im ->
  IsValidator (state_has_future st prod fut lookahead)
              (TerminalSet.subset lset (find_items_map im st prod pos)).
Proof.
  intros ? -> -> HSS%TerminalSet.subset_2. exists pos. split=>//. by apply HSS.
Qed.
(* We do not declare this lemma as an instance, and use [Hint Extern]
   instead, because the typeclass mechanism has trouble instantiating
   some evars if we do not explicitely call [eassumption]. *)
Global Hint Extern 2 (IsValidator (state_has_future _ _ _ _) _) =>
  eapply is_validator_state_has_future_subset; [eassumption|eassumption || reflexivity|]
: typeclass_instances.

(* As said previously, we manipulate lookahead terminal sets instead of
  lookahead individually. Hence, when we quantify over a lookahead set
  in the specification, we do not do anything in the executable
  validator.

  This instance is used for [non_terminal_closed]. *)
Global Instance is_validator_forall_lookahead_set lset P b:
  (forall lookahead, TerminalSet.In lookahead lset -> IsValidator (P lookahead) b) ->
  IsValidator (forall lookahead, TerminalSet.In lookahead lset -> P lookahead) b.
Proof. unfold IsValidator. firstorder. Qed.


(* Dually, we sometimes still need to explicitelly iterate over a
  lookahead set. This is what this lemma allows.
  Used only in [end_reduce]. *)
Lemma is_validator_iterate_lset P b lookahead lset :
  TerminalSet.In lookahead lset ->
  IsValidator P (b lookahead) ->
  IsValidator P (TerminalSet.fold (fun lookahead acc =>
    if acc then b lookahead else false) lset true).
Proof.
  intros Hlset%TerminalSet.elements_1 Hval Val. apply Hval.
  revert Val. rewrite TerminalSet.fold_1. generalize true at 1. clear -Hlset.
  induction Hlset as [? l <-%compare_eq|? l ? IH]=> /= b' Val.
  - destruct (b lookahead). by destruct b'. exfalso. by induction l; destruct b'.
  - eauto.
Qed.
Global Hint Extern 100 (IsValidator _ _) =>
  match goal with
  | H : TerminalSet.In ?lookahead ?lset |- _ =>
    eapply (is_validator_iterate_lset _ (fun lookahead => _) _ _ H); clear H
  end
: typeclass_instances.

(* We often quantify over all the items of all the states of the
   automaton. This lemma and the accompanying [Hint Resolve]
   declaration allow generating the corresponding executable
   validator.

   Note that it turns out that, in all the uses of this pattern, the
   first thing we do for each item is pattern-matching over the
   future. This lemma also embbed this pattern-matching, which makes
   it possible to get the hypothesis [fut' = future_of_prod prod (S pos)]
   in the non-nil branch.

   Moreover, note, again, that while the specification quantifies over
   lookahead terminals individually, the code provides lookahead sets
   instead. *)
Lemma is_validator_forall_items P1 b1 P2 b2 im :
  IsItemsMap im ->

  (forall st prod lookahead lset pos,
      TerminalSet.In lookahead lset ->
      [] = future_of_prod prod pos ->
      IsValidator (P1 st prod lookahead) (b1 st prod pos lset)) ->

  (forall st prod pos lookahead lset s fut',
      TerminalSet.In lookahead lset ->
      fut' = future_of_prod prod (S pos) ->
      IsValidator (P2 st prod lookahead s fut') (b2 st prod pos lset s fut')) ->

  IsValidator (forall st prod fut lookahead,
                  state_has_future st prod fut lookahead ->
                  match fut with
                  | [] => P1 st prod lookahead
                  | s :: fut' => P2 st prod lookahead s fut'
                  end)
              (forallb_items im (fun st prod pos lset =>
                 match future_of_prod prod pos with
                 | [] => b1 st prod pos lset
                 | s :: fut' => b2 st prod pos lset s fut'
                 end)).
Proof.
  intros Him Hval1 Hval2 Val st prod fut lookahead (pos & -> & Hlookahead).
  rewrite -Him in Hlookahead.
  rewrite /forallb_items StateProdPosMap.fold_1 in Val.
  assert (match future_of_prod prod pos with
          | [] => b1 st prod pos (find_items_map im st prod pos)
          | s :: fut' => b2 st prod pos (find_items_map im st prod pos) s fut'
          end = true).
  - unfold find_items_map in *.
    assert (Hfind := @StateProdPosMap.find_2 _ im (st, prod, pos)).
    destruct StateProdPosMap.find as [lset|]; [|by edestruct (TerminalSet.empty_1); eauto].
    specialize (Hfind _ eq_refl). apply StateProdPosMap.elements_1 in Hfind.
    revert Val. generalize true at 1.
    induction Hfind as [[? ?] l [?%compare_eq ?]|??? IH]=>?.
    + simpl in *; subst.
      match goal with |- _ -> ?X = true => destruct X end; [done|].
      rewrite Bool.andb_false_r. clear. induction l as [|[[[??]?]?] l IH]=>//.
    + apply IH.
  - destruct future_of_prod eqn:EQ. by eapply Hval1; eauto.
    eapply Hval2 with (pos := pos); eauto; [].
    unfold future_of_prod in *. rewrite drop_symbols_S EQ //.
Qed.
(* We need a hint to explicitly instantiate b1 and b2 with lambdas. *)
Global Hint Extern 0 (IsValidator
                 (forall st prod fut lookahead,
                     state_has_future st prod fut lookahead -> _)
                 _) =>
    eapply (is_validator_forall_items _ (fun st prod pos lset => _)
                                      _ (fun st prod pos lset s fut' => _))
  : typeclass_instances.

(* Used in [start_future] only. *)
Global Instance is_validator_forall_state_has_future im st prod :
  IsItemsMap im ->
  IsValidator
    (forall look, state_has_future st prod (rev' (prod_rhs_rev prod)) look)
    (let lookaheads := find_items_map im st prod 0 in
     forallb (fun t => TerminalSet.mem t lookaheads) all_list).
Proof.
  move=> -> /forallb_forall Val look.
  specialize (Val look (all_list_forall _)). exists 0. split=>//.
  by apply TerminalSet.mem_2.
Qed.

(** * Validation for completeness **)

(** The nullable predicate is a fixpoint : it is correct. **)
Definition nullable_stable :=
  forall p:production,
    if nullable_word (prod_rhs_rev p) then
      nullable_nterm (prod_lhs p) = true
    else True.

(** The first predicate is a fixpoint : it is correct. **)
Definition first_stable:=
  forall (p:production),
    TerminalSet.Subset (first_word_set (rev' (prod_rhs_rev p)))
                       (first_nterm_set (prod_lhs p)).

(** The initial state has all the S=>.u items, where S is the start non-terminal **)
Definition start_future :=
  forall (init:initstate) (p:production),
    prod_lhs p = start_nt init ->
  forall (t:terminal),
    state_has_future init p (rev' (prod_rhs_rev p)) t.

(** If a state contains an item of the form A->_.av[[b]], where a is a
    terminal, then reading an a does a [Shift_act], to a state containing
    an item of the form A->_.v[[b]]. **)
Definition terminal_shift :=
  forall (s1:state) prod fut lookahead,
    state_has_future s1 prod fut lookahead ->
    match fut with
    | T t::q =>
      match action_table s1 with
      | Lookahead_act awp =>
        match awp t with
        | Shift_act s2 _ =>
          state_has_future s2 prod q lookahead
        | _ => False
        end
      | _ => False
      end
    | _ => True
    end.

(** If a state contains an item of the form A->_.[[a]], then either we do a
    [Default_reduce_act] of the corresponding production, either a is a
    terminal (ie. there is a lookahead terminal), and reading a does a
    [Reduce_act] of the corresponding production. **)
Definition end_reduce :=
  forall (s:state) prod fut lookahead,
    state_has_future s prod fut lookahead ->
    match fut with
    | [] =>
      match action_table s with
      | Default_reduce_act p => p = prod
      | Lookahead_act awt =>
        match awt lookahead with
        | Reduce_act p => p = prod
        | _ => False
        end
      end
    | _ => True
    end.

Definition is_end_reduce items_map :=
  forallb_items items_map (fun s prod pos lset =>
    match future_of_prod prod pos with
    | [] =>
      match action_table s with
      | Default_reduce_act p => compare_eqb p prod
      | Lookahead_act awt =>
        TerminalSet.fold (fun lookahead acc =>
          match awt lookahead with
          | Reduce_act p => (acc && compare_eqb p prod)%bool
          | _ => false
          end) lset true
      end
    | _ => true
    end).

(** If a state contains an item of the form A->_.Bv[[b]], where B is a
    non terminal, then the goto table says we have to go to a state containing
    an item of the form A->_.v[[b]]. **)
Definition non_terminal_goto :=
  forall (s1:state) prod fut lookahead,
    state_has_future s1 prod fut lookahead ->
    match fut with
    | NT nt::q =>
      match goto_table s1 nt with
      | Some (exist _ s2 _) =>
        state_has_future s2 prod q lookahead
      | None => False
      end
    | _ => True
    end.

Definition start_goto :=
  forall (init:initstate),
    match goto_table init (start_nt init) with
    | None => True
    | Some _ => False
    end.

(** Closure property of item sets : if a state contains an item of the form
    A->_.Bv[[b]], then for each production B->u and each terminal a of
    first(vb), the state contains an item of the form B->_.u[[a]] **)
Definition non_terminal_closed :=
  forall s1 prod fut lookahead,
    state_has_future s1 prod fut lookahead ->
    match fut with
    | NT nt::q =>
      forall p, prod_lhs p = nt ->
        (if nullable_word q then
           state_has_future s1 p (future_of_prod p 0) lookahead
         else True) /\
        (forall lookahead2,
           TerminalSet.In lookahead2 (first_word_set q) ->
             state_has_future s1 p (future_of_prod p 0) lookahead2)
      | _ => True
    end.

(** The automaton is complete **)
Definition complete :=
  nullable_stable /\ first_stable /\ start_future /\ terminal_shift
  /\ end_reduce /\ non_terminal_goto /\ start_goto /\ non_terminal_closed.

Local Definition productions_with_lhs (nt : nonterminal) : list production :=
  filter (fun p => compare_eqb (prod_lhs p) nt) all_list.

Module NonterminalComparableM <: ComparableM.
  Definition t := nonterminal.
  Global Instance tComparable : Comparable t := _.
End NonterminalComparableM.
Module NonterminalOrderedType := OrderedType_from_ComparableM NonterminalComparableM.
Module ProductionMap := FMapAVL.Make NonterminalOrderedType.
Module ProductionMapFacts := FMapFacts.WFacts_fun NonterminalOrderedType ProductionMap.

Local Definition find_productions (index : ProductionMap.t (list production)) nt :=
  match ProductionMap.find nt index with
  | Some productions => productions
  | None => []
  end.

Local Definition index_production index p :=
  let nt := prod_lhs p in
  ProductionMap.add nt (p :: find_productions index nt) index.

(* Prepend in reverse production order, so each group preserves the
   original order. The unit argument defers allocation after extraction. *)
Local Definition production_index (_ : unit) :=
  fold_left index_production (rev_append all_list []) (ProductionMap.empty _).

Local Lemma find_index_production index p nt :
  find_productions (index_production index p) nt =
  if compare_eqb (prod_lhs p) nt then p :: find_productions index nt
  else find_productions index nt.
Proof.
  unfold index_production, find_productions at 1.
  destruct (compare_eqb (prod_lhs p) nt) eqn:H.
  - apply compare_eqb_iff in H. subst nt.
    now erewrite ProductionMapFacts.add_eq_o by apply NonterminalOrderedType.eq_refl.
  - assert (Hneq : ~ NonterminalOrderedType.eq (prod_lhs p) nt).
    { change (compare (prod_lhs p) nt <> Eq).
      unfold compare_eqb in H. by destruct (compare (prod_lhs p) nt). }
    now erewrite ProductionMapFacts.add_neq_o by exact Hneq.
Qed.

Local Lemma find_productions_fold ps index nt :
  find_productions (fold_left index_production ps index) nt =
  rev (filter (fun p => compare_eqb (prod_lhs p) nt) ps) ++
  find_productions index nt.
Proof.
  induction ps as [|p ps IH] in index |- *; cbn [fold_left filter].
  - reflexivity.
  - rewrite IH find_index_production.
    destruct (compare_eqb (prod_lhs p) nt); cbn [rev].
    + by rewrite -app_assoc.
    + reflexivity.
Qed.

Local Lemma production_filter_rev nt ps :
  filter (fun p => compare_eqb (prod_lhs p) nt) (rev ps) =
  rev (filter (fun p => compare_eqb (prod_lhs p) nt) ps).
Proof.
  induction ps as [|p ps IH]; cbn [rev filter].
  - reflexivity.
  - rewrite filter_app IH.
    cbn [filter].
    destruct (compare_eqb (prod_lhs p) nt); cbn [rev]; [reflexivity|by rewrite app_nil_r].
Qed.

Local Lemma find_productions_correct nt :
  find_productions (production_index tt) nt = productions_with_lhs nt.
Proof.
  unfold production_index, productions_with_lhs.
  rewrite find_productions_fold -rev_alt production_filter_rev rev_involutive.
  by rewrite /find_productions ProductionMapFacts.empty_o app_nil_r.
Qed.

(* Share facts about the future across the productions of this nonterminal. *)
Local Definition check_closed_nonterminal_item index im st nt fut lset :=
  let nullable := nullable_word fut in
  let first := first_word_set fut in
  forallb (fun p =>
    let expected := find_items_map im st p 0 in
    ((if nullable then TerminalSet.subset lset expected else true) &&
     TerminalSet.subset first expected)%bool)
    (find_productions index nt).

Local Lemma is_validator_closed_nonterminal_item index im st nt fut lookahead lset :
  (forall p, prod_lhs p = nt -> In p (find_productions index nt)) ->
  IsItemsMap im ->
  TerminalSet.In lookahead lset ->
  IsValidator
    (forall p, prod_lhs p = nt ->
       (if nullable_word fut then
          state_has_future st p (future_of_prod p 0) lookahead
        else True) /\
       (forall lookahead2,
          TerminalSet.In lookahead2 (first_word_set fut) ->
          state_has_future st p (future_of_prod p 0) lookahead2))
    (check_closed_nonterminal_item index im st nt fut lset).
Proof.
  intros Hgroup Him Hlookahead Hcheck p Hlhs.
  unfold check_closed_nonterminal_item in Hcheck.
  pose proof (Hgroup p Hlhs) as Hin.
  pose proof (proj1 (forallb_forall _ _) Hcheck p Hin) as Hp.
  apply andb_true_iff in Hp as [Hnullable Hfirst].
  split.
  - destruct (nullable_word fut); [|exact I].
    eapply is_validator_state_has_future_subset; [exact Hlookahead|reflexivity|exact Him|exact Hnullable].
  - intros lookahead2 Hfirstword.
    eapply is_validator_state_has_future_subset; [exact Hfirstword|reflexivity|exact Him|exact Hfirst].
Qed.

Local Definition check_non_terminal_closed im :=
  let index := production_index tt in
  forallb_items im (fun st prod pos lset =>
    match future_of_prod prod pos with
    | NT nt :: fut => check_closed_nonterminal_item index im st nt fut lset
    | _ => true
    end).

Local Lemma production_index_covers_every_production :
  forall nt p, prod_lhs p = nt -> In p (find_productions (production_index tt) nt).
Proof.
  intros nt p <-. rewrite find_productions_correct. apply filter_In; split.
  - apply all_list_forall.
  - by rewrite /compare_eqb compare_refl.
Qed.

Local Lemma is_validator_non_terminal_closed_with_index index im :
  (forall nt p, prod_lhs p = nt -> In p (find_productions index nt)) ->
  IsItemsMap im ->
  IsValidator non_terminal_closed
    (forallb_items im (fun st prod pos lset =>
      match future_of_prod prod pos with
      | NT nt :: fut => check_closed_nonterminal_item index im st nt fut lset
      | _ => true
      end)).
Proof.
  intros Hgroup Him.
  unfold non_terminal_closed.
  eapply is_validator_forall_items.
  - exact Him.
  - intros. apply is_validator_true.
  - intros st prod pos lookahead lset s fut Hlookahead Hfuture.
    destruct s as [t|nt].
    + apply is_validator_true.
    + apply is_validator_closed_nonterminal_item; auto.
Qed.

Local Lemma is_validator_non_terminal_closed im :
  IsItemsMap im -> IsValidator non_terminal_closed (check_non_terminal_closed im).
Proof.
  exact (is_validator_non_terminal_closed_with_index (production_index tt) im
    production_index_covers_every_production).
Qed.

Local Hint Resolve is_validator_non_terminal_closed : typeclass_instances.

Local Definition first_nterm_map (_ : unit) : ProductionMap.t TerminalSet.t :=
  fold_left (fun acc nt => ProductionMap.add nt (first_nterm_set nt) acc)
    all_list (ProductionMap.empty TerminalSet.t).

Local Definition find_first_nterm (fmap : ProductionMap.t TerminalSet.t) nt : TerminalSet.t :=
  match ProductionMap.find nt fmap with
  | Some s => s
  | None => TerminalSet.empty
  end.

Local Lemma first_nterm_map_find_in nts acc nt :
  (In nt nts \/ ProductionMap.find nt acc = Some (first_nterm_set nt)) ->
  ProductionMap.find nt
    (fold_left (fun m n => ProductionMap.add n (first_nterm_set n) m) nts acc) =
  Some (first_nterm_set nt).
Proof.
  induction nts as [|n nts IH] in acc |- *; intros [H|H]; try contradiction; simpl.
  - exact H.
  - apply IH. destruct (NonterminalOrderedType.eq_dec n nt) as [Heq|Hne].
    + right. rewrite ProductionMapFacts.add_eq_o //. apply compare_eq in Heq; subst; reflexivity.
    + destruct H as [<-|Hin]; [exfalso; apply Hne; apply NonterminalOrderedType.eq_refl|left; exact Hin].
  - apply IH. destruct (NonterminalOrderedType.eq_dec n nt) as [Heq|Hne].
    + right. rewrite ProductionMapFacts.add_eq_o //. apply compare_eq in Heq; subst; reflexivity.
    + right. rewrite ProductionMapFacts.add_neq_o // H //.
Qed.

Local Lemma find_first_nterm_correct nt :
  find_first_nterm (first_nterm_map tt) nt = first_nterm_set nt.
Proof.
  unfold find_first_nterm, first_nterm_map.
  rewrite first_nterm_map_find_in; [left; apply all_list_forall|reflexivity].
Qed.

Local Fixpoint first_word_set_fast (fmap : ProductionMap.t TerminalSet.t) (word : list symbol) :=
  match word with
  | [] => TerminalSet.empty
  | t :: q =>
    let s := match t with
             | NT nt => find_first_nterm fmap nt
             | T term => TerminalSet.singleton term
             end in
    if nullable_symb t then TerminalSet.union s (first_word_set_fast fmap q)
    else s
  end.

Local Lemma first_word_set_fast_correct word :
  first_word_set_fast (first_nterm_map tt) word = first_word_set word.
Proof.
  induction word as [|s q IH]; [reflexivity|].
  cbn [first_word_set_fast first_word_set].
  have Hs : match s with NT nt => find_first_nterm (first_nterm_map tt) nt | T t => TerminalSet.singleton t end = first_symb_set s.
  { destruct s as [t|nt]; [reflexivity|apply find_first_nterm_correct]. }
  rewrite Hs IH //.
Qed.

Local Definition check_closed_nonterminal_item_fast index fmap im st nt fut lset :=
  match fut with
  | [] =>
    forallb (fun p =>
      TerminalSet.subset lset (find_items_map im st p 0))
      (find_productions index nt)
  | T t :: _ =>
    forallb (fun p =>
      TerminalSet.mem t (find_items_map im st p 0))
      (find_productions index nt)
  | NT _ :: _ =>
    let nullable := nullable_word fut in
    let first := first_word_set_fast fmap fut in
    forallb (fun p =>
      let expected := find_items_map im st p 0 in
      ((if nullable then TerminalSet.subset lset expected else true) &&
       TerminalSet.subset first expected)%bool)
      (find_productions index nt)
  end.

Local Lemma forallb_items_find im P st prod pos lset :
  forallb_items im P = true ->
  StateProdPosMap.find (st, prod, pos) im = Some lset ->
  P st prod pos lset = true.
Proof.
  unfold forallb_items. rewrite StateProdPosMap.fold_1.
  intros Val Hfind.
  apply StateProdPosMap.find_2, StateProdPosMap.elements_1 in Hfind.
  revert Val. generalize true at 1.
  induction Hfind as [[? ?] l [?%compare_eq ?]|??? IH] => ? Val.
  - simpl in *; subst.
    match goal with |- ?X = true => destruct X eqn:HX end; [reflexivity|].
    rewrite Bool.andb_false_r in Val. clear -Val.
    induction l as [|[[[??]?]?] l IH]; [discriminate|exact (IH Val)].
  - exact (IH _ Val).
Qed.

Local Definition check_item im index fmap st prod pos lset : bool :=
  match future_of_prod prod pos with
  | [] =>
    match action_table st with
    | Default_reduce_act p => compare_eqb p prod
    | Lookahead_act awt =>
      TerminalSet.fold (fun lookahead acc =>
        if acc then
          match awt lookahead with
          | Reduce_act p => compare_eqb p prod
          | _ => false
          end
        else false) lset true
    end
  | T t :: _ =>
    match action_table st with
    | Lookahead_act awp =>
      match awp t with
      | Shift_act s2 _ => TerminalSet.subset lset (find_items_map im s2 prod (S pos))
      | _ => false
      end
    | _ => false
    end
  | NT nt :: fut =>
    (match goto_table st nt with
     | Some (exist _ s2 _) => TerminalSet.subset lset (find_items_map im s2 prod (S pos))
     | None => false
     end &&
     check_closed_nonterminal_item_fast index fmap im st nt fut lset)%bool
  end.

Local Definition check_nullable_stable (_ : unit) : bool :=
  forallb (fun p =>
    if nullable_word (prod_rhs_rev p) then nullable_nterm (prod_lhs p) else true)
    all_list.

Local Definition check_first_stable fmap : bool :=
  forallb (fun p =>
    TerminalSet.subset
      (first_word_set_fast fmap (rev' (prod_rhs_rev p)))
      (find_first_nterm fmap (prod_lhs p)))
    all_list.

Local Definition check_start_future im : bool :=
  forallb (fun (init : initstate) =>
    forallb (fun p =>
      if compare_eqb (prod_lhs p) (start_nt init) then
        let lookaheads := find_items_map im (Init init) p 0 in
        forallb (fun t => TerminalSet.mem t lookaheads) all_list
      else true) all_list) all_list.

Local Definition check_start_goto (_ : unit) : bool :=
  forallb (fun (init : initstate) =>
    match goto_table init (start_nt init) with
    | None => true
    | Some _ => false
    end) all_list.

Definition is_complete_0 (im : StateProdPosMap.t TerminalSet.t) : bool :=
  let fmap := first_nterm_map tt in
  let index := production_index tt in
  (check_nullable_stable tt &&
   check_first_stable fmap &&
   check_start_future im &&
   check_start_goto tt &&
   forallb_items im (check_item im index fmap))%bool.

Lemma complete_0_is_validator :
  forall im, IsItemsMap im -> IsValidator complete (is_complete_0 im).
Proof.
  intros im Him Hcomp.
  unfold is_complete_0 in Hcomp.
  move: Hcomp => /andb_prop [/andb_prop [/andb_prop [/andb_prop [Hnull Hfirst] Hstartf] Hstartg] Hitems].
  have H_null : nullable_stable.
  { unfold nullable_stable, check_nullable_stable in *.
    move: Hnull => /forallb_forall Hforall p.
    specialize (Hforall p (all_list_forall _)).
    by destruct (nullable_word (prod_rhs_rev p)). }
  have H_first : first_stable.
  { unfold first_stable, check_first_stable in *.
    move: Hfirst => /forallb_forall Hforall p.
    specialize (Hforall p (all_list_forall _)).
    rewrite first_word_set_fast_correct find_first_nterm_correct in Hforall.
    by apply TerminalSet.subset_2. }
  have H_startf : start_future.
  { unfold start_future, check_start_future in *.
    move: Hstartf => /forallb_forall Hfor1 init p Hlhs t.
    specialize (Hfor1 init (all_list_forall _)).
    move: Hfor1 => /forallb_forall Hfor2.
    specialize (Hfor2 p (all_list_forall _)).
    rewrite Hlhs /compare_eqb compare_refl in Hfor2.
    move: Hfor2 => /forallb_forall Hfor3.
    specialize (Hfor3 t (all_list_forall _)).
    exists 0. split; [reflexivity|]. rewrite -Him. by apply TerminalSet.mem_2. }
  have H_startg : start_goto.
  { unfold start_goto, check_start_goto in *.
    move: Hstartg => /forallb_forall Hforall init.
    specialize (Hforall init (all_list_forall _)).
    by destruct (goto_table init (start_nt init)). }
  have Hfind_item :
    forall st prod pos lookahead,
      TerminalSet.In lookahead (find_items_map im st prod pos) ->
      exists lset,
        StateProdPosMap.find (st, prod, pos) im = Some lset /\
        TerminalSet.In lookahead lset /\
        check_item im (production_index tt) (first_nterm_map tt) st prod pos lset = true.
  { intros st prod pos lookahead Hlook.
    unfold find_items_map in Hlook.
    destruct (StateProdPosMap.find (st, prod, pos) im) as [lset|] eqn:Hfind;
      [|by edestruct TerminalSet.empty_1; eauto].
    exists lset. repeat split; [exact Hlook|].
    exact (forallb_items_find _ _ _ _ _ _ Hitems Hfind). }
  have H_shift : terminal_shift.
  { intros s1 prod fut lookahead (pos & -> & Hlook).
    rewrite -Him in Hlook.
    destruct (Hfind_item s1 prod pos lookahead Hlook) as (lset & _ & Hin & Hchk).
    unfold check_item in Hchk.
    destruct (future_of_prod prod pos) as [|[t|nt] fut'] eqn:EQ => //=.
    destruct (action_table s1) as [p|awp] => //=.
    destruct (awp t) as [s2 H2|p|] => //=.
    apply TerminalSet.subset_2 in Hchk.
    exists (S pos). split.
    - unfold future_of_prod in *. rewrite drop_symbols_S EQ //.
    - rewrite -Him. exact (Hchk _ Hin). }
  have H_reduce : end_reduce.
  { intros s prod fut lookahead (pos & -> & Hlook).
    rewrite -Him in Hlook.
    destruct (Hfind_item s prod pos lookahead Hlook) as (lset & _ & Hin & Hchk).
    unfold check_item in Hchk.
    destruct (future_of_prod prod pos) eqn:EQ => //=.
    destruct (action_table s) as [p|awt] => //=.
    - by apply compare_eqb_iff.
    - eapply (is_validator_iterate_lset _ (fun l => match awt l with Reduce_act p => compare_eqb p prod | _ => false end) _ _ Hin);
        [|exact Hchk].
      intros Hv. destruct (awt lookahead) as [s2 H2|p|] => //=. by apply compare_eqb_iff. }
  have H_goto : non_terminal_goto.
  { intros s1 prod fut lookahead (pos & -> & Hlook).
    rewrite -Him in Hlook.
    destruct (Hfind_item s1 prod pos lookahead Hlook) as (lset & _ & Hin & Hchk).
    unfold check_item in Hchk.
    destruct (future_of_prod prod pos) as [|[t|nt] fut'] eqn:EQ => //=.
    move: Hchk => /andb_prop [Hgoto_b _].
    destruct (goto_table s1 nt) as [[s2 H2]|] => //=.
    apply TerminalSet.subset_2 in Hgoto_b.
    exists (S pos). split.
    - unfold future_of_prod in *. rewrite drop_symbols_S EQ //.
    - rewrite -Him. exact (Hgoto_b _ Hin). }
  have H_closed : non_terminal_closed.
  { intros s1 prod fut lookahead (pos & -> & Hlook).
    rewrite -Him in Hlook.
    destruct (Hfind_item s1 prod pos lookahead Hlook) as (lset & _ & Hin & Hchk).
    unfold check_item in Hchk.
    destruct (future_of_prod prod pos) as [|[t|nt] fut'] eqn:EQ => //=.
    move: Hchk => /andb_prop [_ Hcl].
    unfold check_closed_nonterminal_item_fast in Hcl.
    intros p Hlhs.
    have Hpin : In p (find_productions (production_index tt) nt) by apply production_index_covers_every_production.
    destruct fut' as [|[t2|nt2] fut2].
    - cbn [check_closed_nonterminal_item_fast] in Hcl.
      move: Hcl => /forallb_forall Hforall. specialize (Hforall p Hpin).
      apply TerminalSet.subset_2 in Hforall. split.
      + exists 0. split; [reflexivity|]. rewrite -Him. exact (Hforall _ Hin).
      + intros look2 Hempty. exfalso. by eapply TerminalSet.empty_1; eauto.
    - cbn [check_closed_nonterminal_item_fast] in Hcl.
      move: Hcl => /forallb_forall Hforall. specialize (Hforall p Hpin).
      apply TerminalSet.mem_2 in Hforall. split; [exact I|].
      intros look2 Hsing. apply TerminalSet.singleton_1 in Hsing.
      apply compare_eq in Hsing. subst look2.
      exists 0. split; [reflexivity|]. rewrite -Him. exact Hforall.
    - cbn [check_closed_nonterminal_item_fast] in Hcl.
      rewrite first_word_set_fast_correct in Hcl.
      move: Hcl => /forallb_forall Hforall. specialize (Hforall p Hpin).
      move: Hforall => /andb_prop [Hnul Hfst].
      split.
      + destruct (nullable_word (NT nt2 :: fut2)) in Hnul |- *; [|exact I].
        apply TerminalSet.subset_2 in Hnul. exists 0. split; [reflexivity|]. rewrite -Him. exact (Hnul _ Hin).
      + intros look2 Hlook2.
        apply TerminalSet.subset_2 in Hfst. exists 0. split; [reflexivity|]. rewrite -Him. exact (Hfst _ Hlook2). }
  unfold complete. repeat split; assumption.
Qed.

Definition is_complete (_:unit) := is_complete_0 (items_map ()).
Lemma complete_is_validator : IsValidator complete (is_complete ()).
Proof. by apply complete_0_is_validator. Qed.

Definition lookahead_set (lookaheads : list terminal) : TerminalSet.t :=
  fold_left (fun acc t => TerminalSet.add t acc) lookaheads TerminalSet.empty.

Local Definition add_item acc st prod pos data :=
  let key := (st, prod, pos) in
  match StateProdPosMap.find key acc with
  | Some x => StateProdPosMap.add key (TerminalSet.union data x) acc
  | None => StateProdPosMap.add key data acc
  end.

(** Generated completeness proofs can share the terminal set for each lookahead list. *)
Definition expand_item (lookaheads : positive -> list terminal) (item : (production * nat * positive)%type) :=
  let '(prod, pos, id) := item in
  {| prod_item := prod; dot_pos_item := pos; lookaheads_item := lookaheads id |}.

(* A positive key identifies the sequence of bit branches ending at [xH]. *)
Inductive lookahead_cache :=
| CacheEmpty
| CacheNode (zero : lookahead_cache) (here : option TerminalSet.t) (one : lookahead_cache).

Fixpoint lookup_cache (id : positive) (cache : lookahead_cache) {struct cache} : option TerminalSet.t :=
  match cache with
  | CacheEmpty => None
  | CacheNode zero here one =>
    match id with
    | xO rest => lookup_cache rest zero
    | xH => here
    | xI rest => lookup_cache rest one
    end
  end.

Fixpoint insert_cache (id : positive) (data : TerminalSet.t) (cache : lookahead_cache) :=
  let '(zero, here, one) := match cache with
    | CacheEmpty => (CacheEmpty, None, CacheEmpty)
    | CacheNode zero here one => (zero, here, one)
    end in
  match id with
  | xO rest => CacheNode (insert_cache rest data zero) here one
  | xH => CacheNode zero (Some data) one
  | xI rest => CacheNode zero here (insert_cache rest data one)
  end.

Local Lemma lookup_insert_same id data cache :
  lookup_cache id (insert_cache id data cache) = Some data.
Proof. induction id in cache |- *; destruct cache; cbn; auto. Qed.

Local Lemma lookup_insert_other id key data cache :
  id <> key -> lookup_cache key (insert_cache id data cache) = lookup_cache key cache.
Proof.
  revert key cache.
  induction id as [id IH|id IH|]; intros [key|key|] [|zero here one] H;
    cbn; try reflexivity; try contradiction; apply IH; congruence.
Qed.

Local Definition cache_sets lookaheads ids cache :=
  fold_left (fun acc id => insert_cache id (lookahead_set (lookaheads id)) acc)
    ids cache.

Local Definition find_lookaheads lookaheads cache id :=
  match lookup_cache id cache with
  | Some data => data
  | None => lookahead_set (lookaheads id)
  end.

Local Definition cache_agrees lookaheads cache :=
  forall id data, lookup_cache id cache = Some data -> data = lookahead_set (lookaheads id).

Local Lemma cache_sets_agrees lookaheads ids cache :
  cache_agrees lookaheads cache -> cache_agrees lookaheads (cache_sets lookaheads ids cache).
Proof.
  intros Hvalid. induction ids as [|id ids IH] in cache, Hvalid |- *; [exact Hvalid|].
  cbn [cache_sets fold_left]. apply IH.
  intros key data Hfind.
  destruct (Pos.eq_dec id key) as [<-|Hne].
  - rewrite lookup_insert_same in Hfind. now injection Hfind.
  - rewrite (lookup_insert_other id key _ _ Hne) in Hfind. eapply Hvalid; eassumption.
Qed.

Local Definition add_indexed_item lookaheads cache state acc (item : (production * nat * positive)%type) :=
  let '(prod, pos, id) := item in
  add_item acc state prod pos (find_lookaheads lookaheads cache id).

Definition indexed_items_map lookaheads ids (items : state -> list (production * nat * positive)) :=
  let cache := cache_sets lookaheads ids (CacheEmpty) in
  fold_left (fun acc state =>
    fold_left (add_indexed_item lookaheads cache state) (items state) acc
  ) all_list (StateProdPosMap.empty TerminalSet.t).

Local Lemma indexed_fold_correct lookaheads cache state items :
  cache_agrees lookaheads cache ->
  forall acc,
    fold_left (add_indexed_item lookaheads cache state) items acc =
    fold_left (fun acc item =>
      add_item acc state (prod_item item) (dot_pos_item item)
        (lookahead_set (lookaheads_item item))
    ) (map (expand_item lookaheads) items) acc.
Proof.
  intros Hvalid. induction items as [|[[prod pos] id] items IH]; intro acc.
  - reflexivity.
  - cbn [map fold_left add_indexed_item expand_item prod_item dot_pos_item lookaheads_item].
    assert (Hset : find_lookaheads lookaheads cache id = lookahead_set (lookaheads id)).
    { unfold find_lookaheads.
      destruct (lookup_cache id cache) as [data|] eqn:Hfind;
        [eapply Hvalid; eassumption|reflexivity]. }
    rewrite Hset. apply IH.
Qed.

Lemma indexed_items_map_correct lookaheads ids items :
  (forall state, items_of_state state = map (expand_item lookaheads) (items state)) ->
  indexed_items_map lookaheads ids items = items_map ().
Proof.
  intros Hitems.
  unfold indexed_items_map, items_map.
  assert (Hcache : cache_agrees lookaheads (cache_sets lookaheads ids CacheEmpty)).
  { apply cache_sets_agrees. intros id data. discriminate. }
  generalize (StateProdPosMap.empty TerminalSet.t).
  induction (all_list : list state) as [|state states IH]; intro acc.
  - reflexivity.
  - cbn [fold_left]. rewrite (Hitems state). rewrite (indexed_fold_correct _ _ _ _ Hcache). apply IH.
Qed.

Definition indexed_is_complete lookaheads ids items (_ : unit) :=
  is_complete_0 (indexed_items_map lookaheads ids items).

Lemma indexed_is_complete_correct lookaheads ids items :
  (forall state, items_of_state state = map (expand_item lookaheads) (items state)) ->
  indexed_is_complete lookaheads ids items = is_complete.
Proof.
  intros Hitems. unfold indexed_is_complete, is_complete.
  rewrite (indexed_items_map_correct _ _ _ Hitems). reflexivity.
Qed.

End Make.
