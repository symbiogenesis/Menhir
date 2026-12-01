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
Import ListNotations.
From Coq.ssr Require Import ssreflect.
Require Automaton.
Require Import Alphabet Validator_classes.

Module Make(Import A:Automaton.T).

(** The singleton predicate for states **)
Definition singleton_state_pred (state:state) :=
  (fun state' => match compare state state' with Eq => true |_ => false end).

(** [past_state_of_non_init_state], extended for all states. **)
Definition past_state_of_state (state:state) :=
  match state with
  | Init _ => []
  | Ninit nis => past_state_of_non_init_state nis
  end.

(** Concatenations of last and past **)
Definition head_symbs_of_state (state:state) :=
  match state with
  | Init _ => []
  | Ninit s =>
    last_symb_of_non_init_state s::past_symb_of_non_init_state s
  end.
Definition head_states_of_state (state:state) :=
  singleton_state_pred state::past_state_of_state state.

(** * Validation for correctness **)

(** Prefix predicate between two lists of symbols. **)
Inductive prefix: list symbol -> list symbol -> Prop :=
| prefix_nil: forall l, prefix [] l
| prefix_cons: forall l1 l2 x, prefix l1 l2 -> prefix (x::l1) (x::l2).

(** [prefix] is transitive **)
Lemma prefix_trans:
  forall (l1 l2 l3:list symbol), prefix l1 l2 -> prefix l2 l3 -> prefix l1 l3.
Proof.
  intros l1 l2 l3 H1 H2. revert l3 H2.
  induction H1; [now constructor|]. inversion 1. subst. constructor. eauto.
Qed.

Fixpoint is_prefix (l1 l2:list symbol) :=
  match l1, l2 with
  | [], _ => true
  | t1::q1, t2::q2 => (compare_eqb t1 t2 && is_prefix q1 q2)%bool
  | _::_, [] => false
  end.

Global Instance prefix_is_validator l1 l2 : IsValidator (prefix l1 l2) (is_prefix l1 l2).
Proof.
  revert l2. induction l1 as [|x1 l1 IH]=>l2 Hpref.
  - constructor.
  - destruct l2 as [|x2 l2]=>//.
    move: Hpref=> /andb_prop [/compare_eqb_iff -> /IH ?]. by constructor.
Qed.

(** If we shift, then the known top symbols of the destination state is
    a prefix of the known top symbols of the source state, with the new
    symbol added. **)
Definition shift_head_symbs :=
  forall s,
    match action_table s with
    | Lookahead_act awp => forall t,
        match awp t with
        | Shift_act s2 _ =>
          prefix (past_symb_of_non_init_state s2) (head_symbs_of_state s)
        | _ => True
        end
    | _ => True
    end.

(** When a goto happens, then the known top symbols of the destination state
    is a prefix of the known top symbols of the source state, with the new
    symbol added. **)
Definition goto_head_symbs :=
  forall s nt,
    match goto_table s nt with
    | Some (exist _ s2 _) =>
      prefix (past_symb_of_non_init_state s2) (head_symbs_of_state s)
    | None => True
    end.

(** We have to say the same kind of checks for the assumptions about the
    states stack. However, theses assumptions are predicates. So we define
    a notion of "prefix" over predicates lists, that means, basically, that
    an assumption entails another **)
Inductive prefix_pred: list (state->bool) -> list (state->bool) -> Prop :=
  | prefix_pred_nil: forall l, prefix_pred [] l
  | prefix_pred_cons: forall l1 l2 f1 f2,
     (forall x, implb (f2 x) (f1 x) = true) ->
     prefix_pred l1 l2 -> prefix_pred (f1::l1) (f2::l2).

(** [prefix_pred] is transitive **)
Lemma prefix_pred_trans:
  forall (l1 l2 l3:list (state->bool)),
  prefix_pred l1 l2 -> prefix_pred l2 l3 -> prefix_pred l1 l3.
Proof.
  intros l1 l2 l3 H1 H2. revert l3 H2.
  induction H1 as [|l1 l2 f1 f2 Hf2f1]; [now constructor|].
  intros l3. inversion 1 as [|??? f3 Hf3f2]. subst. constructor; [|now eauto].
  intros x. specialize (Hf3f2 x). specialize (Hf2f1 x).
  repeat destruct (_ x); auto.
Qed.

Fixpoint is_prefix_pred (l1 l2:list (state->bool)) :=
  match l1, l2 with
  | [], _ => true
  | f1::q1, f2::q2 =>
    (forallb (fun x => implb (f2 x) (f1 x)) all_list
      && is_prefix_pred q1 q2)%bool
  | _::_, [] => false
  end.

Global Instance prefix_pred_is_validator l1 l2 :
  IsValidator (prefix_pred l1 l2) (is_prefix_pred l1 l2).
Proof.
  revert l2. induction l1 as [|x1 l1 IH]=>l2 Hpref.
  - constructor.
  - destruct l2 as [|x2 l2]=>//.
    move: Hpref=> /andb_prop [/forallb_forall ? /IH ?].
    constructor; auto using all_list_forall.
Qed.

(** The first predicate in [head_states_of_state s] holds only at [s]. *)
Definition is_prefix_pred_from_state l s :=
  match l with
  | [] => true
  | p::tail => (p s && is_prefix_pred tail (past_state_of_state s))%bool
  end.

Global Instance prefix_pred_from_state_is_validator l s :
  IsValidator (prefix_pred l (head_states_of_state s))
              (is_prefix_pred_from_state l s) | 0.
Proof.
  destruct l as [|p l]=>/=.
  - intros _. constructor.
  - move=> /andb_prop [Hp Htail]. constructor.
    + intros x. unfold singleton_state_pred.
      destruct (compare s x) eqn:Heq=>//=.
      apply compare_eq in Heq. now subst x.
    + now apply (prefix_pred_is_validator _ _).
Qed.

(** The assumptions about state stack is conserved when we shift **)
Definition shift_past_state :=
  forall s,
    match action_table s with
    | Lookahead_act awp => forall t,
        match awp t with
        | Shift_act s2 _ =>
          prefix_pred (past_state_of_non_init_state s2)
                      (head_states_of_state s)
        | _ => True
        end
    | _ => True
    end.

(** The assumptions about state stack is conserved when we do a goto **)
Definition goto_past_state :=
  forall s nt,
    match goto_table s nt with
    | Some (exist _ s2 _) =>
      prefix_pred (past_state_of_non_init_state s2)
                  (head_states_of_state s)
    | None => True
    end.

(** What states are possible after having popped these symbols from the
    stack, given the annotation of the current state ? **)
Inductive state_valid_after_pop (s:state):
  list symbol -> list (state -> bool) -> Prop :=
  | state_valid_after_pop_nil1:
    forall p pl, p s = true -> state_valid_after_pop s [] (p::pl)
  | state_valid_after_pop_nil2:
    forall sl, state_valid_after_pop s sl []
  | state_valid_after_pop_cons:
    forall st sq p pl, state_valid_after_pop s sq pl ->
      state_valid_after_pop s (st::sq) (p::pl).

Fixpoint is_state_valid_after_pop (state:state) (to_pop:list symbol) annot :=
  match annot, to_pop with
  | [], _ => true
  | p::_, [] => p state
  | p::pl, s::sl => is_state_valid_after_pop state sl pl
  end.

Global Instance impl_is_state_valid_after_pop_is_validator state sl pl P b :
  IsValidator P b ->
  IsValidator (state_valid_after_pop state sl pl -> P)
              (if is_state_valid_after_pop state sl pl then b else true).
Proof.
  destruct (is_state_valid_after_pop _ sl pl) eqn:EQ.
  - intros ???. by eapply is_validator.
  - intros _ _ Hsvap. exfalso. induction Hsvap=>//; [simpl in EQ; congruence|].
    by destruct sl.
Qed.

(** A state is valid for reducing a production when :
      - The assumptions on the state are such that we will find the right hand
        side of the production on the stack.
      - We will be able to do a goto after having popped the right hand side.
**)
Definition valid_for_reduce (state:state) prod :=
    prefix (prod_rhs_rev prod) (head_symbs_of_state state) /\
    forall state_new,
    state_valid_after_pop state_new
      (prod_rhs_rev prod) (head_states_of_state state) ->
    match goto_table state_new (prod_lhs prod) with
    | None =>
      match state_new with
      | Init i => prod_lhs prod = start_nt i
      | Ninit _ => False
      end
    | _ => True
    end.

(** All the states that does a reduce are valid for reduction **)
Definition reduce_ok :=
  forall s,
    match action_table s with
    | Lookahead_act awp =>
      forall t, match awp t with
                | Reduce_act p => valid_for_reduce s p
                | _ => True
                end
    | Default_reduce_act p => valid_for_reduce s p
    end.

Local Derive is_valid_for_reduce
SuchThat (forall s p, IsValidator (valid_for_reduce s p) (is_valid_for_reduce s p))
As valid_for_reduce_is_validator.
Proof. subst is_valid_for_reduce. instantiate (1:=fun _ _ => _). intros; apply _. Qed.

(** Pre-filtered state sets for each predicate in [past_state_of_state s]
    so prefix checks and reduction goto checks scan only matching states. *)
Local Definition past_lists_of_state (s : state) : list (list state) :=
  map (fun f => filter f all_list) (past_state_of_state s).

Local Fixpoint is_prefix_pred_lists
  (l1 : list (state -> bool)) (l2 : list (list state)) : bool :=
  match l1, l2 with
  | [], _ => true
  | f1 :: q1, xs2 :: q2 =>
    (forallb f1 xs2 && is_prefix_pred_lists q1 q2)%bool
  | _ :: _, [] => false
  end.

Local Lemma is_prefix_pred_lists_correct l1 l2 :
  is_prefix_pred_lists l1 (map (fun f => filter f all_list) l2) = true ->
  prefix_pred l1 l2.
Proof.
  revert l2. induction l1 as [|f1 q1 IH]=> l2 Hpref /=.
  - constructor.
  - destruct l2 as [|f2 q2]=> //=.
    move: Hpref => /andb_prop [/forallb_forall H1 /IH H2].
    constructor; [|exact H2].
    intros x. destruct (f2 x) eqn:Hf2; [|reflexivity].
    apply H1. apply filter_In. split; [apply all_list_forall|exact Hf2].
Qed.

Local Definition is_prefix_pred_from_state_lists
  (l : list (state -> bool)) (s : state) (past_lists : list (list state)) : bool :=
  match l with
  | [] => true
  | p :: tail => (p s && is_prefix_pred_lists tail past_lists)%bool
  end.

Local Lemma is_prefix_pred_from_state_lists_correct l s :
  is_prefix_pred_from_state_lists l s (past_lists_of_state s) = true ->
  prefix_pred l (head_states_of_state s).
Proof.
  destruct l as [|p tail] => /=.
  - intros _. constructor.
  - move=> /andb_prop [Hp Htail]. constructor.
    + intros x. unfold singleton_state_pred.
      destruct (compare s x) eqn:Heq => //=.
      apply compare_eq in Heq. now subst x.
    + now apply is_prefix_pred_lists_correct.
Qed.

Local Definition goto_ok (prod : production) (state_new : state) : bool :=
  let nt := prod_lhs prod in
  match goto_table state_new nt with
  | None =>
    match state_new with
    | Init i => compare_eqb nt (start_nt i)
    | Ninit _ => false
    end
  | Some _ => true
  end.

Local Lemma goto_ok_correct prod state_new :
  goto_ok prod state_new = true ->
  match goto_table state_new (prod_lhs prod) with
  | None =>
    match state_new with
    | Init i => prod_lhs prod = start_nt i
    | Ninit _ => False
    end
  | _ => True
  end.
Proof.
  unfold goto_ok.
  destruct (goto_table state_new (prod_lhs prod)) as [[s2 Hs2]|] => //.
  destruct state_new as [i|nis] => //.
  apply compare_eqb_iff.
Qed.

Local Fixpoint states_after_pop (to_pop : list symbol) (past_lists : list (list state)) : list state :=
  match to_pop, past_lists with
  | [], xs :: _ => xs
  | _ :: rest, _ :: pl_rest => states_after_pop rest pl_rest
  | _, [] => all_list
  end.

Local Lemma state_valid_after_pop_in_states_after_pop state_new to_pop past :
  state_valid_after_pop state_new to_pop past ->
  In state_new (states_after_pop to_pop (map (fun f => filter f all_list) past)).
Proof.
  induction 1; cbn [states_after_pop map].
  - apply filter_In. split; [apply all_list_forall|assumption].
  - destruct sl; cbn [states_after_pop]; apply all_list_forall.
  - assumption.
Qed.

Local Definition check_valid_for_reduce
  (s : state) (heads : list symbol) (past_lists : list (list state)) (prod : production) : bool :=
  let rhs := prod_rhs_rev prod in
  (is_prefix rhs heads &&
   match rhs with
   | [] => goto_ok prod s
   | _ :: rest => forallb (goto_ok prod) (states_after_pop rest past_lists)
   end)%bool.

Local Lemma check_valid_for_reduce_correct s prod :
  check_valid_for_reduce s (head_symbs_of_state s) (past_lists_of_state s) prod = true ->
  valid_for_reduce s prod.
Proof.
  unfold check_valid_for_reduce, valid_for_reduce.
  move=> /andb_prop [Hpref Hgoto].
  split; [now apply (prefix_is_validator _ _)|].
  intros state_new Hpop.
  destruct (prod_rhs_rev prod) as [|st rest] eqn:Hrhs.
  - inversion Hpop; subst.
    unfold singleton_state_pred in *.
    destruct (compare s state_new) eqn:Heq; try discriminate.
    apply compare_eq in Heq. subst state_new.
    now apply goto_ok_correct.
  - inversion Hpop; subst.
    move: Hgoto => /forallb_forall Hforall.
    apply goto_ok_correct, Hforall.
    now apply state_valid_after_pop_in_states_after_pop.
Qed.

(** Check actions across lookaheads in one scan, caching validated reductions. *)
Local Fixpoint check_lookahead_actions
  (s : state) (heads : list symbol) (past_lists : list (list state))
  (actions : forall t : terminal, lookahead_action t)
  (seen : list production) (terminals : list terminal) : bool :=
  match terminals with
  | [] => true
  | t :: rest =>
    match actions t with
    | Shift_act s2 _ =>
      if (is_prefix (past_symb_of_non_init_state s2) heads &&
          is_prefix_pred_from_state_lists (past_state_of_non_init_state s2) s past_lists)%bool
      then check_lookahead_actions s heads past_lists actions seen rest
      else false
    | Reduce_act p =>
      if existsb (compare_eqb p) seen then
        check_lookahead_actions s heads past_lists actions seen rest
      else if check_valid_for_reduce s heads past_lists p then
        check_lookahead_actions s heads past_lists actions (p :: seen) rest
      else false
    | Fail_act =>
      check_lookahead_actions s heads past_lists actions seen rest
    end
  end.

Local Lemma check_lookahead_actions_correct s actions seen terminals :
  (forall p, In p seen -> valid_for_reduce s p) ->
  check_lookahead_actions s (head_symbs_of_state s) (past_lists_of_state s) actions seen terminals = true ->
  forall t, In t terminals ->
    match actions t with
    | Shift_act s2 _ =>
      prefix (past_symb_of_non_init_state s2) (head_symbs_of_state s) /\
      prefix_pred (past_state_of_non_init_state s2) (head_states_of_state s)
    | Reduce_act p => valid_for_reduce s p
    | Fail_act => True
    end.
Proof.
  revert seen. induction terminals as [|t rest IH]=> seen Hseen Hcheck t0 Ht0.
  - contradiction.
  - cbn [check_lookahead_actions] in Hcheck.
    destruct (actions t) as [s2 H2|p|] eqn:Hact.
    + destruct (is_prefix _ _ && is_prefix_pred_from_state_lists _ _ _)%bool eqn:Hsh; [|discriminate].
      destruct Ht0 as [<-|Ht0].
      * rewrite Hact. move: Hsh => /andb_prop [Hsym Hst].
        split; [now apply (prefix_is_validator _ _)|now apply is_prefix_pred_from_state_lists_correct].
      * exact (IH seen Hseen Hcheck t0 Ht0).
    + destruct (existsb (compare_eqb p) seen) eqn:Hexists.
      * destruct Ht0 as [<-|Ht0].
        -- rewrite Hact. apply existsb_exists in Hexists as [q [Hin Heq]].
           apply compare_eqb_iff in Heq. subst q. exact (Hseen p Hin).
        -- exact (IH seen Hseen Hcheck t0 Ht0).
      * destruct (check_valid_for_reduce s (head_symbs_of_state s) (past_lists_of_state s) p) eqn:Hred; [|discriminate].
        have Hp : valid_for_reduce s p by exact (check_valid_for_reduce_correct _ _ Hred).
        destruct Ht0 as [<-|Ht0].
        -- rewrite Hact. exact Hp.
        -- apply (IH (p :: seen)); [|exact Hcheck|exact Ht0].
           intros q [<-|Hq]; [exact Hp|exact (Hseen q Hq)].
    + destruct Ht0 as [<-|Ht0].
      * rewrite Hact. exact I.
      * exact (IH seen Hseen Hcheck t0 Ht0).
Qed.

Local Definition check_goto_state (s : state) (heads : list symbol) (past_lists : list (list state)) : bool :=
  forallb (fun nt =>
    match goto_table s nt with
    | Some (exist _ s2 _) =>
      (is_prefix (past_symb_of_non_init_state s2) heads &&
       is_prefix_pred_from_state_lists (past_state_of_non_init_state s2) s past_lists)%bool
    | None => true
    end) all_list.

Local Definition check_state (s : state) : bool :=
  let heads := head_symbs_of_state s in
  let past_lists := past_lists_of_state s in
  (match action_table s with
   | Lookahead_act actions => check_lookahead_actions s heads past_lists actions [] all_list
   | Default_reduce_act p => check_valid_for_reduce s heads past_lists p
   end && check_goto_state s heads past_lists)%bool.

(** The automaton is safe **)
Definition safe :=
  shift_head_symbs /\ goto_head_symbs /\ shift_past_state /\
  goto_past_state /\ reduce_ok.

Definition is_safe (_ : unit) : bool :=
  forallb check_state all_list.

Lemma safe_is_validator : IsValidator safe (is_safe ()).
Proof.
  unfold safe, is_safe.
  move=> /forallb_forall Hstates.
  have Hact : forall s,
    match action_table s with
    | Lookahead_act actions => forall t,
      match actions t with
      | Shift_act s2 _ =>
        prefix (past_symb_of_non_init_state s2) (head_symbs_of_state s) /\
        prefix_pred (past_state_of_non_init_state s2) (head_states_of_state s)
      | Reduce_act p => valid_for_reduce s p
      | Fail_act => True
      end
    | Default_reduce_act p => valid_for_reduce s p
    end.
  { intros s.
    have Hcheck : check_state s = true by apply Hstates, all_list_forall.
    unfold check_state in Hcheck.
    move: Hcheck => /andb_prop [Ha _].
    destruct (action_table s) as [p|actions].
    - now apply check_valid_for_reduce_correct.
    - intros t. apply (check_lookahead_actions_correct s actions [] all_list ltac:(contradiction) Ha t (all_list_forall _)). }
  have Hgoto : forall s nt,
    match goto_table s nt with
    | Some (exist _ s2 _) =>
      prefix (past_symb_of_non_init_state s2) (head_symbs_of_state s) /\
      prefix_pred (past_state_of_non_init_state s2) (head_states_of_state s)
    | None => True
    end.
  { intros s nt.
    have Hcheck : check_state s = true by apply Hstates, all_list_forall.
    unfold check_state, check_goto_state in Hcheck.
    move: Hcheck => /andb_prop [_ /forallb_forall Hg].
    specialize (Hg nt (all_list_forall _)).
    destruct (goto_table s nt) as [[s2 H2]|]; [|exact I].
    move: Hg => /andb_prop [Hsym Hst].
    split; [now apply (prefix_is_validator _ _)|now apply is_prefix_pred_from_state_lists_correct]. }
  repeat split.
  - intros s. specialize (Hact s). destruct (action_table s) as [p|actions]; [exact I|].
    intros t. specialize (Hact t). now destruct (actions t) as [s2 H2|p|]; [destruct Hact| |].
  - intros s nt. specialize (Hgoto s nt). now destruct (goto_table s nt) as [[s2 H2]|]; [destruct Hgoto|].
  - intros s. specialize (Hact s). destruct (action_table s) as [p|actions]; [exact I|].
    intros t. specialize (Hact t). now destruct (actions t) as [s2 H2|p|]; [destruct Hact| |].
  - intros s nt. specialize (Hgoto s nt). now destruct (goto_table s nt) as [[s2 H2]|]; [destruct Hgoto|].
  - intros s. specialize (Hact s). destruct (action_table s) as [p|actions]; [exact Hact|].
    intros t. specialize (Hact t). now destruct (actions t).
Qed.

End Make.
