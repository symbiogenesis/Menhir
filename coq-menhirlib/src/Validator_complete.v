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

From Coq Require Import Bool PArith.BinPos FSets.FMapFacts MSetPositive FMapPositive PeanoNat.
From Coq.Sorting Require Import Sorted.

(** Lightweight balanced binary search tree for fast positive numbering lookup. **)
Inductive bst (A : Type) :=
| BLeaf
| BNode (k : A) (v : positive) (l r : bst A).
Arguments BLeaf {A}.
Arguments BNode {A}.

(** Internal alphabet numbering helper for fast positive-keyed maps/sets. **)
Module InternalNumbering (C : ComparableM).
  Module OT := OrderedType_from_ComparableM C.
  Module Map := FMapAVL.Make OT.
  Module Facts := FMapFacts.WFacts_fun OT Map.

  Fixpoint number_aux (xs : list C.t) (next : positive)
    (to_pos : Map.t positive) (from_pos : PositiveMap.t C.t)
    : positive * Map.t positive * PositiveMap.t C.t :=
    match xs with
    | [] => (next, to_pos, from_pos)
    | x :: rest =>
      match Map.find x to_pos with
      | Some _ => number_aux rest next to_pos from_pos
      | None =>
        number_aux rest (Pos.succ next)
          (Map.add x next to_pos)
          (PositiveMap.add next x from_pos)
      end
    end.

  Definition build (xs : list C.t) : Map.t positive * PositiveMap.t C.t :=
    let '(_, to_pos, from_pos) :=
      number_aux xs 1%positive (Map.empty positive) (PositiveMap.empty C.t) in
    (to_pos, from_pos).

  Definition find_pos (m : Map.t positive) (x : C.t) : positive :=
    match Map.find x m with
    | Some p => p
    | None => 1%positive
    end.

  Definition inv (next : positive) (to_pos : Map.t positive) (from_pos : PositiveMap.t C.t) : Prop :=
    (forall x p, Map.find x to_pos = Some p ->
       (p < next)%positive /\ PositiveMap.find p from_pos = Some x) /\
    (forall p x, PositiveMap.find p from_pos = Some x ->
       (p < next)%positive /\ Map.find x to_pos = Some p).

  Lemma number_aux_spec {HC : ComparableLeibnizEq C.tComparable} xs next to_pos from_pos :
    inv next to_pos from_pos ->
    let '(next', tp, fp) := number_aux xs next to_pos from_pos in
    inv next' tp fp /\
    (forall x, In x xs \/ (exists p, Map.find x to_pos = Some p) ->
               exists p, Map.find x tp = Some p).
  Proof.
    induction xs as [|x rest IH] in next, to_pos, from_pos |- *; intros Hinv; simpl.
    - split; [exact Hinv|]. intros y [[]|Hex]; exact Hex.
    - destruct (Map.find x to_pos) as [px|] eqn:Hx.
      + specialize (IH next to_pos from_pos Hinv).
        destruct number_aux as [[next' tp] fp].
        destruct IH as [Hinv' Hcov]. split; [exact Hinv'|].
        intros y [[<-|Hin]|Hex]; apply Hcov.
        * right. exists px. exact Hx.
        * left. exact Hin.
        * right. exact Hex.
      + assert (Hlt_next : (next < Pos.succ next)%positive) by (apply Pos.lt_succ_r, Pos.le_refl).
        assert (Hinv1 : inv (Pos.succ next) (Map.add x next to_pos) (PositiveMap.add next x from_pos)).
        { destruct Hinv as [Hfwd Hbwd]. split.
          - intros y q Hy. destruct (OT.eq_dec x y) as [Heq|Hne].
            + rewrite (Facts.add_eq_o _ _ Heq) in Hy. injection Hy as <-.
              apply compare_eq in Heq. subst y.
              split; [exact Hlt_next|apply PositiveMap.gss].
            + rewrite (Facts.add_neq_o _ _ Hne) in Hy.
              destruct (Hfwd y q Hy) as [Hqlt Hfp]. split.
              * exact (Pos.lt_trans _ _ _ Hqlt Hlt_next).
              * assert (Hqne : q <> next) by (intro Heq; subst q; exact (Pos.lt_irrefl _ Hqlt)).
                rewrite (PositiveMap.gso _ _ Hqne). exact Hfp.
          - intros q y Hq. destruct (Pos.eq_dec next q) as [<-|Hne].
            + rewrite PositiveMap.gss in Hq. injection Hq as <-.
              split; [exact Hlt_next|].
              rewrite (Facts.add_eq_o _ _ (OT.eq_refl x)). reflexivity.
            + rewrite (PositiveMap.gso _ _ (not_eq_sym Hne)) in Hq.
              destruct (Hbwd q y Hq) as [Hqlt Htp]. split.
              * exact (Pos.lt_trans _ _ _ Hqlt Hlt_next).
              * assert (Hyne : ~ OT.eq x y) by (intro Heq; apply compare_eq in Heq; subst y; congruence).
                rewrite (Facts.add_neq_o _ _ Hyne). exact Htp. }
        specialize (IH (Pos.succ next) (Map.add x next to_pos) (PositiveMap.add next x from_pos) Hinv1).
        destruct number_aux as [[next' tp] fp].
        destruct IH as [Hinv' Hcov]. split; [exact Hinv'|].
        intros y [[<-|Hin]|[q Hq]]; apply Hcov.
        * right. exists next. rewrite (Facts.add_eq_o _ _ (OT.eq_refl x)). reflexivity.
        * left. exact Hin.
        * right. exists q.
          assert (Hyne : ~ OT.eq x y) by (intro Heq; apply compare_eq in Heq; subst y; congruence).
          rewrite (Facts.add_neq_o _ _ Hyne). exact Hq.
  Qed.

  Lemma build_inv {HC : ComparableLeibnizEq C.tComparable} xs :
    let '(tp, fp) := build xs in
    (forall x p, Map.find x tp = Some p -> PositiveMap.find p fp = Some x) /\
    (forall p x, PositiveMap.find p fp = Some x -> Map.find x tp = Some p) /\
    (forall x, In x xs -> exists p, Map.find x tp = Some p).
  Proof.
    assert (Hempty : inv 1%positive (Map.empty positive) (PositiveMap.empty C.t)).
    { split.
      - intros x p H. rewrite Facts.empty_o in H. discriminate.
      - intros p x H. rewrite PositiveMap.gempty in H. discriminate. }
    pose proof (number_aux_spec xs 1%positive (Map.empty positive) (PositiveMap.empty C.t) Hempty) as Hspec.
    unfold build.
    destruct (number_aux xs 1%positive (Map.empty positive) (PositiveMap.empty C.t)) as [[next' tp] fp].
    destruct Hspec as [[Hfwd Hbwd] Hcov].
    repeat split.
    - intros x p H. exact (proj2 (Hfwd x p H)).
    - intros p x H. exact (proj2 (Hbwd p x H)).
    - intros x Hx. apply Hcov. left. exact Hx.
  Qed.

  Lemma build_find_some {HC : ComparableLeibnizEq C.tComparable} xs x :
    In x xs ->
    Map.find x (fst (build xs)) = Some (find_pos (fst (build xs)) x).
  Proof.
    intros Hin.
    pose proof (build_inv xs) as H.
    destruct (build xs) as [tp fp]; simpl in *.
    destruct H as (_ & _ & Hcov).
    destruct (Hcov x Hin) as [p Hp].
    unfold find_pos. rewrite Hp. reflexivity.
  Qed.

  Lemma build_to_from {HC : ComparableLeibnizEq C.tComparable} xs x :
    In x xs ->
    PositiveMap.find (find_pos (fst (build xs)) x) (snd (build xs)) = Some x.
  Proof.
    intros Hin.
    pose proof (build_inv xs) as H.
    pose proof (build_find_some xs x Hin) as Hsome.
    destruct (build xs) as [tp fp]; simpl in *.
    destruct H as (Hfwd & _ & _).
    exact (Hfwd x _ Hsome).
  Qed.

  Lemma build_find_pos_inj {HC : ComparableLeibnizEq C.tComparable} xs x y :
    In x xs -> In y xs ->
    find_pos (fst (build xs)) x = find_pos (fst (build xs)) y -> x = y.
  Proof.
    intros Hx Hy Heq.
    pose proof (build_to_from xs x Hx) as Hfx.
    pose proof (build_to_from xs y Hy) as Hfy.
    rewrite Heq in Hfx. congruence.
  Qed.

  Fixpoint find_bst_opt (t : bst C.t) (x : C.t) : option positive :=
    match t with
    | BLeaf => None
    | BNode k v l r =>
      match compare x k with
      | Eq => Some v
      | Lt => find_bst_opt l x
      | Gt => find_bst_opt r x
      end
    end.

  Fixpoint find_bst (t : bst C.t) (x : C.t) : positive :=
    match t with
    | BLeaf => 1%positive
    | BNode k v l r =>
      match compare x k with
      | Eq => v
      | Lt => find_bst l x
      | Gt => find_bst r x
      end
    end.

  Fixpoint build_bst_fuel (fuel n : nat) (xs : list (C.t * positive))
    : bst C.t * list (C.t * positive) :=
    match fuel, n with
    | O, _ | _, O => (BLeaf, xs)
    | S f, S n' =>
      let half := Nat.div2 (S n') in
      let '(l, rest1) := build_bst_fuel f half xs in
      match rest1 with
      | [] => (l, [])
      | (k, v) :: rest2 =>
        let '(r, rest3) := build_bst_fuel f (n' - half) rest2 in
        (BNode k v l r, rest3)
      end
    end.

  Definition of_map (m : Map.t positive) : bst C.t :=
    let xs := Map.elements m in
    let n := length xs in
    fst (build_bst_fuel n n xs).

  Lemma find_bst_default t x :
    find_bst t x =
    match find_bst_opt t x with
    | Some p => p
    | None => 1%positive
    end.
  Proof.
    induction t as [|k v l IHl r IHr]; simpl; [reflexivity|].
    destruct (compare x k); [reflexivity|exact IHl|exact IHr].
  Qed.

  Fixpoint inorder_bst (t : bst C.t) : list (C.t * positive) :=
    match t with
    | BLeaf => []
    | BNode k v l r => inorder_bst l ++ (k, v) :: inorder_bst r
    end.

  Lemma build_bst_fuel_spec fuel n xs t rest :
    n <= fuel ->
    n <= length xs ->
    build_bst_fuel fuel n xs = (t, rest) ->
    xs = inorder_bst t ++ rest /\ length (inorder_bst t) = n.
  Proof.
    induction fuel as [|f IH] in n, xs, t, rest |- *; intros Hnf Hnl Hrun.
    - destruct n; [simpl in Hrun; injection Hrun as <- <-; simpl; split; reflexivity|exfalso; inversion Hnf].
    - destruct n as [|n']; [simpl in Hrun; injection Hrun as <- <-; simpl; split; reflexivity|].
      simpl build_bst_fuel in Hrun.
      set (half := Nat.div2 (S n')) in *.
      assert (Hhalf_lt : half < S n') by (subst half; apply Nat.lt_div2, Nat.lt_0_succ).
      assert (Hhalf_le_n' : half <= n') by (apply Nat.lt_succ_r; exact Hhalf_lt).
      assert (Hhalf_le_f : half <= f) by (exact (Nat.le_trans _ _ _ Hhalf_le_n' (le_S_n _ _ Hnf))).
      assert (Hhalf_le_xs : half <= length xs)
        by (exact (Nat.le_trans _ _ _ (Nat.lt_le_incl _ _ Hhalf_lt) Hnl)).
      destruct (build_bst_fuel f half xs) as [l rest1] eqn:E1.
      destruct (IH half xs l rest1 Hhalf_le_f Hhalf_le_xs E1) as [Hxs1 Hlen1].
      destruct rest1 as [|[k v] rest2].
      { exfalso. rewrite Hxs1 length_app Hlen1 Nat.add_0_r in Hnl.
        exact (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ Hnl Hhalf_lt)). }
      assert (Hrem_le_f : n' - half <= f)
        by (exact (Nat.le_trans _ _ _ (Nat.le_sub_l n' half) (le_S_n _ _ Hnf))).
      assert (Hrem_le_r2 : n' - half <= length rest2).
      { rewrite Hxs1 length_app Hlen1 in Hnl. simpl length in Hnl.
        rewrite Nat.add_succ_r in Hnl. apply le_S_n in Hnl.
        rewrite -(Nat.sub_add half n' Hhalf_le_n') (Nat.add_comm (n' - half) half) in Hnl.
        exact (proj2 (Nat.add_le_mono_l _ _ half) Hnl). }
      destruct (build_bst_fuel f (n' - half) rest2) as [r rest3] eqn:E2.
      destruct (IH (n' - half) rest2 r rest3 Hrem_le_f Hrem_le_r2 E2) as [Hr2 Hlen2].
      rewrite E1 E2 in Hrun. injection Hrun as <- <-.
      split.
      + simpl inorder_bst. rewrite -app_assoc. simpl. rewrite -Hr2 -Hxs1. reflexivity.
      + simpl inorder_bst. rewrite length_app Hlen1. simpl length.
        rewrite Hlen2 Nat.add_succ_r. f_equal.
        rewrite Nat.add_comm. exact (Nat.sub_add _ _ Hhalf_le_n').
  Qed.

  Lemma of_map_inorder m :
    inorder_bst (of_map m) = Map.elements m.
  Proof.
    unfold of_map.
    destruct build_bst_fuel as [t rest] eqn:E.
    pose proof (build_bst_fuel_spec (length (Map.elements m)) (length (Map.elements m))
                  (Map.elements m) t rest (Nat.le_refl _) (Nat.le_refl _) E) as [Heq Hlen].
    simpl fst.
    assert (Hnil : rest = []).
    { destruct rest as [|x xs]; [reflexivity|].
      exfalso. pose proof (f_equal (@length (C.t * positive)) Heq) as Hlen_eq.
      rewrite length_app Hlen in Hlen_eq. simpl length in Hlen_eq.
      rewrite Nat.add_succ_r in Hlen_eq.
      apply (Nat.lt_irrefl (length (Map.elements m))).
      rewrite {2}Hlen_eq. apply Nat.lt_succ_r, Nat.le_add_r. }
    subst rest. rewrite app_nil_r in Heq. symmetry. exact Heq.
  Qed.

  Lemma strongly_sorted_app_split {A : Type} (R : A -> A -> Prop) xs a ys :
    StronglySorted R (xs ++ a :: ys) ->
    StronglySorted R xs /\
    StronglySorted R ys /\
    Forall (fun x => R x a) xs /\
    Forall (R a) ys.
  Proof.
    induction xs as [|x xs IH]; simpl; intros HS.
    - inversion HS; subst. repeat split; [constructor|assumption|constructor|assumption].
    - inversion HS as [|? ? HS' Hfa]; subst.
      destruct (IH HS') as (HSx & HSy & Hlx & Hly).
      rewrite Forall_app in Hfa. destruct Hfa as [Hfax Hfa_ay].
      inversion Hfa_ay; subst.
      repeat split; [constructor; assumption|exact HSy|constructor; assumption|exact Hly].
  Qed.

  Lemma find_bst_opt_inorder {HC : ComparableLeibnizEq C.tComparable} t :
    StronglySorted (Map.lt_key (elt:=positive)) (inorder_bst t) ->
    forall x p, find_bst_opt t x = Some p <-> In (x, p) (inorder_bst t).
  Proof.
    induction t as [|k v l IHl r IHr]; intros HS x p; simpl.
    - split; [discriminate|contradiction].
    - apply strongly_sorted_app_split in HS as (HSl & HSr & Hlt_l & Hlt_r).
      rewrite in_app_iff. simpl In.
      destruct (compare x k) eqn:Hcmp.
      + apply compare_eq in Hcmp. subst x.
        split.
        * intro H. injection H as <-. right. left. reflexivity.
        * intros [Hin|[Heq|Hin]].
          -- rewrite Forall_forall in Hlt_l. specialize (Hlt_l _ Hin).
             unfold Map.lt_key in Hlt_l. simpl in Hlt_l.
             change (compare k k = Lt) in Hlt_l. rewrite compare_refl in Hlt_l. discriminate.
          -- injection Heq as ->. reflexivity.
          -- rewrite Forall_forall in Hlt_r. specialize (Hlt_r _ Hin).
             unfold Map.lt_key in Hlt_r. simpl in Hlt_r.
             change (compare k k = Lt) in Hlt_r. rewrite compare_refl in Hlt_r. discriminate.
      + rewrite (IHl HSl x p). split.
        * intro Hin. left. exact Hin.
        * intros [Hin|[Heq|Hin]].
          -- exact Hin.
          -- injection Heq as -> _. rewrite compare_refl in Hcmp. discriminate.
          -- exfalso. rewrite Forall_forall in Hlt_r. specialize (Hlt_r _ Hin).
             unfold Map.lt_key in Hlt_r. simpl in Hlt_r.
             change (compare k x = Lt) in Hlt_r.
             pose proof (compare_trans x k x Lt Hcmp Hlt_r) as Hxx.
             rewrite compare_refl in Hxx. discriminate.
      + rewrite (IHr HSr x p). split.
        * intro Hin. right. right. exact Hin.
        * intros [Hin|[Heq|Hin]].
          -- exfalso. rewrite Forall_forall in Hlt_l. specialize (Hlt_l _ Hin).
             unfold Map.lt_key in Hlt_l. simpl in Hlt_l.
             change (compare x k = Lt) in Hlt_l. rewrite Hcmp in Hlt_l. discriminate.
          -- injection Heq as -> _. rewrite compare_refl in Hcmp. discriminate.
          -- exact Hin.
  Qed.

  Lemma lt_key_trans : Relations_1.Transitive (Map.lt_key (elt:=positive)).
  Proof.
    intros [k1 v1] [k2 v2] [k3 v3] H12 H23.
    unfold Map.lt_key in *. simpl in *. exact (OT.lt_trans H12 H23).
  Qed.

  Lemma find_bst_opt_correct {HC : ComparableLeibnizEq C.tComparable} m x :
    find_bst_opt (of_map m) x = Map.find x m.
  Proof.
    assert (HS : StronglySorted (Map.lt_key (elt:=positive)) (inorder_bst (of_map m))).
    { rewrite of_map_inorder. apply Sorted_StronglySorted; [exact lt_key_trans|apply Map.elements_3]. }
    destruct (Map.find x m) as [p|] eqn:Hm.
    - apply (proj2 (find_bst_opt_inorder _ HS x p)).
      rewrite of_map_inorder.
      apply Map.find_2, Map.elements_1 in Hm.
      rewrite InA_alt in Hm. destruct Hm as [[y q] [[Hy Hq] Hin]].
      simpl in *. apply compare_eq in Hy. subst y q. exact Hin.
    - destruct (find_bst_opt (of_map m) x) as [p|] eqn:Hbst; [|reflexivity].
      exfalso. apply (proj1 (find_bst_opt_inorder _ HS x p)) in Hbst.
      rewrite of_map_inorder in Hbst.
      assert (HinA : InA (Map.eq_key_elt (elt:=positive)) (x, p) (Map.elements m)).
      { apply InA_alt. exists (x, p). split; [split; [apply OT.eq_refl|reflexivity]|exact Hbst]. }
      apply Map.elements_2, Map.find_1 in HinA. congruence.
  Qed.

  Lemma find_bst_correct {HC : ComparableLeibnizEq C.tComparable} m x :
    find_bst (of_map m) x = find_pos m x.
  Proof.
    unfold find_pos. rewrite find_bst_default find_bst_opt_correct. reflexivity.
  Qed.

  Lemma build_bst_find_pos_inj {HC : ComparableLeibnizEq C.tComparable} xs x y :
    In x xs -> In y xs ->
    find_bst (of_map (fst (build xs))) x = find_bst (of_map (fst (build xs))) y -> x = y.
  Proof.
    intros Hx Hy. rewrite !find_bst_correct.
    exact (build_find_pos_inj xs x y Hx Hy).
  Qed.

  Lemma build_bst_to_from {HC : ComparableLeibnizEq C.tComparable} xs x :
    In x xs ->
    PositiveMap.find (find_bst (of_map (fst (build xs))) x) (snd (build xs)) = Some x.
  Proof.
    rewrite find_bst_correct. exact (build_to_from xs x).
  Qed.
End InternalNumbering.

Local Fixpoint rev_pos_aux (acc p : positive) : positive :=
  match p with
  | xH => acc
  | xO q => rev_pos_aux (xO acc) q
  | xI q => rev_pos_aux (xI acc) q
  end.

Local Fixpoint pset_pmap_forallb {A : Type} (f : A -> bool) (s : PositiveSet.t) (m : PositiveMap.t A) : bool :=
  match s with
  | PositiveSet.Leaf => true
  | PositiveSet.Node l o r =>
    match m with
    | PositiveMap.Leaf _ => PositiveSet.is_empty s
    | PositiveMap.Node ml mo mr =>
      (if o then match mo with Some x => f x | None => false end else true) &&
      pset_pmap_forallb f l ml &&
      pset_pmap_forallb f r mr
    end
  end.

Local Lemma pset_pmap_forallb_spec {A : Type} (f : A -> bool) s m :
  pset_pmap_forallb f s m = true ->
  forall p x,
    PositiveSet.In p s ->
    PositiveMap.find p m = Some x ->
    f x = true.
Proof.
  induction s as [|l IHl o r IHr] in m |- *; intros Hcheck p x Hin Hfind.
  - exfalso. exact (PositiveSet.empty_spec Hin).
  - destruct m as [|ml mo mr]; simpl in Hcheck.
    + destruct p; simpl in Hfind; discriminate.
    + move: Hcheck => /andb_prop [/andb_prop [Ho Hl] Hr].
      destruct p as [p'|p'|]; simpl in *.
      * eapply IHr; [exact Hr|exact Hin|exact Hfind].
      * eapply IHl; [exact Hl|exact Hin|exact Hfind].
      * change (PositiveSet.In xH (PositiveSet.Node l o r)) in Hin.
        unfold PositiveSet.In in Hin. simpl in Hin.
        subst o. rewrite Hfind in Ho. exact Ho.
Qed.

Local Fixpoint pmap_forallb_k_aux {A : Type}
  (f : positive -> A -> bool) (m : PositiveMap.t A) (p_rev : positive) : bool :=
  match m with
  | PositiveMap.Leaf _ => true
  | PositiveMap.Node l o r =>
    match o with
    | None => true
    | Some v => f (rev_pos_aux xH p_rev) v
    end &&
    pmap_forallb_k_aux f l (xO p_rev) &&
    pmap_forallb_k_aux f r (xI p_rev)
  end.

Local Definition pmap_forallb_k {A : Type} (f : positive -> A -> bool) (m : PositiveMap.t A) : bool :=
  pmap_forallb_k_aux f m xH.

Local Lemma pmap_forallb_k_aux_spec {A : Type} (f : positive -> A -> bool) m p_rev :
  pmap_forallb_k_aux f m p_rev = true ->
  forall q v, PositiveMap.find q m = Some v -> f (rev_pos_aux q p_rev) v = true.
Proof.
  induction m as [|l IHl o r IHr] in p_rev |- *; intros Hchk q v Hfind.
  - destruct q; discriminate.
  - simpl in Hchk.
    move: Hchk => /andb_prop [/andb_prop [Ho Hl] Hr].
    destruct q as [q'|q'|]; simpl in *.
    + exact (IHr _ Hr q' v Hfind).
    + exact (IHl _ Hl q' v Hfind).
    + rewrite Hfind in Ho. exact Ho.
Qed.

Local Lemma pmap_forallb_k_spec {A : Type} (f : positive -> A -> bool) m :
  pmap_forallb_k f m = true ->
  forall q v, PositiveMap.find q m = Some v -> f q v = true.
Proof.
  intros Hchk q v Hfind.
  exact (pmap_forallb_k_aux_spec f m xH Hchk q v Hfind).
Qed.

Local Fixpoint pmap_fold_short_aux {A B : Type}
  (f : positive -> A -> B -> option B)
  (m : PositiveMap.t A) (acc : B) (p_rev : positive) : option B :=
  match m with
  | PositiveMap.Leaf _ => Some acc
  | PositiveMap.Node l o r =>
    match pmap_fold_short_aux f l acc (xO p_rev) with
    | None => None
    | Some acc1 =>
      match o with
      | None => pmap_fold_short_aux f r acc1 (xI p_rev)
      | Some v =>
        match f (rev_pos_aux xH p_rev) v acc1 with
        | None => None
        | Some acc2 => pmap_fold_short_aux f r acc2 (xI p_rev)
        end
      end
    end
  end.

Local Definition pmap_fold_short {A B : Type}
  (f : positive -> A -> B -> option B) (m : PositiveMap.t A) (init : B) : option B :=
  pmap_fold_short_aux f m init xH.

Local Lemma pmap_fold_short_inv_aux_spec {A B : Type}
  (Inv : B -> Prop)
  (R : B -> B -> Prop)
  (R_refl : forall b, R b b)
  (R_trans : forall b1 b2 b3, R b1 b2 -> R b2 b3 -> R b1 b3)
  (Post : positive -> A -> B -> Prop)
  (Post_mono : forall k v b1 b2, R b1 b2 -> Post k v b1 -> Post k v b2)
  (f : positive -> A -> B -> option B)
  (Hf : forall k v b b', Inv b -> f k v b = Some b' -> Inv b' /\ R b b' /\ Post k v b')
  m acc p_rev final :
  Inv acc ->
  pmap_fold_short_aux f m acc p_rev = Some final ->
  Inv final /\
  R acc final /\
  (forall q v, PositiveMap.find q m = Some v -> Post (rev_pos_aux q p_rev) v final).
Proof.
  induction m as [|l IHl o r IHr] in acc, p_rev, final |- *; simpl; intros Hinv Hrun.
  - injection Hrun as <-. split; [exact Hinv|split; [apply R_refl|]].
    intros q v Hfind. destruct q; discriminate.
  - destruct (pmap_fold_short_aux f l acc (xO p_rev)) as [acc1|] eqn:Hl; [|discriminate].
    destruct (IHl _ _ _ Hinv Hl) as [Hinv1 [HRl HPl]].
    destruct o as [v0|].
    + destruct (f (rev_pos_aux xH p_rev) v0 acc1) as [acc2|] eqn:Hf0; [|discriminate].
      destruct (Hf _ _ _ _ Hinv1 Hf0) as [Hinv2 [HR0 HP0]].
      destruct (IHr _ _ _ Hinv2 Hrun) as [Hinvf [HRr HPr]].
      split; [exact Hinvf|split; [exact (R_trans _ _ _ HRl (R_trans _ _ _ HR0 HRr))|]].
      intros q v Hfind. destruct q as [q'|q'|]; simpl in *.
      * exact (HPr q' v Hfind).
      * exact (Post_mono _ _ _ _ (R_trans _ _ _ HR0 HRr) (HPl q' v Hfind)).
      * injection Hfind as <-. exact (Post_mono _ _ _ _ HRr HP0).
    + destruct (IHr _ _ _ Hinv1 Hrun) as [Hinvf [HRr HPr]].
      split; [exact Hinvf|split; [exact (R_trans _ _ _ HRl HRr)|]].
      intros q v Hfind. destruct q as [q'|q'|]; simpl in *.
      * exact (HPr q' v Hfind).
      * exact (Post_mono _ _ _ _ HRr (HPl q' v Hfind)).
      * discriminate.
Qed.

Local Lemma pmap_fold_short_inv_spec {A B : Type}
  (Inv : B -> Prop)
  (R : B -> B -> Prop)
  (R_refl : forall b, R b b)
  (R_trans : forall b1 b2 b3, R b1 b2 -> R b2 b3 -> R b1 b3)
  (Post : positive -> A -> B -> Prop)
  (Post_mono : forall k v b1 b2, R b1 b2 -> Post k v b1 -> Post k v b2)
  (f : positive -> A -> B -> option B)
  (Hf : forall k v b b', Inv b -> f k v b = Some b' -> Inv b' /\ R b b' /\ Post k v b')
  m init final :
  Inv init ->
  pmap_fold_short f m init = Some final ->
  Inv final /\
  R init final /\
  (forall q v, PositiveMap.find q m = Some v -> Post q v final).
Proof.
  exact (pmap_fold_short_inv_aux_spec Inv R R_refl R_trans Post Post_mono f Hf m init xH final).
Qed.

Local Lemma pmap_fold_short_spec {A B : Type}
  (R : B -> B -> Prop)
  (R_refl : forall b, R b b)
  (R_trans : forall b1 b2 b3, R b1 b2 -> R b2 b3 -> R b1 b3)
  (Post : positive -> A -> B -> Prop)
  (Post_mono : forall k v b1 b2, R b1 b2 -> Post k v b1 -> Post k v b2)
  (f : positive -> A -> B -> option B)
  (Hf : forall k v b b', f k v b = Some b' -> R b b' /\ Post k v b')
  m init final :
  pmap_fold_short f m init = Some final ->
  R init final /\
  (forall q v, PositiveMap.find q m = Some v -> Post q v final).
Proof.
  intros Hrun.
  destruct (pmap_fold_short_inv_spec (fun _ => True) R R_refl R_trans Post Post_mono f
              (fun k v b b' _ Hb => conj I (Hf k v b b' Hb)) m init final I Hrun) as [_ Hres].
  exact Hres.
Qed.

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

(** * Fast PositiveMap / PositiveSet completeness validator **)

Module ProdComparableM <: ComparableM.
  Definition t := production.
  Global Instance tComparable : Comparable t := _.
End ProdComparableM.
Module StateComparableM <: ComparableM.
  Definition t := state.
  Global Instance tComparable : Comparable t := _.
End StateComparableM.

Module TermNum := InternalNumbering TerminalComparableM.
Module NtNum := InternalNumbering NonterminalComparableM.
Module ProdNum := InternalNumbering ProdComparableM.
Module StateNum := InternalNumbering StateComparableM.

Module StateProdPosMapFacts :=
  FMapFacts.WFacts_fun StateProdPosOrderedType StateProdPosMap.

Local Definition prod_items_map := PositiveMap.t (list (nat * PositiveSet.t)).
Local Definition state_items_map := PositiveMap.t prod_items_map.

Local Fixpoint add_pos_lset (pos : nat) (lset : PositiveSet.t)
  (xs : list (nat * PositiveSet.t)) : list (nat * PositiveSet.t) :=
  match xs with
  | [] => [(pos, lset)]
  | (p, s) :: rest =>
    if Nat.eqb pos p then (p, PositiveSet.union lset s) :: rest
    else (p, s) :: add_pos_lset pos lset rest
  end.

Local Fixpoint find_pos_lset (pos : nat) (xs : list (nat * PositiveSet.t)) : PositiveSet.t :=
  match xs with
  | [] => PositiveSet.empty
  | (p, s) :: rest =>
    if Nat.eqb pos p then s
    else find_pos_lset pos rest
  end.

Local Lemma find_pos_lset_add_same pos lset xs k :
  PositiveSet.In k (find_pos_lset pos (add_pos_lset pos lset xs)) <->
  PositiveSet.In k lset \/ PositiveSet.In k (find_pos_lset pos xs).
Proof.
  induction xs as [|[p s] rest IH]; simpl.
  - rewrite Nat.eqb_refl. split; [left; assumption|].
    intros [Hk|Hk]; [exact Hk|exfalso; exact (PositiveSet.empty_spec Hk)].
  - destruct (Nat.eqb pos p) eqn:Ep; simpl.
    + rewrite Ep. exact (PositiveSet.union_spec lset s k).
    + rewrite Ep. exact IH.
Qed.

Local Lemma find_pos_lset_add_other pos pos' lset xs :
  pos <> pos' ->
  find_pos_lset pos (add_pos_lset pos' lset xs) = find_pos_lset pos xs.
Proof.
  intros Hne. induction xs as [|[p s] rest IH]; simpl.
  - destruct (Nat.eqb pos pos') eqn:E.
    + apply Nat.eqb_eq in E. contradiction.
    + reflexivity.
  - destruct (Nat.eqb pos' p) eqn:E1; simpl.
    + destruct (Nat.eqb pos p) eqn:E2.
      * apply Nat.eqb_eq in E1. apply Nat.eqb_eq in E2. congruence.
      * reflexivity.
    + destruct (Nat.eqb pos p); [reflexivity|exact IH].
Qed.

Local Lemma find_pos_lset_in_list xs pos k :
  PositiveSet.In k (find_pos_lset pos xs) ->
  exists lset, In (pos, lset) xs /\ PositiveSet.In k lset.
Proof.
  induction xs as [|[p s] rest IH]; simpl; intros Hin.
  - exfalso. exact (PositiveSet.empty_spec Hin).
  - destruct (Nat.eqb pos p) eqn:Ep.
    + apply Nat.eqb_eq in Ep. subst p. exists s. split; [left; reflexivity|exact Hin].
    + destruct (IH Hin) as (lset & Hrest & Hk). exists lset. split; [right; exact Hrest|exact Hk].
Qed.

Local Definition find_prod_entries (pm : prod_items_map) (p_pos : positive)
  : list (nat * PositiveSet.t) :=
  match PositiveMap.find p_pos pm with
  | Some xs => xs
  | None => []
  end.

Local Definition find_state_map (sim : state_items_map) (s_pos : positive) : prod_items_map :=
  match PositiveMap.find s_pos sim with
  | Some pm => pm
  | None => PositiveMap.empty _
  end.

Local Definition find_ps_map (m : PositiveMap.t PositiveSet.t) (k : positive) : PositiveSet.t :=
  match PositiveMap.find k m with
  | Some s => s
  | None => PositiveSet.empty
  end.

Local Definition find_rhs (m : PositiveMap.t (list symbol)) (p_pos : positive) : list symbol :=
  match PositiveMap.find p_pos m with
  | Some l => l
  | None => []
  end.

Local Definition find_prod_index (m : PositiveMap.t (list (production * positive))) (nt_pos : positive)
  : list (production * positive) :=
  match PositiveMap.find nt_pos m with
  | Some l => l
  | None => []
  end.

Local Lemma fold_left_ext {A B : Type} (f g : A -> B -> A) :
  (forall a x, f a x = g a x) ->
  forall xs acc, fold_left f xs acc = fold_left g xs acc.
Proof.
  intros Hfg xs. induction xs as [|x rest IH]; intro acc; simpl; [reflexivity|].
  rewrite Hfg. apply IH.
Qed.

Local Lemma fold_left_pair {A B C : Type} (f : A -> C -> A) (g : B -> C -> B) xs a0 b0 :
  fold_left (fun '(a, b) x => (f a x, g b x)) xs (a0, b0) =
  (fold_left f xs a0, fold_left g xs b0).
Proof.
  induction xs as [|x rest IH] in a0, b0 |- *; simpl; [reflexivity|].
  apply IH.
Qed.

Local Definition ps_of_terminals (term_to_pos : TermNum.Map.t positive) (ts : list terminal)
  : PositiveSet.t :=
  fold_left (fun acc t => PositiveSet.add (TermNum.find_pos term_to_pos t) acc)
    ts PositiveSet.empty.

Local Definition ps_of_terminals_bst (term_bst : bst terminal) (ts : list terminal)
  : PositiveSet.t :=
  fold_left (fun acc t => PositiveSet.add (TermNum.find_bst term_bst t) acc)
    ts PositiveSet.empty.

Local Lemma ps_of_terminals_bst_eq term_to_pos ts :
  ps_of_terminals_bst (TermNum.of_map term_to_pos) ts = ps_of_terminals term_to_pos ts.
Proof.
  unfold ps_of_terminals_bst, ps_of_terminals.
  apply fold_left_ext. intros acc t. rewrite TermNum.find_bst_correct. reflexivity.
Qed.

Local Lemma ps_of_terminals_fold term_to_pos ts acc k :
  PositiveSet.In k (fold_left (fun s t => PositiveSet.add (TermNum.find_pos term_to_pos t) s) ts acc) <->
  (exists t, In t ts /\ k = TermNum.find_pos term_to_pos t) \/ PositiveSet.In k acc.
Proof.
  induction ts as [|t rest IH] in acc |- *; simpl.
  - split; [right; assumption|intros [(?&[]&_)|?]; assumption].
  - rewrite IH PositiveSet.add_spec. split.
    + intros [(t' & Hin & ->)|[->|Hk]].
      * left. exists t'. split; [right; exact Hin|reflexivity].
      * left. exists t. split; [left; reflexivity|reflexivity].
      * right. exact Hk.
    + intros [(t' & [<-|Hin] & ->)|Hk].
      * right. left. reflexivity.
      * left. exists t'. split; [exact Hin|reflexivity].
      * right. right. exact Hk.
Qed.

Local Lemma ps_of_terminals_spec term_to_pos ts t :
  term_to_pos = fst (TermNum.build all_list) ->
  PositiveSet.In (TermNum.find_pos term_to_pos t) (ps_of_terminals term_to_pos ts) <->
  In t ts.
Proof.
  intros ->. unfold ps_of_terminals. rewrite ps_of_terminals_fold. split.
  - intros [(t' & Hin & Heq)|Hempty].
    + apply TermNum.build_find_pos_inj in Heq; [subst t'; exact Hin|apply all_list_forall|apply all_list_forall].
    + exfalso. exact (PositiveSet.empty_spec Hempty).
  - intros Hin. left. exists t. split; [exact Hin|reflexivity].
Qed.

Local Definition add_ps_item
  (prod_to_pos : ProdNum.Map.t positive)
  (acc : prod_items_map) (prod : production) (pos : nat) (lset : PositiveSet.t)
  : prod_items_map :=
  let p_pos := ProdNum.find_pos prod_to_pos prod in
  PositiveMap.add p_pos (add_pos_lset pos lset (find_prod_entries acc p_pos)) acc.

Local Definition fast_state_prod_map
  (term_to_pos : TermNum.Map.t positive) (prod_to_pos : ProdNum.Map.t positive)
  (itms : list item) : prod_items_map :=
  fold_left (fun acc item =>
    add_ps_item prod_to_pos acc
      (prod_item item) (dot_pos_item item)
      (ps_of_terminals term_to_pos (lookaheads_item item))
  ) itms (PositiveMap.empty _).

Local Definition fast_items_map
  (term_to_pos : TermNum.Map.t positive)
  (prod_to_pos : ProdNum.Map.t positive)
  (state_to_pos : StateNum.Map.t positive) : state_items_map :=
  fold_left (fun acc (state : state) =>
    PositiveMap.add (StateNum.find_pos state_to_pos state)
      (fast_state_prod_map term_to_pos prod_to_pos (items_of_state state)) acc
  ) (all_list : list state) (PositiveMap.empty _).

Local Definition cache_ps_sets
  (term_to_pos : TermNum.Map.t positive)
  (lookaheads : positive -> list terminal) (ids : list positive)
  : PositiveMap.t PositiveSet.t :=
  fold_left (fun acc id =>
    PositiveMap.add id (ps_of_terminals term_to_pos (lookaheads id)) acc
  ) ids (PositiveMap.empty _).

Local Definition find_ps_lookaheads
  (term_to_pos : TermNum.Map.t positive)
  (lookaheads : positive -> list terminal)
  (cache : PositiveMap.t PositiveSet.t) (id : positive) : PositiveSet.t :=
  match PositiveMap.find id cache with
  | Some s => s
  | None => ps_of_terminals term_to_pos (lookaheads id)
  end.

Local Definition fast_indexed_state_prod_map
  (term_to_pos : TermNum.Map.t positive) (prod_to_pos : ProdNum.Map.t positive)
  (lookaheads : positive -> list terminal) (cache : PositiveMap.t PositiveSet.t)
  (itms : list (production * nat * positive)) : prod_items_map :=
  fold_left (fun acc '(prod, pos, id) =>
    add_ps_item prod_to_pos acc prod pos (find_ps_lookaheads term_to_pos lookaheads cache id)
  ) itms (PositiveMap.empty _).

Local Definition fast_indexed_items_map
  (lookaheads : positive -> list terminal) (ids : list positive)
  (items : state -> list (production * nat * positive))
  (term_to_pos : TermNum.Map.t positive)
  (prod_to_pos : ProdNum.Map.t positive)
  (state_to_pos : StateNum.Map.t positive) : state_items_map :=
  let cache := cache_ps_sets term_to_pos lookaheads ids in
  fold_left (fun acc (state : state) =>
    PositiveMap.add (StateNum.find_pos state_to_pos state)
      (fast_indexed_state_prod_map term_to_pos prod_to_pos lookaheads cache (items state)) acc
  ) (all_list : list state) (PositiveMap.empty _).

Local Definition add_ps_item_bst
  (prod_bst : bst production)
  (acc : prod_items_map) (prod : production) (pos : nat) (lset : PositiveSet.t)
  : prod_items_map :=
  let p_pos := ProdNum.find_bst prod_bst prod in
  PositiveMap.add p_pos (add_pos_lset pos lset (find_prod_entries acc p_pos)) acc.

Local Lemma add_ps_item_bst_eq prod_to_pos acc prod pos lset :
  add_ps_item_bst (ProdNum.of_map prod_to_pos) acc prod pos lset =
  add_ps_item prod_to_pos acc prod pos lset.
Proof.
  unfold add_ps_item_bst, add_ps_item. rewrite ProdNum.find_bst_correct. reflexivity.
Qed.

Local Definition fast_state_prod_map_bst
  (term_bst : bst terminal) (prod_bst : bst production)
  (itms : list item) : prod_items_map :=
  fold_left (fun acc item =>
    add_ps_item_bst prod_bst acc
      (prod_item item) (dot_pos_item item)
      (ps_of_terminals_bst term_bst (lookaheads_item item))
  ) itms (PositiveMap.empty _).

Local Definition fast_items_map_bst
  (term_bst : bst terminal)
  (prod_bst : bst production)
  (state_bst : bst state) : state_items_map :=
  fold_left (fun acc (state : state) =>
    PositiveMap.add (StateNum.find_bst state_bst state)
      (fast_state_prod_map_bst term_bst prod_bst (items_of_state state)) acc
  ) (all_list : list state) (PositiveMap.empty _).

Local Lemma fast_items_map_bst_eq term_to_pos prod_to_pos state_to_pos :
  fast_items_map_bst (TermNum.of_map term_to_pos) (ProdNum.of_map prod_to_pos)
    (StateNum.of_map state_to_pos) =
  fast_items_map term_to_pos prod_to_pos state_to_pos.
Proof.
  unfold fast_items_map_bst, fast_items_map.
  apply fold_left_ext. intros acc state.
  rewrite StateNum.find_bst_correct. f_equal.
  unfold fast_state_prod_map_bst, fast_state_prod_map.
  apply fold_left_ext. intros acc0 item.
  rewrite add_ps_item_bst_eq ps_of_terminals_bst_eq. reflexivity.
Qed.

Local Definition cache_ps_sets_bst
  (term_bst : bst terminal)
  (lookaheads : positive -> list terminal) (ids : list positive)
  : PositiveMap.t PositiveSet.t :=
  fold_left (fun acc id =>
    PositiveMap.add id (ps_of_terminals_bst term_bst (lookaheads id)) acc
  ) ids (PositiveMap.empty _).

Local Definition find_ps_lookaheads_bst
  (term_bst : bst terminal)
  (lookaheads : positive -> list terminal)
  (cache : PositiveMap.t PositiveSet.t) (id : positive) : PositiveSet.t :=
  match PositiveMap.find id cache with
  | Some s => s
  | None => ps_of_terminals_bst term_bst (lookaheads id)
  end.

Local Definition fast_indexed_state_prod_map_bst
  (term_bst : bst terminal) (prod_bst : bst production)
  (lookaheads : positive -> list terminal) (cache : PositiveMap.t PositiveSet.t)
  (itms : list (production * nat * positive)) : prod_items_map :=
  fold_left (fun acc '(prod, pos, id) =>
    add_ps_item_bst prod_bst acc prod pos (find_ps_lookaheads_bst term_bst lookaheads cache id)
  ) itms (PositiveMap.empty _).

Local Definition fast_indexed_items_map_bst
  (lookaheads : positive -> list terminal) (ids : list positive)
  (items : state -> list (production * nat * positive))
  (term_bst : bst terminal)
  (prod_bst : bst production)
  (state_bst : bst state) : state_items_map :=
  let cache := cache_ps_sets_bst term_bst lookaheads ids in
  fold_left (fun acc (state : state) =>
    PositiveMap.add (StateNum.find_bst state_bst state)
      (fast_indexed_state_prod_map_bst term_bst prod_bst lookaheads cache (items state)) acc
  ) (all_list : list state) (PositiveMap.empty _).

Local Lemma fast_indexed_items_map_bst_eq
  lookaheads ids items term_to_pos prod_to_pos state_to_pos :
  fast_indexed_items_map_bst lookaheads ids items
    (TermNum.of_map term_to_pos) (ProdNum.of_map prod_to_pos) (StateNum.of_map state_to_pos) =
  fast_indexed_items_map lookaheads ids items term_to_pos prod_to_pos state_to_pos.
Proof.
  unfold fast_indexed_items_map_bst, fast_indexed_items_map.
  have Hcache : cache_ps_sets_bst (TermNum.of_map term_to_pos) lookaheads ids =
                cache_ps_sets term_to_pos lookaheads ids.
  { unfold cache_ps_sets_bst, cache_ps_sets.
    apply fold_left_ext. intros acc id. rewrite ps_of_terminals_bst_eq. reflexivity. }
  rewrite Hcache. apply fold_left_ext. intros acc state.
  rewrite StateNum.find_bst_correct. f_equal.
  unfold fast_indexed_state_prod_map_bst, fast_indexed_state_prod_map.
  apply fold_left_ext. intros acc0 [[prod pos] id].
  rewrite add_ps_item_bst_eq. f_equal.
  unfold find_ps_lookaheads_bst, find_ps_lookaheads.
  destruct (PositiveMap.find id _); [reflexivity|apply ps_of_terminals_bst_eq].
Qed.

Local Definition cache_ps_agrees
  (term_to_pos : TermNum.Map.t positive) (lookaheads : positive -> list terminal)
  (cache : PositiveMap.t PositiveSet.t) : Prop :=
  forall id data, PositiveMap.find id cache = Some data ->
    data = ps_of_terminals term_to_pos (lookaheads id).

Local Lemma cache_ps_sets_agrees_aux term_to_pos lookaheads ids acc :
  cache_ps_agrees term_to_pos lookaheads acc ->
  cache_ps_agrees term_to_pos lookaheads
    (fold_left (fun m id => PositiveMap.add id (ps_of_terminals term_to_pos (lookaheads id)) m) ids acc).
Proof.
  induction ids as [|id ids IH] in acc |- *; intros Hacc; simpl; [exact Hacc|].
  apply IH. intros key data Hfind.
  destruct (Pos.eq_dec id key) as [<-|Hne].
  - rewrite PositiveMap.gss in Hfind. now injection Hfind as <-.
  - rewrite (PositiveMap.gso _ _ (not_eq_sym Hne)) in Hfind. exact (Hacc _ _ Hfind).
Qed.

Local Lemma fast_indexed_state_prod_map_correct
  term_to_pos prod_to_pos lookaheads cache items :
  cache_ps_agrees term_to_pos lookaheads cache ->
  fast_indexed_state_prod_map term_to_pos prod_to_pos lookaheads cache items =
  fast_state_prod_map term_to_pos prod_to_pos (map (expand_item lookaheads) items).
Proof.
  intros Hcache.
  unfold fast_indexed_state_prod_map, fast_state_prod_map.
  generalize (PositiveMap.empty (list (nat * PositiveSet.t))).
  induction items as [|[[prod pos] id] rest IH]; intro acc; simpl; [reflexivity|].
  assert (Hset : find_ps_lookaheads term_to_pos lookaheads cache id =
                 ps_of_terminals term_to_pos (lookaheads id)).
  { unfold find_ps_lookaheads. destruct (PositiveMap.find id cache) as [d|] eqn:Hf.
    - exact (Hcache _ _ Hf).
    - reflexivity. }
  rewrite Hset. apply IH.
Qed.

Local Lemma fast_indexed_items_map_correct
  lookaheads ids items term_to_pos prod_to_pos state_to_pos :
  (forall state, items_of_state state = map (expand_item lookaheads) (items state)) ->
  fast_indexed_items_map lookaheads ids items term_to_pos prod_to_pos state_to_pos =
  fast_items_map term_to_pos prod_to_pos state_to_pos.
Proof.
  intros Hitems.
  unfold fast_indexed_items_map, fast_items_map.
  assert (Hcache : cache_ps_agrees term_to_pos lookaheads (cache_ps_sets term_to_pos lookaheads ids)).
  { apply cache_ps_sets_agrees_aux. intros id data H. rewrite PositiveMap.gempty in H. discriminate. }
  generalize (PositiveMap.empty prod_items_map).
  generalize (all_list : list state). intros states.
  induction states as [|st rest IH]; intro acc; simpl; [reflexivity|].
  rewrite (Hitems st) (fast_indexed_state_prod_map_correct _ _ _ _ _ Hcache).
  apply IH.
Qed.

Local Fixpoint first_word_ps
  (term_to_pos : TermNum.Map.t positive)
  (nt_to_pos : NtNum.Map.t positive)
  (first_nterm_ps : PositiveMap.t PositiveSet.t)
  (word : list symbol) : PositiveSet.t :=
  match word with
  | [] => PositiveSet.empty
  | s :: q =>
    let ps := match s with
              | NT nt => find_ps_map first_nterm_ps (NtNum.find_pos nt_to_pos nt)
              | T t => PositiveSet.singleton (TermNum.find_pos term_to_pos t)
              end in
    if nullable_symb s then PositiveSet.union ps (first_word_ps term_to_pos nt_to_pos first_nterm_ps q)
    else ps
  end.

Local Definition add_nt_req (nt_pos : positive) (req : PositiveSet.t)
  (nt_req : PositiveMap.t PositiveSet.t) : PositiveMap.t PositiveSet.t :=
  let prev := find_ps_map nt_req nt_pos in
  PositiveMap.add nt_pos (PositiveSet.union req prev) nt_req.

Inductive step_info :=
| StepEnd
| StepShift (t : terminal) (t_pos : positive)
| StepGoto (nt : nonterminal) (nt_pos : positive) (nullable_rest : bool) (first_rest : PositiveSet.t).

Local Definition find_prod_steps (m : PositiveMap.t (list step_info)) (p_pos : positive) : list step_info :=
  match PositiveMap.find p_pos m with
  | Some steps => steps
  | None => [StepEnd]
  end.

Local Fixpoint nth_step (pos : nat) (steps : list step_info) : step_info :=
  match pos, steps with
  | O, s :: _ => s
  | S pos', _ :: rest => nth_step pos' rest
  | _, [] => StepEnd
  end.

Local Fixpoint build_steps_aux
  (term_bst : bst terminal) (nt_bst : bst nonterminal)
  (first_nterm_ps : PositiveMap.t PositiveSet.t)
  (word : list symbol)
  : list step_info * bool * PositiveSet.t :=
  match word with
  | [] => ([StepEnd], true, PositiveSet.empty)
  | T t :: q =>
    let '(q_steps, _, _) := build_steps_aux term_bst nt_bst first_nterm_ps q in
    let t_pos := TermNum.find_bst term_bst t in
    (StepShift t t_pos :: q_steps, false, PositiveSet.singleton t_pos)
  | NT nt :: q =>
    let '(q_steps, q_null, q_first) := build_steps_aux term_bst nt_bst first_nterm_ps q in
    let nt_pos := NtNum.find_bst nt_bst nt in
    let sym_first := find_ps_map first_nterm_ps nt_pos in
    let step := StepGoto nt nt_pos q_null q_first in
    if nullable_nterm nt then
      (step :: q_steps, q_null, PositiveSet.union sym_first q_first)
    else
      (step :: q_steps, false, sym_first)
  end.

Local Definition check_end_reduce_ok
  (pos_to_term : PositiveMap.t terminal)
  (pos_to_prod : PositiveMap.t production)
  (act : action) (p_pos : positive) (lset : PositiveSet.t) : bool :=
  match PositiveMap.find p_pos pos_to_prod with
  | None => false
  | Some prod =>
    match act with
    | Default_reduce_act p => compare_eqb p prod
    | Lookahead_act awt =>
      pset_pmap_forallb (fun t =>
        match awt t with
        | Reduce_act p => compare_eqb p prod
        | _ => false
        end) lset pos_to_term
    end
  end.

Local Definition cache_map := PositiveMap.t (option prod_items_map).
Local Definition step_state := (PositiveMap.t PositiveSet.t * cache_map * cache_map)%type.

Local Definition check_single_entry
  (pos_to_term : PositiveMap.t terminal)
  (pos_to_prod : PositiveMap.t production)
  (state_bst : bst state)
  (sim : state_items_map)
  (s : state) (act : action) (p_pos : positive) (steps : list step_info)
  (st : step_state) (entry : nat * PositiveSet.t)
  : option step_state :=
  let '(nt_req, shift_cache, goto_cache) := st in
  let '(pos, lset) := entry in
  match nth_step pos steps with
  | StepEnd =>
    if check_end_reduce_ok pos_to_term pos_to_prod act p_pos lset then Some st else None
  | StepShift t t_pos =>
    let '(res, shift_cache') :=
      match PositiveMap.find t_pos shift_cache with
      | Some cached => (cached, shift_cache)
      | None =>
        let computed :=
          match act with
          | Lookahead_act awp =>
            match awp t with
            | Shift_act s2 _ => Some (find_state_map sim (StateNum.find_bst state_bst s2))
            | _ => None
            end
          | _ => None
          end in
        (computed, PositiveMap.add t_pos computed shift_cache)
      end in
    match res with
    | Some s2_pm =>
      if PositiveSet.subset lset (find_pos_lset (S pos) (find_prod_entries s2_pm p_pos))
      then Some (nt_req, shift_cache', goto_cache)
      else None
    | None => None
    end
  | StepGoto nt nt_pos nullable_rest first_rest =>
    let '(res, goto_cache') :=
      match PositiveMap.find nt_pos goto_cache with
      | Some cached => (cached, goto_cache)
      | None =>
        let computed :=
          match goto_table s nt with
          | Some (exist _ s2 _) => Some (find_state_map sim (StateNum.find_bst state_bst s2))
          | None => None
          end in
        (computed, PositiveMap.add nt_pos computed goto_cache)
      end in
    match res with
    | Some s2_pm =>
      if PositiveSet.subset lset (find_pos_lset (S pos) (find_prod_entries s2_pm p_pos)) then
        let req :=
          if nullable_rest then
            match first_rest with
            | PositiveSet.Leaf => lset
            | _ => PositiveSet.union lset first_rest
            end
          else first_rest in
        Some (add_nt_req nt_pos req nt_req, shift_cache, goto_cache')
      else None
    | None => None
    end
  end.

Local Fixpoint check_prod_entries_list {A : Type}
  (step : A -> nat * PositiveSet.t -> option A)
  (entries : list (nat * PositiveSet.t))
  (acc : A)
  : option A :=
  match entries with
  | [] => Some acc
  | e :: rest =>
    match step acc e with
    | None => None
    | Some acc' => check_prod_entries_list step rest acc'
    end
  end.

Local Definition check_nt_req_entry
  (prod_index : PositiveMap.t (list (production * positive)))
  (s_prod_map : prod_items_map)
  (nt_pos : positive) (req_ps : PositiveSet.t) : bool :=
  forallb (fun '(_, p_pos) =>
    PositiveSet.subset req_ps (find_pos_lset 0 (find_prod_entries s_prod_map p_pos)))
    (find_prod_index prod_index nt_pos).

Local Definition check_state_fast
  (pos_to_term : PositiveMap.t terminal)
  (pos_to_prod : PositiveMap.t production)
  (state_bst : bst state)
  (prod_steps : PositiveMap.t (list step_info))
  (prod_index : PositiveMap.t (list (production * positive)))
  (sim : state_items_map) (s : state) : bool :=
  let s_prod_map := find_state_map sim (StateNum.find_bst state_bst s) in
  let act := action_table s in
  match pmap_fold_short
          (fun p_pos entries st =>
            let steps := find_prod_steps prod_steps p_pos in
            check_prod_entries_list
              (check_single_entry pos_to_term pos_to_prod
                 state_bst sim s act p_pos steps)
              entries st)
          s_prod_map (PositiveMap.empty _, PositiveMap.empty _, PositiveMap.empty _) with
  | None => false
  | Some (final_nt_req, _, _) =>
    pmap_forallb_k (check_nt_req_entry prod_index s_prod_map) final_nt_req
  end.

Local Definition check_first_stable_ps
  (nt_bst : bst nonterminal)
  (prod_bst : bst production)
  (first_nterm_ps : PositiveMap.t PositiveSet.t)
  (prod_first : PositiveMap.t PositiveSet.t) : bool :=
  forallb (fun p =>
    PositiveSet.subset
      (find_ps_map prod_first (ProdNum.find_bst prod_bst p))
      (find_ps_map first_nterm_ps (NtNum.find_bst nt_bst (prod_lhs p)))) all_list.

Local Definition check_start_future_ps
  (nt_bst : bst nonterminal)
  (state_bst : bst state)
  (all_terms_ps : PositiveSet.t)
  (prod_index : PositiveMap.t (list (production * positive)))
  (sim : state_items_map) : bool :=
  forallb (fun (init : initstate) =>
    let init_pm := find_state_map sim (StateNum.find_bst state_bst (Init init)) in
    let prods := find_prod_index prod_index (NtNum.find_bst nt_bst (start_nt init)) in
    forallb (fun '(_, p_pos) =>
      PositiveSet.subset all_terms_ps (find_pos_lset 0 (find_prod_entries init_pm p_pos)))
      prods) all_list.

Local Definition run_with_numbering
  (build_sim : bst terminal -> bst production -> bst state -> state_items_map)
  : bool :=
  let '(term_to_pos, pos_to_term) := TermNum.build all_list in
  let '(nt_to_pos, _) := NtNum.build all_list in
  let '(prod_to_pos, pos_to_prod) := ProdNum.build all_list in
  let '(state_to_pos, _) := StateNum.build all_list in
  let term_bst := TermNum.of_map term_to_pos in
  let nt_bst := NtNum.of_map nt_to_pos in
  let prod_bst := ProdNum.of_map prod_to_pos in
  let state_bst := StateNum.of_map state_to_pos in
  let all_terms_ps := ps_of_terminals_bst term_bst all_list in
  let first_nterm_ps :=
    fold_left (fun acc nt =>
      PositiveMap.add (NtNum.find_bst nt_bst nt)
        (ps_of_terminals_bst term_bst (first_nterm nt)) acc
    ) all_list (PositiveMap.empty _) in
  let '(prod_steps, prod_first) :=
    fold_left (fun '(steps_acc, fst_acc) p =>
      let p_pos := ProdNum.find_bst prod_bst p in
      let '(steps, _, fst_ps) :=
        build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev p)) in
      (PositiveMap.add p_pos steps steps_acc,
       PositiveMap.add p_pos fst_ps fst_acc)
    ) all_list (PositiveMap.empty _, PositiveMap.empty _) in
  let prod_index :=
    fold_left (fun acc p =>
      let nt_pos := NtNum.find_bst nt_bst (prod_lhs p) in
      let p_pos := ProdNum.find_bst prod_bst p in
      PositiveMap.add nt_pos ((p, p_pos) :: find_prod_index acc nt_pos) acc
    ) all_list (PositiveMap.empty _) in
  let sim := build_sim term_bst prod_bst state_bst in
  (check_nullable_stable tt &&
   check_first_stable_ps nt_bst prod_bst first_nterm_ps prod_first &&
   check_start_future_ps nt_bst state_bst all_terms_ps prod_index sim &&
   check_start_goto tt &&
   forallb (check_state_fast pos_to_term pos_to_prod state_bst
              prod_steps prod_index sim) all_list)%bool.

Local Lemma run_with_numbering_ext b1 b2 :
  (forall tb pb sb, b1 tb pb sb = b2 tb pb sb) ->
  run_with_numbering b1 = run_with_numbering b2.
Proof.
  intros Hext. unfold run_with_numbering.
  destruct (TermNum.build all_list), (NtNum.build all_list),
    (ProdNum.build all_list), (StateNum.build all_list).
  rewrite Hext. reflexivity.
Qed.

Local Lemma fold_left_pmap_overwrite {A B : Type} `{HFin : Finite A}
  (key : A -> positive) (val : A -> B)
  (Hinj : forall x y, In x all_list -> In y all_list -> key x = key y -> x = y)
  xs (Hxs : forall x, In x xs -> In x all_list)
  acc (x : A) :
  In x all_list ->
  (In x xs \/ PositiveMap.find (key x) acc = Some (val x)) ->
  PositiveMap.find (key x)
    (fold_left (fun m y => PositiveMap.add (key y) (val y) m) xs acc) =
  Some (val x).
Proof.
  induction xs as [|y rest IH] in Hxs, acc |- *; intros Hx [H|H]; simpl.
  - contradiction.
  - exact H.
  - apply IH; [intros; apply Hxs; right; assumption|exact Hx|].
    destruct H as [<-|Hin].
    + right. apply PositiveMap.gss.
    + destruct (Pos.eq_dec (key y) (key x)) as [Heq|Hne].
      * apply Hinj in Heq; [|apply Hxs; left; reflexivity|exact Hx]. subst y.
        right. apply PositiveMap.gss.
      * left. exact Hin.
  - apply IH; [intros; apply Hxs; right; assumption|exact Hx|].
    right. destruct (Pos.eq_dec (key y) (key x)) as [Heq|Hne].
    + apply Hinj in Heq; [|apply Hxs; left; reflexivity|exact Hx]. subst y.
      apply PositiveMap.gss.
    + rewrite (PositiveMap.gso _ _ (not_eq_sym Hne)). exact H.
Qed.

Local Lemma prod_index_step_mono nt_to_pos prod_to_pos acc p k x :
  In x (find_prod_index acc k) ->
  In x (find_prod_index
          (let nt_pos := NtNum.find_pos nt_to_pos (prod_lhs p) in
           let p_pos := ProdNum.find_pos prod_to_pos p in
           PositiveMap.add nt_pos ((p, p_pos) :: find_prod_index acc nt_pos) acc) k).
Proof.
  intros Hin. unfold find_prod_index at 1.
  destruct (Pos.eq_dec (NtNum.find_pos nt_to_pos (prod_lhs p)) k) as [<-|Hne].
  - rewrite PositiveMap.gss. right. exact Hin.
  - rewrite (PositiveMap.gso _ _ (not_eq_sym Hne)). exact Hin.
Qed.

Local Lemma prod_index_fold_mono nt_to_pos prod_to_pos ps acc k x :
  In x (find_prod_index acc k) ->
  In x (find_prod_index
          (fold_left (fun acc p =>
            let nt_pos := NtNum.find_pos nt_to_pos (prod_lhs p) in
            let p_pos := ProdNum.find_pos prod_to_pos p in
            PositiveMap.add nt_pos ((p, p_pos) :: find_prod_index acc nt_pos) acc) ps acc) k).
Proof.
  induction ps as [|p rest IH] in acc |- *; simpl; [auto|].
  intros Hin. apply IH, prod_index_step_mono, Hin.
Qed.

Local Lemma prod_index_in nt_to_pos prod_to_pos ps acc p :
  In p ps ->
  In (p, ProdNum.find_pos prod_to_pos p)
    (find_prod_index
       (fold_left (fun acc q =>
         let nt_pos := NtNum.find_pos nt_to_pos (prod_lhs q) in
         let p_pos := ProdNum.find_pos prod_to_pos q in
         PositiveMap.add nt_pos ((q, p_pos) :: find_prod_index acc nt_pos) acc) ps acc)
       (NtNum.find_pos nt_to_pos (prod_lhs p))).
Proof.
  induction ps as [|q rest IH] in acc |- *; simpl; intros Hin; [contradiction|].
  destruct Hin as [<-|Hin].
  - apply prod_index_fold_mono.
    unfold find_prod_index at 1. rewrite PositiveMap.gss. left. reflexivity.
  - apply (IH _ Hin).
Qed.

Local Lemma terminal_set_lookaheads_fold ts acc t :
  TerminalSet.In t (fold_left (fun s u => TerminalSet.add u s) ts acc) <->
  In t ts \/ TerminalSet.In t acc.
Proof.
  induction ts as [|u rest IH] in acc |- *; simpl.
  - split; [right; assumption|intros [[]|H]; exact H].
  - rewrite IH. split.
    + intros [Hin|Hadd].
      * left. right. exact Hin.
      * destruct (TerminalOrderedType.eq_dec u t) as [Heq|Hne].
        -- apply compare_eq in Heq. subst u. left. left. reflexivity.
        -- right. exact (TerminalSet.add_3 Hne Hadd).
    + intros [[<-|Hin]|Hacc].
      * right. apply TerminalSet.add_1, TerminalOrderedType.eq_refl.
      * left. exact Hin.
      * right. exact (TerminalSet.add_2 _ Hacc).
Qed.

Local Lemma items_map_inner_spec st0 itms acc st prod pos t :
  TerminalSet.In t
    (find_items_map
       (fold_left (fun m item =>
         let key := (st0, prod_item item, dot_pos_item item) in
         let data := fold_left (fun s u => TerminalSet.add u s) (lookaheads_item item) TerminalSet.empty in
         match StateProdPosMap.find key m with
         | Some x => StateProdPosMap.add key (TerminalSet.union data x) m
         | None => StateProdPosMap.add key data m
         end) itms acc) st prod pos) <->
  TerminalSet.In t (find_items_map acc st prod pos) \/
  (st = st0 /\
   exists item, In item itms /\ prod_item item = prod /\ dot_pos_item item = pos /\
     In t (lookaheads_item item)).
Proof.
  induction itms as [|item rest IH] in acc |- *; simpl.
  - split; [left; assumption|intros [H|( _ & item & [] & _ )]; exact H].
  - rewrite IH.
    set (key := (st0, prod_item item, dot_pos_item item)).
    set (data := fold_left (fun s u => TerminalSet.add u s) (lookaheads_item item) TerminalSet.empty).
    assert (Hcur :
      TerminalSet.In t
        (find_items_map
           (match StateProdPosMap.find key acc with
            | Some x => StateProdPosMap.add key (TerminalSet.union data x) acc
            | None => StateProdPosMap.add key data acc
            end) st prod pos) <->
      TerminalSet.In t (find_items_map acc st prod pos) \/
      (st = st0 /\ prod_item item = prod /\ dot_pos_item item = pos /\ In t (lookaheads_item item))).
    { unfold find_items_map.
      destruct (StateProdPosOrderedType.eq_dec key (st, prod, pos)) as [Heq|Hne].
      - assert (Heq' := Heq). apply compare_eq in Heq'.
        unfold key in Heq'. injection Heq' as Hst Hprod Hpos. subst st0 prod pos.
        unfold key in *.
        destruct (StateProdPosMap.find (st, prod_item item, dot_pos_item item) acc) as [x|] eqn:Hacc.
        + rewrite (StateProdPosMapFacts.add_eq_o _ _ Heq).
          split.
          * intros [Ht|Ht]%TerminalSet.union_1; [right|left; exact Ht].
            apply terminal_set_lookaheads_fold in Ht as [Hin|Hemp].
            -- repeat split; auto.
            -- exfalso. exact (TerminalSet.empty_1 Hemp).
          * intros [Ht|(_ & _ & _ & Hin)].
            -- exact (TerminalSet.union_3 _ Ht).
            -- apply TerminalSet.union_2, terminal_set_lookaheads_fold. left. exact Hin.
        + rewrite (StateProdPosMapFacts.add_eq_o _ _ Heq).
          split.
          * intros Ht. right. apply terminal_set_lookaheads_fold in Ht as [Hin|Hemp].
            -- repeat split; auto.
            -- exfalso. exact (TerminalSet.empty_1 Hemp).
          * intros [Hemp|(_ & _ & _ & Hin)].
            -- exfalso. exact (TerminalSet.empty_1 Hemp).
            -- apply terminal_set_lookaheads_fold. left. exact Hin.
      - assert (Hdiff :
          StateProdPosMap.find (st, prod, pos)
            (match StateProdPosMap.find key acc with
             | Some x => StateProdPosMap.add key (TerminalSet.union data x) acc
             | None => StateProdPosMap.add key data acc
             end) = StateProdPosMap.find (st, prod, pos) acc).
        { destruct (StateProdPosMap.find key acc);
            apply StateProdPosMapFacts.add_neq_o; exact Hne. }
        rewrite Hdiff. split; [left; assumption|].
        intros [Ht|(<- & <- & <- & _)]; [exact Ht|].
        exfalso. apply Hne, StateProdPosOrderedType.eq_refl. }
    rewrite Hcur. split.
    + intros [[Ht|(-> & Hp & Hd & Hin)]|(-> & it & Hit & Hp & Hd & Hin)].
      * left. exact Ht.
      * right. split; [reflexivity|]. exists item. repeat split; [left; reflexivity|exact Hp|exact Hd|exact Hin].
      * right. split; [reflexivity|]. exists it. repeat split; [right; exact Hit|exact Hp|exact Hd|exact Hin].
    + intros [Ht|(-> & it & [<-|Hit] & Hp & Hd & Hin)].
      * left. left. exact Ht.
      * left. right. repeat split; auto.
      * right. split; [reflexivity|]. exists it. repeat split; auto.
Qed.

Local Lemma items_map_outer_spec states acc st prod pos t :
  TerminalSet.In t
    (find_items_map
       (fold_left (fun m state =>
         fold_left (fun m item =>
           let key := (state, prod_item item, dot_pos_item item) in
           let data := fold_left (fun s u => TerminalSet.add u s) (lookaheads_item item) TerminalSet.empty in
           match StateProdPosMap.find key m with
           | Some x => StateProdPosMap.add key (TerminalSet.union data x) m
           | None => StateProdPosMap.add key data m
           end) (items_of_state state) m) states acc) st prod pos) <->
  TerminalSet.In t (find_items_map acc st prod pos) \/
  (In st states /\
   exists item, In item (items_of_state st) /\ prod_item item = prod /\ dot_pos_item item = pos /\
     In t (lookaheads_item item)).
Proof.
  induction states as [|s0 rest IH] in acc |- *; simpl.
  - split; [left; assumption|intros [H|([] & _)]; exact H].
  - rewrite IH items_map_inner_spec. split.
    + intros [[Ht|(-> & Hex)]|(Hin & Hex)].
      * left. exact Ht.
      * right. split; [left; reflexivity|exact Hex].
      * right. split; [right; exact Hin|exact Hex].
    + intros [Ht|([<-|Hin] & Hex)].
      * left. left. exact Ht.
      * left. right. split; [reflexivity|exact Hex].
      * right. split; [exact Hin|exact Hex].
Qed.

Local Lemma items_map_iff_in_items st prod pos t :
  TerminalSet.In t (find_items_map (items_map ()) st prod pos) <->
  exists item, In item (items_of_state st) /\ prod_item item = prod /\ dot_pos_item item = pos /\
    In t (lookaheads_item item).
Proof.
  unfold items_map. rewrite items_map_outer_spec.
  unfold find_items_map at 1. rewrite StateProdPosMapFacts.empty_o. split.
  - intros [Hemp|(_ & Hex)]; [exfalso; exact (TerminalSet.empty_1 Hemp)|exact Hex].
  - intros Hex. right. split; [apply all_list_forall|exact Hex].
Qed.

Local Lemma fast_state_prod_map_fold_spec term_to_pos prod_to_pos itms acc prod pos t :
  term_to_pos = fst (TermNum.build all_list) ->
  prod_to_pos = fst (ProdNum.build all_list) ->
  PositiveSet.In (TermNum.find_pos term_to_pos t)
    (find_pos_lset pos (find_prod_entries
       (fold_left (fun m item =>
         add_ps_item prod_to_pos m (prod_item item) (dot_pos_item item)
           (ps_of_terminals term_to_pos (lookaheads_item item))) itms acc)
       (ProdNum.find_pos prod_to_pos prod))) <->
  PositiveSet.In (TermNum.find_pos term_to_pos t)
    (find_pos_lset pos (find_prod_entries acc (ProdNum.find_pos prod_to_pos prod))) \/
  exists item, In item itms /\ prod_item item = prod /\ dot_pos_item item = pos /\
    In t (lookaheads_item item).
Proof.
  intros Htp Hpp.
  induction itms as [|item rest IH] in acc |- *; simpl.
  - split; [left; assumption|intros [H|(item & [] & _)]; exact H].
  - rewrite IH.
    assert (Hcur :
      PositiveSet.In (TermNum.find_pos term_to_pos t)
        (find_pos_lset pos (find_prod_entries
          (add_ps_item prod_to_pos acc (prod_item item) (dot_pos_item item)
            (ps_of_terminals term_to_pos (lookaheads_item item)))
          (ProdNum.find_pos prod_to_pos prod))) <->
      PositiveSet.In (TermNum.find_pos term_to_pos t)
        (find_pos_lset pos (find_prod_entries acc (ProdNum.find_pos prod_to_pos prod))) \/
      (prod_item item = prod /\ dot_pos_item item = pos /\ In t (lookaheads_item item))).
    { unfold add_ps_item, find_prod_entries at 1.
      destruct (Pos.eq_dec (ProdNum.find_pos prod_to_pos (prod_item item))
                           (ProdNum.find_pos prod_to_pos prod)) as [Heq|Hne].
      - rewrite -Heq PositiveMap.gss.
        assert (Hpeq : prod_item item = prod).
        { rewrite Hpp in Heq.
          exact (ProdNum.build_find_pos_inj all_list _ _ (all_list_forall _) (all_list_forall _) Heq). }
        destruct (Nat.eq_dec (dot_pos_item item) pos) as [<-|Hpne].
        + rewrite find_pos_lset_add_same (ps_of_terminals_spec _ _ _ Htp) Heq.
          split; [intros [Hin|Hold]; [right; repeat split; auto|left; exact Hold]|].
          intros [Hold|(_ & _ & Hin)]; [right; exact Hold|left; exact Hin].
        + rewrite (find_pos_lset_add_other _ _ _ _ (not_eq_sym Hpne)) Heq.
          split; [left; assumption|intros [Hold|(_ & Hcon & _)]; [exact Hold|contradiction]].
      - rewrite (PositiveMap.gso _ _ (not_eq_sym Hne)). split; [left; assumption|].
        intros [Hold|(Hpeq & _)]; [exact Hold|].
        exfalso. apply Hne. rewrite Hpeq. reflexivity. }
    rewrite Hcur. split.
    + intros [[Hold|(Hp & Hd & Hin)]|(it & Hit & Hp & Hd & Hin)].
      * left. exact Hold.
      * right. exists item. repeat split; [left; reflexivity|exact Hp|exact Hd|exact Hin].
      * right. exists it. repeat split; [right; exact Hit|exact Hp|exact Hd|exact Hin].
    + intros [Hold|(it & [<-|Hit] & Hp & Hd & Hin)].
      * left. left. exact Hold.
      * left. right. repeat split; auto.
      * right. exists it. repeat split; auto.
Qed.

Local Lemma fast_items_map_iff_items_map term_to_pos prod_to_pos state_to_pos st prod pos t :
  term_to_pos = fst (TermNum.build all_list) ->
  prod_to_pos = fst (ProdNum.build all_list) ->
  state_to_pos = fst (StateNum.build all_list) ->
  PositiveSet.In (TermNum.find_pos term_to_pos t)
    (find_pos_lset pos (find_prod_entries
       (find_state_map (fast_items_map term_to_pos prod_to_pos state_to_pos)
          (StateNum.find_pos state_to_pos st))
       (ProdNum.find_pos prod_to_pos prod))) <->
  TerminalSet.In t (find_items_map (items_map ()) st prod pos).
Proof.
  intros Htp Hpp Hsp.
  rewrite items_map_iff_in_items.
  assert (Hst :
    PositiveMap.find (StateNum.find_pos state_to_pos st)
      (fast_items_map term_to_pos prod_to_pos state_to_pos) =
    Some (fast_state_prod_map term_to_pos prod_to_pos (items_of_state st))).
  { unfold fast_items_map.
    apply (fold_left_pmap_overwrite
             (StateNum.find_pos state_to_pos)
             (fun s => fast_state_prod_map term_to_pos prod_to_pos (items_of_state s))).
    - intros x y Hx Hy Heq. rewrite Hsp in Heq.
      exact (StateNum.build_find_pos_inj all_list _ _ Hx Hy Heq).
    - intros; apply all_list_forall.
    - apply all_list_forall.
    - left. apply all_list_forall. }
  unfold find_state_map. rewrite Hst.
  unfold fast_state_prod_map.
  rewrite (fast_state_prod_map_fold_spec _ _ _ _ _ _ _ Htp Hpp).
  unfold find_prod_entries at 1. rewrite PositiveMap.gempty. simpl. split.
  - intros [Hemp|Hex]; [exfalso; exact (PositiveSet.empty_spec Hemp)|exact Hex].
  - intros Hex. right. exact Hex.
Qed.

Local Lemma first_nterm_ps_iff term_to_pos nt_to_pos first_nterm_ps nt t :
  term_to_pos = fst (TermNum.build all_list) ->
  nt_to_pos = fst (NtNum.build all_list) ->
  first_nterm_ps =
    fold_left (fun acc n =>
      PositiveMap.add (NtNum.find_pos nt_to_pos n)
        (ps_of_terminals term_to_pos (first_nterm n)) acc) all_list (PositiveMap.empty _) ->
  PositiveSet.In (TermNum.find_pos term_to_pos t)
    (find_ps_map first_nterm_ps (NtNum.find_pos nt_to_pos nt)) <->
  TerminalSet.In t (first_nterm_set nt).
Proof.
  intros Htp Hnp ->.
  assert (Hfind :
    PositiveMap.find (NtNum.find_pos nt_to_pos nt)
      (fold_left (fun acc n =>
        PositiveMap.add (NtNum.find_pos nt_to_pos n)
          (ps_of_terminals term_to_pos (first_nterm n)) acc) all_list (PositiveMap.empty _)) =
    Some (ps_of_terminals term_to_pos (first_nterm nt))).
  { apply (fold_left_pmap_overwrite (NtNum.find_pos nt_to_pos)
             (fun n => ps_of_terminals term_to_pos (first_nterm n))).
    - intros x y Hx Hy Heq. rewrite Hnp in Heq.
      exact (NtNum.build_find_pos_inj all_list _ _ Hx Hy Heq).
    - intros; apply all_list_forall.
    - apply all_list_forall.
    - left. apply all_list_forall. }
  unfold find_ps_map. rewrite Hfind (ps_of_terminals_spec _ _ _ Htp).
  unfold first_nterm_set. rewrite terminal_set_lookaheads_fold. split.
  - intros Hin. left. exact Hin.
  - intros [Hin|Hemp]; [exact Hin|exfalso; exact (TerminalSet.empty_1 Hemp)].
Qed.

Local Lemma first_word_ps_iff term_to_pos nt_to_pos first_nterm_ps word t :
  term_to_pos = fst (TermNum.build all_list) ->
  nt_to_pos = fst (NtNum.build all_list) ->
  first_nterm_ps =
    fold_left (fun acc n =>
      PositiveMap.add (NtNum.find_pos nt_to_pos n)
        (ps_of_terminals term_to_pos (first_nterm n)) acc) all_list (PositiveMap.empty _) ->
  PositiveSet.In (TermNum.find_pos term_to_pos t)
    (first_word_ps term_to_pos nt_to_pos first_nterm_ps word) <->
  TerminalSet.In t (first_word_set word).
Proof.
  intros Htp Hnp Hfn.
  induction word as [|s q IH]; simpl.
  - split; intros Hemp; exfalso; [exact (PositiveSet.empty_spec Hemp)|exact (TerminalSet.empty_1 Hemp)].
  - have Hs :
      PositiveSet.In (TermNum.find_pos term_to_pos t)
        (match s with
         | NT nt => find_ps_map first_nterm_ps (NtNum.find_pos nt_to_pos nt)
         | T t0 => PositiveSet.singleton (TermNum.find_pos term_to_pos t0)
         end) <->
      TerminalSet.In t (first_symb_set s).
    { destruct s as [t0|nt]; simpl.
      - rewrite PositiveSet.singleton_spec. split.
        + intros Heq. rewrite Htp in Heq.
          apply TermNum.build_find_pos_inj in Heq; [subst t0; apply TerminalSet.singleton_2, TerminalOrderedType.eq_refl|apply all_list_forall|apply all_list_forall].
        + intros Heq%TerminalSet.singleton_1%compare_eq. subst t0. reflexivity.
      - exact (first_nterm_ps_iff term_to_pos nt_to_pos first_nterm_ps nt t Htp Hnp Hfn). }
    destruct (nullable_symb s).
    + rewrite PositiveSet.union_spec Hs IH. split.
      * intros [H1|H2]; [apply TerminalSet.union_2|apply TerminalSet.union_3]; assumption.
      * intros [H1|H2]%TerminalSet.union_1; [left|right]; assumption.
    + exact Hs.
Qed.

Local Definition nt_req_sub (m1 m2 : PositiveMap.t PositiveSet.t) : Prop :=
  forall k s1, PositiveMap.find k m1 = Some s1 ->
    exists s2, PositiveMap.find k m2 = Some s2 /\ PositiveSet.Subset s1 s2.

Local Lemma nt_req_sub_refl m : nt_req_sub m m.
Proof. intros k s1 H. exists s1. split; [exact H|intros ? ?; assumption]. Qed.

Local Lemma nt_req_sub_trans m1 m2 m3 :
  nt_req_sub m1 m2 -> nt_req_sub m2 m3 -> nt_req_sub m1 m3.
Proof.
  intros H12 H23 k s1 Hk.
  destruct (H12 k s1 Hk) as (s2 & Hs2 & Hsub12).
  destruct (H23 k s2 Hs2) as (s3 & Hs3 & Hsub23).
  exists s3. split; [exact Hs3|intros ? ?; auto].
Qed.

Local Lemma add_nt_req_sub nt_pos req nt_req :
  nt_req_sub nt_req (add_nt_req nt_pos req nt_req) /\
  exists s2, PositiveMap.find nt_pos (add_nt_req nt_pos req nt_req) = Some s2 /\
    PositiveSet.Subset req s2.
Proof.
  unfold add_nt_req. split.
  - intros k s1 Hk. destruct (Pos.eq_dec nt_pos k) as [<-|Hne].
    + rewrite PositiveMap.gss. eexists. split; [reflexivity|].
      intros x Hx. apply PositiveSet.union_spec. right.
      unfold find_ps_map. rewrite Hk. exact Hx.
    + rewrite (PositiveMap.gso _ _ (not_eq_sym Hne)). exists s1. split; [exact Hk|intros ? ?; assumption].
  - rewrite PositiveMap.gss. eexists. split; [reflexivity|].
    intros x Hx. apply PositiveSet.union_spec. left. exact Hx.
Qed.

Local Definition step_matches
  (term_to_pos : TermNum.Map.t positive)
  (nt_to_pos : NtNum.Map.t positive)
  (first_nterm_ps : PositiveMap.t PositiveSet.t)
  (st : step_info) (fut : list symbol) : Prop :=
  match st, fut with
  | StepEnd, [] => True
  | StepShift t t_pos, T t' :: _ => t = t' /\ t_pos = TermNum.find_pos term_to_pos t
  | StepGoto nt nt_pos nul_r fst_r, NT nt' :: q =>
    nt = nt' /\
    nt_pos = NtNum.find_pos nt_to_pos nt /\
    nul_r = nullable_word q /\
    fst_r = first_word_ps term_to_pos nt_to_pos first_nterm_ps q
  | _, _ => False
  end.

Local Definition step_wf
  (term_to_pos : TermNum.Map.t positive)
  (nt_to_pos : NtNum.Map.t positive)
  (st : step_info) : Prop :=
  match st with
  | StepEnd => True
  | StepShift t t_pos => t_pos = TermNum.find_pos term_to_pos t
  | StepGoto nt nt_pos _ _ => nt_pos = NtNum.find_pos nt_to_pos nt
  end.

Local Lemma nth_step_wf term_to_pos nt_to_pos steps pos :
  Forall (step_wf term_to_pos nt_to_pos) steps ->
  step_wf term_to_pos nt_to_pos (nth_step pos steps).
Proof.
  induction steps as [|s rest IH] in pos |- *; intros Hfa; destruct pos; simpl.
  - exact I.
  - exact I.
  - inversion Hfa; subst; assumption.
  - inversion Hfa; subst; apply IH; assumption.
Qed.

Local Lemma build_steps_aux_spec term_to_pos nt_to_pos first_nterm_ps word steps nul fst_ps :
  build_steps_aux (TermNum.of_map term_to_pos) (NtNum.of_map nt_to_pos) first_nterm_ps word =
  (steps, nul, fst_ps) ->
  nul = nullable_word word /\
  fst_ps = first_word_ps term_to_pos nt_to_pos first_nterm_ps word /\
  Forall (step_wf term_to_pos nt_to_pos) steps /\
  forall pos, step_matches term_to_pos nt_to_pos first_nterm_ps (nth_step pos steps) (drop_symbols pos word).
Proof.
  induction word as [|s q IH] in steps, nul, fst_ps |- *; intros Hrun; simpl in Hrun.
  - injection Hrun as <- <- <-.
    repeat split; [constructor; [exact I|constructor]|].
    intros pos; destruct pos as [|[|?]]; simpl; exact I.
  - destruct (build_steps_aux (TermNum.of_map term_to_pos) (NtNum.of_map nt_to_pos) first_nterm_ps q)
      as [[q_steps q_null] q_first] eqn:Eq.
    destruct (IH _ _ _ eq_refl) as (IHnull & IHfst & IHwf & IHpos).
    destruct s as [t|nt].
    + injection Hrun as <- <- <-.
      rewrite TermNum.find_bst_correct. repeat split; try reflexivity.
      * constructor; [simpl; reflexivity|exact IHwf].
      * intros pos. destruct pos as [|pos']; simpl; [split; reflexivity|exact (IHpos pos')].
    + rewrite NtNum.find_bst_correct in Hrun.
      assert (Hwf_head : step_wf term_to_pos nt_to_pos
        (StepGoto nt (NtNum.find_pos nt_to_pos nt) q_null q_first)) by (simpl; reflexivity).
      destruct (nullable_nterm nt) eqn:Hnt; injection Hrun as <- <- <-; simpl.
      * repeat split.
        -- rewrite Hnt. exact IHnull.
        -- rewrite Hnt IHfst. reflexivity.
        -- constructor; [exact Hwf_head|exact IHwf].
        -- intros pos. destruct pos as [|pos']; simpl; [repeat split; assumption|exact (IHpos pos')].
      * repeat split.
        -- rewrite Hnt. reflexivity.
        -- rewrite Hnt. reflexivity.
        -- constructor; [exact Hwf_head|exact IHwf].
        -- intros pos. destruct pos as [|pos']; simpl; [repeat split; assumption|exact (IHpos pos')].
Qed.

Local Lemma fast_validator_sound :
  run_with_numbering fast_items_map_bst = true -> complete.
Proof.
  unfold run_with_numbering.
  destruct (TermNum.build all_list) as [term_to_pos pos_to_term] eqn:Hterm_num.
  destruct (NtNum.build all_list) as [nt_to_pos _pos_to_nt] eqn:Hnt_num.
  destruct (ProdNum.build all_list) as [prod_to_pos pos_to_prod] eqn:Hprod_num.
  destruct (StateNum.build all_list) as [state_to_pos _pos_to_state] eqn:Hstate_num.
  have Htp : term_to_pos = fst (TermNum.build all_list) by rewrite Hterm_num.
  have Hpt : pos_to_term = snd (TermNum.build all_list) by rewrite Hterm_num.
  have Hnp : nt_to_pos = fst (NtNum.build all_list) by rewrite Hnt_num.
  have Hpp : prod_to_pos = fst (ProdNum.build all_list) by rewrite Hprod_num.
  have Hpp_from : pos_to_prod = snd (ProdNum.build all_list) by rewrite Hprod_num.
  have Hsp : state_to_pos = fst (StateNum.build all_list) by rewrite Hstate_num.
  set (term_bst := TermNum.of_map term_to_pos).
  set (nt_bst := NtNum.of_map nt_to_pos).
  set (prod_bst := ProdNum.of_map prod_to_pos).
  set (state_bst := StateNum.of_map state_to_pos).
  set (all_terms_ps := ps_of_terminals_bst term_bst all_list).
  set (first_nterm_ps :=
    fold_left (fun acc nt =>
      PositiveMap.add (NtNum.find_bst nt_bst nt)
        (ps_of_terminals_bst term_bst (first_nterm nt)) acc) all_list (PositiveMap.empty _)).
  destruct (fold_left
    (fun '(steps_acc, fst_acc) p =>
      let p_pos := ProdNum.find_bst prod_bst p in
      let '(steps, _, fst_ps) :=
        build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev p)) in
      (PositiveMap.add p_pos steps steps_acc, PositiveMap.add p_pos fst_ps fst_acc))
    all_list (PositiveMap.empty _, PositiveMap.empty _)) as [prod_steps prod_first] eqn:Hsteps_fold.
  set (prod_index :=
    fold_left (fun acc p =>
      let nt_pos := NtNum.find_bst nt_bst (prod_lhs p) in
      let p_pos := ProdNum.find_bst prod_bst p in
      PositiveMap.add nt_pos ((p, p_pos) :: find_prod_index acc nt_pos) acc)
      all_list (PositiveMap.empty _)).
  set (sim := fast_items_map_bst term_bst prod_bst state_bst).
  move=> /andb_prop [/andb_prop [/andb_prop [/andb_prop [Hnull Hfirst] Hstartf] Hstartg] Hstates].
  have Hfn_eq :
    first_nterm_ps =
    fold_left (fun acc nt =>
      PositiveMap.add (NtNum.find_pos nt_to_pos nt)
        (ps_of_terminals term_to_pos (first_nterm nt)) acc) all_list (PositiveMap.empty _).
  { unfold first_nterm_ps, nt_bst, term_bst.
    apply fold_left_ext. intros acc nt.
    rewrite NtNum.find_bst_correct ps_of_terminals_bst_eq. reflexivity. }
  have Hpi_eq :
    prod_index =
    fold_left (fun acc p =>
      let nt_pos := NtNum.find_pos nt_to_pos (prod_lhs p) in
      let p_pos := ProdNum.find_pos prod_to_pos p in
      PositiveMap.add nt_pos ((p, p_pos) :: find_prod_index acc nt_pos) acc)
      all_list (PositiveMap.empty _).
  { unfold prod_index, nt_bst, prod_bst.
    apply fold_left_ext. intros acc p.
    rewrite NtNum.find_bst_correct ProdNum.find_bst_correct. reflexivity. }
  have Hsim_eq : sim = fast_items_map term_to_pos prod_to_pos state_to_pos.
  { exact (fast_items_map_bst_eq term_to_pos prod_to_pos state_to_pos). }
  have Hsteps_eq :
    prod_steps =
    fold_left (fun acc p =>
      PositiveMap.add (ProdNum.find_pos prod_to_pos p)
        (fst (fst (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev p))))) acc)
      all_list (PositiveMap.empty _) /\
    prod_first =
    fold_left (fun acc p =>
      PositiveMap.add (ProdNum.find_pos prod_to_pos p)
        (snd (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev p)))) acc)
      all_list (PositiveMap.empty _).
  { have Hsplit :
      (prod_steps, prod_first) =
      fold_left
        (fun '(steps_acc, fst_acc) p =>
          (PositiveMap.add (ProdNum.find_pos prod_to_pos p)
             (fst (fst (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev p))))) steps_acc,
           PositiveMap.add (ProdNum.find_pos prod_to_pos p)
             (snd (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev p)))) fst_acc))
        all_list (PositiveMap.empty _, PositiveMap.empty _).
    { rewrite -Hsteps_fold. apply fold_left_ext. intros [sa fa] p.
      unfold prod_bst. rewrite ProdNum.find_bst_correct.
      destruct build_steps_aux as [[st nu] fs]; reflexivity. }
    rewrite fold_left_pair in Hsplit. injection Hsplit as -> ->. split; reflexivity. }
  destruct Hsteps_eq as [Hprod_steps_eq Hprod_first_eq].
  have H_steps_p : forall p,
    find_prod_steps prod_steps (ProdNum.find_pos prod_to_pos p) =
    fst (fst (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev p)))).
  { intros p.
    assert (Hf :
      PositiveMap.find (ProdNum.find_pos prod_to_pos p) prod_steps =
      Some (fst (fst (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev p)))))).
    { rewrite Hprod_steps_eq.
      apply (fold_left_pmap_overwrite (ProdNum.find_pos prod_to_pos)
               (fun q => fst (fst (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev q)))))).
      - intros x y Hx Hy Heq. rewrite Hpp in Heq.
        exact (ProdNum.build_find_pos_inj all_list _ _ Hx Hy Heq).
      - intros; apply all_list_forall.
      - apply all_list_forall.
      - left. apply all_list_forall. }
    unfold find_prod_steps. rewrite Hf. reflexivity. }
  have H_pfst_p : forall p,
    find_ps_map prod_first (ProdNum.find_pos prod_to_pos p) =
    snd (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev p))).
  { intros p.
    assert (Hf :
      PositiveMap.find (ProdNum.find_pos prod_to_pos p) prod_first =
      Some (snd (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev p))))).
    { rewrite Hprod_first_eq.
      apply (fold_left_pmap_overwrite (ProdNum.find_pos prod_to_pos)
               (fun q => snd (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev q))))).
      - intros x y Hx Hy Heq. rewrite Hpp in Heq.
        exact (ProdNum.build_find_pos_inj all_list _ _ Hx Hy Heq).
      - intros; apply all_list_forall.
      - apply all_list_forall.
      - left. apply all_list_forall. }
    unfold find_ps_map. rewrite Hf. reflexivity. }
  have H_prod_steps_wf : forall p_pos,
    Forall (step_wf term_to_pos nt_to_pos) (find_prod_steps prod_steps p_pos).
  { assert (Hfold_wf : forall ps acc,
      (forall q, Forall (step_wf term_to_pos nt_to_pos) (find_prod_steps acc q)) ->
      forall q, Forall (step_wf term_to_pos nt_to_pos)
        (find_prod_steps
           (fold_left (fun m p =>
             PositiveMap.add (ProdNum.find_pos prod_to_pos p)
               (fst (fst (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev p))))) m)
             ps acc) q)).
    { induction ps as [|p ps IH]; intros acc Hacc q; simpl; [exact (Hacc q)|].
      apply IH. intros k. unfold find_prod_steps at 1.
      destruct (Pos.eq_dec (ProdNum.find_pos prod_to_pos p) k) as [<-|Hne].
      - rewrite PositiveMap.gss.
        destruct (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev p)))
          as [[st nu] fs] eqn:Ebs.
        exact (proj1 (proj2 (proj2 (build_steps_aux_spec term_to_pos nt_to_pos first_nterm_ps (rev' (prod_rhs_rev p)) st nu fs Ebs)))).
      - rewrite (PositiveMap.gso _ _ (not_eq_sym Hne)). exact (Hacc k). }
    rewrite Hprod_steps_eq. apply Hfold_wf.
    intros q. unfold find_prod_steps. rewrite PositiveMap.gempty.
    constructor; [exact I|constructor]. }
  have H_null : nullable_stable.
  { unfold nullable_stable, check_nullable_stable in *.
    move: Hnull => /forallb_forall Hfor p.
    specialize (Hfor p (all_list_forall _)).
    by destruct (nullable_word (prod_rhs_rev p)). }
  have H_first : first_stable.
  { unfold first_stable, check_first_stable_ps in *.
    move: Hfirst => /forallb_forall Hfor p t Ht.
    specialize (Hfor p (all_list_forall _)).
    unfold prod_bst, nt_bst in Hfor.
    rewrite ProdNum.find_bst_correct NtNum.find_bst_correct H_pfst_p in Hfor.
    destruct (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev p)))
      as [[st nu] fs] eqn:Ebs.
    destruct (build_steps_aux_spec term_to_pos nt_to_pos first_nterm_ps (rev' (prod_rhs_rev p)) st nu fs Ebs)
      as (_ & Hfs & _).
    simpl snd in Hfor. rewrite Hfs in Hfor.
    apply PositiveSet.subset_spec in Hfor.
    apply (first_nterm_ps_iff term_to_pos nt_to_pos first_nterm_ps (prod_lhs p) t Htp Hnp Hfn_eq).
    apply Hfor.
    apply (first_word_ps_iff term_to_pos nt_to_pos first_nterm_ps (rev' (prod_rhs_rev p)) t Htp Hnp Hfn_eq).
    exact Ht. }
  have H_startf : start_future.
  { unfold start_future, check_start_future_ps in *.
    move: Hstartf => /forallb_forall Hfor init p Hlhs t.
    specialize (Hfor init (all_list_forall _)).
    unfold nt_bst, state_bst in Hfor.
    rewrite NtNum.find_bst_correct StateNum.find_bst_correct in Hfor.
    move: Hfor => /forallb_forall Hforp.
    have Hin_idx :
      In (p, ProdNum.find_pos prod_to_pos p)
        (find_prod_index prod_index (NtNum.find_pos nt_to_pos (start_nt init))).
    { rewrite -Hlhs Hpi_eq. apply prod_index_in, all_list_forall. }
    specialize (Hforp _ Hin_idx).
    apply PositiveSet.subset_spec in Hforp.
    exists 0. split; [reflexivity|].
    apply (fast_items_map_iff_items_map term_to_pos prod_to_pos state_to_pos (Init init) p 0 t Htp Hpp Hsp).
    rewrite -Hsim_eq. apply Hforp.
    unfold all_terms_ps, term_bst. rewrite ps_of_terminals_bst_eq.
    apply (ps_of_terminals_spec term_to_pos all_list t Htp), all_list_forall. }
  have H_startg : start_goto.
  { unfold start_goto, check_start_goto in *.
    move: Hstartg => /forallb_forall Hfor init.
    specialize (Hfor init (all_list_forall _)).
    by destruct (goto_table init (start_nt init)). }
  have H_state_entry :
    forall s prod pos lookahead,
      TerminalSet.In lookahead (find_items_map (items_map ()) s prod pos) ->
      exists entries lset final_nt_req,
        PositiveMap.find (ProdNum.find_pos prod_to_pos prod)
          (find_state_map sim (StateNum.find_pos state_to_pos s)) = Some entries /\
        In (pos, lset) entries /\
        PositiveSet.In (TermNum.find_pos term_to_pos lookahead) lset /\
        (match nth_step pos (find_prod_steps prod_steps (ProdNum.find_pos prod_to_pos prod)) with
         | StepEnd =>
           check_end_reduce_ok pos_to_term pos_to_prod (action_table s)
             (ProdNum.find_pos prod_to_pos prod) lset = true
         | StepShift t _ =>
           match action_table s with
           | Lookahead_act awp =>
             match awp t with
             | Shift_act s2 _ =>
               PositiveSet.subset lset
                 (find_pos_lset (S pos)
                   (find_prod_entries
                     (find_state_map sim (StateNum.find_pos state_to_pos s2))
                     (ProdNum.find_pos prod_to_pos prod))) = true
             | _ => False
             end
           | _ => False
           end
         | StepGoto nt nt_pos nul_r fst_r =>
           (match goto_table s nt with
            | Some (exist _ s2 _) =>
              PositiveSet.subset lset
                (find_pos_lset (S pos)
                  (find_prod_entries
                    (find_state_map sim (StateNum.find_pos state_to_pos s2))
                    (ProdNum.find_pos prod_to_pos prod))) = true
            | None => False
            end) /\
           exists s2,
             PositiveMap.find nt_pos final_nt_req = Some s2 /\
             PositiveSet.Subset
               (if nul_r then
                  match fst_r with PositiveSet.Leaf => lset | _ => PositiveSet.union lset fst_r end
                else fst_r)
               s2
         end) /\
        pmap_forallb_k
          (check_nt_req_entry prod_index (find_state_map sim (StateNum.find_pos state_to_pos s)))
          final_nt_req = true.
  { intros s prod pos lookahead Hlook.
    move: Hstates => /forallb_forall Hfor_s.
    specialize (Hfor_s s (all_list_forall _)).
    unfold check_state_fast in Hfor_s.
    unfold state_bst in Hfor_s. rewrite StateNum.find_bst_correct in Hfor_s.
    set (s_pm := find_state_map sim (StateNum.find_pos state_to_pos s)) in *.
    apply (fast_items_map_iff_items_map term_to_pos prod_to_pos state_to_pos s prod pos lookahead Htp Hpp Hsp) in Hlook.
    rewrite -Hsim_eq in Hlook.
    change (find_state_map sim (StateNum.find_pos state_to_pos s)) with s_pm in Hlook.
    unfold find_prod_entries in Hlook.
    destruct (PositiveMap.find (ProdNum.find_pos prod_to_pos prod) s_pm) as [entries|] eqn:Hfind_e;
      [|exfalso; exact (PositiveSet.empty_spec Hlook)].
    destruct (find_pos_lset_in_list entries pos _ Hlook) as (lset & Hin_e & Hin_lset).
    destruct (pmap_fold_short
                (fun p_pos entries st =>
                   check_prod_entries_list
                     (check_single_entry pos_to_term pos_to_prod state_bst sim s (action_table s) p_pos
                        (find_prod_steps prod_steps p_pos))
                     entries st)
                s_pm
                (PositiveMap.empty PositiveSet.t,
                 PositiveMap.empty (option prod_items_map),
                 PositiveMap.empty (option prod_items_map)))
      as [[[final_nt_req final_sc] final_gc]|] eqn:Hfold;
      [|rewrite Hfold in Hfor_s; discriminate].
    pose (shift_cache_ok (sc : cache_map) :=
      forall t_pos res, PositiveMap.find t_pos sc = Some res ->
        forall t, TermNum.find_pos term_to_pos t = t_pos ->
          res = match action_table s with
                | Lookahead_act awp =>
                  match awp t with
                  | Shift_act s2 _ => Some (find_state_map sim (StateNum.find_pos state_to_pos s2))
                  | _ => None
                  end
                | _ => None
                end).
    pose (goto_cache_ok (gc : cache_map) :=
      forall nt_pos res, PositiveMap.find nt_pos gc = Some res ->
        forall nt, NtNum.find_pos nt_to_pos nt = nt_pos ->
          res = match goto_table s nt with
                | Some (exist _ s2 _) => Some (find_state_map sim (StateNum.find_pos state_to_pos s2))
                | None => None
                end).
    pose (caches_ok (st : step_state) :=
      shift_cache_ok (snd (fst st)) /\ goto_cache_ok (snd st)).
    pose (entry_ok (p_pos : positive) (nt_req : PositiveMap.t PositiveSet.t) (e : nat * PositiveSet.t) :=
      let '(p0, ls) := e in
      match nth_step p0 (find_prod_steps prod_steps p_pos) with
      | StepEnd =>
        check_end_reduce_ok pos_to_term pos_to_prod (action_table s) p_pos ls = true
      | StepShift t _ =>
        match action_table s with
        | Lookahead_act awp =>
          match awp t with
          | Shift_act s2 _ =>
            PositiveSet.subset ls
              (find_pos_lset (S p0)
                (find_prod_entries
                  (find_state_map sim (StateNum.find_pos state_to_pos s2)) p_pos)) = true
          | _ => False
          end
        | _ => False
        end
      | StepGoto nt nt_pos nul_r fst_r =>
        (match goto_table s nt with
         | Some (exist _ s2 _) =>
           PositiveSet.subset ls
             (find_pos_lset (S p0)
               (find_prod_entries
                 (find_state_map sim (StateNum.find_pos state_to_pos s2)) p_pos)) = true
         | None => False
         end) /\
        exists s2,
          PositiveMap.find nt_pos nt_req = Some s2 /\
          PositiveSet.Subset
            (if nul_r then
               match fst_r with PositiveSet.Leaf => ls | _ => PositiveSet.union ls fst_r end
             else fst_r)
            s2
      end).
    pose (state_R (st1 st2 : step_state) :=
      nt_req_sub (fst (fst st1)) (fst (fst st2)) /\
      (caches_ok st1 -> caches_ok st2)).
    assert (HR_refl : forall st, state_R st st).
    { intros st. split; [apply nt_req_sub_refl|auto]. }
    assert (HR_trans : forall st1 st2 st3, state_R st1 st2 -> state_R st2 st3 -> state_R st1 st3).
    { intros st1 st2 st3 [H12 C12] [H23 C23].
      split; [exact (nt_req_sub_trans _ _ _ H12 H23)|auto]. }
    assert (Hentry_mono : forall p_pos e r1 r2,
      nt_req_sub r1 r2 -> entry_ok p_pos r1 e -> entry_ok p_pos r2 e).
    { intros p_pos [p0 ls] r1 r2 Hsub Hok.
      unfold entry_ok in *.
      destruct (nth_step p0 (find_prod_steps prod_steps p_pos)) as [|t t_pos|nt nt_pos nul_r fst_r];
        try exact Hok.
      destruct Hok as [Hgo (s2 & Hs2 & Hsub2)]. split; [exact Hgo|].
      destruct (Hsub _ _ Hs2) as (s3 & Hs3 & Hsub23).
      exists s3. split; [exact Hs3|intros ? ?; auto]. }
    assert (Hstep_mono : forall p_pos st0 e st1,
      check_single_entry pos_to_term pos_to_prod state_bst sim s (action_table s) p_pos
        (find_prod_steps prod_steps p_pos) st0 e = Some st1 ->
      nt_req_sub (fst (fst st0)) (fst (fst st1))).
    { intros p_pos [[r0 sc0] gc0] [p0 ls] st1 Hstep.
      unfold check_single_entry in Hstep.
      destruct (nth_step p0 (find_prod_steps prod_steps p_pos)) as [|t t_pos|nt nt_pos nul_r fst_r].
      - destruct (check_end_reduce_ok _ _ _ _ _); [injection Hstep as <-; apply nt_req_sub_refl|discriminate].
      - destruct (PositiveMap.find t_pos sc0) as [[s2_pm|]|].
        + destruct (PositiveSet.subset ls _); [injection Hstep as <-; apply nt_req_sub_refl|discriminate].
        + discriminate.
        + destruct (match action_table s with
                    | Lookahead_act awp =>
                      match awp t with
                      | Shift_act s2 _ => Some (find_state_map sim (StateNum.find_bst state_bst s2))
                      | _ => None
                      end
                    | Default_reduce_act _ => None
                    end) as [s2_pm|].
          * destruct (PositiveSet.subset ls _); [injection Hstep as <-; apply nt_req_sub_refl|discriminate].
          * discriminate.
      - destruct (PositiveMap.find nt_pos gc0) as [[s2_pm|]|].
        + destruct (PositiveSet.subset ls _);
            [injection Hstep as <-; exact (proj1 (add_nt_req_sub _ _ _))|discriminate].
        + discriminate.
        + destruct (goto_table s nt) as [[s2 _]|].
          * destruct (PositiveSet.subset ls _);
              [injection Hstep as <-; exact (proj1 (add_nt_req_sub _ _ _))|discriminate].
          * discriminate. }
    assert (Hstep_spec : forall p_pos st0 e st1,
      caches_ok st0 ->
      check_single_entry pos_to_term pos_to_prod state_bst sim s (action_table s) p_pos
        (find_prod_steps prod_steps p_pos) st0 e = Some st1 ->
      state_R st0 st1 /\ caches_ok st1 /\ entry_ok p_pos (fst (fst st1)) e).
    { intros p_pos [[r0 sc0] gc0] [p0 ls] st1 [Hsc0 Hgc0] Hstep.
      unfold check_single_entry in Hstep.
      pose proof (nth_step_wf term_to_pos nt_to_pos _ p0 (H_prod_steps_wf p_pos)) as Hwf_s.
      destruct (nth_step p0 (find_prod_steps prod_steps p_pos)) as [|t t_pos|nt nt_pos nul_r fst_r] eqn:Enth.
      - destruct (check_end_reduce_ok _ _ _ _ _) eqn:Hok; [injection Hstep as <-|discriminate].
        split; [split; [apply nt_req_sub_refl|intros _; split; [exact Hsc0|exact Hgc0]]|].
        split; [split; [exact Hsc0|exact Hgc0]|].
        unfold entry_ok. rewrite Enth. exact Hok.
      - simpl in Hwf_s.
        set (computed :=
          match action_table s with
          | Lookahead_act awp =>
            match awp t with
            | Shift_act s2 _ => Some (find_state_map sim (StateNum.find_bst state_bst s2))
            | _ => None
            end
          | _ => None
          end) in *.
        have Hcomp_eq :
          computed =
          match action_table s with
          | Lookahead_act awp =>
            match awp t with
            | Shift_act s2 _ => Some (find_state_map sim (StateNum.find_pos state_to_pos s2))
            | _ => None
            end
          | _ => None
          end.
        { subst computed. destruct (action_table s) as [|awp]; [reflexivity|].
          destruct (awp t) as [s2 _| |]; try reflexivity.
          unfold state_bst. rewrite StateNum.find_bst_correct. reflexivity. }
        destruct (PositiveMap.find t_pos sc0) as [cached|] eqn:Hfind_sc.
        + have Hcached : cached = computed.
          { rewrite Hcomp_eq. exact (Hsc0 _ _ Hfind_sc _ (eq_sym Hwf_s)). }
          destruct cached as [s2_pm|]; [|discriminate].
          destruct (PositiveSet.subset ls _) eqn:Hsub; [injection Hstep as <-|discriminate].
          split; [split; [apply nt_req_sub_refl|intros _; split; [exact Hsc0|exact Hgc0]]|].
          split; [split; [exact Hsc0|exact Hgc0]|].
          unfold entry_ok. rewrite Enth.
          rewrite Hcomp_eq in Hcached.
          destruct (action_table s) as [|awp]; [discriminate|].
          destruct (awp t) as [s2 _| |]; try discriminate.
          injection Hcached as ->. exact Hsub.
        + have Hsc1 : shift_cache_ok (PositiveMap.add t_pos computed sc0).
          { intros k res Hfind t' Ht'.
            destruct (Pos.eq_dec t_pos k) as [<-|Hne].
            - rewrite PositiveMap.gss in Hfind. injection Hfind as <-.
              have Hteq : t = t'.
              { rewrite Hwf_s in Ht'.
                rewrite Htp in Ht'.
                exact (eq_sym (TermNum.build_find_pos_inj all_list _ _ (all_list_forall _) (all_list_forall _) Ht')). }
              subst t'. exact Hcomp_eq.
            - rewrite (PositiveMap.gso _ _ (not_eq_sym Hne)) in Hfind.
              exact (Hsc0 _ _ Hfind _ Ht'). }
          destruct computed as [s2_pm|] eqn:Ecomp; [|discriminate].
          destruct (PositiveSet.subset ls _) eqn:Hsub; [injection Hstep as <-|discriminate].
          split; [split; [apply nt_req_sub_refl|intros _; split; [exact Hsc1|exact Hgc0]]|].
          split; [split; [exact Hsc1|exact Hgc0]|].
          unfold entry_ok. rewrite Enth.
          destruct (action_table s) as [|awp]; [discriminate|].
          destruct (awp t) as [s2 _| |]; try discriminate.
          injection Hcomp_eq as ->. exact Hsub.
      - simpl in Hwf_s.
        set (computed :=
          match goto_table s nt with
          | Some (exist _ s2 _) => Some (find_state_map sim (StateNum.find_bst state_bst s2))
          | None => None
          end) in *.
        have Hcomp_eq :
          computed =
          match goto_table s nt with
          | Some (exist _ s2 _) => Some (find_state_map sim (StateNum.find_pos state_to_pos s2))
          | None => None
          end.
        { subst computed. destruct (goto_table s nt) as [[s2 _]|]; [|reflexivity].
          unfold state_bst. rewrite StateNum.find_bst_correct. reflexivity. }
        destruct (PositiveMap.find nt_pos gc0) as [cached|] eqn:Hfind_gc.
        + have Hcached : cached = computed.
          { rewrite Hcomp_eq. exact (Hgc0 _ _ Hfind_gc _ (eq_sym Hwf_s)). }
          destruct cached as [s2_pm|]; [|discriminate].
          destruct (PositiveSet.subset ls _) eqn:Hsub; [injection Hstep as <-|discriminate].
          destruct (add_nt_req_sub nt_pos
            (if nul_r then match fst_r with PositiveSet.Leaf => ls | _ => PositiveSet.union ls fst_r end else fst_r)
            r0) as [Hrsub Hhas].
          split; [split; [exact Hrsub|intros _; split; [exact Hsc0|exact Hgc0]]|].
          split; [split; [exact Hsc0|exact Hgc0]|].
          unfold entry_ok. rewrite Enth.
          rewrite Hcomp_eq in Hcached.
          destruct (goto_table s nt) as [[s2 _]|]; [|discriminate].
          injection Hcached as ->. split; [exact Hsub|exact Hhas].
        + have Hgc1 : goto_cache_ok (PositiveMap.add nt_pos computed gc0).
          { intros k res Hfind nt' Hnt'.
            destruct (Pos.eq_dec nt_pos k) as [<-|Hne].
            - rewrite PositiveMap.gss in Hfind. injection Hfind as <-.
              have Hnteq : nt = nt'.
              { rewrite Hwf_s in Hnt'.
                rewrite Hnp in Hnt'.
                exact (eq_sym (NtNum.build_find_pos_inj all_list _ _ (all_list_forall _) (all_list_forall _) Hnt')). }
              subst nt'. exact Hcomp_eq.
            - rewrite (PositiveMap.gso _ _ (not_eq_sym Hne)) in Hfind.
              exact (Hgc0 _ _ Hfind _ Hnt'). }
          destruct computed as [s2_pm|] eqn:Ecomp; [|discriminate].
          destruct (PositiveSet.subset ls _) eqn:Hsub; [injection Hstep as <-|discriminate].
          destruct (add_nt_req_sub nt_pos
            (if nul_r then match fst_r with PositiveSet.Leaf => ls | _ => PositiveSet.union ls fst_r end else fst_r)
            r0) as [Hrsub Hhas].
          split; [split; [exact Hrsub|intros _; split; [exact Hsc0|exact Hgc1]]|].
          split; [split; [exact Hsc0|exact Hgc1]|].
          unfold entry_ok. rewrite Enth.
          destruct (goto_table s nt) as [[s2 _]|]; [|discriminate].
          injection Hcomp_eq as ->. split; [exact Hsub|exact Hhas]. }
    pose (Post p_pos es st := caches_ok st /\ forall e, In e es -> entry_ok p_pos (fst (fst st)) e).
    assert (Hlist_spec : forall p_pos es st0 st1,
      check_prod_entries_list
        (check_single_entry pos_to_term pos_to_prod state_bst sim s (action_table s) p_pos
           (find_prod_steps prod_steps p_pos))
        es st0 = Some st1 ->
      state_R st0 st1 /\ (caches_ok st0 -> Post p_pos es st1)).
    { intros p_pos es. induction es as [|e rest IHe]; intros st0 st1 Hlst; simpl in Hlst.
      - injection Hlst as <-. split; [apply HR_refl|intros Hc; split; [exact Hc|intros ? []]].
      - destruct (check_single_entry _ _ _ _ _ _ _ _ st0 e) as [st_mid|] eqn:Hs; [|discriminate].
        destruct (IHe _ _ Hlst) as [[Hsub_mid Hc_mid] Hpost_rest].
        split.
        + split.
          * exact (nt_req_sub_trans _ _ _ (Hstep_mono _ _ _ _ Hs) Hsub_mid).
          * intros Hc0. exact (Hc_mid (proj1 (proj2 (Hstep_spec _ _ _ _ Hc0 Hs)))).
        + intros Hc0.
          destruct (Hstep_spec _ _ _ _ Hc0 Hs) as [_ [Hc1 Hoka]].
          destruct (Hpost_rest Hc1) as [Hc_fin Hok_rest].
          split; [exact Hc_fin|].
          intros e' [<-|Hin]; [exact (Hentry_mono _ _ _ _ Hsub_mid Hoka)|exact (Hok_rest _ Hin)]. }
    assert (Hinit_caches : caches_ok (PositiveMap.empty _, PositiveMap.empty _, PositiveMap.empty _)).
    { split; intros k res Hfind; rewrite PositiveMap.gempty in Hfind; discriminate. }
    assert (Hfold_res :
      forall q es, PositiveMap.find q s_pm = Some es ->
        forall e, In e es -> entry_ok q final_nt_req e).
    { pose (FoldPost (p_pos : positive) (es : list (nat * PositiveSet.t)) (st : step_state) :=
        forall e, In e es -> entry_ok p_pos (fst (fst st)) e).
      destruct (pmap_fold_short_inv_spec caches_ok state_R HR_refl HR_trans FoldPost
                  (fun k es b1 b2 '(conj Hsub _) HP e He => Hentry_mono k e _ _ Hsub (HP e He))
                  (fun p_pos entries st =>
                     check_prod_entries_list
                       (check_single_entry pos_to_term pos_to_prod state_bst sim s (action_table s) p_pos
                          (find_prod_steps prod_steps p_pos))
                       entries st)
                  (fun k es b b' Hcb Hb =>
                     match Hlist_spec k es b b' Hb with
                     | conj HR Hpost =>
                       match Hpost Hcb with
                       | conj Hcb' Hfor => conj Hcb' (conj HR Hfor)
                       end
                     end)
                  s_pm
                  (PositiveMap.empty PositiveSet.t,
                   PositiveMap.empty (option prod_items_map),
                   PositiveMap.empty (option prod_items_map))
                  (final_nt_req, final_sc, final_gc) Hinit_caches Hfold) as [_ [_ Hpost]].
      exact Hpost. }
    pose proof (Hfold_res _ _ Hfind_e _ Hin_e) as Hentry_res.
    unfold entry_ok in Hentry_res.
    rewrite Hfold in Hfor_s.
    exists entries, lset, final_nt_req.
    split; [reflexivity|split; [exact Hin_e|split; [exact Hin_lset|split; [exact Hentry_res|exact Hfor_s]]]]. }
  have H_shift : terminal_shift.
  { intros s1 prod fut lookahead (pos & -> & Hlook).
    destruct (H_state_entry s1 prod pos lookahead Hlook)
      as (entries & lset & final_nt_req & _ & _ & Hin_ls & Hchk & _).
    destruct (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev prod)))
      as [[steps nu] fs] eqn:Ebs.
    destruct (build_steps_aux_spec term_to_pos nt_to_pos first_nterm_ps (rev' (prod_rhs_rev prod)) steps nu fs Ebs)
      as (_ & _ & _ & Hpos_match).
    specialize (Hpos_match pos).
    have Hsteps_eq_p : find_prod_steps prod_steps (ProdNum.find_pos prod_to_pos prod) = steps.
    { rewrite H_steps_p Ebs. reflexivity. }
    rewrite Hsteps_eq_p in Hchk.
    change (drop_symbols pos (rev' (prod_rhs_rev prod))) with (future_of_prod prod pos) in Hpos_match.
    destruct (future_of_prod prod pos) as [|[t|nt] fut'] eqn:EQ; [exact I| |exact I].
    destruct (nth_step pos steps) as [|t0 t_pos|]; try contradiction.
    destruct Hpos_match as [-> _].
    destruct (action_table s1) as [p|awp]; [contradiction|].
    destruct (awp t) as [s2 H2|p|]; [|contradiction|contradiction].
    apply PositiveSet.subset_spec in Hchk.
    exists (S pos). split.
    - unfold future_of_prod in *. rewrite drop_symbols_S EQ //.
    - apply (fast_items_map_iff_items_map term_to_pos prod_to_pos state_to_pos s2 prod (S pos) lookahead Htp Hpp Hsp).
      rewrite -Hsim_eq. exact (Hchk _ Hin_ls). }
  have H_reduce : end_reduce.
  { intros s prod fut lookahead (pos & -> & Hlook).
    destruct (H_state_entry s prod pos lookahead Hlook)
      as (entries & lset & final_nt_req & _ & _ & Hin_ls & Hchk & _).
    destruct (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev prod)))
      as [[steps nu] fs] eqn:Ebs.
    destruct (build_steps_aux_spec term_to_pos nt_to_pos first_nterm_ps (rev' (prod_rhs_rev prod)) steps nu fs Ebs)
      as (_ & _ & _ & Hpos_match).
    specialize (Hpos_match pos).
    have Hsteps_eq_p : find_prod_steps prod_steps (ProdNum.find_pos prod_to_pos prod) = steps.
    { rewrite H_steps_p Ebs. reflexivity. }
    rewrite Hsteps_eq_p in Hchk.
    change (drop_symbols pos (rev' (prod_rhs_rev prod))) with (future_of_prod prod pos) in Hpos_match.
    destruct (future_of_prod prod pos) as [|[t|nt] fut'] eqn:EQ; [|exact I|exact I].
    destruct (nth_step pos steps); try contradiction.
    unfold check_end_reduce_ok in Hchk.
    have Hpos_prod : PositiveMap.find (ProdNum.find_pos prod_to_pos prod) pos_to_prod = Some prod.
    { rewrite Hpp Hpp_from. apply ProdNum.build_to_from, all_list_forall. }
    rewrite Hpos_prod in Hchk.
    destruct (action_table s) as [p|awt].
    - by apply compare_eqb_iff.
    - have Hterm : PositiveMap.find (TermNum.find_pos term_to_pos lookahead) pos_to_term = Some lookahead.
      { rewrite Htp Hpt. apply TermNum.build_to_from, all_list_forall. }
      pose proof (pset_pmap_forallb_spec _ lset pos_to_term Hchk _ _ Hin_ls Hterm) as Hact.
      cbv beta in Hact. revert Hact.
      destruct (awt lookahead) as [s2 H2|p|];
        [by []|intros Hact; by apply compare_eqb_iff|by []]. }
  have H_goto : non_terminal_goto.
  { intros s1 prod fut lookahead (pos & -> & Hlook).
    destruct (H_state_entry s1 prod pos lookahead Hlook)
      as (entries & lset & final_nt_req & _ & _ & Hin_ls & Hchk & _).
    destruct (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev prod)))
      as [[steps nu] fs] eqn:Ebs.
    destruct (build_steps_aux_spec term_to_pos nt_to_pos first_nterm_ps (rev' (prod_rhs_rev prod)) steps nu fs Ebs)
      as (_ & _ & _ & Hpos_match).
    specialize (Hpos_match pos).
    have Hsteps_eq_p : find_prod_steps prod_steps (ProdNum.find_pos prod_to_pos prod) = steps.
    { rewrite H_steps_p Ebs. reflexivity. }
    rewrite Hsteps_eq_p in Hchk.
    change (drop_symbols pos (rev' (prod_rhs_rev prod))) with (future_of_prod prod pos) in Hpos_match.
    destruct (future_of_prod prod pos) as [|[t|nt] fut'] eqn:EQ; [exact I|exact I|].
    destruct (nth_step pos steps) as [| |nt0 nt_pos nul_r fst_r]; try contradiction.
    destruct Hpos_match as [-> _].
    destruct Hchk as [Hgo _].
    destruct (goto_table s1 nt) as [[s2 H2]|]; [|contradiction].
    apply PositiveSet.subset_spec in Hgo.
    exists (S pos). split.
    - unfold future_of_prod in *. rewrite drop_symbols_S EQ //.
    - apply (fast_items_map_iff_items_map term_to_pos prod_to_pos state_to_pos s2 prod (S pos) lookahead Htp Hpp Hsp).
      rewrite -Hsim_eq. exact (Hgo _ Hin_ls). }
  have H_closed : non_terminal_closed.
  { intros s1 prod fut lookahead (pos & -> & Hlook).
    destruct (H_state_entry s1 prod pos lookahead Hlook)
      as (entries & lset & final_nt_req & _ & _ & Hin_ls & Hchk & Hforall_req).
    destruct (build_steps_aux term_bst nt_bst first_nterm_ps (rev' (prod_rhs_rev prod)))
      as [[steps nu] fs] eqn:Ebs.
    destruct (build_steps_aux_spec term_to_pos nt_to_pos first_nterm_ps (rev' (prod_rhs_rev prod)) steps nu fs Ebs)
      as (_ & _ & _ & Hpos_match).
    specialize (Hpos_match pos).
    have Hsteps_eq_p : find_prod_steps prod_steps (ProdNum.find_pos prod_to_pos prod) = steps.
    { rewrite H_steps_p Ebs. reflexivity. }
    rewrite Hsteps_eq_p in Hchk.
    change (drop_symbols pos (rev' (prod_rhs_rev prod))) with (future_of_prod prod pos) in Hpos_match.
    destruct (future_of_prod prod pos) as [|[t|nt] fut'] eqn:EQ; [exact I|exact I|].
    destruct (nth_step pos steps) as [| |nt0 nt_pos nul_r fst_r]; try contradiction.
    destruct Hpos_match as [-> [-> [-> ->]]].
    destruct Hchk as [_ (req_s2 & Hfind_req & Hsub_req)].
    pose proof (pmap_forallb_k_spec _ final_nt_req Hforall_req _ _ Hfind_req) as Hchk_nt.
    unfold check_nt_req_entry in Hchk_nt.
    move: Hchk_nt => /forallb_forall Hfor_p.
    intros p Hlhs.
    have Hin_idx :
      In (p, ProdNum.find_pos prod_to_pos p)
        (find_prod_index prod_index (NtNum.find_pos nt_to_pos nt)).
    { rewrite -Hlhs Hpi_eq. apply prod_index_in, all_list_forall. }
    specialize (Hfor_p _ Hin_idx).
    apply PositiveSet.subset_spec in Hfor_p.
    have Hmem_p0 : forall tok,
      PositiveSet.In (TermNum.find_pos term_to_pos tok)
        (if nullable_word fut' then
           match first_word_ps term_to_pos nt_to_pos first_nterm_ps fut' with
           | PositiveSet.Leaf => lset
           | _ => PositiveSet.union lset (first_word_ps term_to_pos nt_to_pos first_nterm_ps fut')
           end
         else first_word_ps term_to_pos nt_to_pos first_nterm_ps fut') ->
      state_has_future s1 p (future_of_prod p 0) tok.
    { intros tok Htok. exists 0. split; [reflexivity|].
      apply (fast_items_map_iff_items_map term_to_pos prod_to_pos state_to_pos s1 p 0 tok Htp Hpp Hsp).
      rewrite -Hsim_eq. apply Hfor_p, Hsub_req, Htok. }
    split.
    - destruct (nullable_word fut') eqn:Hnul; [|exact I].
      apply Hmem_p0.
      destruct (first_word_ps term_to_pos nt_to_pos first_nterm_ps fut').
      + exact Hin_ls.
      + apply PositiveSet.union_spec. left. exact Hin_ls.
    - intros look2 Hlook2. apply Hmem_p0.
      apply (first_word_ps_iff term_to_pos nt_to_pos first_nterm_ps fut' look2 Htp Hnp Hfn_eq) in Hlook2.
      destruct (nullable_word fut').
      + destruct (first_word_ps term_to_pos nt_to_pos first_nterm_ps fut') eqn:Efst.
        * exfalso. exact (PositiveSet.empty_spec Hlook2).
        * apply PositiveSet.union_spec. right. exact Hlook2.
      + exact Hlook2. }
  unfold complete. repeat split; assumption.
Qed.

Local Definition cache_ps_agrees_bst
  (term_bst : bst terminal) (lookaheads : positive -> list terminal)
  (cache : PositiveMap.t PositiveSet.t) : Prop :=
  forall id data, PositiveMap.find id cache = Some data ->
    data = ps_of_terminals_bst term_bst (lookaheads id).

Local Lemma cache_ps_sets_bst_agrees_aux term_bst lookaheads ids acc :
  cache_ps_agrees_bst term_bst lookaheads acc ->
  cache_ps_agrees_bst term_bst lookaheads
    (fold_left (fun m id => PositiveMap.add id (ps_of_terminals_bst term_bst (lookaheads id)) m) ids acc).
Proof.
  induction ids as [|id ids IH] in acc |- *; intros Hacc; simpl; [exact Hacc|].
  apply IH. intros key data Hfind.
  destruct (Pos.eq_dec id key) as [<-|Hne].
  - rewrite PositiveMap.gss in Hfind. now injection Hfind as <-.
  - rewrite (PositiveMap.gso _ _ (not_eq_sym Hne)) in Hfind. exact (Hacc _ _ Hfind).
Qed.

Local Lemma fast_indexed_state_prod_map_bst_correct
  term_bst prod_bst lookaheads cache items :
  cache_ps_agrees_bst term_bst lookaheads cache ->
  fast_indexed_state_prod_map_bst term_bst prod_bst lookaheads cache items =
  fast_state_prod_map_bst term_bst prod_bst (map (expand_item lookaheads) items).
Proof.
  intros Hcache.
  unfold fast_indexed_state_prod_map_bst, fast_state_prod_map_bst.
  generalize (PositiveMap.empty (list (nat * PositiveSet.t))).
  induction items as [|[[prod pos] id] rest IH]; intro acc; simpl; [reflexivity|].
  assert (Hset : find_ps_lookaheads_bst term_bst lookaheads cache id =
                 ps_of_terminals_bst term_bst (lookaheads id)).
  { unfold find_ps_lookaheads_bst. destruct (PositiveMap.find id cache) as [d|] eqn:Hf.
    - exact (Hcache _ _ Hf).
    - reflexivity. }
  rewrite Hset. apply IH.
Qed.

Local Lemma fast_indexed_items_map_bst_correct
  lookaheads ids items term_bst prod_bst state_bst :
  (forall state, items_of_state state = map (expand_item lookaheads) (items state)) ->
  fast_indexed_items_map_bst lookaheads ids items term_bst prod_bst state_bst =
  fast_items_map_bst term_bst prod_bst state_bst.
Proof.
  intros Hitems.
  unfold fast_indexed_items_map_bst, fast_items_map_bst.
  assert (Hcache : cache_ps_agrees_bst term_bst lookaheads (cache_ps_sets_bst term_bst lookaheads ids)).
  { apply cache_ps_sets_bst_agrees_aux. intros id data H. rewrite PositiveMap.gempty in H. discriminate. }
  generalize (PositiveMap.empty prod_items_map).
  generalize (all_list : list state). intros states.
  induction states as [|st rest IH]; intro acc; simpl; [reflexivity|].
  rewrite (Hitems st) (fast_indexed_state_prod_map_bst_correct _ _ _ _ _ Hcache).
  apply IH.
Qed.

Definition is_complete (_ : unit) := run_with_numbering fast_items_map_bst.

Lemma complete_is_validator : IsValidator complete (is_complete ()).
Proof. exact fast_validator_sound. Qed.

Definition indexed_is_complete lookaheads ids items (_ : unit) :=
  run_with_numbering (fast_indexed_items_map_bst lookaheads ids items).

Lemma indexed_is_complete_correct lookaheads ids items :
  (forall state, items_of_state state = map (expand_item lookaheads) (items state)) ->
  indexed_is_complete lookaheads ids items = is_complete.
Proof.
  intros Hitems. unfold indexed_is_complete, is_complete.
  rewrite (run_with_numbering_ext
             (fast_indexed_items_map_bst lookaheads ids items)
             fast_items_map_bst
             (fun tb pb sb => fast_indexed_items_map_bst_correct lookaheads ids items tb pb sb Hitems)).
  reflexivity.
Qed.

End Make.
