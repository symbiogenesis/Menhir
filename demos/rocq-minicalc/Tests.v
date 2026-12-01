From Coq Require Import List String.
From MenhirLib Require Import Alphabet.
Import ListNotations.
From MiniCalc Require Import Parser Lexer MiniCalc.
Require MiniCalc.Nullable.
Import MenhirLibParser.Inter.
Open Scope string_scope.

Example completeness_certificate_passes :
  MenhirLibParser.complete_validator tt = true.
Proof. exact complete. Qed.

Example respects_precedence_and_parentheses :
  option_map Print.pr_expr (string2expr example) = Some expected_reprint.
Proof. vm_compute. reflexivity. Qed.

Example subtraction_is_left_associative :
  string2expr "10 - 2 - 3" =
    Some (Ast.Sub (Ast.Sub (Ast.Num 10) (Ast.Num 2)) (Ast.Num 3)).
Proof. vm_compute. reflexivity. Qed.

Example accepts_a_single_number :
  string2expr "42" = Some (Ast.Num 42).
Proof. vm_compute. reflexivity. Qed.

Example rejects_an_unexpected_token :
  match option_map (parse_expr 50) (lex_string "10 + * 2") with
  | Some (Fail_pr_full _ (MUL _)) => true
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Example reports_insufficient_fuel :
  option_map (parse_expr 0) (lex_string example) = Some Timeout_pr.
Proof. vm_compute. reflexivity. Qed.

Module NullableInter := Nullable.MenhirLibParser.Inter.

Definition nullable_value (result : NullableInter.parse_result nat) : option nat :=
  match result with
  | NullableInter.Parsed_pr value _ => Some value
  | _ => None
  end.

CoFixpoint nullable_end : NullableInter.buffer :=
  NullableInter.Buf_cons (Nullable.EOF tt) nullable_end.

Example preserves_input_after_the_accepted_prefix :
  match Nullable.parse_a 5
    (NullableInter.Buf_cons (Nullable.A tt)
      (NullableInter.Buf_cons (Nullable.EOF tt)
        (NullableInter.Buf_cons (Nullable.C tt) nullable_end))) with
  | NullableInter.Parsed_pr 1 rest =>
      match NullableInter.buf_head rest with
      | Nullable.C _ => true
      | _ => false
      end
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Example nullable_certificate_passes :
  Nullable.MenhirLibParser.complete_validator tt = true.
Proof. exact Nullable.complete. Qed.

Example nullable_start_accepts_empty_input :
  nullable_value (Nullable.parse_a 5 nullable_end) = Some 0.
Proof. vm_compute. reflexivity. Qed.

Example second_start_accepts_both_nullable_sides :
  nullable_value (Nullable.parse_b 5
    (NullableInter.Buf_cons (Nullable.B tt) nullable_end)) = Some 0.
Proof. vm_compute. reflexivity. Qed.

Example second_start_counts_both_sides :
  nullable_value (Nullable.parse_b 5
    (NullableInter.Buf_cons (Nullable.A tt)
      (NullableInter.Buf_cons (Nullable.B tt)
        (NullableInter.Buf_cons (Nullable.C tt) nullable_end)))) = Some 2.
Proof. vm_compute. reflexivity. Qed.

Module NullableSafe := NullableInter.ValidSafe.

Example empty_state_prefix_needs_no_predicate (state : Nullable.Aut.state) :
  NullableSafe.is_prefix_pred_from_state [] state = true.
Proof. reflexivity. Qed.

Example tests_singleton_membership_at_the_source_state
  (init : Nullable.Aut.initstate) :
  NullableSafe.is_prefix_pred_from_state
    [fun _ => false] (Nullable.Aut.Init init) = false.
Proof. reflexivity. Qed.

Example checks_the_tail_after_the_singleton (init : Nullable.Aut.initstate) :
  NullableSafe.is_prefix_pred_from_state [fun _ => true; fun _ => true]
    (Nullable.Aut.Init init) = false.
Proof. reflexivity. Qed.

Example state_prefix_check_matches_exhaustive_reference :
  forallb (fun source =>
    forallb (fun target =>
      let required := NullableSafe.head_states_of_state target in
      Bool.eqb (NullableSafe.is_prefix_pred_from_state required source)
        (NullableSafe.is_prefix_pred required
          (NullableSafe.head_states_of_state source))) all_list) all_list = true.
Proof. vm_compute. reflexivity. Qed.

Module IndexedValidator := Parser.MenhirLibParser.Complete.Valid.

Example absent_lookup_entries_use_the_original_sets :
  IndexedValidator.indexed_is_complete Parser.Aut.lookahead_list nil
    Parser.Aut.indexed_items_of_state tt = true.
Proof. vm_compute. reflexivity. Qed.

Example duplicate_lookup_entries_preserve_validation :
  IndexedValidator.indexed_is_complete Parser.Aut.lookahead_list
    (List.app Parser.Aut.lookahead_ids Parser.Aut.lookahead_ids)
    Parser.Aut.indexed_items_of_state tt = true.
Proof. vm_compute. reflexivity. Qed.

Example empty_lookaheads_fail_validation :
  IndexedValidator.indexed_is_complete (fun _ => nil) Parser.Aut.lookahead_ids
    Parser.Aut.indexed_items_of_state tt = false.
Proof. vm_compute. reflexivity. Qed.

Module NullableComplete := Nullable.MenhirLibParser.Complete.Valid.

Example empty_production_index_has_no_group
  (nt : Nullable.Gram.nonterminal) :
  NullableComplete.find_productions (NullableComplete.ProductionMap.empty _) nt = [].
Proof. reflexivity. Qed.

Example missing_production_group_is_empty :
  NullableComplete.find_productions
    (NullableComplete.ProductionMap.add Nullable.Gram.count_a'nt
      [Nullable.Gram.Prod'count_a'0] (NullableComplete.ProductionMap.empty _))
    Nullable.Gram.count_c'nt = [].
Proof. vm_compute. reflexivity. Qed.

Example production_groups_preserve_order
  (nt : Nullable.Gram.nonterminal) :
  NullableComplete.find_productions (NullableComplete.production_index tt) nt =
  filter (fun production =>
    compare_eqb (Nullable.Gram.prod_lhs production) nt) all_list.
Proof. destruct nt; vm_compute; reflexivity. Qed.

Example second_start_requires_the_separator :
  match Nullable.parse_b 5 nullable_end with
  | NullableInter.Fail_pr_full _ (Nullable.EOF _) => true
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Definition nullable_items :=
  NullableComplete.indexed_items_map Nullable.Aut.lookahead_list
    Nullable.Aut.lookahead_ids Nullable.Aut.indexed_items_of_state.

Definition nullable_items_without_dot_zero :=
  NullableComplete.StateProdPosMap.fold
    (fun '(state, prod, dot) lookaheads acc =>
      match dot with
      | 0 => acc
      | S _ => NullableComplete.StateProdPosMap.add (state, prod, dot) lookaheads acc
      end)
    nullable_items (NullableComplete.StateProdPosMap.empty _).

Example nullable_production_groups_pass_closure :
  NullableComplete.check_non_terminal_closed nullable_items = true.
Proof. vm_compute. reflexivity. Qed.

Example missing_dot_zero_items_fail_closure :
  NullableComplete.check_non_terminal_closed nullable_items_without_dot_zero = false.
Proof. vm_compute. reflexivity. Qed.
