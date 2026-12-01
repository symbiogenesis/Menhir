From Coq Require Import String.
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
