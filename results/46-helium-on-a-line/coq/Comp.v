(* The computation : Q < -3/100 on the whole box. *)
From Coq Require Import Reals ZArith Lra Bool.
From Interval Require Import Real.Xreal Interval.Interval Interval.Float_full Interval.Float_full_primfloat Float.Basic Float.Sig.
Require Import Slopes Ineq.
Open Scope R_scope.

Definition fr (a b : Z) := I.div pr (I.fromZ pr a) (I.fromZ pr b).
Definition seg (a b c : Z) := I.join (fr a c) (fr b c).

Lemma has_fr a b : 0 < IZR b -> has (fr a b) (IZR a / IZR b).
Proof.
intros H. generalize (I.div_correct pr _ _ _ _ (has_Z a) (has_Z b)). unfold fr, has, Xdiv, Xdiv'.
case is_zero_spec; intros; [lra|assumption].
Qed.
Lemma has_seg a b c x : 0 < IZR c -> IZR a / IZR c <= x <= IZR b / IZR c -> has (seg a b c) x.
Proof.
intros H K. apply (contains_connected (I.convert (seg a b c)) (IZR a / IZR c) (IZR b / IZR c)); [| |exact K];
apply I.join_correct; [left|right]; now apply has_fr.
Qed.

Definition T1 := seg 0 5 7. Definition U1 := seg 0 1 1. Definition W1 := seg (-1) 1 1.
Lemma c1 : check 50 (seg 0 1 8) T1 U1 W1 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma c2 : check 50 (seg 1 2 8) T1 U1 W1 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma c3 : check 50 (seg 2 3 8) T1 U1 W1 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma c4 : check 50 (seg 3 4 8) T1 U1 W1 = true. Proof. vm_cast_no_check (eq_refl true). Qed.


Theorem inequality e t u w : 0 <= e <= 1/2 -> 0 <= t -> t*t <= 1/2 -> -1 <= u <= 1 -> -1 <= w <= 1 -> QR e t u w < -3/100.
Proof.
intros He Ht Ht2 Hu Hw.
assert (Ht' : 0/7 <= t <= 5/7) by nra.
assert (K : forall u w, 0 <= u <= 1 -> -1 <= w <= 1 -> QR e t u w < -3/100).
{ clear u w Hu Hw. intros u w Hu Hw.
  assert (M1 : has T1 t) by (apply has_seg; lra). assert (M2 : has U1 u) by (apply has_seg; lra). assert (M3 : has W1 w) by (apply has_seg; lra).
  destruct (Rle_dec e (1/8)); [apply (check_ok _ _ _ _ _ c1); try assumption; apply has_seg; lra|].
  destruct (Rle_dec e (2/8)); [apply (check_ok _ _ _ _ _ c2); try assumption; apply has_seg; lra|].
  destruct (Rle_dec e (3/8)); [apply (check_ok _ _ _ _ _ c3); try assumption; apply has_seg; lra|].
  apply (check_ok _ _ _ _ _ c4); try assumption; apply has_seg; lra. }
destruct (Rle_dec 0 u); [apply K; lra|]. rewrite <- Q_sym. apply K; lra.
Qed.
Print Assumptions inequality.
