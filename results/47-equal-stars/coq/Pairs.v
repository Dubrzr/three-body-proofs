(* Sums over pairs of points : the waves are of positive type. *)
From Coq Require Import Reals ZArith Lra Lia Arith Bool List.
Import ListNotations.
Require Import Taylor Tri Sums Plane Waves.
Open Scope R_scope.

Section Pairs.
Variable n : nat.
Variables X Y : nat -> R.
Variable wv : list (Z * Z * Z).
Hypothesis cpos : Forall (fun t => let '(c,a,b) := t in (0 <= c)%Z) wv.
Lemma one_wave a b : 0 <= sm n (fun i => sm n (fun j => cos (a*(X j - X i))*cos (b*(Y j - Y i)))).
Proof.
set (S1 := sm n (fun i => cos (a*X i)*cos (b*Y i))). set (S2 := sm n (fun i => cos (a*X i)*sin (b*Y i))). set (S3 := sm n (fun i => sin (a*X i)*cos (b*Y i))). set (S4 := sm n (fun i => sin (a*X i)*sin (b*Y i))).
assert (E : sm n (fun i => sm n (fun j => cos (a*(X j - X i))*cos (b*(Y j - Y i)))) = S1*S1 + S2*S2 + S3*S3 + S4*S4).
{ unfold S1, S2, S3, S4. rewrite !sm_mul, <- !sm_add. apply sm_ext; intros i _. rewrite <- !sm_add. apply sm_ext; intros j _.
  replace (a*(X j - X i)) with (a*X j - a*X i) by ring. replace (b*(Y j - Y i)) with (b*Y j - b*Y i) by ring. rewrite !cos_minus. ring. }
rewrite E. assert (Q1 := Rle_0_sqr S1). assert (Q2 := Rle_0_sqr S2). assert (Q3 := Rle_0_sqr S3). assert (Q4 := Rle_0_sqr S4). unfold Rsqr in *. lra.
Qed.
Lemma waves_full : 0 <= sm n (fun i => sm n (fun j => Wv wv (X j - X i) (Y j - Y i))).
Proof.
unfold Wv. induction cpos as [|[[c a] b] l C F IH]; simpl.
- right. symmetry. rewrite (sm_ext n _ (fun _ => 0)) by (intros; apply sm_0). apply sm_0.
- apply IZR_le in C.
  rewrite (sm_ext n _ (fun i => IZR c/10000*sm n (fun j => cos (IZR a/100*(X j - X i))*cos (IZR b/100*(Y j - Y i))) + sm n (fun j => fold_right (fun t z => (let '(c,a,b) := t in IZR c/10000*cos (IZR a/100*(X j - X i))*cos (IZR b/100*(Y j - Y i))) + z) 0 l))).
  + rewrite sm_add, sm_scl. apply Rplus_le_le_0_compat; [|exact (IH F)]. apply Rmult_le_pos; [lra|apply one_wave].
  + intros i _. rewrite <- sm_scl, <- sm_add. apply sm_ext; intros j _. ring.
Qed.
Lemma Wv_00 : Wv wv 0 0 = amp wv.
Proof. unfold Wv, amp. clear cpos. induction wv as [|[[c a] b] l IH]; simpl; [reflexivity|]. rewrite IH, !Rmult_0_r, cos_0. ring. Qed.
Lemma waves_sum : - (INR n*amp wv) <= s2 n (fun i j => Wv wv (X j - X i) (Y j - Y i)).
Proof.
assert (A := waves_full). rewrite (s2_diag n (fun i j => Wv wv (X j - X i) (Y j - Y i))) in A.
rewrite (sm_ext n (fun i => Wv wv (X i - X i) (Y i - Y i)) (fun _ => amp wv)) in A by (intros; rewrite <- Wv_00; f_equal; ring). rewrite sm_cst in A. lra.
Qed.
End Pairs.
