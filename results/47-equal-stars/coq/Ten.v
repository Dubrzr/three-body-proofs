(* Ten points or more : the first trace is negative, for every figure. Lower bound of the distances, for 9 and 8 points. *)
From Coq Require Import Reals ZArith Lra Lia Arith Bool List.
Import ListNotations.
Require Import Taylor Tri Sums Plane Waves Pairs Small.
Open Scope R_scope.

Lemma s2_pos n f : (2 <= n)%nat -> (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < f i j) -> 0 < s2 n f.
Proof.
intros Hn H. assert (A : od 0 1 (f 0%nat 1%nat) <= sm n (fun j => od 0 j (f 0%nat j))).
{ apply (sm_pick n (fun j => od 0 j (f 0%nat j)) 1%nat); [lia|]. intros j Hj. unfold od. destruct (Nat.eqb_spec 0 j); [lra|left; apply H; lia]. }
assert (B : sm n (fun j => od 0 j (f 0%nat j)) <= s2 n f).
{ unfold s2. apply (sm_pick n (fun i => sm n (fun j => od i j (f i j))) 0%nat); [lia|]. intros i Hi. apply sm_ge0. intros j Hj. unfold od. destruct (Nat.eqb_spec i j); [lra|left; apply H; lia]. }
rewrite od_ne in A by lia. assert (0 < f 0%nat 1%nat) by (apply H; lia). lra.
Qed.

Section Ten.
Variable n : nat. Variables X Y : nat -> R.
Hypothesis Hn : (10 <= n)%nat.
Hypothesis distinct : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < r2 X Y i j.
Notation r := (r X Y).
Theorem ten : INR n*(2*INR n - 3)*s2 n (fun i j => /r i j) < s2 n (fun i j => /r i j*/r i j*/r i j)*s2 n (fun i j => r i j*r i j).
Proof.
set (A := s2 n (fun i j => /r i j*/r i j*/r i j)). set (B := s2 n (fun i j => r i j*r i j)). set (C := s2 n (fun i j => /r i j)).
assert (N10 : 10 <= INR n) by (replace 10 with (INR 10) by (simpl; lra); now apply le_INR). set (N := INR n) in *.
assert (RP : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < r i j) by (intros; now apply (r_pos n X Y distinct)).
assert (BP : 0 < B) by (apply s2_pos; [lia|]; intros i j Hi Hj K; assert (P := RP i j Hi Hj K); nra).
assert (N' : 0 < N*(N-1)) by nra. set (s := sqrt (N*(N-1)/B)).
assert (S2 : s*s = N*(N-1)/B) by (apply sqrt_sqrt; left; now apply Rdiv_lt_0_compat). assert (SP : 0 < s) by (apply sqrt_lt_R0; now apply Rdiv_lt_0_compat).
assert (SB : s*s*B = N*(N-1)) by (rewrite S2; field; lra). assert (SI : 0 < /s) by now apply Rinv_0_lt_compat.
assert (I1 : N*(N-1)*(3365/1000) + s2 n (fun i j => Wv wF (s*X j - s*X i) (s*Y j - s*Y i)) <= /s*/s*/s*A + (-2*/s)*C + 233/100*(s*s)*B).
{ unfold A, B, C, N. rewrite <- !s2_scl, <- s2_cst, <- !s2_add. apply s2_le; intros i j Hi Hj K. assert (P := RP i j Hi Hj K).
  assert (Q := ineqF (s*X j - s*X i) (s*Y j - s*Y i) (s*r i j) (Rmult_lt_0_compat _ _ SP P) ltac:(replace (s*r i j*(s*r i j)) with (s*s*(r i j*r i j)) by ring; rewrite r_sq; unfold r2; ring)).
  eapply Rle_trans; [exact Q|]. right. field. split; lra. }
assert (I2 := waves_sum n (fun i => s*X i) (fun i => s*Y i) wF posF). cbv beta in I2. rewrite ampF in I2. fold N in I2.
assert (I3 : N*(N-1)*(3/2) + (-(1/2)*(s*s))*B <= /s*C).
{ unfold B, C, N. rewrite <- !s2_scl, <- s2_cst, <- s2_add. apply s2_le; intros i j Hi Hj K. assert (P := RP i j Hi Hj K). assert (Q : 0 < s*r i j) by now apply Rmult_lt_0_compat.
  set (u := s*r i j) in *. replace (/s*/r i j) with (/u) by (unfold u; field; lra). replace (-(1/2)*(s*s)*(r i j*r i j)) with (-(1/2)*(u*u)) by (unfold u; ring).
  apply (Rmult_le_reg_r u); [exact Q|]. rewrite Rinv_l by lra. assert (0 <= (u-1)*(u-1)*(u+2)) by (apply Rmult_le_pos; [apply Rle_0_sqr|lra]). nra. }
set (a := /s*/s*/s*A) in *. set (c := /s*C) in *.
assert (Ea : A = a*(s*s*s)) by (unfold a; field; lra). assert (Ec : C = c*s) by (unfold c; field; lra).
replace (-2*/s*C) with (-2*c) in I1 by (unfold c; ring). replace (233/100*(s*s)*B) with (233/100*(N*(N-1))) in I1 by (rewrite <- SB; ring). replace (-(1/2)*(s*s)*B) with (-(1/2)*(N*(N-1))) in I3 by (rewrite <- SB; ring).
assert (F1 : a >= 2*c + N*(N-1)*(1035/1000) - N*(1025/100)) by lra. assert (F2 : c >= N*(N-1)) by lra.
assert (F3 : (2*N-3)*c < (N-1)*a).
{ assert ((N-1)*a >= (N-1)*(2*c + N*(N-1)*(1035/1000) - N*(1025/100))) by nra. assert (0 < N*(N-1)*((N-1)*(1035/1000) - 925/100)) by (apply Rmult_lt_0_compat; lra). lra. }
rewrite Ea, Ec. replace (a*(s*s*s)*B) with (a*s*(s*s*B)) by ring. rewrite SB. replace (N*(2*N-3)*(c*s)) with (N*s*((2*N-3)*c)) by ring. replace (a*s*(N*(N-1))) with (N*s*((N-1)*a)) by ring. apply Rmult_lt_compat_l; [nra|exact F3].
Qed.
Hypothesis centralX : forall i, (i < n)%nat -> sm n (fun j => od i j ((X j - X i)*w X Y i j)) = - X i.
Hypothesis centralY : forall i, (i < n)%nat -> sm n (fun j => od i j ((Y j - Y i)*w X Y i j)) = - Y i.
Theorem ten_p1 : p1 n X Y < 0.
Proof.
assert (T := ten). assert (V := virial n X Y distinct (Z.of_nat n) centralX centralY ltac:(lia)). unfold D1, Ds in V.
rewrite (s2_ext n (fun i j => uR (Z.of_nat n) (Po [1%Z]) (r i j)) (fun i j => /r i j)) in V by (intros; simpl; ring). rewrite <- V in T.
assert (N10 : 10 <= INR n) by (replace 10 with (INR 10) by (simpl; lra); now apply le_INR).
assert (CP : 0 < s2 n (fun i j => /r i j)) by (apply s2_pos; [lia|]; intros i j Hi Hj K; apply Rinv_0_lt_compat; now apply (r_pos n X Y distinct)).
unfold p1. change (s2 n (w X Y)) with (s2 n (fun i j => /r i j*/r i j*/r i j)).
set (C := s2 n (fun i j => /r i j)) in *. set (A := s2 n (fun i j => /r i j*/r i j*/r i j)) in *. assert (0 < INR n*C) by (apply Rmult_lt_0_compat; lra).
assert ((INR n*C)*(2*INR n-3) < (INR n*C)*A) by lra. apply Rmult_lt_reg_l in H0; lra.
Qed.
End Ten.

(* two points which are close make the first trace negative *)
Section Near.
Variable n : nat. Variables X Y : nat -> R.
Hypothesis distinct : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < r2 X Y i j.
Hypothesis centralX : forall i, (i < n)%nat -> sm n (fun j => od i j ((X j - X i)*w X Y i j)) = - X i.
Hypothesis centralY : forall i, (i < n)%nat -> sm n (fun j => od i j ((Y j - Y i)*w X Y i j)) = - Y i.
Hypothesis npos : (0 < n)%nat.
Variable wv : list (Z*Z*Z). Hypothesis cpos : Forall (fun t => let '(c,a,b) := t in (0 <= c)%Z) wv.
Variables K H H' rr : R.
Hypothesis all : forall x y r, 0 < r -> r*r = x*x+y*y -> H + Wv wv x y <= /r*/r*/r - K*/r + K/INR n*(r*r).
Hypothesis close : forall x y r, 0 < r -> r < rr -> r*r = x*x+y*y -> H' + Wv wv x y <= /r*/r*/r - K*/r + K/INR n*(r*r).
Lemma near a b : (a < n)%nat -> (b < n)%nat -> a <> b -> r X Y a b < rr -> INR n*(INR n-1)*H - INR n*amp wv + 2*(H'-H) <= 2*INR n - 3 - p1 n X Y.
Proof.
intros Ha Hb Nab C. assert (NR := nR n npos).
assert (V := virial n X Y distinct (Z.of_nat n) centralX centralY npos). unfold D1, Ds in V.
rewrite (s2_ext n (fun i j => uR (Z.of_nat n) (Po [1%Z]) (r X Y i j)) (fun i j => /r X Y i j)) in V by (intros; simpl; ring).
assert (I : INR n*(INR n-1)*H + (s2 n (fun i j => Wv wv (X j - X i) (Y j - Y i)) + (H'-H)*s2 n (one a b)) <= s2 n (w X Y) + ((-K)*s2 n (fun i j => /r X Y i j) + K/INR n*s2 n (fun i j => r X Y i j*r X Y i j))).
{ rewrite <- !s2_scl, <- s2_cst, <- !s2_add. apply s2_le; intros i j Hi Hj Nij. assert (P := r_pos n X Y distinct i j Hi Hj Nij).
  assert (E : r X Y i j*r X Y i j = (X j - X i)*(X j - X i) + (Y j - Y i)*(Y j - Y i)) by apply r_sq.
  assert (Q := all _ _ _ P E). unfold w.
  assert (CC : one a b i j = 0 \/ (one a b i j = 1 /\ r X Y i j < rr)).
  { unfold one. destruct (Nat.eqb_spec i a), (Nat.eqb_spec j b), (Nat.eqb_spec i b), (Nat.eqb_spec j a); subst; try (left; ring); try (exfalso; now apply Nab); right; (split; [ring|]); try exact C; rewrite r_sym; exact C. }
  destruct CC as [->|[-> L]]; [lra|]. assert (Q' := close _ _ _ P L E). lra. }
assert (W := waves_sum n X Y wv cpos). rewrite s2_one in I by assumption. rewrite <- V in I. unfold p1.
replace (- K*s2 n (fun i j => /r X Y i j) + K/INR n*(INR n*s2 n (fun i j => /r X Y i j))) with 0 in I by (field; lra). lra.
Qed.
End Near.
