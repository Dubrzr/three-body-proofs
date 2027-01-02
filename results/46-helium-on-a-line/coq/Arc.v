(* Along a motion : the distances, and the speeds which keep their sign ; an electron which falls reaches the nucleus. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop. Open Scope R_scope.

Section Arc.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).

(* ---------- along a solution ---------- *)
Section Along.
Variables (z : R -> nat -> R) (A B : R).
Hypothesis S : Sol z A B. Hypothesis I : forall u, A < u < B -> inv (z u). Hypothesis P : forall u, A < u < B -> 0 < z u 6%nat.
Lemma da u : A < u < B -> is_derive (fun u => z u 6%nat*z u 0%nat) u (z u 6%nat*z u 1%nat^2*z u 2%nat).
Proof.
intros Hu. assert (D1 := drh e z A B u S Hu). assert (D2 := dX1 e z A B u S Hu). destruct (I u Hu) as (J & _).
evar_last; [apply (is_derive_mult (fun u => z u 6%nat) (fun u => z u 0%nat) u _ _ D1 D2); intros; apply Rmult_comm|]. unfold plus, mult; simpl.
transitivity (z u 6%nat*z u 1%nat^2*z u 2%nat*(z u 0%nat^2+z u 1%nat^2)); [ring|rewrite J; ring].
Qed.
Lemma db u : A < u < B -> is_derive (fun u => z u 6%nat*z u 1%nat) u (z u 6%nat*z u 0%nat^2*z u 3%nat).
Proof.
intros Hu. assert (D1 := drh e z A B u S Hu). assert (D2 := dX2 e z A B u S Hu). destruct (I u Hu) as (J & _).
evar_last; [apply (is_derive_mult (fun u => z u 6%nat) (fun u => z u 1%nat) u _ _ D1 D2); intros; apply Rmult_comm|]. unfold plus, mult; simpl.
transitivity (z u 6%nat*z u 0%nat^2*z u 3%nat*(z u 0%nat^2+z u 1%nat^2)); [ring|rewrite J; ring].
Qed.
(* the speed of the electron 2 decreases *)
Definition p2 u := z u 3%nat/(z u 6%nat*z u 1%nat).
Lemma dp2 u : A < u < B -> z u 1%nat <> 0 -> is_derive p2 u (-(2*z u 0%nat^2*(1-e*z u 1%nat^4)/(z u 6%nat*z u 1%nat^2))).
Proof.
intros Hu N. assert (D1 := dw2 e z A B u S Hu). assert (D2 := db u Hu). destruct (I u Hu) as (_ & _ & J & _). assert (Pu := P u Hu).
evar_last; [apply (is_derive_div (fun u => z u 3%nat) (fun u => z u 6%nat*z u 1%nat) u _ _ D1 D2); apply Rmult_integral_contrapositive_currified; lra|].
unfold minus, plus, opp, mult, scal; simpl. field_simplify; [|lra|lra]. apply Rdiv_eq_compat_r || idtac. unfold Rdiv.
transitivity ((z u 0%nat^2*(2*z u 5%nat*z u 1%nat^2+2*e*z u 1%nat^4-z u 3%nat^2))*/(z u 6%nat*z u 1%nat^2)); [|rewrite J; field; lra]. field. lra.
Qed.
Lemma p2_dec a b : A < a -> a <= b -> b < B -> (forall u, a <= u <= b -> 0 < z u 1%nat) -> p2 b <= p2 a.
Proof.
intros Ha ab Hb X. apply Ropp_le_cancel. apply (incr (fun u => - p2 u) (fun u => 2*z u 0%nat^2*(1-e*z u 1%nat^4)/(z u 6%nat*z u 1%nat^2)) a b ab).
- intros u Hu. evar_last; [apply (is_derive_opp p2); apply dp2; [lra|specialize (X u ltac:(lra)); lra]|unfold opp; simpl; ring].
- intros u Hu. apply (continuous_opp p2). apply (ex_derive_continuous p2). eexists. apply dp2; [lra|specialize (X u ltac:(lra)); lra].
- intros u Hu. assert (Xu := X u ltac:(lra)). assert (Pu := P u ltac:(lra)). destruct (I u ltac:(lra)) as (J & _). assert (Q1 := pow2_ge_0 (z u 0%nat)). assert (Q2 := pow2_ge_0 (z u 1%nat)).
  assert (Q3 : 0 <= z u 1%nat^4 <= 1). { replace (z u 1%nat^4) with (z u 1%nat^2*z u 1%nat^2) by ring. nra. }
  assert (Q4 : 0 <= 1-e*z u 1%nat^4) by nra. assert (Q5 : 0 <= 2*z u 0%nat^2*(1-e*z u 1%nat^4)) by (apply Rmult_le_pos; lra).
  apply Rmult_le_pos; [exact Q5|]. apply Rlt_le, Rinv_0_lt_compat. apply Rmult_lt_0_compat; [exact Pu|apply pow_lt; exact Xu].
Qed.
Lemma p2_sgn u : A < u < B -> 0 < z u 1%nat -> (p2 u <= 0 <-> z u 3%nat <= 0) /\ (p2 u < 0 <-> z u 3%nat < 0).
Proof.
intros Hu X. assert (Q : 0 < z u 6%nat*z u 1%nat) by (apply Rmult_lt_0_compat; auto). assert (Q' := Rinv_0_lt_compat _ Q). assert (E : z u 3%nat = p2 u*(z u 6%nat*z u 1%nat)) by (unfold p2; field; split; [lra|]; specialize (P u Hu); lra).
set (k := z u 6%nat*z u 1%nat) in *. set (p := p2 u) in *. rewrite E. repeat split; intros H; nra.
Qed.
Lemma w2_stays a b : A < a -> a <= b -> b < B -> (forall u, a <= u <= b -> 0 < z u 1%nat) -> (z a 3%nat <= 0 -> z b 3%nat <= 0) /\ (z a 3%nat < 0 -> z b 3%nat < 0).
Proof.
intros Ha ab Hb X. assert (Q := p2_dec a b Ha ab Hb X). destruct (p2_sgn a ltac:(lra) (X a ltac:(lra))) as [[H1 H2] [H3 H4]]. destruct (p2_sgn b ltac:(lra) (X b ltac:(lra))) as [[K1 K2] [K3 K4]].
split; intros H; [apply K1|apply K3]; [specialize (H2 H)|specialize (H4 H)]; lra.
Qed.
(* energy of the electron 2, without scale *)
Lemma de2 u : A < u < B -> is_derive (fun u => z u 5%nat/z u 6%nat^2) u (2*e*z u 0%nat^2*z u 1%nat*z u 3%nat/z u 6%nat^2).
Proof.
intros Hu. assert (D1 := dE2 e z A B u S Hu). assert (D2 := drh e z A B u S Hu). assert (Pu := P u Hu).
assert (D3 := is_derive_pow (fun u => z u 6%nat) 2 u _ D2). assert (N : z u 6%nat^2 <> 0) by (apply pow_nonzero; lra).
evar_last; [exact (is_derive_div (fun u => z u 5%nat) (fun u => z u 6%nat^2) u _ _ D1 D3 N)|].
unfold minus, plus, opp, mult, scal; simpl. field. lra.
Qed.
End Along.

(* ---------- the same for the electron 1 ---------- *)
Lemma exch_inv z : inv z -> inv (exch z).
Proof. intros (I1 & I2 & I3 & I4). unfold Field.inv; cbn [exch]. repeat split; lra. Qed.
Definition p1 (z : R -> nat -> R) u := z u 2%nat/(z u 6%nat*z u 0%nat).
Lemma w1_stays z A B (S : Sol z A B) (I : forall u, A < u < B -> inv (z u)) (P : forall u, A < u < B -> 0 < z u 6%nat) a b :
  A < a -> a <= b -> b < B -> (forall u, a <= u <= b -> 0 < z u 0%nat) -> (z a 2%nat <= 0 -> z b 2%nat <= 0) /\ (z a 2%nat < 0 -> z b 2%nat < 0).
Proof. intros. apply (w2_stays (fun u => exch (z u)) A B (exch_sol e z A B S) (fun u Hu => exch_inv _ (I u Hu)) P a b); auto. Qed.

(* ---------- an electron which falls, while the other one is not at the nucleus, hits the nucleus soon ---------- *)
Definition ok (z : nat -> R) := 0 < z 0%nat /\ 0 < z 1%nat /\ z 4%nat < 0 /\ z 5%nat < 0.
Lemma ok_exch z : ok z -> ok (exch z). Proof. intros (O1 & O2 & O3 & O4). exact (conj O2 (conj O1 (conj O4 O3))). Qed.
Lemma fall al b0 p : 0 < al -> 0 < b0 -> 0 < p -> exists C, 0 < C /\ forall z A B T0 T, Sol z A B -> (forall u, A < u < B -> inv (z u)) -> (forall u, A < u < B -> 0 < z u 6%nat) ->
  A < T0 -> T0 <= T -> T < B -> (forall u, T0 <= u <= T -> ok (z u)) -> (forall u, T0 <= u <= T -> al <= z u 6%nat*z u 0%nat) -> z T0 6%nat*z T0 1%nat <= b0 -> p2 z T0 <= -p -> T - T0 <= C.
Proof.
intros Ha Hb Hp. set (K := 2*e/al^2+2). assert (al2 : 0 < al^2) by (apply pow_lt; exact Ha). assert (Kp : 0 < K). { assert (0 < 2*e/al^2) by (apply Rdiv_lt_0_compat; lra). unfold K. lra. }
set (k := Rmin 1 (p/(K+1))). assert (k1 := Rmin_l 1 (p/(K+1))). assert (k2 := Rmin_r 1 (p/(K+1))). assert (kp : 0 < k) by (apply Rmin_pos; [lra|apply Rdiv_lt_0_compat; lra]). fold k in k1, k2.
set (c := al/(al+b0)). assert (cp : 0 < c) by (apply Rdiv_lt_0_compat; lra). assert (Q0 : 0 < al*c*k) by (apply Rmult_lt_0_compat; [now apply Rmult_lt_0_compat|exact kp]).
exists (b0/(al*c*k)). split; [now apply Rdiv_lt_0_compat|]. intros z A B T0 T S I P H1 H2 H3 O Ga Gb Gp.
assert (W : forall u, T0 <= u <= T -> z u 3%nat <= - k).
{ intros u Hu. destruct (O u Hu) as (O1 & O2 & O3 & O4). destruct (I u ltac:(lra)) as (I1 & I2 & I3 & I4). assert (Pu := P u ltac:(lra)).
  assert (Dp := p2_dec z A B S I P T0 u ltac:(lra) ltac:(lra) ltac:(lra) ltac:(intros v Hv; destruct (O v ltac:(lra)) as (_ & ? & _); assumption)).
  specialize (Ga u Hu). set (b := z u 6%nat*z u 1%nat) in *. assert (bp : 0 < b) by (now apply Rmult_lt_0_compat). assert (E : z u 3%nat = p2 z u*b) by (unfold p2, b; field; lra).
  destruct (Rle_dec (z u 3%nat) (-k)) as [L|L]; [exact L|exfalso]. assert (L1 : p*b < k) by nra.
  assert (L2 : (K+1)*b < 1). { apply Rmult_lt_reg_l with p; [exact Hp|]. rewrite Rmult_1_r. replace (p*((K+1)*b)) with ((K+1)*(p*b)) by ring. apply Rlt_le_trans with ((K+1)*k); [apply Rmult_lt_compat_l; lra|].
    apply Rle_trans with ((K+1)*(p/(K+1))); [apply Rmult_le_compat_l; lra|right; field; lra]. }
  assert (B1 : b < 1) by nra. assert (B2 : K*b^2 < 1) by nra.
  assert (X2 : al^2*z u 1%nat^2 <= b^2). { unfold b. rewrite Rpow_mult_distr. apply Rmult_le_compat_r; [apply pow2_ge_0|]. assert (z u 0%nat <= 1) by nra. assert (al <= z u 6%nat) by nra. nra. }
  assert (Y2 : 2*e*z u 1%nat^2 <= (2*e/al^2)*b^2). { apply Rmult_le_reg_l with (al^2); [exact al2|]. replace (al^2*(2*e/al^2*b^2)) with (2*e*b^2) by (field; lra). nra. }
  assert (Z2 : z u 3%nat^2 >= 2 - K*b^2). { rewrite I3. unfold K. rewrite Rmult_plus_distr_r. replace (b^2) with (z u 6%nat^2*z u 1%nat^2) at 2 by (unfold b; ring). assert (0 <= (z u 5%nat + e + z u 6%nat^2)*z u 1%nat^2) by (apply Rmult_le_pos; [lra|apply pow2_ge_0]). lra. }
  assert (N : z u 3%nat < 0). { rewrite E. assert (p2 z u < 0) by lra. nra. } nra. }
assert (M : (fun u => - (z u 6%nat*z u 1%nat) - al*c*k*u) T0 <= (fun u => - (z u 6%nat*z u 1%nat) - al*c*k*u) T).
{ assert (D : forall u, T0 <= u <= T -> is_derive (fun u => - (z u 6%nat*z u 1%nat) - al*c*k*u) u (- (z u 6%nat*z u 0%nat^2*z u 3%nat) - al*c*k)).
  { intros u Hu. apply (is_derive_minus (fun u => - (z u 6%nat*z u 1%nat)) (fun u => al*c*k*u)); [apply (is_derive_opp (fun u => z u 6%nat*z u 1%nat)); apply (db z A B S I); lra|auto_derive; [exact Logic.I|ring]]. }
  refine (incr (fun u => - (z u 6%nat*z u 1%nat) - al*c*k*u) (fun u => - (z u 6%nat*z u 0%nat^2*z u 3%nat) - al*c*k) T0 T H2 _ _ _); [intros; apply D; lra|intros u Hu; eapply der_cont; apply D; lra|].
  intros u Hu. assert (Wu := W u ltac:(lra)). destruct (O u ltac:(lra)) as (O1 & O2 & O3 & O4). destruct (I u ltac:(lra)) as (I1 & _). assert (Pu := P u ltac:(lra)). assert (Gu := Ga u ltac:(lra)).
  (* b has decreased *)
  assert (Bu : z u 6%nat*z u 1%nat <= b0).
  { apply Rle_trans with (z T0 6%nat*z T0 1%nat); [|exact Gb]. apply Ropp_le_cancel. apply (incr (fun u => - (z u 6%nat*z u 1%nat)) (fun u => - (z u 6%nat*z u 0%nat^2*z u 3%nat)) T0 u ltac:(lra)).
    - intros v Hv. apply (is_derive_opp (fun u => z u 6%nat*z u 1%nat)). apply (db z A B S I). lra.
    - intros v Hv. apply (continuous_opp (fun u => z u 6%nat*z u 1%nat)). eapply der_cont. apply (db z A B S I). lra.
    - intros v Hv. assert (Wv := W v ltac:(lra)). assert (Pv := P v ltac:(lra)). assert (0 <= z v 6%nat*z v 0%nat^2) by (apply Rmult_le_pos; [lra|apply pow2_ge_0]). nra. }
  assert (Cx : c <= z u 0%nat). { unfold c. apply Rle_div_l; [lra|]. set (r := z u 6%nat) in *. set (a := z u 0%nat) in *. set (b := z u 1%nat) in *. assert (T1 : 1 <= a + b) by nra.
    (* al <= r a, r b <= b0 : a (al + b0) >= a al + a r b >= ... *) assert (T2 : al*b <= r*a*b) by (apply Rmult_le_compat_r; lra). assert (T3 : a*(r*b) <= a*b0) by (apply Rmult_le_compat_l; lra). nra. }
  assert (G1 : al*c <= z u 6%nat*z u 0%nat*z u 0%nat) by (apply Rmult_le_compat; lra).
  assert (G2 : al*c*k <= (z u 6%nat*z u 0%nat*z u 0%nat)*(- z u 3%nat)) by (apply Rmult_le_compat; [apply Rmult_le_pos; lra|lra|exact G1|lra]). simpl. lra. }
cbv beta in M. destruct (O T ltac:(lra)) as (_ & O2 & _). assert (PT := P T ltac:(lra)). assert (0 < z T 6%nat*z T 1%nat) by (now apply Rmult_lt_0_compat).
apply Rle_div_r; [exact Q0|]. lra.
Qed.
End Arc.
