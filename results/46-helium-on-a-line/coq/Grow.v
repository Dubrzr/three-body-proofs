(* The quantity L of the paper, in the regular variables, increases along every variation of a motion. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alg Var. Require Growth Motion. Open Scope R_scope.

Section Grow.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Definition dc1 (z q : nat -> R) := q 6%nat*z 0%nat + z 6%nat*q 0%nat.
Definition dc2 (z q : nat -> R) := q 6%nat*z 1%nat + z 6%nat*q 1%nat.
Definition kk (z : nat -> R) := 2*z 6%nat^3*(z 0%nat*z 1%nat)^2.
Definition Lam (z q : nat -> R) := ((z 6%nat*z 0%nat)^3*q 2%nat - (z 6%nat*z 0%nat)^2*z 2%nat*dc1 z q)/(1-e*z 0%nat^4) - ((z 6%nat*z 1%nat)^3*q 3%nat - (z 6%nat*z 1%nat)^2*z 3%nat*dc2 z q)/(1-e*z 1%nat^4).
Definition Mu (z q : nat -> R) := q 4%nat/z 6%nat^2 - 2*z 4%nat*q 6%nat/z 6%nat^3 - 2*e*z 6%nat*z 0%nat*dc1 z q/z 6%nat^4.
Definition Psr (z : nat -> R) := e/z 6%nat^4/(10-3*e)*(z 2%nat*z 0%nat^5/z 6%nat*(1-e*z 0%nat^4)*h1 (z 0%nat^2) (z 1%nat^2) (z 2%nat^2/2) (z 3%nat^2/2) + z 3%nat*z 1%nat^5/z 6%nat*(1-e*z 1%nat^4)*h1 (z 1%nat^2) (z 0%nat^2) (z 3%nat^2/2) (z 2%nat^2/2)).
Definition Up (z q : nat -> R) := Mu z q - Psr z*Lam z q.
Definition LL (z q : nat -> R) := Lam z q*Up z q.

Section At.
Variables (z q : R -> nat -> R) (A B : R).
Hypothesis S : Sol z A B. Hypothesis I : forall u, A < u < B -> inv (z u). Hypothesis P : forall u, A < u < B -> 0 < z u 6%nat.
Hypothesis Vq : var e z q A B. Hypothesis J : forall u, A < u < B -> JJ4 (z u) (q u).
(* physical variables along the solution *)
Definition rr1 u := (z u 6%nat*z u 0%nat)^2. Definition rr2 u := (z u 6%nat*z u 1%nat)^2.
Definition pp1 u := z u 2%nat/(z u 6%nat*z u 0%nat). Definition pp2 u := z u 3%nat/(z u 6%nat*z u 1%nat).
Definition aa1 u := 2*(z u 6%nat*z u 0%nat)*dc1 (z u) (q u) - pp1 u*q u 7%nat. Definition aa2 u := 2*(z u 6%nat*z u 1%nat)*dc2 (z u) (q u) - pp2 u*q u 7%nat.
Definition bb1 u := q u 2%nat/(z u 6%nat*z u 0%nat) - z u 2%nat*dc1 (z u) (q u)/(z u 6%nat*z u 0%nat)^2 - Motion.Fo e (rr1 u) (rr2 u)*q u 7%nat.
Definition bb2 u := q u 3%nat/(z u 6%nat*z u 1%nat) - z u 3%nat*dc2 (z u) (q u)/(z u 6%nat*z u 1%nat)^2 - Motion.Fo e (rr2 u) (rr1 u)*q u 7%nat.
Lemma dFo (f g : R -> R) u f' g' : is_derive f u f' -> is_derive g u g' -> f u <> 0 -> f u + g u <> 0 -> is_derive (fun u => Motion.Fo e (f u) (g u)) u (2*f'/(f u)^3 - 2*e*(f'+g')/(f u+g u)^3).
Proof.
intros Df Dg N1 N2. unfold Motion.Fo. evar_last; [auto_derive; [repeat split; try (eexists; eassumption); auto|]; reflexivity|]. rewrite ?(is_derive_unique (fun z : R => f z) u _ Df), ?(is_derive_unique (fun z : R => g z) u _ Dg). field. auto.
Qed.
Section Here.
Variable u : R. Hypothesis Hu : A < u < B. Hypothesis X1 : 0 < z u 0%nat. Hypothesis X2 : 0 < z u 1%nat.
Lemma c1p : 0 < z u 6%nat*z u 0%nat. Proof. apply Rmult_lt_0_compat; [now apply P|exact X1]. Qed.
Lemma c2p : 0 < z u 6%nat*z u 1%nat. Proof. apply Rmult_lt_0_compat; [now apply P|exact X2]. Qed.
Lemma ddc1 : is_derive (fun u => dc1 (z u) (q u)) u (q u 6%nat*z u 1%nat^2*z u 2%nat + 2*z u 6%nat*z u 1%nat*q u 1%nat*z u 2%nat + z u 6%nat*z u 1%nat^2*q u 2%nat).
Proof.
assert (D1 := is_derive_mult _ _ u _ _ (Vq u Hu 6%nat ltac:(lia)) (dX1 e z A B u S Hu) Rmult_comm). assert (D2 := is_derive_mult _ _ u _ _ (drh e z A B u S Hu) (Vq u Hu 0%nat ltac:(lia)) Rmult_comm).
unfold dc1. evar_last; [exact (is_derive_plus _ _ u _ _ D1 D2)|]. destruct (I u Hu) as (I1 & _). destruct (J u Hu) as (J1 & _). cbn [W]. unfold plus, mult, aaz, daa, ccz, dcc; simpl.
transitivity ((q u 6%nat*z u 1%nat^2*z u 2%nat + 2*z u 6%nat*z u 1%nat*q u 1%nat*z u 2%nat + z u 6%nat*z u 1%nat^2*q u 2%nat)*(z u 0%nat^2+z u 1%nat^2) + 2*z u 6%nat*z u 1%nat^2*z u 2%nat*(z u 0%nat*q u 0%nat+z u 1%nat*q u 1%nat)); [unfold mult; simpl; ring|rewrite I1, J1; ring].
Qed.
Lemma drr1 : is_derive rr1 u (pp1 u*kk (z u)).
Proof. unfold rr1. evar_last; [apply (is_derive_pow (fun u => z u 6%nat*z u 0%nat) 2 u _ (da e z A B S I u Hu))|]. simpl. assert (Q := dr1_alg (z u 0%nat) (z u 1%nat) (z u 2%nat) (z u 6%nat) X1 (P u Hu)). unfold pp1, kk. rewrite <- Q. ring. Qed.
Lemma dpp1 : is_derive pp1 u (Motion.Fo e (rr1 u) (rr2 u)*kk (z u)).
Proof.
assert (C := c1p). assert (Pu := P u Hu). assert (D1 := dw1 e z A B u S Hu). assert (D2 := da e z A B S I u Hu). destruct (I u Hu) as (I1 & I2 & _).
assert (Q := dp1_alg e (z u 0%nat) (z u 1%nat) (z u 2%nat) (z u 4%nat) (z u 6%nat) X1 (P u Hu) I1 I2).
unfold pp1. evar_last; [exact (is_derive_div _ _ u _ _ D1 D2 (Rgt_not_eq _ _ C))|]. unfold kk. change (Motion.Fo e (rr1 u) (rr2 u)) with (Fk e (rr1 u) (rr2 u)). unfold rr1, rr2. rewrite <- Q. unfold minus, plus, opp, mult, scal; simpl. field. split; lra.
Qed.
Lemma daa1 : is_derive aa1 u (bb1 u*kk (z u)).
Proof.
assert (C := c1p). assert (Pu := P u Hu). assert (D1 := da e z A B S I u Hu). assert (D2 := ddc1). assert (D3 := dpp1). assert (D4 := Vq u Hu 7%nat ltac:(lia)).
assert (E1 := is_derive_mult _ _ u _ _ (is_derive_scal _ u 2 _ D1) D2 Rmult_comm). assert (E2 := is_derive_mult _ _ u _ _ D3 D4 Rmult_comm).
assert (Q := ddr1_alg (z u 0%nat) (z u 1%nat) (z u 2%nat) (z u 6%nat) (q u 0%nat) (q u 1%nat) (q u 2%nat) (q u 6%nat) X1 (P u Hu)).
unfold aa1. evar_last; [exact (is_derive_minus _ _ u _ _ E1 E2)|]. cbn [W]. unfold minus, plus, opp, mult, scal; simpl. unfold mult; simpl. unfold bb1. fold (dc1 (z u) (q u)) in Q. unfold pp1, kk in *. 
match type of Q with ?l = ?r => transitivity (l - (Motion.Fo e (rr1 u) (rr2 u)*(2*z u 6%nat^3*(z u 0%nat*z u 1%nat)^2)*q u 7%nat + z u 2%nat/(z u 6%nat*z u 0%nat)*(6*z u 6%nat^2*q u 6%nat*(z u 0%nat*z u 1%nat)^2 + 4*z u 6%nat^3*(z u 0%nat*z u 1%nat)*(q u 0%nat*z u 1%nat+z u 0%nat*q u 1%nat)))) end.
- unfold dc1. ring.
- rewrite Q. unfold dc1. ring.
Qed.
End Here.
End At.

Lemma kk_exch z : kk (exch z) = kk z. Proof. unfold kk; cbn [exch]. ring. Qed.
Section Both.
Variables (z q : R -> nat -> R) (A B : R).
Hypothesis S : Sol z A B. Hypothesis I : forall u, A < u < B -> inv (z u). Hypothesis P : forall u, A < u < B -> 0 < z u 6%nat.
Hypothesis Vq : var e z q A B. Hypothesis J : forall u, A < u < B -> JJ4 (z u) (q u).
Let Sx := exch_sol e z A B S. Let Ix := fun u Hu => exch_inv e _ (I u Hu). Let Vx := exch_var e z q A B Vq. Let Jx := fun u Hu => JJ_exch _ _ (J u Hu).
Notation rr1 := (rr1 z). Notation rr2 := (rr2 z). Notation pp1 := (pp1 z). Notation pp2 := (pp2 z). Notation aa1 := (aa1 z q). Notation aa2 := (aa2 z q). Notation bb1 := (bb1 z q). Notation bb2 := (bb2 z q).
Section Here2.
Variable u : R. Hypothesis Hu : A < u < B. Hypothesis X1 : 0 < z u 0%nat. Hypothesis X2 : 0 < z u 1%nat.
Lemma drr2 : is_derive rr2 u (pp2 u*kk (z u)). Proof. rewrite <- kk_exch. exact (drr1 (fun u => exch (z u)) A B Sx Ix P u Hu X2). Qed.
Lemma dpp2 : is_derive pp2 u (Motion.Fo e (rr2 u) (rr1 u)*kk (z u)). Proof. rewrite <- kk_exch. exact (dpp1 (fun u => exch (z u)) A B Sx Ix P u Hu X2). Qed.
Lemma daa2 : is_derive aa2 u (bb2 u*kk (z u)). Proof. rewrite <- kk_exch. exact (daa1 (fun u => exch (z u)) (fun u => exch (q u)) A B Sx Ix P Vx Jx u Hu X2). Qed.
Lemma dbb1 : is_derive bb1 u ((2/rr1 u^3*aa1 u - 2*e/(rr1 u+rr2 u)^3*(aa1 u+aa2 u))*kk (z u)).
Proof.
assert (Pu := P u Hu). assert (C : 0 < z u 6%nat*z u 0%nat) by (now apply Rmult_lt_0_compat). assert (C' : 0 < z u 6%nat*z u 1%nat) by (now apply Rmult_lt_0_compat).
assert (R1 : 0 < rr1 u) by (now apply pow_lt). assert (R2 : 0 < rr2 u) by (now apply pow_lt). destruct (I u Hu) as (I1 & I2 & _). destruct (J u Hu) as (J1 & J2 & _).
assert (D1 := da e z A B S I u Hu). assert (D2 := ddc1 z q A B S I Vq J u Hu). assert (D3 := Vq u Hu 2%nat ltac:(lia)). assert (D4 := dw1 e z A B u S Hu). assert (D5 := Vq u Hu 7%nat ltac:(lia)).
assert (E1 := is_derive_div _ _ u _ _ D3 D1 (Rgt_not_eq _ _ C)). assert (E2 := is_derive_mult _ _ u _ _ D4 D2 Rmult_comm). assert (E3 := is_derive_pow _ 2 u _ D1).
assert (E4 := is_derive_div _ _ u _ _ E2 E3 (Rgt_not_eq _ _ (pow_lt _ 2 C))).
assert (E5 := dFo rr1 rr2 u _ _ (drr1 z A B S I P u Hu X1) drr2 (Rgt_not_eq _ _ R1) ltac:(lra)). assert (E6 := is_derive_mult _ _ u _ _ E5 D5 Rmult_comm).
assert (Q := ddp1_alg e (z u 0%nat) (z u 1%nat) (z u 2%nat) (z u 4%nat) (z u 6%nat) (q u 0%nat) (q u 1%nat) (q u 2%nat) (q u 4%nat) (q u 6%nat) X1 Pu I1 I2 J1 J2). cbv zeta in Q. fold (dc1 (z u) (q u)) in Q. fold (dc2 (z u) (q u)) in Q.
unfold Grow.bb1. evar_last; [exact (is_derive_minus _ _ u _ _ (is_derive_minus _ _ u _ _ E1 E4) E6)|]. cbn [W]. unfold minus, plus, opp, mult, scal; simpl. unfold mult; simpl.
match type of Q with ?l = ?r => transitivity (l - ((2*(pp1 u*kk (z u))/rr1 u^3 - 2*e*(pp1 u*kk (z u)+pp2 u*kk (z u))/(rr1 u+rr2 u)^3)*q u 7%nat + Motion.Fo e (rr1 u) (rr2 u)*(6*z u 6%nat^2*q u 6%nat*(z u 0%nat*z u 1%nat)^2 + 4*z u 6%nat^3*(z u 0%nat*z u 1%nat)*(q u 0%nat*z u 1%nat+z u 0%nat*q u 1%nat)))) end.
- unfold dc1. field. split; lra.
- rewrite Q. change (Fk e ((z u 6%nat*z u 0%nat)^2) ((z u 6%nat*z u 1%nat)^2)) with (Motion.Fo e (rr1 u) (rr2 u)). fold (rr1 u). fold (rr2 u). fold (kk (z u)). unfold Grow.aa1, Grow.aa2. 
  generalize (Motion.Fo e (rr1 u) (rr2 u)) (kk (z u)) (pp1 u) (pp2 u) (dc1 (z u) (q u)) (dc2 (z u) (q u)) (z u 6%nat*z u 0%nat) (z u 6%nat*z u 1%nat). intros. field. split; lra.
Qed.
End Here2.
End Both.

Section Both3.
Variables (z q : R -> nat -> R) (A B : R).
Hypothesis S : Sol z A B. Hypothesis I : forall u, A < u < B -> inv (z u). Hypothesis P : forall u, A < u < B -> 0 < z u 6%nat.
Hypothesis Vq : var e z q A B. Hypothesis J : forall u, A < u < B -> JJ4 (z u) (q u).
Notation rr1 := (rr1 z). Notation rr2 := (rr2 z). Notation pp1 := (pp1 z). Notation pp2 := (pp2 z). Notation aa1 := (aa1 z q). Notation aa2 := (aa2 z q). Notation bb1 := (bb1 z q). Notation bb2 := (bb2 z q).
Lemma dbb2 u : A < u < B -> 0 < z u 0%nat -> 0 < z u 1%nat -> is_derive bb2 u ((2/rr2 u^3*aa2 u - 2*e/(rr1 u+rr2 u)^3*(aa1 u+aa2 u))*kk (z u)).
Proof.
intros Hu X1 X2. rewrite <- kk_exch. replace (rr1 u + rr2 u) with (rr2 u + rr1 u) by ring. replace (aa1 u + aa2 u) with (aa2 u + aa1 u) by ring.
exact (dbb1 (fun u => exch (z u)) (fun u => exch (q u)) A B (exch_sol e z A B S) (fun u Hu => exch_inv e _ (I u Hu)) P (exch_var e z q A B Vq) (fun u Hu => JJ_exch _ _ (J u Hu)) u Hu X2 X1).
Qed.
Lemma phys_lam v : A < v < B -> 0 < z v 0%nat -> 0 < z v 1%nat -> Motion.lam e rr1 rr2 bb1 bb2 v = Lam (z v) (q v).
Proof.
intros Hv Y1 Y2. assert (Pv := P v Hv). destruct (I v Hv) as (I1 & _ & _ & I4). assert (I1' : z v 1%nat^2 + z v 0%nat^2 = 1) by lra. assert (I4' : z v 5%nat + z v 4%nat + e = - z v 6%nat^2) by lra.
assert (Q1 := lam1_alg e (z v 0%nat) (z v 1%nat) (z v 2%nat) (z v 4%nat) (z v 5%nat) (z v 6%nat) (q v 0%nat) (q v 2%nat) (q v 6%nat) Y1 Y2 Pv I1 I4 He (q v 7%nat)).
assert (Q2 := lam1_alg e (z v 1%nat) (z v 0%nat) (z v 3%nat) (z v 5%nat) (z v 4%nat) (z v 6%nat) (q v 1%nat) (q v 3%nat) (q v 6%nat) Y2 Y1 Pv I1' I4' He (q v 7%nat)).
fold (dc1 (z v) (q v)) in Q1. fold (dc2 (z v) (q v)) in Q2. unfold Motion.lam, Lam. 
change (bb1 v/Motion.Fo e (rr1 v) (rr2 v)) with ((q v 2%nat/(z v 6%nat*z v 0%nat) - z v 2%nat*dc1 (z v) (q v)/(z v 6%nat*z v 0%nat)^2 - Fk e ((z v 6%nat*z v 0%nat)^2) ((z v 6%nat*z v 1%nat)^2)*q v 7%nat)/Fk e ((z v 6%nat*z v 0%nat)^2) ((z v 6%nat*z v 1%nat)^2)).
change (bb2 v/Motion.Fo e (rr2 v) (rr1 v)) with ((q v 3%nat/(z v 6%nat*z v 1%nat) - z v 3%nat*dc2 (z v) (q v)/(z v 6%nat*z v 1%nat)^2 - Fk e ((z v 6%nat*z v 1%nat)^2) ((z v 6%nat*z v 0%nat)^2)*q v 7%nat)/Fk e ((z v 6%nat*z v 1%nat)^2) ((z v 6%nat*z v 0%nat)^2)).
rewrite Q1, Q2. ring.
Qed.
Lemma phys_mu v : A < v < B -> 0 < z v 0%nat -> 0 < z v 1%nat -> Motion.mu e rr1 pp1 rr2 aa1 bb1 v = Mu (z v) (q v).
Proof.
intros Hv Y1 Y2. assert (Pv := P v Hv). destruct (I v Hv) as (I1 & I2 & _). destruct (J v Hv) as (J1 & J2 & _).
assert (Q := mu1_alg e (z v 0%nat) (z v 1%nat) (z v 2%nat) (z v 4%nat) (z v 6%nat) (q v 0%nat) (q v 2%nat) (q v 4%nat) (q v 6%nat) Y1 Pv I1 I2 J2). fold (dc1 (z v) (q v)) in Q. unfold Mu. rewrite <- Q.
change (Fk e ((z v 6%nat*z v 0%nat)^2) ((z v 6%nat*z v 1%nat)^2)) with (Motion.Fo e (rr1 v) (rr2 v)). unfold Motion.mu, Grow.aa1, Grow.bb1. change (z v 2%nat/(z v 6%nat*z v 0%nat)) with (pp1 v). ring.
Qed.
Lemma phys_psi v : A < v < B -> 0 < z v 0%nat -> 0 < z v 1%nat -> Motion.psi e rr1 pp1 rr2 pp2 v = Psr (z v).
Proof.
intros Hv Y1 Y2. assert (Pv := P v Hv). destruct (I v Hv) as (I1 & _). exact (psi_alg e (z v 0%nat) (z v 1%nat) (z v 2%nat) (z v 3%nat) (z v 6%nat) Y1 Y2 Pv I1 He).
Qed.
Theorem growu u : A < u < B -> 0 < z u 0%nat -> 0 < z u 1%nat -> z u 4%nat <= 0 -> z u 5%nat <= 0 ->
  exists dL, is_derive (fun u => LL (z u) (q u)) u dL /\ kk (z u)*(2*z u 6%nat^2*Up (z u) (q u)^2 + 3*e/(100*(z u 6%nat^2)^4)*Lam (z u) (q u)^2) <= dL.
Proof.
intros Hu X1 X2 E1 E2. assert (Pu := P u Hu). destruct (I u Hu) as (I1 & I2 & I3 & I4). assert (kp : 0 < kk (z u)) by (unfold kk; apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [lra|now apply pow_lt]|apply pow_lt; now apply Rmult_lt_0_compat]).
set (k := kk (z u)) in *. set (f := fun t => u + t/k). assert (f0 : f 0 = u) by (unfold f; field; lra).
assert (Df : is_derive f 0 (/k)) by (unfold f; auto_derive; [lra|field; lra]).
assert (Rp : forall (g : R -> R) l, is_derive g u (l*k) -> is_derive (fun t => g (f t)) 0 l).
{ intros g l Dg. evar_last; [apply (is_derive_comp g f); [rewrite f0; exact Dg|exact Df]|]. unfold scal; simpl; unfold mult; simpl. field. lra. }
assert (Srr : rr1 u + rr2 u = z u 6%nat^2) by (unfold Grow.rr1, Grow.rr2; apply (sum_r _ _ _ I1)).
assert (G := Motion.growth e He (fun t => rr1 (f t)) (fun t => pp1 (f t)) (fun t => rr2 (f t)) (fun t => pp2 (f t)) (fun t => aa1 (f t)) (fun t => bb1 (f t)) (fun t => aa2 (f t)) (fun t => bb2 (f t)) 0). cbv beta in G. rewrite !f0 in G.
destruct G as (dL & DL & HL).
- apply pow_lt. now apply Rmult_lt_0_compat.
- apply pow_lt. now apply Rmult_lt_0_compat.
- assert (Q := en1_alg (z u 0%nat) (z u 2%nat) (z u 4%nat) (z u 6%nat) X1 Pu I2). unfold Grow.rr1, Grow.pp1. rewrite Q. apply Rmult_le_reg_r with (z u 6%nat^2); [now apply pow_lt|]. replace (z u 4%nat/z u 6%nat^2*z u 6%nat^2) with (z u 4%nat) by (field; lra). lra.
- assert (Q := en1_alg (z u 1%nat) (z u 3%nat) (z u 5%nat) (z u 6%nat) X2 Pu I3). unfold Grow.rr2, Grow.pp2. rewrite Q. apply Rmult_le_reg_r with (z u 6%nat^2); [now apply pow_lt|]. replace (z u 5%nat/z u 6%nat^2*z u 6%nat^2) with (z u 5%nat) by (field; lra). lra.
- apply (Rp rr1). apply (drr1 z A B S I P u Hu X1).
- apply (Rp rr2). apply (drr2 z A B S I P u Hu X2).
- apply (Rp pp1). apply (dpp1 z A B S I P u Hu X1).
- apply (Rp pp2). apply (dpp2 z A B S I P u Hu X2).
- apply (Rp aa1). apply (daa1 z q A B S I P Vq J u Hu X1).
- apply (Rp bb1). apply (dbb1 z q A B S I P Vq J u Hu X1 X2).
- apply (Rp bb2). apply (dbb2 u Hu X1 X2).
- (* the variation does not change the energy *)
  assert (Q1 := phys_mu u Hu X1 X2). unfold Motion.mu in Q1. rewrite Q1.
  assert (Q2 := mu1_alg e (z u 1%nat) (z u 0%nat) (z u 3%nat) (z u 5%nat) (z u 6%nat) (q u 1%nat) (q u 3%nat) (q u 5%nat) (q u 6%nat) X2 Pu ltac:(lra) I3). destruct (J u Hu) as (J1 & J2 & J3 & J4). specialize (Q2 J3).
  fold (dc2 (z u) (q u)) in Q2. change (Fk e ((z u 6%nat*z u 1%nat)^2) ((z u 6%nat*z u 0%nat)^2)) with (Motion.Fo e (rr2 u) (rr1 u)) in Q2. change (z u 3%nat/(z u 6%nat*z u 1%nat)) with (pp2 u) in Q2.
  replace (pp2 u*bb2 u - Motion.Fo e (rr2 u) (rr1 u)*aa2 u) with (q u 5%nat/z u 6%nat^2 - 2*z u 5%nat*q u 6%nat/z u 6%nat^3 - 2*e*z u 6%nat*z u 1%nat*dc2 (z u) (q u)/z u 6%nat^4) by (rewrite <- Q2; unfold Grow.bb2, Grow.aa2; ring).
  assert (Q3 := sum_dr (z u 0%nat) (z u 1%nat) (z u 6%nat) (q u 0%nat) (q u 1%nat) (q u 6%nat) I1 J1). fold (dc1 (z u) (q u)) in Q3. fold (dc2 (z u) (q u)) in Q3. unfold Mu.
  transitivity ((q u 4%nat + q u 5%nat + 2*z u 6%nat*q u 6%nat)/z u 6%nat^2 - 2*q u 6%nat/z u 6%nat^3*(z u 4%nat + z u 5%nat + e + z u 6%nat^2) - e/z u 6%nat^4*(2*(z u 6%nat*z u 0%nat)*dc1 (z u) (q u) + 2*(z u 6%nat*z u 1%nat)*dc2 (z u) (q u) - 2*z u 6%nat*q u 6%nat)); [field; lra|].
  rewrite J4, Q3. replace (z u 4%nat + z u 5%nat + e + z u 6%nat^2) with 0 by lra. field. lra.
- exists (k*dL). split.
  + assert (Dg : is_derive (fun v => (v-u)*k) u k) by (auto_derive; [exact Logic.I|ring]).
    assert (D2 : is_derive (fun v => Motion.L e (fun t => rr1 (f t)) (fun t => pp1 (f t)) (fun t => rr2 (f t)) (fun t => pp2 (f t)) (fun t => aa1 (f t)) (fun t => bb1 (f t)) (fun t => bb2 (f t)) ((v-u)*k)) u (k*dL)).
    { apply (is_derive_comp (Motion.L e (fun t => rr1 (f t)) (fun t => pp1 (f t)) (fun t => rr2 (f t)) (fun t => pp2 (f t)) (fun t => aa1 (f t)) (fun t => bb1 (f t)) (fun t => bb2 (f t))) (fun v => (v-u)*k) u dL k); [|exact Dg]. replace ((u-u)*k) with 0 by ring. exact DL. }
    destruct (cont_pos (fun u => z u 0%nat) u (sol_cont 8 (V e) z A B 0%nat u S Hu ltac:(lia)) X1) as (d1 & d1p & C1). destruct (cont_pos (fun u => z u 1%nat) u (sol_cont 8 (V e) z A B 1%nat u S Hu ltac:(lia)) X2) as (d2 & d2p & C2).
    set (m := Rmin (Rmin d1 d2) (Rmin (u-A) (B-u))). assert (m1 := Rmin_l (Rmin d1 d2) (Rmin (u-A) (B-u))). assert (m2 := Rmin_r (Rmin d1 d2) (Rmin (u-A) (B-u))). assert (m3 := Rmin_l d1 d2). assert (m4 := Rmin_r d1 d2). assert (m5 := Rmin_l (u-A) (B-u)). assert (m6 := Rmin_r (u-A) (B-u)).
    assert (mp : 0 < m) by (unfold m; repeat apply Rmin_pos; lra). fold m in m1, m2.
    refine (is_derive_ext_loc _ _ _ _ _ D2). exists (mkposreal m mp). intros v Hv.
    change (Rabs (v-u) < m) in Hv. assert (Hv' : A < v < B) by (apply Rabs_lt_between' in Hv; lra). specialize (C1 v ltac:(lra)). specialize (C2 v ltac:(lra)).
    assert (fv : f ((v-u)*k) = v) by (unfold f; field; lra). unfold Motion.L. 
    change (Motion.lam e (fun t => rr1 (f t)) (fun t => rr2 (f t)) (fun t => bb1 (f t)) (fun t => bb2 (f t)) ((v-u)*k)) with (Motion.lam e rr1 rr2 bb1 bb2 (f ((v-u)*k))).
    change (Motion.mu e (fun t => rr1 (f t)) (fun t => pp1 (f t)) (fun t => rr2 (f t)) (fun t => aa1 (f t)) (fun t => bb1 (f t)) ((v-u)*k)) with (Motion.mu e rr1 pp1 rr2 aa1 bb1 (f ((v-u)*k))).
    change (Motion.psi e (fun t => rr1 (f t)) (fun t => pp1 (f t)) (fun t => rr2 (f t)) (fun t => pp2 (f t)) ((v-u)*k)) with (Motion.psi e rr1 pp1 rr2 pp2 (f ((v-u)*k))).
    rewrite fv, phys_lam, phys_mu, phys_psi by assumption. reflexivity.
  + change (Motion.lam e (fun t => rr1 (f t)) (fun t => rr2 (f t)) (fun t => bb1 (f t)) (fun t => bb2 (f t)) 0) with (Motion.lam e rr1 rr2 bb1 bb2 (f 0)) in HL.
    change (Motion.mu e (fun t => rr1 (f t)) (fun t => pp1 (f t)) (fun t => rr2 (f t)) (fun t => aa1 (f t)) (fun t => bb1 (f t)) 0) with (Motion.mu e rr1 pp1 rr2 aa1 bb1 (f 0)) in HL.
    change (Motion.psi e (fun t => rr1 (f t)) (fun t => pp1 (f t)) (fun t => rr2 (f t)) (fun t => pp2 (f t)) 0) with (Motion.psi e rr1 pp1 rr2 pp2 (f 0)) in HL.
    rewrite f0, Srr, phys_lam, phys_mu, phys_psi in HL by assumption. apply Rmult_le_compat_l; [lra|exact HL].
Qed.
(* Lam and Up are regular, also at the hits *)
Lemma exz i u : A < u < B -> (i < 8)%nat -> ex_derive (fun u => z u i) u. Proof. intros Hu Hi. eexists. now apply S. Qed.
Lemma exq i u : A < u < B -> (i < 8)%nat -> ex_derive (fun u => q u i) u. Proof. intros Hu Hi. eexists. now apply Vq. Qed.
Lemma N4 X : X^2 <= 1 -> 1 - e*X^4 <> 0. Proof. intros H. assert (0 <= X^2) by apply pow2_ge_0. replace (X^4) with (X^2*X^2) by ring. assert (0 <= X^2*X^2 <= 1) by nra. nra. Qed.
Ltac exd u Hu := lazymatch goal with
  | |- ex_derive (fun x => z x ?i) _ => apply (exz i u Hu); lia
  | |- ex_derive (fun x => q x ?i) _ => apply (exq i u Hu); lia
  | |- ex_derive (fun _ => ?a) _ => apply (@ex_derive_const R_AbsRing R_NormedModule)
  | |- ex_derive (fun x => @?f x + @?g x) _ => apply (ex_derive_plus f g); exd u Hu
  | |- ex_derive (fun x => @?f x - @?g x) _ => apply (ex_derive_minus f g); exd u Hu
  | |- ex_derive (fun x => @?f x * @?g x) _ => apply (ex_derive_mult f g); exd u Hu
  | |- ex_derive (fun x => @?f x / @?g x) _ => apply (ex_derive_div f g); [exd u Hu|exd u Hu|]
  | |- ex_derive (fun x => (@?f x)^?n) _ => apply (ex_derive_pow f n); exd u Hu end.
Lemma Lam_ex u : A < u < B -> ex_derive (fun u => Lam (z u) (q u)) u.
Proof.
intros Hu. destruct (I u Hu) as (I1 & _). assert (a1 := pow2_ge_0 (z u 0%nat)). assert (a2 := pow2_ge_0 (z u 1%nat)). assert (n1 := N4 (z u 0%nat) ltac:(lra)). assert (n2 := N4 (z u 1%nat) ltac:(lra)).
unfold Lam, dc1, dc2. exd u Hu; [exact n1|exact n2].
Qed.
Lemma Up_ex u : A < u < B -> ex_derive (fun u => Up (z u) (q u)) u.
Proof.
intros Hu. assert (Pu := P u Hu). assert (D1 := Lam_ex u Hu). unfold Up. apply (ex_derive_minus (fun u => Mu (z u) (q u)) (fun u => Psr (z u)*Lam (z u) (q u))).
- unfold Mu, dc1. exd u Hu; apply pow_nonzero; lra.
- apply (ex_derive_mult (fun u => Psr (z u)) (fun u => Lam (z u) (q u))); [|exact D1]. unfold Psr, h1. exd u Hu; try (apply pow_nonzero; lra); lra.
Qed.
End Both3.

(* ---------- a product which increases keeps the signs ---------- *)
Lemma signs (l m L' : R -> R) U : 0 < U -> (forall u, 0 <= u <= U -> continuous l u) -> (forall u, 0 <= u <= U -> continuous m u) ->
  (forall u, 0 < u < U -> is_derive (fun u => l u*m u) u (L' u) /\ exists c1 c2, 0 < c1 /\ 0 < c2 /\ c1*m u^2 + c2*l u^2 <= L' u) -> l 0 <= 0 -> m 0 <= 0 -> l 0 < 0 \/ m 0 < 0 ->
  (forall u, 0 < u <= U -> l u < 0 /\ m u < 0) /\ forall u, 0 <= u <= U -> l 0*m 0 <= l u*m u.
Proof.
intros U0 Cl Cm D l0 m0 N.
assert (Pd : forall u, 0 < u < U -> 0 <= L' u). { intros u Hu. destruct (D u Hu) as (_ & c1 & c2 & c1p & c2p & H). assert (Q1 := pow2_ge_0 (m u)). assert (Q2 := pow2_ge_0 (l u)). nra. }
assert (Mo : forall u v, 0 <= u -> u <= v -> v <= U -> l u*m u <= l v*m v).
{ intros u v Hu Huv Hv. apply (incr (fun u => l u*m u) L' u v Huv); [intros w Hw; apply D; lra|intros w Hw; apply (continuous_mult l m); [apply Cl|apply Cm]; lra|intros w Hw; apply Pd; lra]. }
assert (L0 : 0 <= l 0*m 0) by nra.
assert (Ps : forall u, 0 < u <= U -> 0 < l u*m u).
{ intros u Hu. assert (G := Mo 0 u ltac:(lra) ltac:(lra) ltac:(lra)). destruct (Req_dec (l u*m u) 0) as [Z|Z]; [exfalso|lra].
  (* then L = 0 on [0,u], so l = m = 0 near 0 *)
  assert (Zv : forall v, 0 < v < u -> l v = 0 /\ m v = 0).
  { intros v Hv. destruct (D v ltac:(lra)) as (Dv & c1 & c2 & c1p & c2p & H). 
    assert (Cst : is_derive (fun u => l u*m u) v 0).
    { apply (is_derive_ext_loc (fun _ => 0)); [|apply @is_derive_const]. assert (dp : 0 < Rmin v (u-v)) by (apply Rmin_pos; lra). exists (mkposreal _ dp). intros w Hw. change (Rabs (w-v) < Rmin v (u-v)) in Hw.
      assert (e1 := Rmin_l v (u-v)). assert (e2 := Rmin_r v (u-v)). apply Rabs_lt_between in Hw. assert (g1 := Mo 0 w ltac:(lra) ltac:(lra) ltac:(lra)). assert (g2 := Mo w u ltac:(lra) ltac:(lra) ltac:(lra)). lra. }
    assert (E : L' v = 0) by (rewrite <- (is_derive_unique _ _ _ Dv); now apply is_derive_unique). rewrite E in H. assert (Q1 := pow2_ge_0 (m v)). assert (Q2 := pow2_ge_0 (l v)).
    assert (m v^2 = 0) by nra. assert (l v^2 = 0) by nra. split; [destruct (Req_dec (l v) 0) as [y|y]; [exact y|]|destruct (Req_dec (m v) 0) as [y|y]; [exact y|]]; apply (pow_nonzero _ 2) in y; lra. }
  assert (Lim : forall g : R -> R, continuous g 0 -> (forall v, 0 < v < u -> g v = 0) -> g 0 = 0).
  { intros g Cg Hg. destruct (Req_dec (g 0) 0) as [e0|e0]; [exact e0|exfalso]. destruct (Rlt_dec 0 (g 0)) as [s|s].
    - destruct (cont_pos g 0 Cg s) as (d & dp & Hd). assert (r1 := Rmin_l d u). assert (r2 := Rmin_r d u). assert (rp : 0 < Rmin d u) by (apply Rmin_pos; lra). specialize (Hd (Rmin d u/2) ltac:(rewrite Rminus_0_r, Rabs_right; lra)). rewrite Hg in Hd; lra.
    - destruct (cont_pos (fun v => - g v) 0 (continuous_opp _ _ Cg) ltac:(lra)) as (d & dp & Hd). assert (r1 := Rmin_l d u). assert (r2 := Rmin_r d u). assert (rp : 0 < Rmin d u) by (apply Rmin_pos; lra). specialize (Hd (Rmin d u/2) ltac:(rewrite Rminus_0_r, Rabs_right; lra)). cbv beta in Hd. rewrite Hg in Hd; lra. }
  assert (z1 := Lim l (Cl 0 ltac:(lra)) (fun v Hv => proj1 (Zv v Hv))). assert (z2 := Lim m (Cm 0 ltac:(lra)) (fun v Hv => proj2 (Zv v Hv))). lra. }
split; [|intros u Hu; apply Mo; lra].
(* a function which does not vanish on (0, U] and is < 0 at 0 stays < 0 *)
assert (Neg : forall g : R -> R, (forall u, 0 <= u <= U -> continuous g u) -> g 0 < 0 -> (forall u, 0 < u <= U -> g u <> 0) -> forall u, 0 < u <= U -> g u < 0).
{ intros g Cg g0 Hg u Hu. destruct (Rlt_dec (g u) 0) as [s|s]; [exact s|exfalso]. assert (s' : 0 < g u) by (specialize (Hg u Hu); lra).
  destruct (Ranalysis5.IVT_interv g 0 u) as (c & Hc & Zc); [intros v Hv; apply continuity_pt_filterlim; apply Cg; lra|lra|exact g0|exact s'|].
  apply (Hg c); [|exact Zc]. destruct (Req_dec c 0) as [->|]; lra. }
intros u Hu. assert (Pu := Ps u Hu). destruct N as [N|N].
- assert (n := Neg l Cl N ltac:(intros v Hv e0; specialize (Ps v Hv); rewrite e0 in Ps; lra) u Hu). split; [exact n|nra].
- assert (n := Neg m Cm N ltac:(intros v Hv e0; specialize (Ps v Hv); rewrite e0 in Ps; lra) u Hu). split; [nra|exact n].
Qed.
End Grow.
