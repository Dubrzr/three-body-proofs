(* The quantity L = lam (mu - psi lam) increases along every motion, for every variation of energy zero. *)
From Coq Require Import Reals ZArith Lra.
From Coquelicot Require Import Coquelicot.
Require Import Slopes Ineq Comp Growth.
Open Scope R_scope.

(* f_i = force = -n_i/r_i^2, n_i = 1-e x_i^2 *)
Lemma lam_alg (e x s p1 p2 a1 b1 b2 n1 n2 : R) : n1 = 1-e*x^2 -> n2 = 1-e*(1-x)^2 -> s <> 0 -> x <> 0 -> 1-x <> 0 -> n1 <> 0 -> n2 <> 0 ->
  let r1 := x*s in let r2 := (1-x)*s in let f1 := -n1/r1^2 in let f2 := -n2/r2^2 in let B := p1*b1-f1*a1 in let a2 := (p2*b2+B)/f2 in
  ((2/r2^3*a2-2*e/s^3*(a1+a2))*f2-b2*(2*p2/r2^3-2*e*(p1+p2)/s^3))/f2^2 - ((2/r1^3*a1-2*e/s^3*(a1+a2))*f1-b1*(2*p1/r1^3-2*e*(p1+p2)/s^3))/f1^2
  = s*(2*x*(1-e*x^3)/n1^2+2*(1-x)*(1-e*(1-x)^3)/n2^2+4*e*x^2*(1-x)^2/(n1*n2))*B - 2*e/s*(p1*(1-x)^2/n2+p2*x^2/n1)*(b2/f2-b1/f1).
Proof. intros H1 H2 Hs Hx Hy Hn1 Hn2. cbv zeta. 
clear H1 H2. field. repeat split; assumption. Qed.
Lemma mu_alg (e x s p1 p2 a1 b1 b2 n1 n2 : R) : s <> 0 -> x <> 0 -> 1-x <> 0 -> n1 <> 0 -> n2 <> 0 ->
  let r1 := x*s in let r2 := (1-x)*s in let f1 := -n1/r1^2 in let f2 := -n2/r2^2 in let B := p1*b1-f1*a1 in let a2 := (p2*b2+B)/f2 in
  (f1*b1+p1*(2/r1^3*a1-2*e/s^3*(a1+a2))) - ((2*p1/r1^3-2*e*(p1+p2)/s^3)*a1+f1*b1)
  = 2*e/s*(p1*(1-x)^2/n2+p2*x^2/n1)*B - 2*e*p1*p2/s^3*(b2/f2-b1/f1).
Proof. intros Hs Hx Hy Hn1 Hn2. cbv zeta. field. repeat split; assumption. Qed.

(* derivative of Psi along functions of the time *)
Lemma dPsi_gen (e : R) (S X Y p1 p2 P Q : R -> R) (t dS dX dY dp1 dp2 dP dQ : R) :
  is_derive S t dS -> is_derive X t dX -> is_derive Y t dY -> is_derive p1 t dp1 -> is_derive p2 t dp2 -> is_derive P t dP -> is_derive Q t dQ ->
  S t <> 0 -> 10-3*e <> 0 ->
  is_derive (fun z => Psi e (S z) (X z) (Y z) (p1 z) (p2 z) (P z) (Q z)) t
   (let x := X t in let y := Y t in
    -2*dS/S t*Psi e (S t) x y (p1 t) (p2 t) (P t) (Q t)
    + e/(S t)^2*(dp1*(N e x*H x y (P t) (Q t)) + p1 t*((-2*e*x*dX)*H x y (P t) (Q t) + N e x*(Hx x y (P t) (Q t)*dX + Hy x y (P t) (Q t)*dY - 15*x^3*y^2*dP + 45*x^3*y^2*dQ))
               + dp2*(N e y*H y x (Q t) (P t)) + p2 t*((-2*e*y*dY)*H y x (Q t) (P t) + N e y*(Hy y x (Q t) (P t)*dX + Hx y x (Q t) (P t)*dY - 15*y^3*x^2*dQ + 45*y^3*x^2*dP)))/(10-3*e)).
Proof.
intros D1 D2 D3 D4 D5 D6 D7 HS HM. unfold Psi, N, H, Hx, Hy, g1. auto_derive.
- repeat split; try (eexists; eassumption); try exact HM; rewrite Rmult_1_r; apply Rmult_integral_contrapositive_currified; exact HS.
- try rewrite !(is_derive_unique (fun z : R => S z) t _ D1); try rewrite !(is_derive_unique (fun z : R => X z) t _ D2); try rewrite !(is_derive_unique (fun z : R => Y z) t _ D3);
  try rewrite !(is_derive_unique (fun z : R => p1 z) t _ D4); try rewrite !(is_derive_unique (fun z : R => p2 z) t _ D5); try rewrite !(is_derive_unique (fun z : R => P z) t _ D6); try rewrite !(is_derive_unique (fun z : R => Q z) t _ D7).
  cbv zeta. field. split; assumption.
Qed.

Section Motion.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
(* force on the electron at distance r, when the other one is at distance r' *)
Definition Fo (r r' : R) := -/r^2 + e/(r+r')^2.
(* positions, momenta ; a_i, b_i : variations of r_i, p_i *)
Variables r1 p1 r2 p2 a1 b1 a2 b2 : R -> R.
Definition lam t := b2 t/Fo (r2 t) (r1 t) - b1 t/Fo (r1 t) (r2 t).
Definition mu t := p1 t*b1 t - Fo (r1 t) (r2 t)*a1 t.
Definition psi t := Psi e (r1 t+r2 t) (r1 t/(r1 t+r2 t)) (r2 t/(r1 t+r2 t)) (p1 t) (p2 t) (r1 t*(p1 t)^2/2) (r2 t*(p2 t)^2/2).
Definition L t := lam t*(mu t - psi t*lam t).

Variable t : R.
Hypothesis R1 : 0 < r1 t. Hypothesis R2 : 0 < r2 t.
Hypothesis E1 : (p1 t)^2/2 - /r1 t <= 0. Hypothesis E2 : (p2 t)^2/2 - /r2 t <= 0.
Hypothesis Dr1 : is_derive r1 t (p1 t). Hypothesis Dr2 : is_derive r2 t (p2 t).
Hypothesis Dp1 : is_derive p1 t (Fo (r1 t) (r2 t)). Hypothesis Dp2 : is_derive p2 t (Fo (r2 t) (r1 t)).
Hypothesis Da1 : is_derive a1 t (b1 t). Hypothesis Da2 : is_derive a2 t (b2 t).
Hypothesis Db1 : is_derive b1 t (2/(r1 t)^3*a1 t - 2*e/(r1 t+r2 t)^3*(a1 t+a2 t)).
Hypothesis Db2 : is_derive b2 t (2/(r2 t)^3*a2 t - 2*e/(r1 t+r2 t)^3*(a1 t+a2 t)).
(* the variation does not change the energy *)
Hypothesis En : p1 t*b1 t - Fo (r1 t) (r2 t)*a1 t + (p2 t*b2 t - Fo (r2 t) (r1 t)*a2 t) = 0.

Let s := r1 t + r2 t. Let x := r1 t/s. Let y := r2 t/s.
Let al := s*alh e x y. Let c := cc e s x y (p1 t) (p2 t). Let ga := 2*e*p1 t*p2 t/s^3.

Lemma s_pos : 0 < s. Proof. unfold s; lra. Qed.
Lemma x_in : 0 < x < 1.
Proof. assert (S := s_pos). unfold x. split; [apply Rdiv_lt_0_compat; lra|]. apply Rlt_div_l; unfold s in *; lra. Qed.
Lemma y_eq : y = 1 - x. Proof. assert (S := s_pos). unfold x, y, s in *. field. lra. Qed.
Lemma F1 : Fo (r1 t) (r2 t) = - N e x/(r1 t)^2.
Proof. assert (S := s_pos). unfold Fo, N, x, s in *. field. lra. Qed.
Lemma F2 : Fo (r2 t) (r1 t) = - N e y/(r2 t)^2.
Proof. assert (S := s_pos). unfold Fo, N, y, s in *. field. lra. Qed.
Lemma Nx : 1/2 < N e x. Proof. apply N_pos; [exact He|exact x_in]. Qed.
Lemma Ny : 1/2 < N e y. Proof. apply N_pos; [exact He|]. rewrite y_eq. assert (K := x_in). lra. Qed.
Lemma F1n : Fo (r1 t) (r2 t) <> 0.
Proof. rewrite F1. assert (K := Nx). assert (0 < N e x/(r1 t)^2) by (apply Rdiv_lt_0_compat; [lra|nra]). unfold Rdiv in *. lra. Qed.
Lemma F2n : Fo (r2 t) (r1 t) <> 0.
Proof. rewrite F2. assert (K := Ny). assert (0 < N e y/(r2 t)^2) by (apply Rdiv_lt_0_compat; [lra|nra]). unfold Rdiv in *. lra. Qed.

Ltac known := try rewrite !(is_derive_unique (fun z : R => r1 z) t _ Dr1); try rewrite !(is_derive_unique (fun z : R => r2 z) t _ Dr2); try rewrite !(is_derive_unique (fun z : R => p1 z) t _ Dp1); try rewrite !(is_derive_unique (fun z : R => p2 z) t _ Dp2).
Ltac ex := repeat split; try (eexists; eassumption); auto.

Lemma dF1 : is_derive (fun z => Fo (r1 z) (r2 z)) t (2*p1 t/(r1 t)^3 - 2*e*(p1 t+p2 t)/s^3).
Proof.
assert (S := s_pos). unfold Fo. auto_derive.
- repeat split; try (eexists; eassumption); apply Rgt_not_eq; repeat apply Rmult_lt_0_compat; unfold s in *; lra.
- known. unfold s in *. field. lra.
Qed.
Lemma dF2 : is_derive (fun z => Fo (r2 z) (r1 z)) t (2*p2 t/(r2 t)^3 - 2*e*(p1 t+p2 t)/s^3).
Proof.
assert (S := s_pos). unfold Fo. auto_derive.
- repeat split; try (eexists; eassumption); apply Rgt_not_eq; repeat apply Rmult_lt_0_compat; unfold s in *; lra.
- known. unfold s in *. field. lra.
Qed.

(* lam' = al mu - c lam *)
Lemma a2_eq : a2 t = (p2 t*b2 t + (p1 t*b1 t - Fo (r1 t) (r2 t)*a1 t))/Fo (r2 t) (r1 t).
Proof. assert (n2 := F2n). field_simplify_eq; [lra|exact n2]. Qed.
Lemma r1x : r1 t = x*s. Proof. assert (S := s_pos). unfold x. field. lra. Qed.
Lemma r2y : r2 t = y*s. Proof. assert (S := s_pos). unfold y. field. lra. Qed.
Lemma dlam : is_derive lam t (al*mu t - c*lam t).
Proof.
assert (S := s_pos). assert (Kx := Nx). assert (Ky := Ny). assert (Xi := x_in). assert (Ye := y_eq).
assert (K := lam_alg e x s (p1 t) (p2 t) (a1 t) (b1 t) (b2 t) (N e x) (N e y) ltac:(reflexivity) ltac:(rewrite <- Ye; reflexivity) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)).
cbv zeta in K. rewrite <- Ye, <- r1x, <- r2y, <- F1, <- F2, <- a2_eq in K.
unfold lam. evar_last.
- apply (is_derive_minus (fun z => b2 z/Fo (r2 z) (r1 z)) (fun z => b1 z/Fo (r1 z) (r2 z))).
  + apply is_derive_div; [exact Db2|exact dF2|exact F2n].
  + apply is_derive_div; [exact Db1|exact dF1|exact F1n].
- exact K.
Qed.
(* mu' = c mu - ga lam *)
Lemma dmu : is_derive mu t (c*mu t - ga*lam t).
Proof.
assert (S := s_pos). assert (Kx := Nx). assert (Ky := Ny). assert (Xi := x_in). assert (Ye := y_eq).
assert (K := mu_alg e x s (p1 t) (p2 t) (a1 t) (b1 t) (b2 t) (N e x) (N e y) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)).
cbv zeta in K. rewrite <- Ye, <- r1x, <- r2y, <- F1, <- F2, <- a2_eq in K.
unfold mu. evar_last.
- apply (is_derive_minus (fun z => p1 z*b1 z) (fun z => Fo (r1 z) (r2 z)*a1 z)).
  + exact (is_derive_mult p1 b1 t _ _ Dp1 Db1 Rmult_comm).
  + exact (is_derive_mult (fun z => Fo (r1 z) (r2 z)) a1 t _ _ dF1 Da1 Rmult_comm).
- exact K.
Qed.

Let P := r1 t*(p1 t)^2/2. Let Q := r2 t*(p2 t)^2/2.
Lemma dpsi : is_derive psi t (dPsi e s x y (p1 t) (p2 t) P Q).
Proof.
assert (S := s_pos). assert (Xi := x_in). assert (Ye := y_eq). assert (HM : 10-3*e <> 0) by lra.
assert (DS : is_derive (fun z => r1 z + r2 z) t (p1 t+p2 t)) by exact (is_derive_plus r1 r2 t _ _ Dr1 Dr2).
assert (DX : is_derive (fun z => r1 z/(r1 z+r2 z)) t ((p1 t*y-x*p2 t)/s)).
{ evar_last; [apply is_derive_div; [exact Dr1|exact DS|unfold s in S; lra]|]. unfold x, y, s in *. field. lra. }
assert (DY : is_derive (fun z => r2 z/(r1 z+r2 z)) t (-((p1 t*y-x*p2 t)/s))).
{ evar_last; [apply is_derive_div; [exact Dr2|exact DS|unfold s in S; lra]|]. unfold x, y, s in *. field. lra. }
assert (DP : is_derive (fun z => r1 z*(p1 z)^2/2) t (-(p1 t/(x*s))*(N e x-P))).
{ rewrite <- r1x. assert (F := F1). auto_derive; [repeat split; eexists; eassumption|]. known. rewrite F. unfold P. field. lra. }
assert (DQ : is_derive (fun z => r2 z*(p2 z)^2/2) t (-(p2 t/(y*s))*(N e y-Q))).
{ rewrite <- r2y. assert (F := F2). auto_derive; [repeat split; eexists; eassumption|]. known. rewrite F. unfold Q. field. lra. }
evar_last.
- exact (dPsi_gen e _ _ _ p1 p2 _ _ t _ _ _ _ _ _ _ DS DX DY Dp1 Dp2 DP DQ (Rgt_not_eq _ _ S) HM).
- cbv zeta beta. fold s. fold x. fold y. fold P. fold Q. rewrite F1, F2. rewrite r1x, r2y. unfold dPsi. cbv zeta.
  assert (Y0 : y <> 0) by lra. assert (X0 : x <> 0) by lra. assert (S0 : s <> 0) by lra.
  generalize (N e x) (N e y) (H x y P Q) (H y x Q P) (Hx x y P Q) (Hy x y P Q) (Hx y x Q P) (Hy y x Q P) (Psi e s x y (p1 t) (p2 t) P Q). intros. field. repeat split; assumption.
Qed.

(* the theorem : L increases *)
Theorem growth : exists dL, is_derive L t dL /\ 2*s*(mu t - psi t*lam t)^2 + 3*e/(100*s^4)*(lam t)^2 <= dL.
Proof.
assert (S := s_pos). assert (Xi := x_in). assert (Ye := y_eq).
set (Ph := Phi e s x y (p1 t) (p2 t) P Q).
exists (al*(mu t - psi t*lam t)^2 - Ph*(lam t)^2). split.
- assert (D1 := is_derive_mult psi lam t _ _ dpsi dlam Rmult_comm).
  assert (D2 := is_derive_minus mu _ t _ _ dmu D1).
  assert (D3 := is_derive_mult lam _ t _ _ dlam D2 Rmult_comm).
  unfold L. evar_last.
  + exact D3.
  + unfold minus, plus, opp, mult; simpl. unfold Ph, Phi.
    change (Psi e s x y (p1 t) (p2 t) P Q) with (psi t). change (s*alh e x y) with al. change (2*cc e s x y (p1 t) (p2 t)) with (2*c).
    change (2*e*p1 t*p2 t/s^3) with ga. ring.
- assert (A : 2 <= alh e x y) by (rewrite Ye; apply alh_pos; assumption).
  assert (B : Ph < -(3/100)*(e/s^4)).
  { unfold Ph, P, Q. rewrite r1x, r2y, Ye. replace (x*s*(p1 t)^2/2) with (x*s*(p1 t)^2/2) by reflexivity.
    assert (I1 : 0 < /r1 t) by (apply Rinv_0_lt_compat; lra). assert (I2 : 0 < /r2 t) by (apply Rinv_0_lt_compat; lra).
    apply Phi_neg; [exact He|exact S|exact Xi| |].
    - rewrite <- r1x. apply Rmult_le_reg_l with (/r1 t); [exact I1|]. replace (/r1 t*(r1 t*(p1 t)^2/2)) with ((p1 t)^2/2) by (field; lra). lra.
    - rewrite <- Ye, <- r2y. apply Rmult_le_reg_l with (/r2 t); [exact I2|]. replace (/r2 t*(r2 t*(p2 t)^2/2)) with ((p2 t)^2/2) by (field; lra). lra. }
  assert (C : 2*s <= al) by (unfold al; nra).
  assert (U2 := pow2_ge_0 (mu t - psi t*lam t)). assert (L2 := pow2_ge_0 (lam t)).
  replace (3*e/(100*s^4)) with ((3/100)*(e/s^4)) by (field; lra).
  assert (G1 := Rmult_le_compat_r _ _ _ U2 C). assert (G2 := Rmult_le_compat_r _ _ _ L2 (Rlt_le _ _ B)). lra.
Qed.
End Motion.
Check growth.
Print Assumptions growth.
