(* The small computations of the paper which are not in Motion.v. *)
From Coq Require Import Reals Lra.
Open Scope R_scope.

(* formula for L at a hit : electron 2 at the nucleus, electron 1 at distance y with speed v ; (dy,dv) perturbation *)
Lemma L_at_a_hit (e y v dy dv : R) : 0 < e <= 1/2 -> 0 < y ->
  let mu := v*dv + (1-e)*dy/y^2 in let lam := y^2*dv/(1-e) in
  let psi := e/((10-3*e)*y^2)*(v*(1-e)*7) in let dh := v*dv + (1-3/10*e)*dy/y^2 in
  mu - psi*lam = (1-e)/(1-3/10*e)*dh /\ lam*(mu - psi*lam) = y^2*dh*dv/(1-3/10*e).
Proof. intros He Hy. cbv zeta. split; field; repeat split; lra. Qed.

(* two perturbations of energy 0 : area form.  f_i = dp_i/dt *)
Lemma area (p1 p2 f1 f2 a1 b1 a2 b2 a1' b1' a2' b2' : R) : f1 <> 0 -> f2 <> 0 ->
  p1*b1 - f1*a1 + (p2*b2 - f2*a2) = 0 -> p1*b1' - f1*a1' + (p2*b2' - f2*a2') = 0 ->
  (a1*b1' - a1'*b1) + (a2*b2' - a2'*b2) = (p1*b1 - f1*a1)*(b2'/f2 - b1'/f1) - (p1*b1' - f1*a1')*(b2/f2 - b1/f1).
Proof.
intros F1 F2 H H'. assert (A : a2 = (p1*b1 - f1*a1 + p2*b2)/f2) by (field_simplify_eq; [lra|exact F2]).
assert (A' : a2' = (p1*b1' - f1*a1' + p2*b2')/f2) by (field_simplify_eq; [lra|exact F2]). rewrite A, A'. field. split; assumption.
Qed.

(* the expanding homothetic motion at energy 0 : trace and determinant *)
Lemma saddle (e q : R) : q^2 = 4-e -> 0 < q ->
  let m11 := -(4*e/q) - 3*q in let m12 := 32/q^4 in let m21 := -2*e*q^2 in let m22 := 4*e/q + 2*q in
  m11 + m22 = -q /\ m11*m22 - m12*m21 = -2*(12-e).
Proof.
intros Q P. cbv zeta. split; [ring|].
replace ((-(4*e/q) - 3*q)*(4*e/q + 2*q) - 32/q^4*(-2*e*q^2)) with (-(16*e^2 + 20*e*q^2 + 6*(q^2)^2 - 64*e)/q^2) by (field; lra).
rewrite Q. field. intros K. assert (0 < q^2) by (apply pow_lt; exact P). lra.
Qed.

(* the strip -om < h < 0 is contained in D *)
Lemma strip (e y v h : R) : 0 < e <= 1/2 -> 0 < y -> h = v^2/2 - (1-3/10*e)/y -> -((1-3/10*e)/(1-e)) < h < 0 ->
  v^2/2 - 1/y < 0 /\ -1 - e/y - (v^2/2 - 1/y) < 0.
Proof.
intros He Hy Hh [H1 H2]. set (z := 1/y). assert (Z : 0 < z) by (apply Rdiv_lt_0_compat; lra).
assert (E : (1-3/10*e)/y = (1-3/10*e)*z) by (unfold z; field; lra). assert (E' : e/y = e*z) by (unfold z; field; lra). rewrite E in Hh. rewrite E'.
assert (V := pow2_ge_0 v). split; [nra|].
assert (B : -h*(1-e) < 1-3/10*e). { apply Rmult_lt_reg_r with (/(1-e)); [apply Rinv_0_lt_compat; lra|]. replace (-h*(1-e)*/(1-e)) with (-h) by (field; lra). unfold Rdiv in H1. lra. }
assert (C : -h <= (1-3/10*e)*z) by lra. nra.
Qed.

(* Lemma 1 : 7^2/8 * 9/32 > 4/3 *)
Lemma lemma1_numbers : 4/3 < 7^2/8*(9/32) /\ 7 < 5*sqrt 2.
Proof.
split; [lra|]. assert (S := sqrt_sqrt 2 ltac:(lra)). assert (P := sqrt_lt_R0 2 ltac:(lra)). nra.
Qed.
