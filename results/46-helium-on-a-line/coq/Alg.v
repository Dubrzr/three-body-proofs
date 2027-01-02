(* Algebra : from the regular variables to the physical ones (positions r = c^2, c = rh X ; speeds p = w/c). *)
From Coq Require Import Reals Lra Psatz. Require Growth. Open Scope R_scope.
Section Alg.
Variables e X1 X2 w1 w2 E1 E2 rh q0 q1 q2 q3 q4 q5 q6 : R.
Hypothesis PX1 : 0 < X1. Hypothesis PX2 : 0 < X2. Hypothesis Pr : 0 < rh.
Hypothesis I1 : X1^2+X2^2 = 1. Hypothesis I2 : w1^2 = 2+2*E1*X1^2. Hypothesis I3 : w2^2 = 2+2*E2*X2^2. Hypothesis I4 : E1+E2+e = -rh^2.
Hypothesis J1 : X1*q0+X2*q1 = 0. Hypothesis J2 : w1*q2 = q4*X1^2+2*E1*X1*q0. Hypothesis J3 : w2*q3 = q5*X2^2+2*E2*X2*q1. Hypothesis J4 : q4+q5+2*rh*q6 = 0.
Let c1 := rh*X1. Let c2 := rh*X2. Let dc1 := q6*X1+rh*q0. Let dc2 := q6*X2+rh*q1.
Let k := 2*rh^3*(X1*X2)^2. Let dk := 6*rh^2*q6*(X1*X2)^2 + 4*rh^3*(X1*X2)*(q0*X2+X1*q1).
Definition Fk (r r' : R) := -/r^2 + e/(r+r')^2.
Lemma sum_r : c1^2 + c2^2 = rh^2. Proof. unfold c1, c2. transitivity (rh^2*(X1^2+X2^2)); [ring|rewrite I1; ring]. Qed.
Lemma sum_dr : 2*c1*dc1 + 2*c2*dc2 = 2*rh*q6. Proof. unfold c1, c2, dc1, dc2. transitivity (2*rh*q6*(X1^2+X2^2) + 2*rh^2*(X1*q0+X2*q1)); [ring|rewrite I1, J1; ring]. Qed.
(* derivative of p1 *)
Lemma dp1_alg : (2*X1*X2^2*(E1+e*X1^2))/c1 - w1*(rh*X2^2*w1)/c1^2 = Fk (c1^2) (c2^2)*k.
Proof.
unfold Fk. rewrite sum_r. unfold c1, k. transitivity (X2^2/(rh*X1^2)*(2*E1*X1^2+2*e*X1^4-w1^2)); [field; lra|]. rewrite I2. field. lra.
Qed.
(* derivative of the variation of p1 *)
Lemma ddp1_alg : let V2 := 2*X1*X2^2*(E1+e*X1^2) in let W2 := 2*(q0*X2^2+2*X1*X2*q1)*(E1+e*X1^2) + 2*X1*X2^2*(q4+2*e*X1*q0) in let c1' := rh*X2^2*w1 in let dc1' := q6*X2^2*w1+2*rh*X2*q1*w1+rh*X2^2*q2 in
  W2/c1 - q2*c1'/c1^2 - (V2*dc1+w1*dc1')/c1^2 + 2*w1*dc1*c1'/c1^3 = (2*(2*c1*dc1)/(c1^2)^3 - 2*e*(2*c1*dc1+2*c2*dc2)/(c1^2+c2^2)^3)*k + Fk (c1^2) (c2^2)*dk.
Proof.
intros V2 W2 c1' dc1'. unfold Fk. rewrite sum_r, sum_dr. unfold V2, W2, c1', dc1', c1, dc1, k, dk.
transitivity ((2*(2*(rh*X1)*(q6*X1+rh*q0))/((rh*X1)^2)^3 - 2*e*(2*rh*q6)/(rh^2)^3)*(2*rh^3*(X1*X2)^2) + (-/((rh*X1)^2)^2 + e/(rh^2)^2)*(6*rh^2*q6*(X1*X2)^2 + 4*rh^3*(X1*X2)*(q0*X2+X1*q1))
  - (2*X2*q1/(rh*X1^2) - X2^2*q6/(rh^2*X1^2) - 2*X2^2*q0/(rh*X1^3))*(w1^2-(2+2*E1*X1^2)) - X2^2/(rh*X1^2)*2*(w1*q2-(q4*X1^2+2*E1*X1*q0))).
- field. lra.
- rewrite I2, J2. field. lra.
Qed.
(* the energy received by the electron 1 *)
Lemma mu1_alg : w1/c1*(q2/c1 - w1*dc1/c1^2) - Fk (c1^2) (c2^2)*(2*c1*dc1) = q4/rh^2 - 2*E1*q6/rh^3 - 2*e*rh*X1*dc1/rh^4.
Proof.
unfold Fk. rewrite sum_r. unfold c1, dc1.
transitivity (q4/rh^2 - 2*E1*q6/rh^3 - 2*e*rh*X1*(q6*X1+rh*q0)/rh^4 + (w1*q2-(q4*X1^2+2*E1*X1*q0))/(rh*X1)^2 - (w1^2-(2+2*E1*X1^2))*(q6*X1+rh*q0)/(rh*X1)^3).
- field. lra.
- rewrite I2, J2. field. lra.
Qed.
Lemma en1_alg : (w1/c1)^2/2 - /(c1^2) = E1/rh^2.
Proof. unfold c1. transitivity (E1/rh^2 + (w1^2-(2+2*E1*X1^2))/(2*(rh*X1)^2)); [field; lra|rewrite I2; field; lra]. Qed.
(* derivative of the variation of r1 *)
Lemma dr1_alg : 2*c1*(rh*X2^2*w1) = w1/c1*k. Proof. unfold c1, k. field. lra. Qed.
Lemma ddr1_alg : 2*(rh*X2^2*w1*dc1 + c1*(q6*X2^2*w1+2*rh*X2*q1*w1+rh*X2^2*q2)) = (q2/c1 - w1*dc1/c1^2)*k + w1/c1*dk.
Proof. unfold c1, dc1, k, dk. field. lra. Qed.
Hypothesis He : 0 < e <= 1/2.
Lemma N_pos4 X : 0 <= X <= 1 -> 1/2 <= 1 - e*X^4. Proof. intros H. assert (0 <= X^2 <= 1) by nra. replace (X^4) with (X^2*X^2) by ring. assert (0 <= X^2*X^2 <= 1) by nra. nra. Qed.
Lemma x1_in : 0 <= X1 <= 1. Proof. split; nra. Qed. Lemma x2_in : 0 <= X2 <= 1. Proof. split; nra. Qed.
Lemma Fk1 : Fk (c1^2) (c2^2) = -(1-e*X1^4)/(rh*X1)^4. Proof. unfold Fk. rewrite sum_r. unfold c1. field. lra. Qed.
Lemma lam1_alg q7 : (q2/c1 - w1*dc1/c1^2 - Fk (c1^2) (c2^2)*q7)/Fk (c1^2) (c2^2) = - ((c1^3*q2 - c1^2*w1*dc1)/(1-e*X1^4)) - q7.
Proof. assert (N := N_pos4 X1 x1_in). rewrite Fk1. unfold c1. field. lra. Qed.
Definition h1 (x y P Pj : R) := 7*x^3 + 36*x^2*y + 45*x*y^2 + 15*y^2*(3*Pj-P).
Lemma psi_alg : Growth.Psi e (c1^2+c2^2) (c1^2/(c1^2+c2^2)) (c2^2/(c1^2+c2^2)) (w1/c1) (w2/c2) (c1^2*(w1/c1)^2/2) (c2^2*(w2/c2)^2/2)
  = e/rh^4/(10-3*e)*(w1*X1^5/rh*(1-e*X1^4)*h1 (X1^2) (X2^2) (w1^2/2) (w2^2/2) + w2*X2^5/rh*(1-e*X2^4)*h1 (X2^2) (X1^2) (w2^2/2) (w1^2/2)).
Proof.
rewrite sum_r. replace (c1^2/rh^2) with (X1^2) by (unfold c1; field; lra). replace (c2^2/rh^2) with (X2^2) by (unfold c2; field; lra).
replace (c1^2*(w1/c1)^2/2) with (w1^2/2) by (unfold c1; field; lra). replace (c2^2*(w2/c2)^2/2) with (w2^2/2) by (unfold c2; field; lra).
unfold Growth.Psi, Growth.N, Growth.H, h1, c1, c2. field. lra.
Qed.
End Alg.
