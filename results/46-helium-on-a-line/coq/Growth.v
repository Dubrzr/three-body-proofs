(* Along every motion and every variation of it, dL/dt = al u^2 - Phi lam^2, with al >= 2 s and Phi = (e/s^4) Q. *)
From Coq Require Import Reals ZArith Lra.
From Coquelicot Require Import Coquelicot.
Require Import Slopes Ineq Comp.
Open Scope R_scope.

(* x = r1/s, y = r2/s, P = r1 p1^2/2, R = r2 p2^2/2, s = r1+r2 *)
Definition N (e x : R) := 1 - e*x^2.
Definition H (x y P Pj : R) := x^3*(7*x^3 + 36*x^2*y + 45*x*y^2 + 15*y^2*(3*Pj - P)).
Definition Psi (e s x y p1 p2 P R : R) := e/s^2*(p1*N e x*H x y P R + p2*N e y*H y x R P)/(10-3*e).
Definition alh (e x y : R) := 2*x*(1-e*x^3)/(N e x)^2 + 2*y*(1-e*y^3)/(N e y)^2 + 4*e*x^2*y^2/(N e x*N e y).

(* the polynomial parts of Qg *)
Definition g1 (x y P R : R) := 7*x^3 + 36*x^2*y + 45*x*y^2 + 15*y^2*(3*R - P).
Definition g1' (x y P R : R) := 21*x^2 + 36*(2*x*y-x^2) + 45*(y^2-2*x*y) - 30*y*(3*R-P).
Definition KK0 e x y P R := ((N e x)^2*x*g1 x y P R + (N e y)^2*y*g1 y x R P)/(10-3*e).
Definition KK1 e x y P R := (N e x*(y*(3*(x*g1 x y P R)+x^2*g1' x y P R) - 2*(x^2*g1 x y P R) + 15*(x*y^2*(N e x-P))) - 2*(e*x^3*y*g1 x y P R)
   - 4*(e*y^2*N e x*x^2*g1 x y P R/N e y))/(10-3*e) + e*alh e x y*(N e x*g1 x y P R/(10-3*e))^2*x^5.
Definition KK2 e x y P R := (N e y*(x*(3*(y^2*g1 y x R P)+y^3*g1' y x R P) - 2*(y^3*g1 y x R P) + 15*(y^2*x^2*(N e y-R))) - 2*(e*x*y*(y^3*g1 y x R P))
   - 4*(e*x^2*N e y*(y^3*g1 y x R P)/N e x))/(10-3*e) + e*alh e x y*(N e y*(y^3*g1 y x R P)/(10-3*e))^2.
Definition Ex (e x P R : R) := -87 + 375*x - 320*x^2 - 480*x^3 + 768*x^4 - 256*x^5
  + e*(87 - 507*x + 1014*x^2 - 750*x^3 - 246*x^4 + 978*x^5 - 768*x^6 + 192*x^7 + e*(-45*x^2 + 225*x^3 - 495*x^4 + 585*x^5 - 360*x^6 + 90*x^7)
       + P*(-135 + 900*x - 2475*x^2 + 3600*x^3 - 2970*x^4 + 1380*x^5 - 300*x^6) + R*(30 - 225*x + 675*x^2 - 1050*x^3 + 990*x^4 - 720*x^5 + 300*x^6))
  + P*(135 - 720*x + 1425*x^2 - 1260*x^3 + 420*x^4) + R*(-30 + 195*x - 585*x^2 + 840*x^3 - 420*x^4).
Definition KKx e x y P R := Ex e x P R/(10-3*e) + 2*(e*alh e x y*N e x*N e y*x^2*g1 x y P R*(y^3*g1 y x R P)/(10-3*e)^2).

Lemma Q_parts e t u w : 0 < 10-3*e -> 0 < N e (t^2) -> 0 < N e (1-t^2) -> 0 < 1-t^2 ->
  QR e t u w = 2*(u^2*KK1 e (t^2) (1-t^2) (u^2) (w^2)) + 2*(w^2/(1-t^2)*KK2 e (t^2) (1-t^2) (u^2) (w^2))
   + 2*(t*u*w*KKx e (t^2) (1-t^2) (u^2) (w^2)/sqrt (1-t^2)) - KK0 e (t^2) (1-t^2) (u^2) (w^2).
Proof.
intros HM H1 H2 Hy. assert (Hs := sqrt_lt_R0 _ Hy).
unfold QR, Qg, fM, fN1, fN2, fy, Ro, olet; cbv beta iota delta [oadd osub omul osqr oscal ocst].
replace (1-t*t) with (1-t^2) by ring. set (q := sqrt (1-t^2)) in *. clearbody q.
unfold KK0, KK1, KK2, KKx, Ex, alh, g1, g1', N in *. field. repeat split; try lra; nra.
Qed.

(* partial derivatives of H *)
Definition Hx x y P Pj := 3*x^2*g1 x y P Pj + x^3*(21*x^2 + 72*x*y + 45*y^2).
Definition Hy x y P Pj := x^3*(36*x^2 + 90*x*y + 30*y*(3*Pj - P)).
Definition cc e s x y p1 p2 := 2*e/s*(p1*y^2/N e y + p2*x^2/N e x).
Definition dPsi e s x y p1 p2 P R :=
  let x' := (p1*y-x*p2)/s in let P' := -(p1/(x*s))*(N e x-P) in let R' := -(p2/(y*s))*(N e y-R) in
  -2*(p1+p2)/s*Psi e s x y p1 p2 P R
  + e/s^2*(-(N e x/(x^2*s^2))*(N e x*H x y P R) + p1*((-2*e*x*x')*H x y P R + N e x*(Hx x y P R*x' - Hy x y P R*x' - 15*x^3*y^2*P' + 45*x^3*y^2*R'))
           -(N e y/(y^2*s^2))*(N e y*H y x R P) + p2*((2*e*y*x')*H y x R P + N e y*(Hy y x R P*x' - Hx y x R P*x' - 15*y^3*x^2*R' + 45*y^3*x^2*P')))/(10-3*e).

Lemma Phi_parts e s x p1 p2 P R : let y := 1 - x in 0 < s -> 0 < x -> 0 < y -> 0 < 10-3*e -> 0 < N e x -> 0 < N e y ->
  dPsi e s x y p1 p2 P R + s*alh e x y*(Psi e s x y p1 p2 P R)^2 - 2*cc e s x y p1 p2*Psi e s x y p1 p2 P R + 2*e*p1*p2/s^3
  = e/s^4*(-KK0 e x y P R + p1^2*s*(x*KK1 e x y P R) + p2^2*s*KK2 e x y P R + p1*p2*s*(x*KKx e x y P R)).
Proof.
intros y Hs Hx0 Hy0 HM H1 H2. unfold dPsi, Psi, cc, KK0, KK1, KK2, KKx, Ex, alh, Hx, Hy, H, g1, g1', N in *. subst y. field. repeat split; lra.
Qed.

Lemma Psi_sym e s x y p1 p2 P R : Psi e s y x p2 p1 R P = Psi e s x y p1 p2 P R.
Proof. unfold Psi. f_equal. ring. Qed.
Lemma dPsi_sym e s x y p1 p2 P R : 0 < s -> 0 < x -> 0 < y -> 0 < 10-3*e -> dPsi e s y x p2 p1 R P = dPsi e s x y p1 p2 P R.
Proof.
intros Hs Hx0 Hy0 HM. unfold dPsi. rewrite (Psi_sym e s x y p1 p2 P R).
unfold Hx, Hy, H, g1, N. cbv zeta. field. repeat split; lra.
Qed.
Lemma alh_sym e x y : alh e y x = alh e x y.
Proof. unfold alh, Rdiv. rewrite (Rmult_comm (N e y) (N e x)). ring. Qed.
Lemma cc_sym e s x y p1 p2 : cc e s y x p2 p1 = cc e s x y p1 p2.
Proof. unfold cc, Rdiv. ring. Qed.

(* Phi < 0, more precisely Phi < - (3/100) e/s^4, as soon as both electrons have a negative energy *)
Definition Phi e s x y p1 p2 P R := dPsi e s x y p1 p2 P R + s*alh e x y*(Psi e s x y p1 p2 P R)^2 - 2*cc e s x y p1 p2*Psi e s x y p1 p2 P R + 2*e*p1*p2/s^3.

Lemma N_pos e x : 0 < e <= 1/2 -> 0 < x < 1 -> 1/2 < N e x.
Proof. intros; unfold N. assert (x^2 < 1) by nra. nra. Qed.

Lemma Phi_neg_half e s x p1 p2 : 0 < e <= 1/2 -> 0 < s -> 0 < x <= 1/2 -> x*s*p1^2/2 <= 1 -> (1-x)*s*p2^2/2 <= 1 ->
  Phi e s x (1-x) p1 p2 (x*s*p1^2/2) ((1-x)*s*p2^2/2) < -(3/100)*(e/s^4).
Proof.
intros He Hs Hx0 HP HR.
assert (N1 := N_pos e x He ltac:(lra)). assert (N2 := N_pos e (1-x) He ltac:(lra)).
unfold Phi. rewrite Phi_parts by lra.
assert (Hs4 : 0 < e/s^4) by (apply Rdiv_lt_0_compat; [lra|apply pow_lt; lra]).
set (t := sqrt x). set (u := p1*sqrt (x*s/2)). set (w := p2*sqrt ((1-x)*s/2)).
assert (Ht : t^2 = x) by (unfold t; rewrite pow2_sqrt; lra).
assert (Hu : u^2 = x*s*p1^2/2) by (unfold u; rewrite Rpow_mult_distr, pow2_sqrt; [field|nra]).
assert (Hw : w^2 = (1-x)*s*p2^2/2) by (unfold w; rewrite Rpow_mult_distr, pow2_sqrt; [field|nra]).
assert (Ht0 : 0 < t) by (apply sqrt_lt_R0; lra). assert (Hy := sqrt_lt_R0 (1-x) ltac:(lra)).
assert (Htuw : t*u*w/sqrt (1-x) = p1*p2*(x*s)/2).
{ unfold t, u, w. replace (x*s/2) with (x*(s/2)) by field. replace ((1-x)*s/2) with ((1-x)*(s/2)) by field. rewrite !sqrt_mult by lra.
  replace (sqrt x*(p1*(sqrt x*sqrt (s/2)))*(p2*(sqrt (1-x)*sqrt (s/2)))/sqrt (1-x)) with (p1*p2*(sqrt x*sqrt x)*(sqrt (s/2)*sqrt (s/2))) by (field; lra).
  rewrite !sqrt_sqrt by lra. field. }
assert (Bu : -1 <= u <= 1) by (split; nra). assert (Bw : -1 <= w <= 1) by (split; nra).
assert (I := inequality e t u w ltac:(lra) (Rlt_le _ _ Ht0) ltac:(nra) Bu Bw).
rewrite Q_parts in I by (try rewrite Ht; lra). rewrite Ht, Hu, Hw in I.
match type of I with ?A < _ => match goal with |- _ * ?B < _ => replace B with A end end.
- replace (-(3/100)*(e/s^4)) with (e/s^4*(-3/100)) by (unfold Rdiv; ring). apply Rmult_lt_compat_l; assumption.
- replace (t*u*w*KKx e x (1-x) (x*s*p1^2/2) ((1-x)*s*p2^2/2)/sqrt (1-x)) with (t*u*w/sqrt (1-x)*KKx e x (1-x) (x*s*p1^2/2) ((1-x)*s*p2^2/2)) by (field; lra).
  rewrite Htuw. field. lra.
Qed.

Lemma Phi_neg e s x p1 p2 : 0 < e <= 1/2 -> 0 < s -> 0 < x < 1 -> x*s*p1^2/2 <= 1 -> (1-x)*s*p2^2/2 <= 1 ->
  Phi e s x (1-x) p1 p2 (x*s*p1^2/2) ((1-x)*s*p2^2/2) < -(3/100)*(e/s^4).
Proof.
intros He Hs Hx0 HP HR. destruct (Rle_dec x (1/2)) as [K|K]; [apply Phi_neg_half; try assumption; lra|].
assert (I := Phi_neg_half e s (1-x) p2 p1 He Hs ltac:(lra) HR ltac:(replace (1-(1-x)) with x by ring; exact HP)).
replace (1-(1-x)) with x in I by ring. unfold Phi in *.
rewrite (dPsi_sym e s x (1-x) p1 p2), (Psi_sym e s x (1-x) p1 p2), (alh_sym e x (1-x)), (cc_sym e s x (1-x) p1 p2) in I by lra.
replace (2*e*p2*p1/s^3) with (2*e*p1*p2/s^3) in I by (field; lra). exact I.
Qed.

Lemma alh_pos e x : 0 < e <= 1/2 -> 0 < x < 1 -> 2 <= alh e x (1-x).
Proof.
intros He Hx0. assert (N1 := N_pos e x He Hx0). assert (N2 := N_pos e (1-x) He ltac:(lra)).
assert (A : forall z, 0 < z < 1 -> 1/2 < N e z -> 2*z <= 2*z*(1-e*z^3)/(N e z)^2).
{ intros z Hz Nz. assert (N e z <= 1) by (unfold N; nra). assert (0 < z^2 < 1) by nra. assert (z^3 <= z^2) by nra.
  assert (S1 : (N e z)^2 <= N e z) by nra. assert (S2 : e*z^3 <= e*z^2) by (apply Rmult_le_compat_l; lra).
  assert (S3 : N e z = 1 - e*z^2) by reflexivity. assert (S4 : (N e z)^2 <= 1 - e*z^3) by lra.
  apply Rle_trans with (2*z*(N e z)^2/(N e z)^2); [right; field; lra|]. unfold Rdiv. apply Rmult_le_compat_r; [apply Rlt_le, Rinv_0_lt_compat; nra|]. apply Rmult_le_compat_l; lra. }
assert (A1 := A x Hx0 N1). assert (A2 := A (1-x) ltac:(lra) N2). unfold alh.
assert (0 <= 4*e*x^2*(1-x)^2/(N e x*N e (1-x))); [|lra].
apply Rmult_le_pos; [|apply Rlt_le, Rinv_0_lt_compat; nra].
apply Rmult_le_pos; [|nra]. apply Rmult_le_pos; nra.
Qed.
