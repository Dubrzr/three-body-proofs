(* Every free homotopy class, for all masses, II: angular momentum zero.
   This file checks the algebra which is used in Sections 2 and 3 of the paper.
   It does not check the long integrations, which are done by another program. *)
From Coq Require Import Reals Lra Psatz.
From Coquelicot Require Import Coquelicot.
Local Open Scope R_scope.

Ltac der H := match type of H with is_derive ?f ?t ?l =>
  let K := fresh in assert (K : Derive (fun u => f u) t = l) by (apply is_derive_unique; exact H); rewrite ?K; clear K end.

(** * 1. The rest point E_j: the exponents 1/4 +- i Omega *)

(* The eigenvalues normal to the collinear shapes solve l^2 + (v/2) l + beta U = 0 with v^2 = 2U.
   In units of v they are -1/4 +- i Omega, with Omega = sqrt(8 beta - 1)/4. *)
Lemma spiral_exponents : forall beta, 1/8 < beta ->
  let Om := sqrt (8*beta-1) / 4 in
  0 < Om /\ (-1/4)*(-1/4) - Om*Om + (1/2)*(-1/4) + beta/2 = 0 /\ 2*(-1/4)*Om + (1/2)*Om = 0.
Proof.
  intros beta H Om.
  assert (Hs : sqrt (8*beta-1) * sqrt (8*beta-1) = 8*beta-1) by (apply sqrt_sqrt; lra).
  assert (Hp : 0 < sqrt (8*beta-1)) by (apply sqrt_lt_R0; lra).
  unfold Om; repeat split; nra.
Qed.

(* The period of g and the equation of the crossing of A_n with its image are in AllMasses.v: half_turn, crossing. *)

(** * 2. The equations in the coordinates (p, phi) *)

Section Equations.

(* Newton's equations relative to the heavy body, of mass 1.  T2, T3, T are the numbers 1/r2^3, 1/r3^3, 1/r23^3. *)
Definition acc2 (m2 m3 x2 x3 T2 T3 T : R) := -(1+m2)*x2*T2 + m3*((x3-x2)*T - x3*T3).
Definition acc3 (m2 m3 x2 x3 T2 T3 T : R) := -(1+m3)*x3*T3 + m2*((x2-x3)*T - x2*T2).

(* The same with a mass M = 1+m2+m3 at the origin and a remaining force F. *)
Definition F2 (m3 x2 x3 T2 T3 T : R) := m3*(x2*T2 + (x3-x2)*T - x3*T3).
Definition F3 (m2 x2 x3 T2 T3 T : R) := m2*(x3*T3 + (x2-x3)*T - x2*T2).

Lemma split2 : forall m2 m3 x2 x3 T2 T3 T, acc2 m2 m3 x2 x3 T2 T3 T = -(1+m2+m3)*x2*T2 + F2 m3 x2 x3 T2 T3 T.
Proof. intros; unfold acc2, F2; ring. Qed.
Lemma split3 : forall m2 m3 x2 x3 T2 T3 T, acc3 m2 m3 x2 x3 T2 T3 T = -(1+m2+m3)*x3*T3 + F3 m2 x2 x3 T2 T3 T.
Proof. intros; unfold acc3, F3; ring. Qed.

(* The two torques. The cross product x2 ^ x3 is r2 r3 sin(phi). *)
Lemma torques : forall m2 m3 x2 y2 x3 y3 T2 T3 T,
  x2 * F2 m3 y2 y3 T2 T3 T - y2 * F2 m3 x2 x3 T2 T3 T =  m3*(x2*y3-y2*x3)*(T-T3) /\
  x3 * F3 m2 y2 y3 T2 T3 T - y3 * F3 m2 x2 x3 T2 T3 T = -m2*(x2*y3-y2*x3)*(T-T2).
Proof. intros; unfold F2, F3; split; ring. Qed.

(* The number Gamma. Put d = x3/x2 = dr + i di, n2 = |d|^2, and measure lengths with |x2| = 1.
   Then x2 can be taken equal to 1, x3 = d, and Gamma = acc3/x3 - acc2/x2. *)
Lemma Gamma_formula : forall m2 m3 dr di e T, dr*dr+di*di <> 0 ->
  let n2 := dr*dr+di*di in
  let a2r := acc2 m2 m3 1 dr 1 e T in let a2i := acc2 m2 m3 0 di 1 e T in
  let a3r := acc3 m2 m3 1 dr 1 e T in let a3i := acc3 m2 m3 0 di 1 e T in
  (* the second factor of the formula of the paper, (d-1) T - d e + 1 *)
  let qr := (dr-1)*T - dr*e + 1 in let qi := di*T - di*e in
  (* m2/d + m3 *)
  let hr := m2*dr/n2 + m3 in let hi := -m2*di/n2 in
  (a3r*dr+a3i*di)/n2 - a2r = (1+m2+m3)*(1-e) - (hr*qr-hi*qi) /\
  (a3i*dr-a3r*di)/n2 - a2i = - (hr*qi+hi*qr).
Proof.
  intros m2 m3 dr di e T Hn; cbv zeta; unfold acc2, acc3; split; field; assumption.
Qed.

(* The equation (1). In a time s with ds = dt/k, where k' = (3/2) sg k, let W = sg + i w = k x2./x2 and
   D = a + i b = k (x3./x3 - x2./x2).  With G = k^2 (x3../x3 - x2../x2), the rules of derivation give D' = (3/2) sg D + G - (W+D)^2 + W^2. *)
Lemma equation_one : forall sg w a b Gr Gi,
  (3/2)*sg*a + Gr - ((sg+a)*(sg+a)-(w+b)*(w+b)) + (sg*sg-w*w) = Gr - (sg/2)*a + 2*w*b - (a*a-b*b) /\
  (3/2)*sg*b + Gi - 2*(sg+a)*(w+b) + 2*sg*w = Gi - (sg/2)*b - 2*w*a - 2*a*b.
Proof. intros; split; field. Qed.

(* The rule of derivation which is used in equation_one, for a quotient of two functions. *)
Lemma log_derivative : forall (x v : R -> R) (t acc : R), x t <> 0 -> is_derive x t (v t) -> is_derive v t acc ->
  is_derive (fun u => v u / x u) t (acc / x t - (v t / x t)^2).
Proof.
  intros x v t acc H Hx Hv. auto_derive.
  - repeat split; [ eexists; exact Hv | eexists; exact Hx | assumption ].
  - der Hx; der Hv. field. assumption.
Qed.

(* Second derivative of p - theta(phi) at an instant where it is zero with its first derivative. *)
Theorem tangency : forall sg w a b Gr Gi t1 t2, b <> 0 -> a = t1*b ->
  let a' := Gr - (sg/2)*a + 2*w*b - (a*a-b*b) in
  let b' := Gi - (sg/2)*b - 2*w*a - 2*a*b in
  a' - (t1*b' + t2*b*b) = Gr - t1*Gi + b*b*((1+t1*t1)*(1-2*(-w/b)) - t2).
Proof. intros; subst a; unfold a', b'; field; assumption. Qed.

(* It is an affine function of b^2, so its sign is known when it is known at both ends of the interval. *)
Lemma affine_sign : forall A B X Xmax, 0 <= X <= Xmax -> 0 < A -> 0 < A + Xmax*B -> 0 < A + X*B.
Proof. intros. destruct (Rle_dec 0 B); nra. Qed.

End Equations.

(** * 3. Angular momentum zero *)

Section Momentum.
Variables m rho : R.
Hypothesis Hm : 0 < m <= 3/64.
Hypothesis Hr : 0 < rho <= 1.
Let m3 := rho*m.
Let M := 1+m+m3.

(* The angular momentum in the barycentric frame, times M. Here x3 = d x2 and v3 = d. x2 + d v2. *)
Lemma momentum_formula : forall x y vx vy dr di er ei,
  let x3 := dr*x-di*y in let y3 := dr*y+di*x in
  let v3 := er*x-ei*y+dr*vx-di*vy in let w3 := er*y+ei*x+dr*vy+di*vx in
  let cr := fun a b c e => a*e-b*c in
  M*(m*cr x y vx vy + m3*cr x3 y3 v3 w3) - cr (m*x+m3*x3) (m*y+m3*y3) (m*vx+m3*v3) (m*vy+m3*w3)
  = m*((M-m)*cr x y vx vy + rho*(M-m3)*cr x3 y3 v3 w3 - m3*((x*x+y*y)*ei + 2*dr*cr x y vx vy)).
Proof. intros; unfold x3, y3, v3, w3, cr, m3; ring. Qed.

(* In the coordinates of the paper: x2 = rho2, L2 = sqrt(rho2) w, L3 = sqrt(rho2) E^2 (w+b), d. = d (a+ib): zero momentum means *)
Definition J0 (E sn cs a b w : R) := (M-m)*w + rho*(M-m3)*(E*E)*(w+b) - m3*(E*(a*sn+b*cs) + 2*(E*cs)*w).

Variables E sn cs : R.
Hypothesis HE : 0 < E.
Hypothesis Hsn : 0 < sn <= 87/100.
Hypothesis Hcs : 0 <= cs <= 1.

Lemma m3_bounds : 0 < m3 <= m.
Proof. unfold m3; split; nra. Qed.

Lemma coef_pos : 0 < (M-m) + rho*(M-m3)*(E*E) - 2*m3*(E*cs).
Proof.
  destruct m3_bounds as [H1 H2]. unfold M.
  replace (1+m+m3-m3) with (1+m) by ring.
  assert (A1 : m3*(E*cs) <= m3*E) by (apply Rmult_le_compat_l; nra).
  assert (A2 : 0 <= rho*(m*((E-1)*(E-1)))) by (apply Rmult_le_pos; [lra | apply Rmult_le_pos; [lra | apply Rle_0_sqr]]).
  assert (A3 : 0 <= rho*(E*E)) by (apply Rmult_le_pos; nra).
  assert (A4 : rho*(m*((E-1)*(E-1))) = rho*m*(E*E) - 2*(m3*E) + m3) by (unfold m3; ring).
  nra.
Qed.

(* If b = 0, then w has the sign of a. *)
Lemma momentum_b0 : forall a w, J0 E sn cs a 0 w = 0 -> 0 <= w*a.
Proof.
  intros a w H. unfold J0 in H.
  pose proof coef_pos as Hc. destruct m3_bounds as [H1 H2].
  set (c := (M-m) + rho*(M-m3)*(E*E) - 2*m3*(E*cs)) in *.
  assert (Hw : c*w = m3*E*sn*a) by (unfold c; lra).
  assert (Hk : 0 < m3*E*sn) by (repeat apply Rmult_lt_0_compat; lra).
  assert (c*(w*a) = m3*E*sn*(a*a)) by (rewrite <- Rmult_assoc, Hw; ring).
  assert (0 <= m3*E*sn*(a*a)) by (apply Rmult_le_pos; nra).
  nra.
Qed.

(* So the angle can only turn back towards 0: b = 0 implies b' < 0. *)
Lemma angle_turns : forall sg a w Gi, J0 E sn cs a 0 w = 0 -> Gi < 0 ->
  Gi - (sg/2)*0 - 2*w*a - 2*a*0 < 0.
Proof. intros sg a w Gi H HG. pose proof (momentum_b0 a w H). nra. Qed.

(* If L2 and L3 have the same sign while b > 0, then b <= (7/5) m |a|, and a has this sign. *)
Lemma same_sign_plus : 85/100 <= E <= 135/100 -> forall a b w, J0 E sn cs a b w = 0 -> 0 < b -> 0 <= w -> 0 < a /\ b <= 7/5*m*a.
Proof.
  intros HE2 a b w H Hb Hw. unfold J0 in H. pose proof coef_pos as Hc. destruct m3_bounds as [H1 H2].
  assert (H3 : rho*(1+m)*(E*E)*b - m3*(E*cs)*b <= m3*E*(a*sn)).
  { unfold M in *. replace (1+m+m3-m3) with (1+m) in * by ring. nra. }
  assert (H4 : E*rho*b*((1+m)*E - m*cs) <= E*rho*(m*(a*sn))) by (unfold m3 in H3; nra).
  assert (Hq : 0 < E*rho) by nra.
  assert (H5 : b*((1+m)*E - m*cs) <= m*(a*sn)) by (apply (Rmult_le_reg_l (E*rho)); nra).
  assert (H6 : 80/100 <= (1+m)*E - m*cs) by nra.
  assert (H7 : 80/100*b <= m*(a*sn)) by nra.
  assert (Ha : 0 < a) by (destruct (Rlt_dec 0 a); [assumption | assert (a*sn <= 0) by nra; nra]).
  split; [assumption|]. assert (a*sn <= 87/100*a) by nra. nra.
Qed.

Lemma same_sign_minus : 85/100 <= E <= 135/100 -> forall a b w, J0 E sn cs a b w = 0 -> 0 < b -> w+b <= 0 -> a < 0 /\ b <= 7/5*m*(-a).
Proof.
  intros HE2 a b w H Hb Hw. unfold J0 in H. pose proof coef_pos as Hc. destruct m3_bounds as [H1 H2].
  set (w3 := w+b) in *. assert (Ew : w = w3-b) by (unfold w3; ring).
  assert (H3 : b*((M-m) - m3*(E*cs)) <= m3*E*(-a*sn)).
  { rewrite Ew in H. unfold M in *. replace (1+m+m3-m3) with (1+m) in * by ring. nra. }
  assert (0 <= E*cs <= 135/100) by (split; nra).
  assert (H6 : 98/100 <= (M-m) - m3*(E*cs)) by (unfold M; nra).
  assert (H7 : 98/100*b <= m3*E*(-a*sn)) by nra.
  assert (Ha : a < 0).
  { destruct (Rlt_dec a 0); [assumption|]. assert (-a*sn <= 0) by nra. assert (0 < m3*E) by nra. nra. }
  split; [assumption|].
  assert (H8 : -a*sn <= 87/100*(-a)) by nra.
  assert (H9 : m3*E <= 135/100*m) by nra.
  assert (0 <= -a*sn) by nra.
  assert (m3*E*(-a*sn) <= 135/100*m*(87/100*(-a))) by (apply Rmult_le_compat; nra).
  nra.
Qed.

End Momentum.

(** * 4. The directions of the two parabolas *)

(* In polar coordinates (r, th) of a body, q = r. and l = r^2 th. ; the force is -M/r^2 plus (Fr, Ft), so l. = r Ft = ld.
   The vector A is (M - l^2/r + i l q) e^{i th}. *)
Theorem direction_of_A : forall (r th q l : R -> R) (t M Fr ld : R),
  0 < r t ->
  is_derive r t (q t) -> is_derive th t (l t / (r t)^2) -> is_derive l t ld ->
  is_derive q t ((l t)^2/(r t)^3 - M/(r t)^2 + Fr) ->
  let c := fun u => M - (l u)^2 / r u in
  let Ax := fun u => c u * cos (th u) - l u * q u * sin (th u) in
  let Ay := fun u => c u * sin (th u) + l u * q u * cos (th u) in
  exists Ax' Ay', is_derive Ax t Ax' /\ is_derive Ay t Ay' /\
    Ax t * Ay' - Ay t * Ax' = ld * q t * (c t + 2*(l t)^2/r t) + c t * l t * Fr.
Proof.
  intros r th q l t M Fr ld Hr Dr Dth Dl Dq c Ax Ay.
  assert (Hr0 : r t <> 0) by lra.
  pose (c' := - (2*l t*ld/r t - (l t)^2*q t/(r t)^2)).
  pose (g' := ld*q t + l t*((l t)^2/(r t)^3 - M/(r t)^2 + Fr)).
  pose (w := l t/(r t)^2).
  exists (c'*cos (th t) - c t*w*sin (th t) - (g'*sin (th t) + l t*q t*w*cos (th t))).
  exists (c'*sin (th t) + c t*w*cos (th t) + (g'*cos (th t) - l t*q t*w*sin (th t))).
  split; [|split].
  - unfold Ax, c. auto_derive.
    + repeat split; try (eexists; eassumption); assumption.
    + der Dr; der Dth; der Dl; der Dq.
      unfold c', g', w, c. field. assumption.
  - unfold Ay, c. auto_derive.
    + repeat split; try (eexists; eassumption); assumption.
    + der Dr; der Dth; der Dl; der Dq.
      unfold c', g', w, c. field. assumption.
  - assert (Hcs : sin (th t) * sin (th t) + cos (th t) * cos (th t) = 1) by (pose proof (sin2_cos2 (th t)) as H; unfold Rsqr in H; exact H).
    set (S := sin (th t)) in *; set (C := cos (th t)) in *.
    transitivity ((S*S + C*C) * (c t * (c t*w + g') - l t*q t*(c' - l t*q t*w))).
    + unfold Ax, Ay. fold S C. ring.
    + rewrite Hcs. unfold c', g', w, c. field. assumption.
Qed.

(* The first term wins: the sign of d(arg A)/dt is the sign of the torque. *)
Theorem first_term_wins_3 : forall r q l ld M c Fr, 0 < r -> 0 < l -> ld < 0 -> 0 < c -> c = M - l^2/r ->
  Fr <= 3/5*(-ld)/r -> 3/5*sqrt (M*r) < r*q -> ld*q*(c + 2*l^2/r) + c*l*Fr < 0.
Proof.
  intros r q l ld M c Fr Hr Hl Hld Hc Ec HF Hq.
  assert (Hl2 : l^2 < M*r).
  { assert (0 < M - l^2/r) by lra. assert (0 < (M - l^2/r)*r) by nra.
    replace ((M - l^2/r)*r) with (M*r - l^2) in H0 by (field; lra). lra. }
  assert (Hls : l < sqrt (M*r)).
  { apply Rsqr_incrst_0; [| lra | apply sqrt_pos]. rewrite Rsqr_sqrt by nra. unfold Rsqr. nra. }
  assert (Hrq : 3/5*l < r*q) by lra.
  assert (0 < q) by nra.
  assert (H1 : l*Fr <= l*(3/5*(-ld)/r)) by (apply Rmult_le_compat_l; lra).
  assert (H2 : l*(3/5*(-ld)/r) < q*(-ld)).
  { apply (Rmult_lt_reg_r r); [assumption|]. replace (l*(3/5*(-ld)/r)*r) with ((3/5*l)*(-ld)) by (field; lra). nra. }
  assert (0 <= 2*l^2/r) by (apply Rmult_le_pos; [nra | left; apply Rinv_0_lt_compat; lra]).
  assert (c*(l*Fr) < c*(q*(-ld))) by nra.
  assert (0 <= q*(-ld)*(2*l^2/r)) by (apply Rmult_le_pos; nra).
  nra.
Qed.

Theorem first_term_wins_2 : forall r q l ld M c Fr, 0 < r -> l < 0 -> 0 < ld -> 0 < c -> c = M - l^2/r ->
  Fr <= 3/5*ld/r -> 3/5*sqrt (M*r) < r*q -> 0 < ld*q*(c + 2*l^2/r) + c*l*Fr.
Proof.
  intros r q l ld M c Fr Hr Hl Hld Hc Ec HF Hq.
  pose proof (first_term_wins_3 r q (-l) (-ld) M c Fr Hr) as H.
  assert (E : c = M - (-l)^2/r) by (rewrite Ec; f_equal; f_equal; ring).
  assert (F : Fr <= 3/5*(- - ld)/r) by (replace (- - ld) with ld by ring; assumption).
  specialize (H ltac:(lra) ltac:(lra) Hc E F Hq).
  replace ((-l)^2) with (l^2) in H by ring. nra.
Qed.

(* The force F is zero for an equilateral triangle. *)
Lemma no_force_at_L : forall m x2 x3 T, F2 m x2 x3 T T T = 0 /\ F3 m x2 x3 T T T = 0.
Proof. intros; unfold F2, F3; split; ring. Qed.

(** * 5. The level *)

(* Hermitian form of the masses 1, m2, m3 in the variables x2, x3 relative to the heavy body, and Lagrange's identity:
   |z|^2 |z.|^2 - |<z,z.>|^2 = (m2 m3 / M) |x2 x3. - x3 x2.|^2 .
   The three terms are I * 2K, (I./2)^2 + J^2, and the speed of the shape. *)
Theorem lagrange : forall m2 m3 a b c d a' b' c' d', let M := 1+m2+m3 in M <> 0 ->
  let In := m2*(a*a+b*b) + m3*(c*c+d*d) - ((m2*a+m3*c)^2+(m2*b+m3*d)^2)/M in
  let K2 := m2*(a'*a'+b'*b') + m3*(c'*c'+d'*d') - ((m2*a'+m3*c')^2+(m2*b'+m3*d')^2)/M in
  let D  := m2*(a*a'+b*b') + m3*(c*c'+d*d') - ((m2*a+m3*c)*(m2*a'+m3*c')+(m2*b+m3*d)*(m2*b'+m3*d'))/M in
  let J  := m2*(a*b'-b*a') + m3*(c*d'-d*c') - ((m2*a+m3*c)*(m2*b'+m3*d')-(m2*b+m3*d)*(m2*a'+m3*c'))/M in
  let P := a*c'-b*d' - (c*a'-d*b') in let Q := a*d'+b*c' - (c*b'+d*a') in
  In*K2 - D^2 - J^2 = m2*m3/M*(P^2+Q^2).
Proof. intros m2 m3 a b c d a' b' c' d' M HM; cbv zeta; unfold M in *; field; assumption. Qed.

(* Jacobi's form of the moment of inertia, with |x2| = 1 and x3 = d. *)
Lemma inertia : forall m rho dr di, let m3 := rho*m in let M := 1+m+m3 in 0 < m -> 0 < rho ->
  m + m3*(dr*dr+di*di) - ((m+m3*dr)^2+(m3*di)^2)/M
  = m/(1+m)*(1 + rho*(1+m)^2/M*((dr-m/(1+m))^2+di^2)).
Proof. intros; unfold M, m3; field; split; nra. Qed.

(* v. = U - v^2/2 in the time dtau = dt/r^(3/2), for energy 0: Lagrange-Jacobi's identity r r.. + r.^2 = U/r. *)
Lemma level_increases : forall r q rr U, 0 < r -> r*rr + q^2 = U/r ->
  let v := sqrt r * q in r*sqrt r*((q/(2*sqrt r))*q + sqrt r*rr) = U - v^2/2.
Proof.
  intros r q rr U Hr H v. unfold v.
  assert (Hs : 0 < sqrt r) by (apply sqrt_lt_R0; assumption).
  assert (Hq : sqrt r * sqrt r = r) by (apply sqrt_sqrt; lra).
  assert (HU : U = r*(r*rr+q^2)) by (rewrite H; field; lra).
  rewrite HU. replace ((sqrt r * q)^2) with ((sqrt r*sqrt r)*q^2) by ring.
  replace (r*sqrt r*(q/(2*sqrt r)*q + sqrt r*rr)) with (r*(q^2/2) + r*(sqrt r*sqrt r)*rr) by (field; lra).
  rewrite Hq. field.
Qed.

(* Equation (2): for energy 0 and momentum 0, r (2U - v^2) = (m m3/M) r2 E^2 (a^2+b^2), with r = r2 sqrt(m k/(1+m)).
   With U - v^2/2 = eps m3 sqrt(m/M) (e - lam) this is a^2+b^2 = 2 eps E^-2 sqrt(M k/(1+m)) (e-lam). *)
Theorem equation_two : forall m rho eps E X k y, let m3 := rho*m in let M := 1+m+m3 in
  0 < m -> 0 < rho -> 0 < E -> 0 < k ->
  sqrt (m*k/(1+m)) * (2*(eps*m3*sqrt (m/M)*y)) = m*m3/M*(E*E)*X ->
  X = 2*eps/(E*E)*sqrt (M*k/(1+m))*y.
Proof.
  intros m rho eps E X k y m3 M Hm Hr HE Hk H.
  assert (H3 : 0 < m3) by (unfold m3; nra). assert (HM : 0 < M) by (unfold M; lra).
  assert (Hs : sqrt (m*k/(1+m)) * sqrt (m/M) = m/M*sqrt (M*k/(1+m))).
  { rewrite <- sqrt_mult_alt.
    2: { apply Rmult_le_pos; [nra | left; apply Rinv_0_lt_compat; lra]. }
    replace (m*k/(1+m)*(m/M)) with ((m/M)*(m/M)*(M*k/(1+m))) by (field; split; lra).
    rewrite sqrt_mult_alt.
    2: { apply Rle_0_sqr. }
    rewrite sqrt_square; [reflexivity|]. apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]. }
  assert (H' : 2*eps*m3*y*(m/M*sqrt (M*k/(1+m))) = m*m3/M*(E*E)*X) by (rewrite <- Hs; lra).
  apply (Rmult_eq_reg_l (m*m3/M*(E*E))).
  - rewrite <- H'. field. split; lra.
  - apply Rgt_not_eq. repeat apply Rmult_lt_0_compat; try lra. apply Rinv_0_lt_compat; lra.
Qed.

(** * 6. The end of the proof for almost zero masses *)

(* q = b/(a+sg): the bounds of the paper. *)
Lemma slope_bounds : forall a b sg, 205/100 <= a <= 22/10 -> 66/100 <= b <= 75/100 -> 134/100 <= sg <= 149/100 ->
  178/1000 <= b/(a+sg) <= 222/1000.
Proof.
  intros. assert (0 < a+sg) by lra. split.
  - apply (Rmult_le_reg_r (a+sg)); [assumption|]. replace (b/(a+sg)*(a+sg)) with b by (field; lra). nra.
  - apply (Rmult_le_reg_r (a+sg)); [assumption|]. replace (b/(a+sg)*(a+sg)) with b by (field; lra). nra.
Qed.

(* At |x2| = R the sign of a is the sign of p. Here x = e R and |p - q x| <= 0.06 eps. *)
Lemma sign_at_R : forall eps p x q a b c l, 0 < eps -> 12/10*eps <= p -> 178/1000 <= q <= 222/1000 ->
  Rabs (p - q*x) <= 6/100*eps -> 205/100 <= a <= 22/10 -> 66/100 <= b <= 75/100 -> 33/100 <= c <= 39/100 -> 0 <= l <= 9/10000 ->
  1/2*eps <= - a*p + b*x - c*(l/(3/(100*eps))).
Proof.
  intros eps p x q a b c l He Hp Hq Hx Ha Hb Hc Hl.
  assert (Hq' : p - 6/100*eps <= q*x) by (unfold Rabs in Hx; destruct (Rcase_abs (p-q*x)); lra).
  assert (Hx0 : 0 < x) by nra.
  assert (H1 : p - 6/100*eps <= 222/1000*x) by nra.
  assert (H2 : 66/100*x <= b*x) by nra.
  assert (H3 : a*p <= 22/10*p) by nra.
  replace (l/(3/(100*eps))) with (l*100/3*eps) by (field; lra).
  assert (0 <= l*100/3*eps <= 3/100*eps) by (split; nra).
  nra.
Qed.

Print Assumptions tangency.
Print Assumptions direction_of_A.
Print Assumptions equation_two.
Print Assumptions same_sign_minus.
