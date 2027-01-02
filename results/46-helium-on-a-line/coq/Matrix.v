(* The derivative of the map from hit to hit : a matrix of determinant 1, which expands the form LH. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Bar Bar2 Rev Open Alg Var Grow Deriv Curve Exist Omega Phys. Open Scope R_scope.

Section Matrix.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Notation D := (D e). Notation arc := (arc e). Notation st := (st e). Notation fS := (fS e). Notation fX := (fX e). Notation fl := (fl e). Notation path := (path e).
Notation dh := (dh e). Notation LH := (LH e).

Definition vart (x : state) (z : R -> nat -> R) U a b (q : R -> nat -> R) : Prop := var e z q 0 U /\ (forall u, 0 <= u <= U -> forall i, (i < 8)%nat -> continuous (fun u => q u i) u) /\ (forall u, 0 <= u <= U -> JJ4 (z u) (q u)) /\ forall i, (i < 8)%nat -> q 0 i = dst x a b i.
Lemma vart_of x z U a b zb q k T : D x -> arc x z U -> 0 < k -> U < T -> (forall u, 0 <= u <= U -> forall i, (i < 8)%nat -> zb u i = z u i) -> var e zb q (-k) (T+k) -> (forall u, -k < u < T+k -> JJ4 (zb u) (q u)) -> (forall i, (i < 8)%nat -> q 0 i = dst x a b i) -> vart x z U a b q.
Proof.
intros Dx Az kp UT Ez Vq J Q0. assert (U0 : 0 < U) by apply Az. split; [|split; [|split; [|exact Q0]]].
- intros u Hu i Hi. replace (W e (z u) (q u) i) with (W e (zb u) (q u) i); [apply (Vq u ltac:(lra) i Hi)|]. assert (E := fun j Hj => Ez u ltac:(lra) j Hj). do 8 (destruct i as [|i]; [cbn [W]; unfold aaz, ccz, daa, dcc; now rewrite ?(E 0%nat), ?(E 1%nat), ?(E 2%nat), ?(E 3%nat), ?(E 4%nat), ?(E 5%nat), ?(E 6%nat), ?(E 7%nat) by lia|]). lia.
- intros u Hu i Hi. exact (der_cont _ _ _ (Vq u ltac:(lra) i Hi)).
- intros u Hu. apply (JJ_ext (zb u) (q u)); [intros i Hi; now apply Ez|reflexivity|apply J; lra].
Qed.
Lemma const_ends (F : R -> R) U : 0 < U -> (forall u, 0 <= u <= U -> continuous F u) -> (forall s t, 0 < s < U -> 0 < t < U -> F s = F t) -> F 0 = F U.
Proof.
intros U0 C K. assert (E1 : F U = F (U/2)) by (apply (lim_eq F (fun _ => F (U/2)) 0 U U0 (C U ltac:(lra)) (continuous_const _ _)); intros u Hu; apply K; lra).
assert (E2 : F (- 0) = F (U/2)). { apply (lim_eq (fun u => F (-u)) (fun _ => F (U/2)) (-U) 0 ltac:(lra)); [|apply continuous_const|intros u Hu; apply K; lra]. apply (continuous_comp (fun u : R => - u) F); [apply (continuous_opp (fun u : R => u)); apply continuous_id|apply C; lra]. }
rewrite Ropp_0 in E2. congruence.
Qed.
Lemma om_cont (z q r : R -> nat -> R) u : (forall i, (i < 8)%nat -> continuous (fun u => z u i) u) -> (forall i, (i < 8)%nat -> continuous (fun u => q u i) u) -> (forall i, (i < 8)%nat -> continuous (fun u => r u i) u) -> continuous (fun u => om (z u) (q u) (r u)) u.
Proof.
intros Cz Cq Cr. assert (M : forall f g : R -> R, continuous f u -> continuous g u -> continuous (fun u => f u*g u) u) by (intros f g A B; exact (continuous_mult f g u A B)). assert (P : forall f g : R -> R, continuous f u -> continuous g u -> continuous (fun u => f u+g u) u) by (intros f g A B; exact (continuous_plus f g u A B)). assert (Mi : forall f g : R -> R, continuous f u -> continuous g u -> continuous (fun u => f u-g u) u) by (intros f g A B; exact (continuous_minus f g u A B)).
unfold om, dc1, dc2. apply P; apply Mi; apply M; try (apply P; apply M); first [apply Cz; lia|apply Cq; lia|apply Cr; lia].
Qed.
(* conservation of the area form from the start of a flight to its end *)
Lemma symp x z U a b q a' b' r : D x -> arc x z U -> vart x z U a b q -> vart x z U a' b' r -> om (z U) (q U) (r U) = a*b' - a'*b.
Proof.
intros Dx Az (Vq & Cq & Jq & Q0) (Vr & Cr & Jr & R0). assert (U0 : 0 < U) by apply Az. destruct (arc_reg e x z U Dx Az) as (k & kp & S & I & P). assert (Z0 : forall i, (i < 8)%nat -> z 0 i = st x i) by apply Az.
assert (E0 : om (z 0) (q 0) (r 0) = a*b' - a'*b) by (unfold om, dc1, dc2; rewrite !Z0, !Q0, !R0 by lia; cbn [Alt.st dst]; ring). rewrite <- E0. symmetry.
apply (const_ends (fun u => om (z u) (q u) (r u)) U U0).
- intros u Hu. apply om_cont; [intros i Hi; apply (sol_cont 8 (V e) z (-k) (U+k) i u S); [lra|exact Hi]|intros i Hi; now apply Cq|intros i Hi; now apply Cr].
- intros s t Hs Ht. apply (om_const e z q r 0 U); auto; try (intros; auto; fail).
  + apply (sol_inc 8 (V e) z (-k) (U+k)); [lra|lra|exact S]. + intros u Hu. apply I. lra. + intros u Hu. apply P. lra. + intros u Hu. assert (O : ok (z u)) by (apply Az; exact Hu). split; apply O. + intros u Hu. apply Jq. lra. + intros u Hu. apply Jr. lra.
Qed.
Lemma om_endS z q r : z 0%nat = 0 -> z 1%nat = 1 -> z 2%nat <> 0 -> JJ4 z q -> JJ4 z r -> om z q r = q 6%nat*r 3%nat - r 6%nat*q 3%nat.
Proof.
intros Z0 Z1 Z2 (j1 & j2 & _) (l1 & l2 & _). rewrite Z0, Z1 in *. assert (q1 : q 1%nat = 0) by lra. assert (r1 : r 1%nat = 0) by lra. assert (q2 : q 2%nat = 0) by (apply (Rmult_eq_reg_l (z 2%nat)); [lra|exact Z2]). assert (r2 : r 2%nat = 0) by (apply (Rmult_eq_reg_l (z 2%nat)); [lra|exact Z2]).
unfold om, dc1, dc2. rewrite Z0, Z1, q1, r1, q2, r2. ring.
Qed.
Lemma om_endX z q r : z 1%nat = 0 -> z 0%nat = 1 -> z 3%nat <> 0 -> JJ4 z q -> JJ4 z r -> om z q r = q 6%nat*r 2%nat - r 6%nat*q 2%nat.
Proof.
intros Z0 Z1 Z2 (j1 & _ & j2 & _) (l1 & _ & l2 & _). rewrite Z0, Z1 in *. assert (q1 : q 0%nat = 0) by lra. assert (r1 : r 0%nat = 0) by lra. assert (q2 : q 3%nat = 0) by (apply (Rmult_eq_reg_l (z 3%nat)); [lra|exact Z2]). assert (r2 : r 3%nat = 0) by (apply (Rmult_eq_reg_l (z 3%nat)); [lra|exact Z2]).
unfold om, dc1, dc2. rewrite Z0, Z1, q1, r1, q2, r2. ring.
Qed.

(* a curve g of states through x at t0, with the speed (a,b) ; G follows it *)
Definition cur (g : R -> state) t0 x a b := g t0 = x /\ is_derive (fun t => fst (g t)) t0 a /\ is_derive (fun t => snd (g t)) t0 b.
Lemma solve2 A B A1 B1 A2 B2 a b : A*B1 - A1*B = - b -> A*B2 - A2*B = a -> A1*B2 - A2*B1 = 1 -> A = A1*a + A2*b /\ B = B1*a + B2*b.
Proof. intros H1 H2 H3. split; [transitivity (A*(A1*B2-A2*B1)); [rewrite H3; ring|]; transitivity (A1*(A*B2-A2*B) - A2*(A*B1-A1*B)); [ring|rewrite H1, H2; ring]|transitivity (B*(A1*B2-A2*B1)); [rewrite H3; ring|]; transitivity (B1*(A*B2-A2*B) - B2*(A*B1-A1*B)); [ring|rewrite H1, H2; ring]]. Qed.
Theorem mat s x x' : D x -> fl s x x' -> exists m11 m12 m21 m22, m11*m22 - m12*m21 = 1 /\
  forall g G t0 a b, cur g t0 x a b -> (exists d, 0 < d /\ forall t, Rabs (t-t0) < d -> fl s (g t) (G t)) -> cur G t0 x' (m11*a+m12*b) (m21*a+m22*b).
Proof.
intros Dx F. destruct s; cbn [Curve.fl] in F; destruct F as (z & U & Az & H0 & h4 & h5 & Ex).
- destruct (flight_var e x z U 1 0 Dx Az) as (zb1 & q1 & k1 & T1 & kp1 & UT1 & SB1 & Ez1 & _ & _ & Vq1 & J1 & _ & Q1 & _). assert (V1 := vart_of x z U 1 0 zb1 q1 k1 T1 Dx Az kp1 UT1 Ez1 Vq1 J1 Q1).
  destruct (flight_var e x z U 0 1 Dx Az) as (zb2 & q2 & k2 & T2 & kp2 & UT2 & SB2 & Ez2 & _ & _ & Vq2 & J2 & _ & Q2 & _). assert (V2 := vart_of x z U 0 1 zb2 q2 k2 T2 Dx Az kp2 UT2 Ez2 Vq2 J2 Q2).
  destruct (hit1 e x z U Dx Az H0) as (X2 & W1 & _). assert (sp := s2p). assert (W1' : z U 2%nat <> 0) by lra. assert (U0 : 0 < U) by apply Az.
  assert (K : forall a b q a' b' r, vart x z U a b q -> vart x z U a' b' r -> q U 6%nat*r U 3%nat - r U 6%nat*q U 3%nat = a*b' - a'*b).
  { intros a b q a' b' r A B. rewrite <- (symp x z U a b q a' b' r Dx Az A B). symmetry. apply om_endS; auto; [apply A|apply B]; lra. }
  exists (q1 U 6%nat), (q2 U 6%nat), (q1 U 3%nat), (q2 U 3%nat). split; [rewrite (K _ _ _ _ _ _ V1 V2); ring|].
  intros g G t0 a b (Eg & Da & Db) N. destruct (flight_var e x z U a b Dx Az) as (zb & q & k & T & kp & UT & SB & Ez & _ & _ & Vq & J & _ & Q0 & Cl). assert (Vt := vart_of x z U a b zb q k T Dx Az kp UT Ez Vq J Q0).
  destruct (derS e He x z U a b zb q k T g G t0 Dx Az H0 kp UT SB Ez Vq Cl Eg Da Db N) as (EG & D6 & D3).
  destruct (solve2 (q U 6%nat) (q U 3%nat) (q1 U 6%nat) (q1 U 3%nat) (q2 U 6%nat) (q2 U 3%nat) a b) as (E1 & E2); [rewrite (K _ _ _ _ _ _ Vt V1); ring|rewrite (K _ _ _ _ _ _ Vt V2); ring|rewrite (K _ _ _ _ _ _ V1 V2); ring|].
  rewrite <- E1, <- E2. split; [now rewrite EG, Ex|now split].
- destruct (flight_var e x z U 1 0 Dx Az) as (zb1 & q1 & k1 & T1 & kp1 & UT1 & SB1 & Ez1 & _ & _ & Vq1 & J1 & _ & Q1 & _). assert (V1 := vart_of x z U 1 0 zb1 q1 k1 T1 Dx Az kp1 UT1 Ez1 Vq1 J1 Q1).
  destruct (flight_var e x z U 0 1 Dx Az) as (zb2 & q2 & k2 & T2 & kp2 & UT2 & SB2 & Ez2 & _ & _ & Vq2 & J2 & _ & Q2 & _). assert (V2 := vart_of x z U 0 1 zb2 q2 k2 T2 Dx Az kp2 UT2 Ez2 Vq2 J2 Q2).
  destruct (hit2 e x z U Dx Az H0) as (X2 & W1 & _). assert (sp := s2p). assert (W1' : z U 3%nat <> 0) by lra. assert (U0 : 0 < U) by apply Az.
  assert (K : forall a b q a' b' r, vart x z U a b q -> vart x z U a' b' r -> q U 6%nat*r U 2%nat - r U 6%nat*q U 2%nat = a*b' - a'*b).
  { intros a b q a' b' r A B. rewrite <- (symp x z U a b q a' b' r Dx Az A B). symmetry. apply om_endX; auto; [apply A|apply B]; lra. }
  exists (q1 U 6%nat), (q2 U 6%nat), (q1 U 2%nat), (q2 U 2%nat). split; [rewrite (K _ _ _ _ _ _ V1 V2); ring|].
  intros g G t0 a b (Eg & Da & Db) N. destruct (flight_var e x z U a b Dx Az) as (zb & q & k & T & kp & UT & SB & Ez & _ & _ & Vq & J & _ & Q0 & Cl). assert (Vt := vart_of x z U a b zb q k T Dx Az kp UT Ez Vq J Q0).
  destruct (derX e He x z U a b zb q k T g G t0 Dx Az H0 kp UT SB Ez Vq Cl Eg Da Db N) as (EG & D6 & D3).
  destruct (solve2 (q U 6%nat) (q U 2%nat) (q1 U 6%nat) (q1 U 2%nat) (q2 U 6%nat) (q2 U 2%nat) a b) as (E1 & E2); [rewrite (K _ _ _ _ _ _ Vt V1); ring|rewrite (K _ _ _ _ _ _ Vt V2); ring|rewrite (K _ _ _ _ _ _ V1 V2); ring|].
  rewrite <- E1, <- E2. split; [now rewrite EG, Ex|now split].
Qed.
End Matrix.
