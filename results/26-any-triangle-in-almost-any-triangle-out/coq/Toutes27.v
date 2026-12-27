(* Une paire de depart, un nombre de rebonds : la geometrie de la sphere des formes, puis le theoreme pour un astre leger au milieu. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Kep Couvre Fam26 Cote2 Milieu Vol27 Leg27 Reg27 Fut27 Outil27 Rebond27 Pas27 Pas27b Base27 Suite27 Chaine27 Vise27 Joint27 Viser27 Chemin27 Chemin27b Chemin27c Angles27. Import ListNotations. Open Scope R_scope.
(* l'inegalite triangulaire sur la sphere *)
Lemma sphere de r1 r2 : 0<de<PI/2 -> 0<=r1<=PI/2 -> 0<=r2<=PI/2 -> (sin r1^2+sin r2^2-sin de^2)^2<=(2*cos de*(sin r1*sin r2))^2 -> Rabs (r1-r2)<=de /\ de<=r1+r2 /\ r1+r2<=PI-de.
Proof. intros Hd Hr Hs H. pose proof PI_RGT_0 as pi0. assert (cd: 0<cos de) by (apply cos_gt_0; lra). assert (cr0: 0<=cos r1) by (apply cos_ge_0; lra). assert (cs0: 0<=cos r2) by (apply cos_ge_0; lra). assert (sr: 0<=sin r1) by (apply sin_ge_0; lra). assert (ss: 0<=sin r2) by (apply sin_ge_0; lra).
 set (S := sin r1*sin r2) in *. set (C := cos r1*cos r2). assert (S0: 0<=S) by now apply Rmult_le_pos. assert (C0: 0<=C) by now apply Rmult_le_pos.
 pose proof (sin2_cos2 r1) as q1. pose proof (sin2_cos2 r2) as q2. pose proof (sin2_cos2 de) as q3. unfold Rsqr in q1,q2,q3. assert (E: sin r1^2+sin r2^2-sin de^2 = cos de^2+S^2-C^2). { assert (CC: C^2 = (1-sin r1*sin r1)*(1-sin r2*sin r2)) by (unfold C; replace (1-sin r1*sin r1) with (cos r1*cos r1) by lra; replace (1-sin r2*sin r2) with (cos r2*cos r2) by lra; ring). rewrite CC. unfold S. replace (sin de^2) with (1-cos de*cos de) by lra. ring. }
 rewrite E in H. set (x := cos de^2+S^2-C^2) in *. set (y := 2*cos de*S) in *. assert (y0: 0<=y) by (unfold y; apply Rmult_le_pos; lra). assert (L: Rabs x<=y). { rewrite <- (Rabs_right y) by lra. apply Rsqr_le_abs_0. now rewrite !Rsqr_pow2. } apply ab_ in L.
 assert (Le: forall u v, 0<=v -> u^2<=v^2 -> u<=v) by (intros u v Hv Huv; apply Rnot_lt_le; intro G; assert (0<(u-v)*(u+v)) by (apply Rmult_lt_0_compat; lra); lra).
 assert (K1: C<=cos de+S) by (apply Le; [lra|unfold x,y in L; lra]). assert (K2: cos de-S<=C) by (apply Le; [auto|unfold x,y in L; lra]). assert (K3: S-cos de<=C) by (apply Le; [auto|unfold x,y in L; lra]).
 split; [|split].
 - apply Rnot_lt_le. intro G. assert (Q: cos (Rabs (r1-r2))<cos de) by (apply cos_decreasing_1; try lra; try apply Rabs_pos; apply Rabs_le; lra). assert (Ec: cos (Rabs (r1-r2)) = C+S). { transitivity (cos (r1-r2)). unfold Rabs. destruct (Rcase_abs (r1-r2)); auto. apply cos_neg. rewrite cos_minus. reflexivity. } lra.
 - apply Rnot_lt_le. intro G. assert (Q: cos de<cos (r1+r2)) by (apply cos_decreasing_1; lra). rewrite cos_plus in Q. fold C S in Q. lra.
 - apply Rnot_lt_le. intro G. assert (Q: cos de<cos (PI-(r1+r2))) by (apply cos_decreasing_1; lra). rewrite cos_minus,cos_PI,sin_PI,cos_plus in Q. fold C S in Q. lra. Qed.
Definition an1 m1 m2 (T:vec) := As (sqrt (m1*m2/(m1+m2)*(T 0%nat^2+T 1%nat^2))).
Definition an2 m2 m3 (T:vec) := As (sqrt (m2*m3/(m2+m3)*(T 2%nat^2+T 3%nat^2))).
Definition an0 m1 m2 m3 := As (sqrt (m2*(m1+m2+m3)/((m1+m2)*(m2+m3)))).
Lemma As_sqrt x : 0<x<=1 -> 0<As (sqrt x)<=PI/2 /\ sin (As (sqrt x))^2 = x.
Proof. intro H. assert (s0: 0<sqrt x) by (apply sqrt_lt_R0; lra). assert (s1: sqrt x*sqrt x = x) by (apply sqrt_sqrt; lra). assert (s2: sqrt x<=1) by nra. destruct (As_sin (sqrt x) ltac:(lra)) as [E B]. split. split; [|lra]. apply Rnot_le_lt. intro L. assert (sin (As (sqrt x))<=sin 0) by (apply sin_mono; lra). rewrite sin_0 in *. lra. rewrite E. lra. Qed.
Section Si.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3) (Le : m2*(m1+m2+m3)<m1*m3).
Notation MM := (m1+m2+m3). Notation de := (an0 m1 m2 m3). Notation I0 := (MM/(m1*m3)). Notation mu := (m1/(m1+m2)).
Lemma an0_ : 0<de<PI/4 /\ sin de^2 = m2*MM/((m1+m2)*(m2+m3)) /\ cos de^2 = m1*m3/((m1+m2)*(m2+m3)) /\ 0<sin de /\ 0<cos de.
Proof. pose proof PI_RGT_0 as pi0. assert (D: 0<(m1+m2)*(m2+m3)) by (apply Rmult_lt_0_compat; lra). assert (N: 0<m2*MM) by (apply Rmult_lt_0_compat; lra). set (x := m2*MM/((m1+m2)*(m2+m3))). assert (x0: 0<x) by now apply Rdiv_lt_0_compat. assert (x1: x<1/2). { unfold x. apply Rmult_lt_reg_r with ((m1+m2)*(m2+m3)); auto. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 destruct (As_sqrt x ltac:(lra)) as [B E]. unfold an0. fold x. set (d := As (sqrt x)) in *. assert (d4: d<PI/4). { apply Rnot_le_lt. intro L. assert (S: sin (PI/4)<=sin d) by (apply sin_mono; lra). rewrite sin_PI4 in S. assert (Q: 0<sqrt 2) by (apply sqrt_lt_R0; lra). assert (Q2: sqrt 2*sqrt 2 = 2) by (apply sqrt_sqrt; lra). assert (i0: 0</sqrt 2) by now apply Rinv_0_lt_compat. assert (I: 1/sqrt 2 = /sqrt 2) by (field; lra). rewrite I in S. assert (/sqrt 2*/sqrt 2<=sin d*sin d) by (apply Rmult_le_compat; lra). assert (J: /sqrt 2*/sqrt 2 = 1/2) by (rewrite <- Rinv_mult,Q2; lra). lra. }
 split. lra. split. exact E. pose proof (sin2_cos2 d) as q. unfold Rsqr in q. split. replace (cos d^2) with (1-sin d^2) by lra. rewrite E. unfold x. field. lra. split. apply sin_gt_0; lra. apply cos_gt_0; lra. Qed.
Lemma parts T : kT m1 m2 m3 T = 1 -> dist3 T -> 0<m1*m2/(m1+m2)*(T 0%nat^2+T 1%nat^2)<=1 /\ 0<m2*m3/(m2+m3)*(T 2%nat^2+T 3%nat^2)<=1.
Proof. intros K [D1 [D2 _]]. assert (P: forall a b, 0<a -> 0<b -> 0<a*b/(a+b)) by (intros; apply Rdiv_lt_0_compat; [now apply Rmult_lt_0_compat|lra]). assert (N: forall a b c v, 0<a -> 0<b -> 0<c -> 0<=a*(a+b+c)/(b+c)*n2 a b c v). { intros a b c v Ha Hb Hc. apply Rmult_le_pos. apply Rlt_le,Rdiv_lt_0_compat; [apply Rmult_lt_0_compat; lra|lra]. unfold n2. pose proof (pow2_ge_0 (va a b c (v 0%nat) (v 2%nat))). pose proof (pow2_ge_0 (va a b c (v 1%nat) (v 3%nat))). lra. }
 split; (split; [apply Rmult_lt_0_compat; auto|]).
 - assert (K': kT m3 m2 m1 (swT T) = 1) by (rewrite <- K; unfold kT; cbn [swT]; now apply kin_sw). rewrite (kin_n m3 m2 m1 M3 M2 M1) in K'. pose proof (N m3 m2 m1 (swT T) M3 M2 M1) as Q. cbn [swT] in K'. replace (m1*m2/(m1+m2)) with (m2*m1/(m2+m1)) by (field; lra). lra.
 - rewrite (kin_n m1 m2 m3 M1 M2 M3) in K. pose proof (N m1 m2 m3 T M1 M2 M3) as Q. lra. Qed.
Lemma angles T : kT m1 m2 m3 T = 1 -> dist3 T -> let r1 := an1 m1 m2 T in let r2 := an2 m2 m3 T in (0<r1<=PI/2 /\ sin r1^2 = m1*m2/(m1+m2)*(T 0%nat^2+T 1%nat^2)) /\ (0<r2<=PI/2 /\ sin r2^2 = m2*m3/(m2+m3)*(T 2%nat^2+T 3%nat^2)) /\ (Rabs (r1-r2)<=de /\ de<=r1+r2 /\ r1+r2<=PI-de).
Proof. intros K D r1 r2. destruct (parts T K D) as [P1 P2]. destruct (As_sqrt _ P1) as [B1 E1]. destruct (As_sqrt _ P2) as [B2 E2]. fold (an1 m1 m2 T) in B1,E1. fold (an2 m2 m3 T) in B2,E2. fold r1 in B1,E1. fold r2 in B2,E2. destruct an0_ as [d1 [d2 [d3 [d4 d5]]]]. pose proof PI_RGT_0. split. auto. split. auto. apply sphere; try lra.
 set (Y := T 0%nat^2+T 1%nat^2) in *. set (U := T 2%nat^2+T 3%nat^2) in *. set (w := T 0%nat*T 2%nat+T 1%nat*T 3%nat). assert (CS: w^2<=Y*U) by (unfold w,Y,U; pose proof (pow2_ge_0 (T 0%nat*T 3%nat-T 1%nat*T 2%nat)); lra).
 assert (KK: m1*(m2+m3)*Y+m3*(m1+m2)*U-2*(m1*m3)*w = MM). { transitivity (kT m1 m2 m3 T*MM). unfold kT,kin,Y,U,w. field. lra. rewrite K. ring. }
 assert (E: sin r1^2+sin r2^2-sin de^2 = 2*(m1*m2*m3*w/((m1+m2)*(m2+m3)))). { rewrite E1,E2,d2. rewrite <- KK at 1. field. lra. }
 rewrite E. replace ((2*cos de*(sin r1*sin r2))^2) with (4*(cos de^2)*(sin r1^2*sin r2^2)) by ring. rewrite d3,E1,E2. assert (Q: 0<=4*(m1*m2*m3/((m1+m2)*(m2+m3)))^2*(Y*U-w^2)) by (apply Rmult_le_pos; [pose proof (pow2_ge_0 (m1*m2*m3/((m1+m2)*(m2+m3)))); lra|lra]).
 replace (4*(m1*m3/((m1+m2)*(m2+m3)))*(m1*m2/(m1+m2)*Y*(m2*m3/(m2+m3)*U))) with (4*(m1*m2*m3/((m1+m2)*(m2+m3)))^2*(Y*U)) by (field; lra). replace ((2*(m1*m2*m3*w/((m1+m2)*(m2+m3))))^2) with (4*(m1*m2*m3/((m1+m2)*(m2+m3)))^2*w^2) by (field; lra). lra. Qed.
(* la direction de W, entre les deux premieres rencontres *)
Lemma milieu y1 y2 u1 u2 a b c s : kin m1 m2 m3 y1 y2 u1 u2 = 1 -> 0<s -> s^2 = I0 -> (y1^2+y2^2)*(m2+m3) = m3*(s*a)^2 -> 0<(u1-mu*y1)^2+(u2-mu*y2)^2 -> a^2+b^2-2*c*a*b = 1 -> c^2<=m1*m3/((m1+m2)*(m2+m3)) ->
 exists W1 W2, W1^2+W2^2 = y1^2+y2^2 /\ abc m1 m2 m3 W1 W2 (u1-mu*y1+mu*W1) (u2-mu*y2+mu*W2) (s*a) (s*b) c.
Proof. intros K s0 Es Ea G0 Ei Hc. set (g1 := u1-mu*y1) in *. set (g2 := u2-mu*y2) in *. set (Y := y1^2+y2^2) in *. set (G := g1^2+g2^2) in *. assert (i0: 0<m1*m3) by now apply Rmult_lt_0_compat.
 set (w := s*a*(s*b)*c). set (t := w-mu*Y). set (PP := m1*(s*b)^2/(m1+m2)).
 assert (KG: m1*m2/(m1+m2)*Y+m3*(m1+m2)/MM*G = 1). { rewrite <- K. replace u1 with (g1+mu*y1) by (unfold g1; ring). replace u2 with (g2+mu*y2) by (unfold g2; ring). rewrite (kin_g m1 m2 m3 M1 M2 M3). reflexivity. }
 assert (Q: Y*(m2+m3)/m3+PP*(m1+m2)/m1-2*w = MM/(m1*m3)). { rewrite <- Es. transitivity (s^2*(a^2+b^2-2*c*a*b)). rewrite Ea. unfold PP,w. field. lra. rewrite Ei. ring. }
 assert (EG: G = PP-2*mu*w+mu^2*Y). { apply Rmult_eq_reg_l with (m3*(m1+m2)/MM). 2: { assert (0<m3*(m1+m2)/MM) by (apply Rdiv_lt_0_compat; [apply Rmult_lt_0_compat; lra|lra]). lra. } transitivity (1-m1*m2/(m1+m2)*Y). lra. transitivity (m1*m3/MM*(Y*(m2+m3)/m3+PP*(m1+m2)/m1-2*w)-m1*m2/(m1+m2)*Y). rewrite Q. field. lra. field. lra. }
 assert (Dp: 0<=G*Y-t^2). { assert (EY: Y = m3*(s*a)^2/(m2+m3)) by (rewrite <- Ea; field; lra). replace (G*Y-t^2) with (PP*Y-w^2) by (rewrite EG; unfold t; ring). rewrite EY. unfold PP,w. replace (m1*(s*b)^2/(m1+m2)*(m3*(s*a)^2/(m2+m3))-(s*a*(s*b)*c)^2) with ((s*a*(s*b))^2*(m1*m3/((m1+m2)*(m2+m3))-c^2)) by (field; lra). apply Rmult_le_pos. apply pow2_ge_0. lra. }
 set (r := sqrt (G*Y-t^2)). assert (rr: r*r = G*Y-t^2) by now apply sqrt_sqrt. exists ((t*g1-r*g2)/G),((t*g2+r*g1)/G).
 assert (N: ((t*g1-r*g2)/G)^2+((t*g2+r*g1)/G)^2 = Y). { transitivity ((t^2+r*r)*(g1^2+g2^2)/(G*G)). field. lra. fold G. rewrite rr. field. lra. } assert (D: g1*((t*g1-r*g2)/G)+g2*((t*g2+r*g1)/G) = t). { transitivity (t*(g1^2+g2^2)/G). field. lra. fold G. field. lra. }
 set (W1 := (t*g1-r*g2)/G) in *. set (W2 := (t*g2+r*g1)/G) in *. split. exact N. split; [|split].
 - rewrite N. exact Ea.
 - replace ((g1+mu*W1)^2+(g2+mu*W2)^2) with (G+2*mu*(g1*W1+g2*W2)+mu^2*(W1^2+W2^2)) by (unfold G; ring). rewrite N,D,EG. unfold t,PP. field. lra.
 - replace (W1*(g1+mu*W1)+W2*(g2+mu*W2)) with ((g1*W1+g2*W2)+mu*(W1^2+W2^2)) by ring. rewrite N,D. unfold t,w. ring. Qed.
End Si.
Lemma tb_val n : forall m1 m2 m3 T, 0<m1 -> 0<m2 -> 0<m3 -> tb n m1 m2 m3 T*(m2*(m1+m2+m3)/((m1+m2)*(m2+m3))) = if Nat.even (S n) then m1*m2/(m1+m2)*(T 0%nat^2+T 1%nat^2) else m2*m3/(m2+m3)*(T 2%nat^2+T 3%nat^2).
Proof. induction n as [|n IH]; intros m1 m2 m3 T M1 M2 M3. cbn [tb Nat.even]. field. lra. cbn [tb]. replace (m2*(m1+m2+m3)/((m1+m2)*(m2+m3))) with (m2*(m3+m2+m1)/((m3+m2)*(m2+m1))) by (field; lra). rewrite IH by auto. cbn [swT]. replace (Nat.even (S (S n))) with (negb (Nat.even (S n))) by (rewrite (Nat.even_succ (S n)),<- Nat.negb_even; reflexivity). destruct (Nat.even (S n)); cbn [negb]; field; lra. Qed.
Theorem un_sens m1 m2 m3 TA TB N : 0<m1 -> 0<m2 -> 0<m3 -> m2*(m1+m2+m3)<m1*m3 -> kT m1 m2 m3 TA = 1 -> dist3 TA -> kT m1 m2 m3 TB = 1 -> dist3 TB -> (1<=N)%nat -> let de := an0 m1 m2 m3 in let r := an1 m1 m2 TA in let t := alt (an1 m1 m2 TB) (an2 m2 m3 TB) N in
 r<PI/2 -> Rabs (r-t)<=INR N*de -> INR N*de<=PI-r-t -> (N = 1%nat -> de<=r+t) -> forall eta, 0<eta -> exists T2 d, kT m1 m2 m3 T2 = 1 /\ (forall i, (i<4)%nat -> Rabs (T2 i-TB i)<=eta) /\ 0<d /\
 forall T', kT m1 m2 m3 T' = 1 -> (forall i, (i<4)%nat -> Rabs (T' i-T2 i)<=d) -> exists eps x, 0<eps /\ sep3 x /\ Arrive m3 m2 m1 eps (rev x) (revT (arr (TA 0%nat) (TA 1%nat) (TA 2%nat) (TA 3%nat))) /\ Arrive m1 m2 m3 eps x T'.
Proof. intros M1 M2 M3 Le KA DA KB DB HN de r t Hr H1 H2 H3 eta He. pose proof PI_RGT_0 as pi0. destruct (an0_ m1 m2 m3 M1 M2 M3 Le) as [[d1 d2] [Sd [Cd [sd cd]]]]. fold de in d1,d2,Sd,Cd,sd,cd.
 destruct (angles m1 m2 m3 M1 M2 M3 Le TA KA DA) as [[B1 E1] _]. fold r in B1,E1. destruct (angles m1 m2 m3 M1 M2 M3 Le TB KB DB) as [[C1 F1] [[C2 F2] _]].
 assert (Bt: 0<t<=PI/2) by (unfold t,alt; destruct (Nat.even N); lra). destruct (partie N de r t HN ltac:(lra) ltac:(lra) Bt H1 H2 H3) as [b [c [G1 [G2 [G3 [G4 G5]]]]]]. set (a := sin r/sin de) in *.
 assert (sr: 0<sin r) by (apply sin_gt_0; lra). assert (a0: 0<a) by now apply Rdiv_lt_0_compat. assert (b0: 0<b) by (apply (G3 1%nat); lia).
 set (s := sqrt ((m1+m2+m3)/(m1*m3))). destruct (I00 m1 m2 m3 M1 M2 M3) as [i0 i1]. assert (s0: 0<s) by now apply sqrt_lt_R0. assert (Es: s^2 = (m1+m2+m3)/(m1*m3)) by (unfold s; rewrite <- Rsqr_pow2; apply Rsqr_sqrt; lra).
 set (y1 := TA 0%nat) in *. set (y2 := TA 1%nat) in *. set (u1 := TA 2%nat) in *. set (u2 := TA 3%nat) in *. set (mu := m1/(m1+m2)).
 assert (Ea: (y1^2+y2^2)*(m2+m3) = m3*(s*a)^2). { replace ((s*a)^2) with (s^2*(sin r^2/sin de^2)) by (unfold a; field; lra). rewrite Es,E1,Sd. field. repeat split; lra. }
 assert (Sr: sin r^2<1). { pose proof (sin2_cos2 r) as q. unfold Rsqr in q. assert (0<cos r) by (apply cos_gt_0; lra). assert (0<cos r*cos r) by now apply Rmult_lt_0_compat. lra. }
 assert (KA': kin m1 m2 m3 y1 y2 u1 u2 = 1) by exact KA. set (g1 := u1-mu*y1). set (g2 := u2-mu*y2).
 assert (G0: 0<g1^2+g2^2). { assert (KG: m1*m2/(m1+m2)*(y1^2+y2^2)+m3*(m1+m2)/(m1+m2+m3)*(g1^2+g2^2) = 1). { rewrite <- KA'. replace u1 with (g1+mu*y1) by (unfold g1; ring). replace u2 with (g2+mu*y2) by (unfold g2; ring). unfold mu. rewrite (kin_g m1 m2 m3 M1 M2 M3). reflexivity. } rewrite <- E1 in KG. assert (k0: 0<m3*(m1+m2)/(m1+m2+m3)) by (apply Rdiv_lt_0_compat; [apply Rmult_lt_0_compat; lra|lra]). apply Rmult_lt_reg_l with (m3*(m1+m2)/(m1+m2+m3)); auto. lra. }
 destruct (milieu m1 m2 m3 M1 M2 M3 y1 y2 u1 u2 a b c s KA' s0 Es Ea G0 G4 ltac:(rewrite <- Cd; exact G2)) as [W1 [W2 [HW HA]]].
 destruct N as [|n]; [lia|]. destruct DA as [D1 [D2 D3]].
 apply (chemin m1 m2 m3 M1 M2 M3 n y1 y2 u1 u2 W1 W2 (s*a) (s*b) c TB); auto.
 - unfold y1,y2,u1,u2. replace ((TA 2%nat-TA 0%nat)^2+(TA 3%nat-TA 1%nat)^2) with ((TA 0%nat-TA 2%nat)^2+(TA 1%nat-TA 3%nat)^2) by ring. exact D3.
 - intros k Hk. rewrite el_ech. apply Rmult_lt_0_compat; auto. - intro. apply G1. lia.
 - rewrite el_ech,G5. replace ((s*a)^2+(s*b)^2-2*c*(s*a)*(s*b)) with (s^2*(a^2+b^2-2*c*a*b)) by ring. rewrite G4. apply Rmult_eq_reg_r with (sin de^2). 2: { assert (0<sin de^2) by now apply pow_lt. lra. } transitivity (s^2*sin t^2). field. lra. transitivity (s^2*(tb n m1 m2 m3 TB*sin de^2)). 2: ring. f_equal. rewrite Sd,tb_val by auto. unfold t,alt. destruct (Nat.even (S n)); auto. Qed.
