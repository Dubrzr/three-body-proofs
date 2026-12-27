(* Le theoreme exact, ecrit avec des vecteurs quelconques du plan : U1 et U3 sont les vitesses des corps 1 et 3 entre les deux rencontres,
   y la vitesse de 1 par rapport a 2 a l'arrivee, z celle de 3 par rapport a 2 au depart. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep Passage26 Milieu Cote2 Fam26 Exact Echelle. Open Scope R_scope.
Lemma sep X1 X2 Y1 Y2 : X1*Y2-X2*Y1<>0 -> exists d, 0<d /\ forall s, 0<=s -> d*(2+s)<=nr (2*X1+Y1*s) (2*X2+Y2*s).
Proof. intro H. assert (C0: 0<Rabs (X1*Y2-X2*Y1)) by now apply Rabs_pos_lt. set (C := Rabs (X1*Y2-X2*Y1)) in *. pose proof (nr0 X1 X2) as n1. pose proof (nr0 Y1 Y2) as n2. pose proof (nr_cr X1 X2 Y1 Y2) as Q. fold C in Q.
 assert (N0: 0<nr X1 X2+nr Y1 Y2). { destruct (Rle_or_lt (nr X1 X2+nr Y1 Y2) 0); auto. exfalso. assert (nr X1 X2 = 0) by lra. rewrite H1 in Q. lra. }
 exists (C/(nr X1 X2+nr Y1 Y2)). split. now apply Rdiv_lt_0_compat. intros s Hs. set (V1 := 2*X1+Y1*s). set (V2 := 2*X2+Y2*s). pose proof (nr_cr V1 V2 Y1 Y2) as Q1. pose proof (nr_cr V1 V2 X1 X2) as Q2.
 replace (V1*Y2-V2*Y1) with (2*(X1*Y2-X2*Y1)) in Q1 by (unfold V1,V2; ring). replace (V1*X2-V2*X1) with (-s*(X1*Y2-X2*Y1)) in Q2 by (unfold V1,V2; ring). rewrite Rabs_mult,(Rabs_right 2) in Q1 by lra. rewrite Rabs_mult,Rabs_Ropp,(Rabs_right s) in Q2 by lra. fold C in Q1,Q2.
 apply Rmult_le_reg_r with (nr X1 X2+nr Y1 Y2); auto. replace (C/(nr X1 X2+nr Y1 Y2)*(2+s)*(nr X1 X2+nr Y1 Y2)) with (2*C+s*C) by (field; lra). lra. Qed.
Section Geo.
Variables m2 m3 P1 P2 W1 W2 l : R.
Notation Zz1 := (Z1 (m2+m3) P1 P2 l). Notation Zz2 := (Z2 (m2+m3) P1 P2 l). Notation nn := (m3/(m2+m3)).
Hypotheses (C1 : W1*P2-W2*P1<>0) (C2 : W1*(W2-nn*P2+nn*Zz2)-W2*(W1-nn*P1+nn*Zz1)<>0) (C3 : W1*(W2-nn*P2+nn*Zz2-Zz2)-W2*(W1-nn*P1+nn*Zz1-Zz1)<>0).
Theorem geo_ : exists D1, 0<D1 /\ forall D0, 0<D0<=D1 -> forall t, 0<=t -> 8*D0*(1+t)<=nr (al1 m2 m3 P1 P2 W1 l t) (al2 m2 m3 P1 P2 W2 l t) /\ 8*D0*(1+t)<=nr (al1 m2 m3 P1 P2 W1 l t-bl1 m2 m3 P1 P2 l t) (al2 m2 m3 P1 P2 W2 l t-bl2 m2 m3 P1 P2 l t).
Proof. destruct (sep _ _ _ _ C2) as [d2 [p2 H2]]. destruct (sep _ _ _ _ C3) as [d3 [p3 H3]]. pose proof (nr_cr W1 W2 P1 P2) as Q. assert (C0: 0<Rabs (W1*P2-W2*P1)) by now apply Rabs_pos_lt. pose proof (nr0 W1 W2). pose proof (nr0 P1 P2).
 assert (NW: 0<nr W1 W2) by (destruct (Rle_or_lt (nr W1 W2) 0); auto; assert (nr W1 W2 = 0) by lra; rewrite H4 in Q; lra). assert (NP: 0<nr P1 P2) by (destruct (Rle_or_lt (nr P1 P2) 0); auto; assert (nr P1 P2 = 0) by lra; rewrite H4 in Q; lra).
 set (d1 := Rabs (W1*P2-W2*P1)/nr P1 P2). assert (p1: 0<d1) by now apply Rdiv_lt_0_compat.
 exists (Rmin (Rmin (nr W1 W2) d1) (Rmin d2 d3)/8). pose proof (Rmin_l (Rmin (nr W1 W2) d1) (Rmin d2 d3)). pose proof (Rmin_r (Rmin (nr W1 W2) d1) (Rmin d2 d3)). pose proof (Rmin_l (nr W1 W2) d1). pose proof (Rmin_r (nr W1 W2) d1). pose proof (Rmin_l d2 d3). pose proof (Rmin_r d2 d3).
 split. apply Rdiv_lt_0_compat; [|lra]. repeat apply Rmin_glb_lt; auto. intros D0 [HD HD'] t Ht. assert (B: 8*D0<=nr W1 W2 /\ 8*D0<=d1 /\ 8*D0<=d2 /\ 8*D0<=d3) by lra. destruct B as [B1 [B2 [B3 B4]]].
 assert (Sc: forall d d', d<=d' -> d*(1+t)<=d'*(1+t)) by (intros; apply Rmult_le_compat_r; lra). unfold al1,al2,bl1,bl2,nu,Passage26.Mb. destruct (Rle_dec t 1) as [L|G].
 - replace (W1+nn*P1+(W1-nn*P1)*t+nn*-(P1*(1-t))) with (W1*(1+t)) by ring. replace (W2+nn*P2+(W2-nn*P2)*t+nn*-(P2*(1-t))) with (W2*(1+t)) by ring. split.
   + eapply Rle_trans. apply (Sc _ _ B1). right. unfold nr. replace ((W1*(1+t))^2+(W2*(1+t))^2) with ((1+t)^2*(W1^2+W2^2)) by ring. rewrite sqrt_mult by nra. rewrite sqrt_pow2 by lra. ring.
   + eapply Rle_trans. apply (Sc _ _ B2). pose proof (nr_cr (W1*(1+t)--(P1*(1-t))) (W2*(1+t)--(P2*(1-t))) P1 P2) as Q1. replace ((W1*(1+t)--(P1*(1-t)))*P2-(W2*(1+t)--(P2*(1-t)))*P1) with ((W1*P2-W2*P1)*(1+t)) in Q1 by ring. rewrite Rabs_mult,(Rabs_right (1+t)) in Q1 by lra. unfold d1. apply Rmult_le_reg_r with (nr P1 P2); auto. replace (Rabs (W1*P2-W2*P1)/nr P1 P2*(1+t)*nr P1 P2) with (Rabs (W1*P2-W2*P1)*(1+t)) by (field; lra). exact Q1.
 - specialize (H2 (t-1) ltac:(lra)). specialize (H3 (t-1) ltac:(lra)). replace (2+(t-1)) with (1+t) in * by ring. split.
   + eapply Rle_trans. apply (Sc _ _ B3). eapply Rle_trans. apply H2. right. f_equal; ring.
   + eapply Rle_trans. apply (Sc _ _ B4). eapply Rle_trans. apply H3. right. f_equal; ring. Qed.
End Geo.
(* toute direction de sortie, sauf tout droit et demi-tour, est obtenue avec un moment cinetique non nul *)
Lemma angle Mb P1 P2 z1 z2 : 0<Mb -> z1^2+z2^2 = P1^2+P2^2 -> P1*z2-P2*z1<>0 -> exists l, l<>0 /\ Z1 Mb P1 P2 l = z1 /\ Z2 Mb P1 P2 l = z2.
Proof. intros HM Hn Hc. assert (N0: 0<P1^2+P2^2). { destruct (Rle_or_lt (P1^2+P2^2) 0); auto. exfalso. assert (P1 = 0) by nra. assert (P2 = 0) by nra. subst. apply Hc. ring. } set (N := P1^2+P2^2) in *.
 set (C := P1*z1+P2*z2). set (S := P1*z2-P2*z1) in *. assert (CS: C^2+S^2 = N^2) by (transitivity (N*(z1^2+z2^2)); [unfold C,S,N; ring|rewrite Hn; unfold N; ring]).
 assert (p0: 0<p P1 P2) by now apply nr_p. assert (S2: 0<S^2) by nra. assert (NC: 0<N+C) by nra. set (tau := (N+C)/S). assert (t0: tau<>0) by (unfold tau; intro E; assert (E1: N+C = (N+C)/S*S) by (field; auto); rewrite E in E1; lra).
 exists (tau*Mb/p P1 P2). split. { intro E. apply t0. assert (E1: tau = tau*Mb/p P1 P2*(p P1 P2/Mb)) by (field; lra). rewrite E in E1. lra. }
 assert (E1: tau*Mb/p P1 P2*p P1 P2/Mb = tau) by (field; lra). destruct (Zz Mb P1 P2 (tau*Mb/p P1 P2) HM) as [-> ->]. rewrite E1.
 assert (Q: 1+tau^2 = 2*N*(N+C)/S^2). { unfold tau. replace (1+((N+C)/S)^2) with ((S^2+(N+C)^2)/S^2) by (field; auto). f_equal. replace (S^2) with (N^2-C^2) by lra. ring. } assert (Q0: 0<2*N*(N+C)) by (apply Rmult_lt_0_compat; lra).
 assert (c1: z1c tau = C/N). { unfold z1c. rewrite Q. replace (tau^2-1) with ((1+tau^2)-2) by ring. rewrite Q. replace (S^2) with (N^2-C^2) by lra. assert (N^2-C^2<>0) by lra. field. repeat split; lra. }
 assert (c2: z2c tau = S/N). { unfold z2c. rewrite Q. unfold tau. field. repeat split; auto; lra. }
 rewrite c1,c2. split; apply Rmult_eq_reg_r with N; try lra; [replace ((C/N*P1-S/N*P2)*N) with (C*P1-S*P2) by (field; lra)|replace ((C/N*P2+S/N*P1)*N) with (C*P2+S*P1) by (field; lra)]; unfold C,S,N; ring. Qed.
Section Ca.
Variables m1 m2 m3 p1 p2 q1 q2 y1 y2 z1 z2 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation MM := (m1+m2+m3).
Definition mP a b := b+(m1*a+m3*b)/m2. Definition mW a b := a+(m1*a+m3*b)/m2.
Notation P1 := (mP p1 q1). Notation P2 := (mP p2 q2). Notation W1 := (mW p1 q1). Notation W2 := (mW p2 q2).
Definition wB p z := MM/(m2+m3)*p+m3/(m2+m3)*z. Definition uA q y := MM/(m1+m2)*q+m1/(m1+m2)*y.
Hypotheses (Hd : p1*q1+p2*q2 = dd m1 m2 m3 (q1^2+q2^2) (p1^2+p2^2)) (Hc : p1*q2-p2*q1<>0).
Hypotheses (Hy : y1^2+y2^2 = W1^2+W2^2) (Cy : W1*y2-W2*y1<>0) (Hz : z1^2+z2^2 = P1^2+P2^2) (Cz : P1*z2-P2*z1<>0).
Hypotheses (F1 : W1*wB p2 z2-W2*wB p1 z1<>0) (F2 : W1*(wB p2 z2-z2)-W2*(wB p1 z1-z1)<>0) (G1 : P1*uA q2 y2-P2*uA q1 y1<>0) (G2 : P1*(uA q2 y2-y2)-P2*(uA q1 y1-y1)<>0).
Theorem carrefour g E : 0<g -> 0<E -> exists c s a1 a2 b1 b2 w1 w2 u1 u2, c^2+s^2 = 1 /\ Glob m1 m2 m3 g E a1 a2 b1 b2 w1 w2 u1 u2 /\
 (Tend a1 w1 (-1) (sqrt E*y1) /\ Tend a2 w2 (-1) (sqrt E*y2) /\ Tend b1 u1 (-1) (sqrt E*uA q1 y1) /\ Tend b2 u2 (-1) (sqrt E*uA q2 y2)) /\
 (Tend a1 w1 1 (sqrt E*(c*wB p1 z1-s*wB p2 z2)) /\ Tend a2 w2 1 (sqrt E*(s*wB p1 z1+c*wB p2 z2)) /\ Tend b1 u1 1 (sqrt E*(c*z1-s*z2)) /\ Tend b2 u2 1 (sqrt E*(s*z1+c*z2))).
Proof. intros Hg HE. set (X := q1^2+q2^2) in *. set (Y := p1^2+p2^2) in *. set (cr := p1*q2-p2*q1) in *. assert (Cr2: 0<cr^2) by nra.
 assert (Y0: 0<Y). { unfold Y. destruct (Rle_or_lt (p1^2+p2^2) 0); auto. exfalso. assert (p1 = 0) by nra. assert (p2 = 0) by nra. apply Hc. unfold cr. rewrite H0,H1. ring. } assert (X0: 0<X). { unfold X. destruct (Rle_or_lt (q1^2+q2^2) 0); auto. exfalso. assert (q1 = 0) by nra. assert (q2 = 0) by nra. apply Hc. unfold cr. rewrite H0,H1. ring. }
 assert (Dc: X*Y-dd m1 m2 m3 X Y^2 = cr^2) by (rewrite <- Hd; unfold X,Y,cr; ring). assert (Hb: bon m1 m2 m3 X Y) by (split; [auto|split; [auto|rewrite Dc; auto]]).
 set (sg := if Rle_dec 0 cr then 1 else -1). assert (Hsg: sg=1\/sg=-1) by (unfold sg; destruct (Rle_dec 0 cr); auto). assert (Sg: sg*sqrt (cr^2) = cr). { unfold sg. rewrite <- (Rsqr_pow2 cr),sqrt_Rsqr_abs. destruct (Rle_dec 0 cr); [rewrite Rabs_right|rewrite Rabs_left]; lra. }
 set (sY := sqrt Y). assert (sY0: 0<sY) by now apply sqrt_lt_R0. assert (sYY: sY*sY = Y) by (apply sqrt_sqrt; lra). set (k0 := p1/sY). set (s0 := p2/sY).
 assert (K0: k0^2+s0^2 = 1) by (unfold k0,s0; replace ((p1/sY)^2+(p2/sY)^2) with (Y/(sY*sY)) by (unfold Y; field; lra); rewrite sYY; field; lra).
 assert (Er1: r1 m1 m2 m3 X Y = k0*q1+s0*q2) by (unfold r1; rewrite <- Hd; fold sY; unfold k0,s0; field; lra). assert (Er2: r2 m1 m2 m3 sg X Y = k0*q2-s0*q1) by (unfold r2; rewrite Dc,Sg; fold sY; unfold cr,k0,s0; field; lra).
 assert (Ep: sY = k0*p1+s0*p2) by (unfold k0,s0; replace (p1/sY*p1+p2/sY*p2) with (Y/sY) by (unfold Y; field; lra); rewrite <- sYY; field; lra). assert (Ep': 0 = k0*p2-s0*p1) by (unfold k0,s0; field; lra).
 assert (EP1: Px m1 m2 m3 X Y = k0*P1+s0*P2) by (unfold Px,vx; rewrite Er1; fold sY; rewrite Ep; unfold mP; field; lra). assert (EP2: Py m1 m2 m3 sg X Y = k0*P2-s0*P1) by (unfold Py,vy; rewrite Er2; replace (-(m3*(k0*q2-s0*q1))/m2) with (-(m1*0+m3*(k0*q2-s0*q1))/m2) by (field; lra); rewrite Ep'; unfold mP; field; lra).
 assert (EW1: Wx m1 m2 m3 X Y = k0*W1+s0*W2) by (unfold Wx,vx; rewrite Er1; fold sY; rewrite Ep; unfold mW; field; lra). assert (EW2: Wy m1 m2 m3 sg X Y = k0*W2-s0*W1) by (unfold Wy,vy; rewrite Er2; replace (- (-(m3*(k0*q2-s0*q1))/m2)) with (0- (-(m1*0+m3*(k0*q2-s0*q1))/m2)) by (field; lra); rewrite Ep'; unfold mW; field; lra).
 (* les vecteurs vus dans le repere ou U1 est horizontal *)
 assert (Rn: forall a b, (k0*a+s0*b)^2+(k0*b-s0*a)^2 = a^2+b^2) by (intros; replace ((k0*a+s0*b)^2+(k0*b-s0*a)^2) with ((k0^2+s0^2)*(a^2+b^2)) by ring; rewrite K0; ring).
 assert (Rc: forall a b a' b', (k0*a+s0*b)*(k0*b'-s0*a')-(k0*b-s0*a)*(k0*a'+s0*b') = a*b'-b*a') by (intros; replace ((k0*a+s0*b)*(k0*b'-s0*a')-(k0*b-s0*a)*(k0*a'+s0*b')) with ((k0^2+s0^2)*(a*b'-b*a')) by ring; rewrite K0; ring).
 destruct (angle (m2+m3) (Px m1 m2 m3 X Y) (Py m1 m2 m3 sg X Y) (k0*z1+s0*z2) (k0*z2-s0*z1)) as [l2 [L2 [A1 A2]]]. lra. now rewrite EP1,EP2,!Rn. now rewrite EP1,EP2,Rc.
 destruct (angle (m2+m1) (-Wx m1 m2 m3 X Y) (-Wy m1 m2 m3 sg X Y) (-(k0*y1+s0*y2)) (-(k0*y2-s0*y1))) as [l1 [L1 [B1 B2]]]. lra. { rewrite EW1,EW2. rewrite <- !Rsqr_pow2,<- !Rsqr_neg,!Rsqr_pow2. now rewrite !Rn. } { rewrite EW1,EW2. match goal with |- ?x<>0 => replace x with ((k0*W1+s0*W2)*(k0*y2-s0*y1)-(k0*W2-s0*W1)*(k0*y1+s0*y2)) by ring end. now rewrite Rc. }
 assert (S23: 0<m2+m3) by lra. assert (S12: 0<m1+m2) by lra. assert (S21: 0<m2+m1) by lra.
 assert (Vf: forall a b, mW a b-m3/(m2+m3)*mP a b = MM/(m2+m3)*a) by (intros; unfold mW,mP; field; lra). assert (Vp: forall a b, mP a b-m1/(m2+m1)*mW a b = MM/(m2+m1)*b) by (intros; unfold mW,mP; field; lra).
 destruct (geo_ m2 m3 (Px m1 m2 m3 X Y) (Py m1 m2 m3 sg X Y) (Wx m1 m2 m3 X Y) (Wy m1 m2 m3 sg X Y) l2) as [D1 [D10 Ge1]].
 { rewrite EP1,EP2,EW1,EW2,Rc. intro E1. apply Hc. unfold cr. assert (E2: W1*P2-W2*P1 = MM/m2*(p1*q2-p2*q1)) by (unfold mW,mP; field; lra). rewrite E2 in E1. apply Rmult_integral in E1. destruct E1 as [E1|E1]; auto. exfalso. assert (0<MM/m2) by (apply Rdiv_lt_0_compat; lra). lra. }
 { rewrite A1,A2,EP1,EP2,EW1,EW2. match goal with |- ?x<>0 => replace x with ((k0*W1+s0*W2)*(k0*(W2-m3/(m2+m3)*P2+m3/(m2+m3)*z2)-s0*(W1-m3/(m2+m3)*P1+m3/(m2+m3)*z1))-(k0*W2-s0*W1)*(k0*(W1-m3/(m2+m3)*P1+m3/(m2+m3)*z1)+s0*(W2-m3/(m2+m3)*P2+m3/(m2+m3)*z2))) by ring end. rewrite Rc,!Vf. exact F1. }
 { rewrite A1,A2,EP1,EP2,EW1,EW2. match goal with |- ?x<>0 => replace x with ((k0*W1+s0*W2)*(k0*(W2-m3/(m2+m3)*P2+m3/(m2+m3)*z2-z2)-s0*(W1-m3/(m2+m3)*P1+m3/(m2+m3)*z1-z1))-(k0*W2-s0*W1)*(k0*(W1-m3/(m2+m3)*P1+m3/(m2+m3)*z1-z1)+s0*(W2-m3/(m2+m3)*P2+m3/(m2+m3)*z2-z2))) by ring end. rewrite Rc,!Vf. exact F2. }
 destruct (geo_ m2 m1 (-Wx m1 m2 m3 X Y) (-Wy m1 m2 m3 sg X Y) (-Px m1 m2 m3 X Y) (-Py m1 m2 m3 sg X Y) l1) as [D2 [D20 Ge2]].
 { rewrite EP1,EP2,EW1,EW2. match goal with |- ?x<>0 => replace x with ((k0*P1+s0*P2)*(k0*W2-s0*W1)-(k0*P2-s0*P1)*(k0*W1+s0*W2)) by ring end. rewrite Rc. intro E1. apply Hc. unfold cr. assert (E2: P1*W2-P2*W1 = -(MM/m2)*(p1*q2-p2*q1)) by (unfold mW,mP; field; lra). rewrite E2 in E1. apply Rmult_integral in E1. destruct E1 as [E1|E1]; auto. exfalso. assert (0<MM/m2) by (apply Rdiv_lt_0_compat; lra). lra. }
 { rewrite B1,B2,EP1,EP2,EW1,EW2. match goal with |- ?x<>0 => replace x with ((k0*P1+s0*P2)*(k0*(P2-m1/(m2+m1)*W2+m1/(m2+m1)*y2)-s0*(P1-m1/(m2+m1)*W1+m1/(m2+m1)*y1))-(k0*P2-s0*P1)*(k0*(P1-m1/(m2+m1)*W1+m1/(m2+m1)*y1)+s0*(P2-m1/(m2+m1)*W2+m1/(m2+m1)*y2))) by ring end. rewrite Rc,!Vp. unfold uA in G1. rewrite (Rplus_comm m2 m1). exact G1. }
 { rewrite B1,B2,EP1,EP2,EW1,EW2. match goal with |- ?x<>0 => replace x with ((k0*P1+s0*P2)*(k0*(P2-m1/(m2+m1)*W2+m1/(m2+m1)*y2-y2)-s0*(P1-m1/(m2+m1)*W1+m1/(m2+m1)*y1-y1))-(k0*P2-s0*P1)*(k0*(P1-m1/(m2+m1)*W1+m1/(m2+m1)*y1-y1)+s0*(P2-m1/(m2+m1)*W2+m1/(m2+m1)*y2-y2))) by ring end. rewrite Rc,!Vp. unfold uA in G2. rewrite (Rplus_comm m2 m1). exact G2. }
 set (D0 := Rmin D1 D2). assert (D00: 0<D0) by now apply Rmin_glb_lt. pose proof (Rmin_l D1 D2). pose proof (Rmin_r D1 D2). fold D0 in H,H0.
 destruct (exact_rel m1 m2 m3 sg X Y l1 l2 D0 M1 M2 M3 Hsg Hb L1 L2 D00 (Ge1 D0 (conj D00 H)) (Ge2 D0 (conj D00 H0))) as [eps [E0 [c [s [c' [s' [a1 [a2 [b1 [b2 [w1 [w2 [u1 [u2 [[ep0 [E00 [Cs Cs']]] [Gl [[T1 [T2 [T3 T4]]] [T5 [T6 [T7 T8]]]]]]]]]]]]]]]]]]]].
 assert (Ku: (k0*c'+s0*s')^2+(s0*c'-k0*s')^2 = 1) by (replace ((k0*c'+s0*s')^2+(s0*c'-k0*s')^2) with ((k0^2+s0^2)*(c'^2+s'^2)) by ring; rewrite K0,Cs'; ring).
 destruct (glob_norm m1 m2 m3 eps E0 _ _ _ _ _ _ _ _ g E (k0*c'+s0*s') (s0*c'-k0*s') M1 M2 M3 ep0 E00 Hg HE Ku Gl) as [aa1 [aa2 [bb1 [bb2 [ww1 [ww2 [uu1 [uu2 [Gn Tn]]]]]]]]].
 destruct (Tn _ _ _ _ _ (or_introl eq_refl) T1 T2 T3 T4) as [N1 [N2 [N3 N4]]]. destruct (Tn _ _ _ _ _ (or_intror eq_refl) T5 T6 T7 T8) as [N5 [N6 [N7 N8]]].
 exists (c'*c+s'*s),(c'*s-s'*c),aa1,aa2,bb1,bb2,ww1,ww2,uu1,uu2. split. replace ((c'*c+s'*s)^2+(c'*s-s'*c)^2) with ((c'^2+s'^2)*(c^2+s^2)) by ring. rewrite Cs,Cs'. ring. split. exact Gn.
 assert (Ti: forall g g' s l l', l = l' -> Tend g g' s l -> Tend g g' s l') by (intros g1' g2' s1 l l' ->; auto).
 (* revenir du repere tourne *)
 assert (Vb: forall a b, k0*(k0*a+s0*b)-s0*(k0*b-s0*a) = a /\ s0*(k0*a+s0*b)+k0*(k0*b-s0*a) = b) by (intros a b; split; [transitivity ((k0^2+s0^2)*a)|transitivity ((k0^2+s0^2)*b)]; try ring; rewrite K0; ring).
 assert (Ps: forall v1 v2 a b, v1 = k0*a+s0*b -> v2 = k0*b-s0*a -> (k0*c'+s0*s')*(c'*v1-s'*v2)-(s0*c'-k0*s')*(s'*v1+c'*v2) = a /\ (s0*c'-k0*s')*(c'*v1-s'*v2)+(k0*c'+s0*s')*(s'*v1+c'*v2) = b).
 { intros v1 v2 a b E1 E2. destruct (Vb a b) as [Va Vb']. split; [transitivity ((c'^2+s'^2)*(k0*v1-s0*v2))|transitivity ((c'^2+s'^2)*(s0*v1+k0*v2))]; try ring; rewrite Cs',Rmult_1_l,E1,E2; assumption. }
 assert (Fu: forall v1 v2 a b, v1 = k0*a+s0*b -> v2 = k0*b-s0*a -> (k0*c'+s0*s')*(c*v1-s*v2)-(s0*c'-k0*s')*(s*v1+c*v2) = (c'*c+s'*s)*a-(c'*s-s'*c)*b /\ (s0*c'-k0*s')*(c*v1-s*v2)+(k0*c'+s0*s')*(s*v1+c*v2) = (c'*s-s'*c)*a+(c'*c+s'*s)*b).
 { intros v1 v2 a b E1 E2. destruct (Vb a b) as [Va Vb']. split.
   - transitivity ((c'*c+s'*s)*(k0*v1-s0*v2)-(c'*s-s'*c)*(s0*v1+k0*v2)). ring. rewrite E1,E2,Va,Vb'. reflexivity.
   - transitivity ((c'*s-s'*c)*(k0*v1-s0*v2)+(c'*c+s'*s)*(s0*v1+k0*v2)). ring. rewrite E1,E2,Va,Vb'. reflexivity. }
 assert (HwB1: wB1 m1 m2 m3 sg X Y l2 = k0*wB p1 z1+s0*wB p2 z2) by (unfold wB1; rewrite A1; fold sY; rewrite Ep; unfold wB; ring).
 assert (HwB2: wB2 m1 m2 m3 sg X Y l2 = k0*wB p2 z2-s0*wB p1 z1) by (unfold wB2; rewrite A2; transitivity (MM/(m2+m3)*0+m3/(m2+m3)*(k0*z2-s0*z1)); [ring|rewrite Ep'; unfold wB; ring]).
 assert (HwA1: wA1 m1 m2 m3 sg X Y l1 = k0*y1+s0*y2) by (unfold wA1; rewrite B1; ring). assert (HwA2: wA2 m1 m2 m3 sg X Y l1 = k0*y2-s0*y1) by (unfold wA2; rewrite B2; ring).
 assert (HuA1: uA1 m1 m2 m3 sg X Y l1 = k0*uA q1 y1+s0*uA q2 y2) by (unfold uA1; rewrite B1,Er1; unfold uA; rewrite (Rplus_comm m2 m1); ring). assert (HuA2: uA2 m1 m2 m3 sg X Y l1 = k0*uA q2 y2-s0*uA q1 y1) by (unfold uA2; rewrite B2,Er2; unfold uA; rewrite (Rplus_comm m2 m1); ring).
 split; (split; [|split; [|split]]); (eapply Ti; [|eassumption]); f_equal.
 - exact (proj1 (Ps _ _ _ _ HwA1 HwA2)). - exact (proj2 (Ps _ _ _ _ HwA1 HwA2)). - exact (proj1 (Ps _ _ _ _ HuA1 HuA2)). - exact (proj2 (Ps _ _ _ _ HuA1 HuA2)).
 - exact (proj1 (Fu _ _ _ _ HwB1 HwB2)). - exact (proj2 (Fu _ _ _ _ HwB1 HwB2)). - exact (proj1 (Fu _ _ _ _ A1 A2)). - exact (proj2 (Fu _ _ _ _ A1 A2)). Qed.
End Ca.
