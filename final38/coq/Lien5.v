(* Tout mouvement de Newton lache de l'arret est suivi par la solution regularisee partie du meme triangle. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Bloc1 Bloc4 Bloc5 Bloc7 Lien1 Lien2 Lien3 Lien4 Trois. Require Ham. Import ListNotations. Open Scope R_scope.
Lemma angle x y r : 0<r -> x*x+y*y = r*r -> exists p, cos p*r = x /\ sin p*r = y.
Proof. intros Hr E. assert (Bx: -1<=x/r<=1). { split; apply Rmult_le_reg_r with r; auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l; nra. }
 set (p := acos (x/r)). assert (Cp: cos p = x/r) by (apply cos_acos; exact Bx). assert (S0: 0<=sin p). { apply sin_ge_0; apply acos_bound. } pose proof (sin2_cos2 p) as Q. unfold Rsqr in Q. rewrite Cp in Q.
 assert (Q2: (sin p*r)*(sin p*r) = y*y). { replace ((sin p*r)*(sin p*r)) with ((sin p*sin p)*(r*r)) by ring. replace (sin p*sin p) with (1-x/r*(x/r)) by lra. replace ((1-x/r*(x/r))*(r*r)) with (r*r-x*x) by (field; lra). lra. }
 destruct (Rle_dec 0 y) as [Hy|Hy].
 - exists p. split. rewrite Cp. field. lra. assert (0<=sin p*r) by nra. nra.
 - exists (-p). rewrite cos_neg,sin_neg. split. rewrite Cp. field. lra. assert (0<=sin p*r) by nra. nra. Qed.
Section L.
Variables (m:mouvement)(A B:R). Hypotheses (N:newton m A B)(A0:A<0)(B0:0<B)(Ar:arret m 0)(NA:~aligne m 0).
Notation q1 := (ecart m 2 3 0). Notation q2 := (ecart m 1 3 0). Notation q3 := (ecart m 1 2 0).
Lemma J : A<0<B. Proof. lra. Qed.
Lemma qp : 0<q1 /\ 0<q2 /\ 0<q3. Proof. repeat split; apply (ecp m A B N 0 _ _ J); auto using c1,c2,c3. Qed.
Lemma tri a b c d : a*d-b*c<>0 -> forall r s t, 0<r -> 0<s -> 0<t -> r*r = a*a+b*b -> s*s = c*c+d*d -> t*t = (a+c)*(a+c)+(b+d)*(b+d) -> t<r+s /\ r<s+t /\ s<r+t.
Proof. intros H r s t Hr Hs Ht Er Es Et. assert (P: 0<(a*d-b*c)*(a*d-b*c)) by (destruct (Rdichotomy _ _ H); nra). set (p := a*c+b*d). assert (Q: p*p<(r*s)*(r*s)). { replace ((r*s)*(r*s)) with ((r*r)*(s*s)) by ring. rewrite Er,Es. unfold p. nra. } assert (Rs: 0<r*s) by nra. assert (Q1: p<r*s) by nra. assert (Q2: -(r*s)<p) by nra. assert (Et': t*t = r*r+s*s+2*p) by (unfold p; nra). clearbody p. repeat split; nra. Qed.
Lemma tri0 : q1<q2+q3 /\ q2<q1+q3 /\ q3<q1+q2.
Proof. destruct qp as [P1 [P2 P3]]. unfold aligne in NA. destruct (tri (X m 2 0-X m 1 0) (Y m 2 0-Y m 1 0) (X m 3 0-X m 2 0) (Y m 3 0-Y m 2 0)) with (r := q3) (s := q1) (t := q2) as [T1 [T2 T3]]; auto. intro Q. apply NA. lra. all: try (rewrite ec2; ring). lra. Qed.
Definition al1 := sqrt ((q2+q3-q1)/2). Definition al2 := sqrt ((q1+q3-q2)/2). Definition al3 := sqrt ((q1+q2-q3)/2).
Lemma al_ : 0<al1 /\ 0<al2 /\ 0<al3 /\ al1*al1 = (q2+q3-q1)/2 /\ al2*al2 = (q1+q3-q2)/2 /\ al3*al3 = (q1+q2-q3)/2.
Proof. destruct tri0 as [T1 [T2 T3]]. repeat split; try (apply sqrt_lt_R0; lra); apply sqrt_sqrt; lra. Qed.
Definition y0 : vec := fun i => match i with 0 => al1 | 2 => al2 | 4 => al3 | 6 => 1%R | 7 => 1%R | 8 => (/q1+/q2+/q3)%R | _ => 0%R end%nat.
Lemma R0 : R1 y0 = q1 /\ R2 y0 = q2 /\ R3 y0 = q3. Proof. destruct al_ as [_ [_ [_ [a1 [a2 a3]]]]]. unfold R1,R2,R3,y0. repeat split; lra. Qed.
Lemma K_y0 : Kx y0 = 0.
Proof. destruct R0 as [e1 [e2 e3]]. destruct qp as [P1 [P2 P3]]. unfold Kx. replace (Ham.Kh (y0 0%nat) (y0 1%nat) (y0 2%nat) (y0 3%nat) (y0 4%nat) (y0 5%nat) (y0 8%nat)) with (-8*(R1 y0*R2 y0+R2 y0*R3 y0+R3 y0*R1 y0)+8*(/q1+/q2+/q3)*R1 y0*R2 y0*R3 y0). rewrite e1,e2,e3. field. lra. unfold R1,R2,R3,y0. Ham.hd. ring. Qed.
Section F.
Variables (f:R->vec)(Af Bf:R). Hypothesis D : depuis y0 f Af Bf.
Lemma Jf : Af<0<Bf. Proof. destruct D as [a [b _]]. lra. Qed.
Lemma Sol : solB f Af Bf. Proof. apply D. Qed.
Lemma f0 : eq9 (f 0) y0. Proof. apply D. Qed.
Lemma F6 t : Af<t<Bf -> f t 6%nat = 1. Proof. intro Ht. rewrite (par_cst f Af Bf Sol t 0 6%nat) by (auto using Jf||lia). now rewrite f0 by lia. Qed.
Lemma F7 t : Af<t<Bf -> f t 7%nat = 1. Proof. intro Ht. rewrite (par_cst f Af Bf Sol t 0 7%nat) by (auto using Jf||lia). now rewrite f0 by lia. Qed.
Lemma FK t : Af<t<Bf -> Kx (f t) = 0. Proof. intro Ht. rewrite (K_cst f Af Bf Sol 0 Jf (F6 0 Jf) (F7 0 Jf) t Ht). rewrite (Kx_ext _ _ f0). exact K_y0. Qed.
(* depart : la phase et l'orientation *)
Lemma depart_ : exists ep ps0, ep*ep = 1 /\ forall i, (i<11)%nat -> Zh f ep ps0 0 i = Yn m 0 i.
Proof. destruct qp as [P1 [P2 P3]]. destruct R0 as [e1 [e2 e3]]. destruct al_ as [l1 [l2 [l3 [a1 [a2 a3]]]]]. pose proof c1 as C1. pose proof c2 as C2. pose proof c3 as C3.
 assert (E: forall i, (i<9)%nat -> f 0 i = y0 i) by exact f0. assert (Rf: R1 (f 0) = q1 /\ R2 (f 0) = q2 /\ R3 (f 0) = q3). { rewrite <- e1,<- e2,<- e3. unfold R1,R2,R3. rewrite !E by lia. auto. } destruct Rf as [f1 [f2 f3]].
 set (x1 := X m 3 0-X m 2 0). set (x2 := Y m 3 0-Y m 2 0). set (z1 := X m 1 0-X m 3 0). set (z2 := Y m 1 0-Y m 3 0).
 assert (Q1: x1*x1+x2*x2 = q1*q1) by (rewrite ec2; unfold x1,x2; ring). assert (Q2: z1*z1+z2*z2 = q2*q2) by (rewrite ec2; unfold z1,z2; ring). assert (Q3: (x1+z1)*(x1+z1)+(x2+z2)*(x2+z2) = q3*q3) by (rewrite ec2; unfold x1,x2,z1,z2; ring).
 destruct (angle x1 x2 q1 P1 Q1) as [ps0 [Hc Hs]]. set (S0 := sqrt (Ss (f 0))). assert (Sp: 0<Ss (f 0)) by (apply Ss_pos; lra). assert (S2: S0*S0 = Ss (f 0)) by (apply sqrt_sqrt; lra). assert (S0p: 0<S0) by (now apply sqrt_lt_R0).
 set (cr := x1*z2-x2*z1). set (dt := x1*z1+x2*z2). assert (Ed: 2*dt = q3*q3-q1*q1-q2*q2) by (unfold dt; lra). assert (Ec: cr*cr+dt*dt = (q1*q1)*(q2*q2)) by (rewrite <- Q1,<- Q2; unfold cr,dt; ring).
 assert (XQ: Xq2 (f 0)*q1 = dt). { rewrite <- f1. replace (Xq2 (f 0)*R1 (f 0)) with (f 0 0%nat*f 0 0%nat*f 0 2%nat*f 0 2%nat-Ss (f 0)*f 0 4%nat*f 0 4%nat) by (unfold Xq2; field; lra). unfold Ss. rewrite !E by lia. cbn [y0]. replace (al1*al1*al2*al2-(al1*al1+al2*al2+al3*al3)*al3*al3) with ((al1*al1)*(al2*al2)-(al1*al1+al2*al2+al3*al3)*(al3*al3)) by ring. rewrite a1,a2,a3. nra. }
 assert (YQ: (S0*Yq2 (f 0)*q1)*(S0*Yq2 (f 0)*q1) = cr*cr). { pose proof (nq2 (f 0) ltac:(lra)) as K. rewrite f2 in K. replace ((S0*Yq2 (f 0)*q1)*(S0*Yq2 (f 0)*q1)) with ((S0*S0)*(Yq2 (f 0)*Yq2 (f 0))*(q1*q1)) by ring. rewrite S2. replace (Ss (f 0)*(Yq2 (f 0)*Yq2 (f 0))) with (q2*q2-Xq2 (f 0)*Xq2 (f 0)) by lra. replace ((q2*q2-Xq2 (f 0)*Xq2 (f 0))*(q1*q1)) with ((q1*q1)*(q2*q2)-(Xq2 (f 0)*q1)*(Xq2 (f 0)*q1)) by ring. rewrite XQ. lra. }
 assert (Sg: exists ep, ep*ep = 1 /\ ep*S0*Yq2 (f 0)*q1 = cr). { assert (Z: (S0*Yq2 (f 0)*q1-cr)*(S0*Yq2 (f 0)*q1+cr) = 0) by lra. apply Rmult_integral in Z. destruct Z as [Z|Z]; [exists 1|exists (-1)]; split; lra. } destruct Sg as [ep [Ep Ec2]].
 exists ep,ps0. split; auto. assert (Ph: Psi f ep ps0 0 = ps0). { unfold Psi. rewrite RInt_point. unfold zero. simpl. ring. } assert (HC: Cc f ep ps0 0 = cos ps0) by (unfold Cc; now rewrite Ph). assert (HN: Nn f ep ps0 0 = sin ps0) by (unfold Nn; now rewrite Ph). assert (HS: Sf f ep 0 = ep*S0) by reflexivity.
 assert (V0: Xv2 (f 0) = 0 /\ Yv2 (f 0) = 0 /\ Xv3 (f 0) = 0 /\ Yv3 (f 0) = 0). { unfold Xv2,Yv2,Xv3,Yv3,M1,M2,M3. rewrite !(E 1%nat),!(E 3%nat),!(E 5%nat) by lia. cbn [y0]. repeat split; field; lra. } destruct V0 as [V1 [V2 [V3 V4]]].
 destruct (Ar 2%nat C2) as [U2 W2]. destruct (Ar 3%nat C3) as [U3 W3].
 assert (Hcq: cos ps0 = x1/q1) by (rewrite <- Hc; field; lra). assert (Hsq: sin ps0 = x2/q1) by (rewrite <- Hs; field; lra). assert (X2': Xq2 (f 0) = dt/q1) by (rewrite <- XQ; field; lra). assert (Y2': ep*S0*Yq2 (f 0) = cr/q1) by (rewrite <- Ec2; field; lra).
 intros i Hi. cas i 11%nat; try lia; cbn [Zh Yn]; unfold px_,py_; rewrite ?HC,?HN,?HS,?f1,?f2,?f3,?V1,?V2,?V3,?V4,?U2,?W2,?U3,?W3; try ring.
 - fold x1. lra. - fold x2. lra.
 - fold z1. replace (sin ps0*(ep*S0*Yq2 (f 0))) with (sin ps0*(cr/q1)) by (rewrite Y2'; reflexivity). rewrite X2',Hcq,Hsq. replace (x1/q1*(dt/q1)-x2/q1*(cr/q1)) with ((x1*dt-x2*cr)/(q1*q1)) by (field; lra). rewrite <- Q1. unfold dt,cr. field. rewrite Q1. nra.
 - fold z2. replace (cos ps0*(ep*S0*Yq2 (f 0))) with (cos ps0*(cr/q1)) by (rewrite Y2'; reflexivity). rewrite X2',Hcq,Hsq. replace (x2/q1*(dt/q1)+x1/q1*(cr/q1)) with ((x2*dt+x1*cr)/(q1*q1)) by (field; lra). rewrite <- Q1. unfold dt,cr. field. rewrite Q1. nra. Qed.
End F.
End L.
