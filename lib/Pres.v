(* Question 7 : un triangle presque equilateral, d'energie de forme petite, a ses variables regularisees pres du point de Lagrange. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Champ Flot Lien1 Lien3 Lien2 Aire. Require Ham. Import ListNotations. Open Scope R_scope.
Section P.
Variable x : vec.
Notation a1 := (x 0%nat). Notation b1 := (x 1%nat). Notation a2 := (x 2%nat). Notation b2 := (x 3%nat). Notation a3 := (x 4%nat). Notation b3 := (x 5%nat).
Definition Wx := R1 x*R1 x+R2 x*R2 x+R3 x*R3 x.
Definition Ax_ := a1*b1+a2*b2+a3*b3.
Definition Kix := R1 x*(Ss x*b1*b1+M1 x*M1 x)+R2 x*(Ss x*b2*b2+M2 x*M2 x)+R3 x*(Ss x*b3*b3+M3 x*M3 x).
(* carre complete : b = (partie radiale) + d *)
Definition d1 := Wx*b1-Ax_*a1*(R2 x+R3 x). Definition d2 := Wx*b2-Ax_*a2*(R1 x+R3 x). Definition d3 := Wx*b3-Ax_*a3*(R1 x+R2 x).
Lemma id_beta : R1 x*(Ss x*d1*d1+(a3*d2-a2*d3)*(a3*d2-a2*d3))+R2 x*(Ss x*d2*d2+(a1*d3-a3*d1)*(a1*d3-a3*d1))+R3 x*(Ss x*d3*d3+(a2*d1-a1*d2)*(a2*d1-a1*d2)) = Wx*(Wx*Kix-3*(R1 x*R2 x*R3 x)*(Ax_*Ax_)).
Proof. unfold d1,d2,d3,Kix,Wx,Ax_,M1,M2,M3,R1,R2,R3,Ss. ring. Qed.
End P.
Definition eA := 1/100000000000000000000. Definition eB := 1/1000000.
Lemma carre_abs x k : 0<=k -> x*x<=k*k -> Rabs x<=k. Proof. intros K H. apply Rabs_le. split; nra. Qed.
Lemma demi g : 0<g -> (1-g)*(1-g)<=2*/g-3+g*g.
Proof. intro G. assert (0</g) by now apply Rinv_0_lt_compat. replace (2*/g-3+g*g) with ((1-g)*(1-g)+2*/g*((1-g)*(1-g))) by (field; lra). assert (0<=2*/g*((1-g)*(1-g))) by (apply Rmult_le_pos; [lra|apply Rle_0_sqr]). lra. Qed.
Section N.
Variable x : vec.
Notation a1 := (x 0%nat). Notation b1 := (x 1%nat). Notation a2 := (x 2%nat). Notation b2 := (x 3%nat). Notation a3 := (x 4%nat). Notation b3 := (x 5%nat).
Hypotheses (W12:Wx x = 12)(P1:0<a1)(P2:0<a2)(P3:0<a3)(HV:2*(/R1 x+/R2 x+/R3 x)<=3+eA)(H8:0<=x 8%nat)(E8:2*x 8%nat<=eA)
 (HK:Kix x = 8*(R1 x*R2 x+R2 x*R3 x+R3 x*R1 x)-8*(R1 x*R2 x*R3 x)*x 8%nat)(HT:Kix x-(R1 x*R2 x*R3 x)*(Ax_ x*Ax_ x)/4<=4*(R1 x*R2 x*R3 x)*eA)(HA:Ax_ x<0).
Lemma R_p : 0<R1 x /\ 0<R2 x /\ 0<R3 x. Proof. unfold R1,R2,R3. repeat split; nra. Qed.
Definition e1 := 1/1000000000.
Lemma R_2 : Rabs (R1 x/2-1)<=e1 /\ Rabs (R2 x/2-1)<=e1 /\ Rabs (R3 x/2-1)<=e1.
Proof. destruct R_p as [r1 [r2 r3]]. pose proof (demi (R1 x/2) ltac:(lra)) as D1. pose proof (demi (R2 x/2) ltac:(lra)) as D2. pose proof (demi (R3 x/2) ltac:(lra)) as D3. assert (I: forall z, 0<z -> /(z/2) = 2*/z) by (intros; field; lra). rewrite I in D1,D2,D3 by auto.
 unfold Wx in W12. assert (S: (1-R1 x/2)*(1-R1 x/2)+(1-R2 x/2)*(1-R2 x/2)+(1-R3 x/2)*(1-R3 x/2)<=2*eA) by lra. pose proof (Rle_0_sqr (1-R1 x/2)) as Q1. pose proof (Rle_0_sqr (1-R2 x/2)) as Q2. pose proof (Rle_0_sqr (1-R3 x/2)) as Q3. unfold Rsqr in *.
 assert (E: 2*eA<=e1*e1) by (unfold eA,e1; lra). repeat split; apply carre_abs; try (unfold e1; lra); eapply Rle_trans; [|exact E| |exact E| |exact E]; lra. Qed.
Lemma a_1 : Rabs (a1-1)<=3*e1 /\ Rabs (a2-1)<=3*e1 /\ Rabs (a3-1)<=3*e1.
Proof. destruct R_2 as [q1 [q2 q3]]. apply Rabs_le_between in q1,q2,q3. unfold R1,R2,R3 in *. assert (K: forall a, 0<a -> -(3*e1)<=a*a-1<=3*e1 -> Rabs (a-1)<=3*e1). { intros a A H. apply Rabs_le. unfold e1 in *. split; nra. } repeat split; apply K; auto; lra. Qed.
Lemma A_b : -694/100<=Ax_ x<=-692/100.
Proof. destruct R_p as [r1 [r2 r3]]. set (P := R1 x*R2 x*R3 x) in *. assert (P0: 0<P) by (unfold P; repeat apply Rmult_lt_0_compat; auto). set (U := /R1 x+/R2 x+/R3 x) in *. assert (EU: R1 x*R2 x+R2 x*R3 x+R3 x*R1 x = P*U) by (unfold P,U; field; lra). rewrite EU in HK.
 pose proof (id_beta x) as Id. rewrite W12 in Id. fold P in Id. assert (Pos: 0<=12*(12*Kix x-3*P*(Ax_ x*Ax_ x))). { rewrite <- Id. assert (0<Ss x) by (unfold Ss; nra). assert (K: forall r d m, 0<r -> 0<=r*(Ss x*d*d+m*m)). { intros r d m Hr. apply Rmult_le_pos. lra. pose proof (Rle_0_sqr d) as J1. pose proof (Rle_0_sqr m) as J2. unfold Rsqr in *. rewrite Rmult_assoc. assert (0<=Ss x*(d*d)) by (apply Rmult_le_pos; lra). lra. } repeat apply Rplus_le_le_0_compat; apply K; auto. }
 assert (U3: 3/2<=U). { destruct R_p as [p1 [p2 p3]]. pose proof (demi (R1 x/2) ltac:(lra)) as D1. pose proof (demi (R2 x/2) ltac:(lra)) as D2. pose proof (demi (R3 x/2) ltac:(lra)) as D3. assert (I: forall z, 0<z -> /(z/2) = 2*/z) by (intros; field; lra). rewrite I in D1,D2,D3 by auto. pose proof (Rle_0_sqr (1-R1 x/2)). pose proof (Rle_0_sqr (1-R2 x/2)). pose proof (Rle_0_sqr (1-R3 x/2)). unfold Rsqr,Wx,U in *. lra. }
 set (A2 := Ax_ x*Ax_ x) in *. assert (L1: P*(A2/4)<=P*(8*U-8*x 8%nat)) by lra. assert (L2: P*(8*U-8*x 8%nat-4*eA)<=P*(A2/4)) by lra. apply Rmult_le_reg_l in L1; auto. apply Rmult_le_reg_l in L2; auto. unfold eA in *. unfold A2 in *. split; nra. Qed.
Lemma b_1 : exists b0, Rabs (b1-b0)<=eB /\ Rabs (b2-b0)<=eB /\ Rabs (b3-b0)<=eB /\ -232/100<=b0<=-230/100.
Proof. destruct R_p as [r1 [r2 r3]]. destruct R_2 as [q1 [q2 q3]]. destruct a_1 as [k1 [k2 k3]]. pose proof A_b as HB. apply Rabs_le_between in q1,q2,q3,k1,k2,k3. set (A := Ax_ x) in *. exists (A/3). set (P := R1 x*R2 x*R3 x) in *. assert (P0: 0<P) by (unfold P; repeat apply Rmult_lt_0_compat; auto).
 pose proof (id_beta x) as Id. rewrite W12 in Id. fold A P in Id. assert (S3: 2<=Ss x) by (unfold Ss,e1 in *; nra). assert (T: 12*(12*Kix x-3*P*(A*A))<=576*P*eA) by lra.
 assert (K: forall r d m, 0<r -> 0<=r*(Ss x*d*d+m*m)). { intros r d m Hr. apply Rmult_le_pos. lra. pose proof (Rle_0_sqr d) as J1. pose proof (Rle_0_sqr m) as J2. unfold Rsqr in *. rewrite Rmult_assoc. assert (0<=Ss x*(d*d)) by (apply Rmult_le_pos; lra). lra. }
 assert (Sq: forall r d m, 1<=r -> r*(Ss x*d*d+m*m)<=576*P*eA -> Rabs d<=1/100000000). { intros r d m Hr H. apply carre_abs. lra. pose proof (Rle_0_sqr d) as J1. pose proof (Rle_0_sqr m) as J2. unfold Rsqr in *. assert (B1: 0<=(Ss x-1)*(d*d)) by (apply Rmult_le_pos; lra). assert (B2: 0<=(r-1)*(Ss x*d*d+m*m)) by (apply Rmult_le_pos; [lra|]; rewrite Rmult_assoc; assert (0<=Ss x*(d*d)) by (apply Rmult_le_pos; lra); lra). assert (d*d<=r*(Ss x*d*d+m*m)) by lra. assert (P<=10) by (unfold P,e1 in *; assert (R1 x*R2 x<=(201/100)*(201/100)) by (apply Rmult_le_compat; lra); assert (R1 x*R2 x*R3 x<=(201/100)*(201/100)*(201/100)) by (apply Rmult_le_compat; try lra; apply Rmult_le_pos; lra); lra). unfold eA in *. lra. }
 assert (G1: 1<=R1 x /\ 1<=R2 x /\ 1<=R3 x) by (unfold e1 in *; lra). destruct G1 as [G1 [G2 G3]].
 pose proof (K (R1 x) (d1 x) (a3*d2 x-a2*d3 x) r1) as Z1. pose proof (K (R2 x) (d2 x) (a1*d3 x-a3*d1 x) r2) as Z2. pose proof (K (R3 x) (d3 x) (a2*d1 x-a1*d2 x) r3) as Z3.
 pose proof (Sq (R1 x) (d1 x) (a3*d2 x-a2*d3 x) G1 ltac:(lra)) as X1. pose proof (Sq (R2 x) (d2 x) (a1*d3 x-a3*d1 x) G2 ltac:(lra)) as X2. pose proof (Sq (R3 x) (d3 x) (a2*d1 x-a1*d2 x) G3 ltac:(lra)) as X3. clear Z1 Z2 Z3 Sq K T Id.
 assert (F: forall a b R S d, -(3*e1)<=a-1<=3*e1 -> -e1<=R/2-1<=e1 -> -e1<=S/2-1<=e1 -> d = 12*b-A*a*(R+S) -> Rabs d<=1/100000000 -> Rabs (b-A/3)<=eB).
 { intros a b R S d Ha Hr Hs E Hd. apply Rabs_le_between in Hd. replace (b-A/3) with (d/12+A/12*(a*(R+S)-4)) by (rewrite E; field). assert (N: Rabs (a*(R+S)-4)<=20*e1) by (apply Rabs_le; unfold e1 in *; split; nra). eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_mult. assert (Rabs (A/12)<=1) by (apply Rabs_le; lra). assert (Rabs (d/12)<=1/1000000000) by (apply Rabs_le; lra). pose proof (Rabs_pos (a*(R+S)-4)). pose proof (Rabs_pos (A/12)). assert (Rabs (A/12)*Rabs (a*(R+S)-4)<=1*(20*e1)) by (apply Rmult_le_compat; auto). unfold eB,e1 in *. lra. }
 split; [|split; [|split]].
 - apply (F a1 b1 (R2 x) (R3 x) (d1 x)); auto. unfold d1. rewrite W12. reflexivity.
 - apply (F a2 b2 (R1 x) (R3 x) (d2 x)); auto. unfold d2. rewrite W12. reflexivity.
 - apply (F a3 b3 (R1 x) (R2 x) (d3 x)); auto. unfold d3. rewrite W12. reflexivity.
 - lra. Qed.
End N.
