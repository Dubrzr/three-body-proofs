(* Question 7 : pres de l'effondrement, l'etat regularise est, aux signes pres, celui du point de Lagrange. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Ech Bloc1 Bloc4 Bloc7 Evt Lien1 Lien2 Lien3 Lien4 Lien5 Lien6 Trois Aire Mono Ricc Croit Appro Nouv Pres Val7 Atteint. Require Ham. Import ListNotations. Open Scope R_scope.
Definition Fs (s:nat->R) (x:vec) : vec := fun i => match i with 0|1 => (s 0%nat*x i)%R | 2|3 => (s 1%nat*x i)%R | 4|5 => (s 2%nat*x i)%R | _ => x i end%nat.
Definition signes (s:nat->R) := forall j, (j<3)%nat -> s j = 1 \/ s j = -1.
Definition quasi (e:R) (x:vec) (s:nat->R) (mu b0:R) := signes s /\ 0<mu /\ -232/100<=b0<=-230/100 /\ forall j, (j<3)%nat -> Rabs (s j*x (2*j)%nat-mu)<=e*mu /\ Rabs (s j*x (2*j+1)%nat-b0)<=e.
Ltac signs H := let s0 := fresh in let s1 := fresh in let s2 := fresh in pose proof (H 0%nat ltac:(lia)) as s0; pose proof (H 1%nat ltac:(lia)) as s1; pose proof (H 2%nat ltac:(lia)) as s2; destruct s0 as [s0|s0]; destruct s1 as [s1|s1]; destruct s2 as [s2|s2]; rewrite ?s0,?s1,?s2.
Section Inv.
Variables (s:nat->R)(x:vec). Hypothesis H : signes s.
Lemma R_Fs : R1 (Fs s x) = R1 x /\ R2 (Fs s x) = R2 x /\ R3 (Fs s x) = R3 x. Proof. unfold R1,R2,R3,Fs. repeat split; signs H; ring. Qed.
Lemma Kix_Fs : Kix (Fs s x) = Kix x. Proof. unfold Kix,M1,M2,M3,Ss,R1,R2,R3,Fs. signs H; ring. Qed.
Lemma Ax_Fs : Ax_ (Fs s x) = Ax_ x. Proof. unfold Ax_,Fs. signs H; ring. Qed.
Lemma Wx_Fs : Wx (Fs s x) = Wx x. Proof. destruct R_Fs as [E1 [E2 E3]]. unfold Wx. now rewrite E1,E2,E3. Qed.
End Inv.
Section Sca.
Variables (l:R)(x:vec).
Lemma R_Sl : R1 (Sl l x) = l*l*R1 x /\ R2 (Sl l x) = l*l*R2 x /\ R3 (Sl l x) = l*l*R3 x. Proof. unfold R1,R2,R3,Sl. repeat split; ring. Qed.
Lemma Kix_Sl : Kix (Sl l x) = l*l*(l*l)*Kix x. Proof. unfold Kix,M1,M2,M3,Ss,R1,R2,R3,Sl. ring. Qed.
Lemma Ax__Sl : Ax_ (Sl l x) = l*Ax_ x. Proof. unfold Ax_,Sl. ring. Qed.
Lemma Wx_Sl : Wx (Sl l x) = l*l*(l*l)*Wx x. Proof. destruct R_Sl as [E1 [E2 E3]]. unfold Wx. rewrite E1,E2,E3. ring. Qed.
End Sca.
(* version algebrique *)
Lemma entree_alg (x:vec) (r:R) : 0<r -> 3*(r*r) = Wx x -> x 0%nat<>0 -> x 2%nat<>0 -> x 4%nat<>0 -> r*(/R1 x+/R2 x+/R3 x)<=3+eA -> 0<=x 8%nat -> r*x 8%nat<=eA ->
 Kix x = 8*(R1 x*R2 x+R2 x*R3 x+R3 x*R1 x)-8*(R1 x*R2 x*R3 x)*x 8%nat -> r*(Kix x-3*(R1 x*R2 x*R3 x)*(Ax_ x*Ax_ x)/Wx x)<=8*(R1 x*R2 x*R3 x)*eA -> Ax_ x<0 -> exists s b0, quasi eB x s (sqrt (r/2)) b0.
Proof. intros r0 rW n1 n2 n3 HV H8 E8 HK HT HA. set (t := sqrt (r/2)). assert (t0: 0<t) by (apply sqrt_lt_R0; lra). assert (t2: t*t = r/2) by (unfold t; apply sqrt_sqrt; lra). assert (it: 0</t) by now apply Rinv_0_lt_compat.
 assert (R0p: 0<R1 x /\ 0<R2 x /\ 0<R3 x). { assert (K: forall a, a<>0 -> 0<a*a) by (intros a Ha; destruct (Rdichotomy _ _ Ha); nra). pose proof (K _ n1). pose proof (K _ n2). pose proof (K _ n3). unfold R1,R2,R3. repeat split; lra. } destruct R0p as [r1 [r2 r3]].
 set (s := fun j => if Rlt_dec 0 (x (2*j)%nat) then 1 else -1). assert (Hs: signes s) by (intros j Hj; unfold s; destruct (Rlt_dec 0 (x (2*j)%nat)); auto).
 set (z := Sl (/t) (Fs s x)). assert (Ez: R1 z = 2/r*R1 x /\ R2 z = 2/r*R2 x /\ R3 z = 2/r*R3 x). { assert (I: /t*/t = 2/r) by (rewrite <- Rinv_mult,t2; field; lra). destruct (R_Sl (/t) (Fs s x)) as [E1 [E2 E3]]. destruct (R_Fs s x Hs) as [F1 [F2 F3]]. unfold z. now rewrite E1,E2,E3,F1,F2,F3,I. }
 destruct Ez as [Z1 [Z2 Z3]]. assert (I: /t*/t = 2/r) by (rewrite <- Rinv_mult,t2; field; lra). assert (ZW: Wx z = 12) by (unfold z; rewrite Wx_Sl,Wx_Fs,I,<- rW by auto; field; lra).
 assert (ZK: Kix z = 2/r*(2/r)*Kix x) by (unfold z; now rewrite Kix_Sl,Kix_Fs,I by auto). assert (ZA: Ax_ z = /t*Ax_ x) by (unfold z; now rewrite Ax__Sl,Ax_Fs by auto). assert (Z8: z 8%nat = r/2*x 8%nat) by (unfold z,Sl,Fs; rewrite <- t2; field; lra).
 assert (ir: 0<2/r) by (apply Rdiv_lt_0_compat; lra). set (P := R1 x*R2 x*R3 x) in *. assert (P0: 0<P) by (unfold P; repeat apply Rmult_lt_0_compat; auto). assert (ZP: R1 z*R2 z*R3 z = 2/r*(2/r)*(2/r)*P) by (rewrite Z1,Z2,Z3; unfold P; ring).
 assert (Pa: forall a j, x (2*j)%nat = a -> a<>0 -> 0</t*(s j*a)). { intros a j Ea Ha. apply Rmult_lt_0_compat; auto. unfold s. rewrite Ea. destruct (Rlt_dec 0 a); lra. }
 assert (p1: 0<z 0%nat) by (apply (Pa _ 0%nat eq_refl n1)). assert (p2: 0<z 2%nat) by (apply (Pa _ 1%nat eq_refl n2)). assert (p3: 0<z 4%nat) by (apply (Pa _ 2%nat eq_refl n3)).
 assert (H1: 2*(/R1 z+/R2 z+/R3 z)<=3+eA). { rewrite Z1,Z2,Z3. replace (2*(/(2/r*R1 x)+/(2/r*R2 x)+/(2/r*R3 x))) with (r*(/R1 x+/R2 x+/R3 x)) by (field; lra). exact HV. }
 assert (H2: 0<=z 8%nat) by (rewrite Z8; apply Rmult_le_pos; lra). assert (H3: 2*z 8%nat<=eA) by (rewrite Z8; lra).
 assert (H4: Kix z = 8*(R1 z*R2 z+R2 z*R3 z+R3 z*R1 z)-8*(R1 z*R2 z*R3 z)*z 8%nat) by (rewrite ZK,HK,ZP,Z8,Z1,Z2,Z3; field; lra).
 assert (H5: Kix z-(R1 z*R2 z*R3 z)*(Ax_ z*Ax_ z)/4<=4*(R1 z*R2 z*R3 z)*eA).
 { rewrite ZK,ZA,ZP. replace (/t*Ax_ x*(/t*Ax_ x)) with ((/t*/t)*(Ax_ x*Ax_ x)) by ring. rewrite I. rewrite <- rW in HT. replace (2/r*(2/r)*Kix x-2/r*(2/r)*(2/r)*P*(2/r*(Ax_ x*Ax_ x))/4) with (2/r*(2/r)*/r*(r*(Kix x-3*P*(Ax_ x*Ax_ x)/(3*(r*r))))) by (field; lra). replace (4*(2/r*(2/r)*(2/r)*P)*eA) with (2/r*(2/r)*/r*(8*P*eA)) by (field; lra). apply Rmult_le_compat_l; auto. apply Rlt_le. apply Rmult_lt_0_compat; [now apply Rmult_lt_0_compat|now apply Rinv_0_lt_compat]. }
 assert (H6: Ax_ z<0) by (rewrite ZA; assert (0</t*(-Ax_ x)) by (apply Rmult_lt_0_compat; lra); lra).
 destruct (a_1 z ZW p1 p2 p3 H1) as [q1 [q2 q3]]. destruct (b_1 z ZW p1 p2 p3 H1 H2 H3 H4 H5 H6) as [b0 [k1 [k2 [k3 kb]]]]. exists s,b0. split; auto. split; auto. split; auto.
 assert (Qa: forall a j, Rabs (/t*(s j*a)-1)<=3*e1 -> Rabs (s j*a-t)<=eB*t). { intros a j Ha. replace (s j*a-t) with (t*(/t*(s j*a)-1)) by (field; lra). rewrite Rabs_mult,(Rabs_right t) by lra. rewrite (Rmult_comm eB). apply Rmult_le_compat_l. lra. eapply Rle_trans; [exact Ha|]. unfold e1,eB. lra. }
 intros j Hj. destruct j as [|[|[|j]]]; [| | |lia]; (split; [apply Qa; assumption|assumption]). Qed.
(* version dynamique *)
Definition effondre (m:mouvement) (T:R) := forall e, 0<e -> exists d, 0<=d<T /\ forall t, d<=t<T -> ecart m 1 2 t+ecart m 1 3 t+ecart m 2 3 t<e.
Section E.
Variables (p:mouvement)(A T:R). Hypotheses (N:newton p A T)(A0:A<0)(T0:0<T)(Ar:arret p 0)(NA:~aligne p 0)(Ef:effondre p T).
Lemma ef_W e : 0<e -> forall a, 0<=a<T -> exists d, a<=d<T /\ forall t, d<=t<T -> Wy (Yn p t)<e.
Proof. intros e0 a Ha. set (q := Rmin e 1). assert (Q: 0<q /\ q<=e /\ q<=1) by (unfold q; split; [apply Rmin_glb_lt; lra|split; [apply Rmin_l|apply Rmin_r]]). destruct (Ef q ltac:(lra)) as [d [Hd Kd]]. set (b := Rmax a d). assert (B: a<=b<T /\ d<=b) by (unfold b; split; [split; [apply Rmax_l|apply Rmax_lub_lt; lra]|apply Rmax_r]). exists b. split. tauto. intros t Ht. rewrite W_ecart. specialize (Kd t ltac:(lra)).
 assert (P: forall i j, 0<=ecart p i j t) by (intros; apply sqrt_pos). pose proof (P 1%nat 2%nat). pose proof (P 1%nat 3%nat). pose proof (P 2%nat 3%nat). nra. Qed.
Theorem entree a e : 0<=a<T -> (forall t, a<=t<T -> ~aligne p t) -> 0<e -> exists t1, a<=t1<T /\ forall f Af Bf u, depuis (y0 p) f Af Bf -> 0<=u<Bf -> th f u = t1 -> exists s mu b0, quasi eB (f u) s mu b0 /\ mu<=e.
Proof. intros Ha Na e0. set (h := hN p). pose proof (hN_p p A T N A0 T0) as h0. fold h in h0. set (g1 := eA/(h+1)). set (g2 := 2*(e*e)). assert (g1p: 0<g1) by (unfold g1,eA; apply Rdiv_lt_0_compat; lra). assert (g2p: 0<g2) by (unfold g2; nra).
 set (e' := Rmin eA (Rmin (3*(g1*g1)) (3*(g2*g2)))). assert (Ee: 0<e' /\ e'<=eA /\ e'<=3*(g1*g1) /\ e'<=3*(g2*g2)). { unfold e'. split. repeat apply Rmin_glb_lt; try (unfold eA; lra); nra. split. apply Rmin_l. split; (eapply Rle_trans; [apply Rmin_r|]). apply Rmin_l. apply Rmin_r. }
 destruct (approche (Yn p) h a T (Rlt_le _ _ h0) (proj2 Ha)) with (e := e') (t0 := a) as [t [Ht [W1n [HV [HT HW]]]]]; try lra.
 - intros b Hb. apply (newton_Mv7 p A T N A0 T0 Ar); lra. - intros q q0. apply ef_W; auto. - intros t Ht Z. apply (Na t Ht). now apply aligne_D.
 - exists t. split. lra. intros f Af Bf u D Hu Eu. destruct (lien_tout p A T N A0 T0 Ar NA f Af Bf D) as [ep [ps0 L]]. pose proof (L ((t+T)/2) u u ltac:(lra) Hu ltac:(rewrite Eu; lra) ltac:(lra)) as Li. rewrite Eu in Li.
   assert (Jj: Af<0<Bf) by exact (Jf p f Af Bf D). pose proof (cotesN p A T N t ltac:(lra)) as Ct. pose proof (ry_p _ Ct) as r0. pose proof (ry2 _ Ct) as r2. rewrite (val_W p f ep ps0 u t Li) in r2. pose proof (val_U p f ep ps0 u t Li) as VU. pose proof (val_W1 p f ep ps0 u t Li) as VW. pose proof (EN p A T N A0 T0 Ar t ltac:(lra)) as En. fold h in En.
   pose proof (cotes_R p f ep ps0 u t Li) as [E1 [E2 E3]]. assert (Rp: 0<R1 (f u) /\ 0<R2 (f u) /\ 0<R3 (f u)). { rewrite E1,E2,E3. repeat split; apply (ecp p A T N); try lra; unfold corps; auto. }
   destruct Rp as [p1 [p2 p3]]. set (x := f u) in *. set (r := ry (Yn p t)) in *. assert (X8: x 8%nat = h) by (unfold x; rewrite (f8 p f Af Bf D u ltac:(lra)); apply h8). pose proof (FK p A T N A0 T0 NA f Af Bf D u ltac:(lra)) as K0. fold x in K0. rewrite Kx_Kix in K0.
   set (P := R1 x*R2 x*R3 x) in *. assert (P0: 0<P) by (unfold P; repeat apply Rmult_lt_0_compat; auto). rewrite (val_W p f ep ps0 u t Li) in HW. fold x in HW. assert (SR: R1 x*R2 x+R2 x*R3 x+R3 x*R1 x = P*(/R1 x+/R2 x+/R3 x)) by (unfold P; field; lra).
   assert (L1: r<=g1) by (apply Rnot_lt_le; intro; nra). assert (L2: r<=g2) by (apply Rnot_lt_le; intro; nra). assert (Hr: r*x 8%nat<=eA). { rewrite X8. apply Rle_trans with (g1*h). apply Rmult_le_compat_r; lra. unfold g1. apply Rmult_le_reg_r with (h+1). lra. replace (eA/(h+1)*h*(h+1)) with (eA*h) by (field; lra). unfold eA. lra. }
   assert (Nz: x 0%nat*x 2%nat*x 4%nat<>0) by (intro Z; apply (Na t ltac:(lra)); now apply (aligne_z p f ep ps0 u t Li)).
   destruct (entree_alg x r) as [s [b0 Q]]; auto.
   + intro Z. apply Nz. rewrite Z. ring. + intro Z. apply Nz. rewrite Z. ring. + intro Z. apply Nz. rewrite Z. ring.
   + unfold Vy in HV. rewrite VU in HV. fold x r in HV. lra. + rewrite X8. lra. + fold P. lra.
   + fold P. unfold Ts in HT. rewrite En,VU,VW,(val_W p f ep ps0 u t Li) in HT. fold x r in HT. assert (Wp: 0<Wx x) by nra. replace (Kix x-3*P*(Ax_ x*Ax_ x)/Wx x) with (8*P*(6*(/R1 x+/R2 x+/R3 x-h)/6-3*Ax_ x*(3*Ax_ x)/(24*Wx x))). 2:{ replace (Kix x) with (8*(P*(/R1 x+/R2 x+/R3 x))-8*P*h) by (rewrite <- SR,<- X8; unfold P in *; lra). field. repeat split; lra. }
     replace (r*(8*P*(6*(/R1 x+/R2 x+/R3 x-h)/6-3*Ax_ x*(3*Ax_ x)/(24*Wx x)))) with (8*P*(r*(6*(/R1 x+/R2 x+/R3 x-h)/6-3*Ax_ x*(3*Ax_ x)/(24*Wx x)))) by ring. apply Rmult_le_compat_l; lra.
   + rewrite VW in W1n. fold x in W1n. lra.
   + exists s,(sqrt (r/2)),b0. split; auto. rewrite <- (sqrt_square e) by lra. apply sqrt_le_1_alt. unfold g2 in L2. lra. Qed.
End E.
