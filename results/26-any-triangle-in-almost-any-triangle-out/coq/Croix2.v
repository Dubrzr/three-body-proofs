(* Le theoreme de Poincare-Miranda, applique aux quatre parametres : il existe un mouvement qui arrive et qui repart avec exactement les formes voulues. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot Prog26 Outil26 Kep Passage26 Demi Flot26 Fam26 Milieu Cote Cote2 Miranda Croix. Import ListNotations. Open Scope R_scope.
Definition cl t := Rmax 0 (Rmin t 1).
Lemma cl_b t : 0<=cl t<=1. Proof. unfold cl. split. apply Rmax_l. apply Rmax_lub. lra. apply Rmin_r. Qed.
Lemma cl_l a b : Rabs (cl a-cl b)<=Rabs (a-b). Proof. unfold cl,Rmax,Rmin. repeat destruct (Rle_dec _ _); unfold Rabs; repeat destruct (Rcase_abs _); lra. Qed.
Lemma cl_0 : cl 0 = 0. Proof. unfold cl,Rmax,Rmin. repeat destruct (Rle_dec _ _); lra. Qed. Lemma cl_1 : cl 1 = 1. Proof. unfold cl,Rmax,Rmin. repeat destruct (Rle_dec _ _); lra. Qed.
Lemma ct_cl i z a b : (i<4)%nat -> ct (fun z => a+b*(2*cl (z i)-1)) z.
Proof. intro Hi. apply ct_plus. apply ct_c. apply ct_mult. apply ct_c. apply ct_minus; [|apply ct_c]. apply ct_mult. apply ct_c. intros h Hh. exists h. split; auto. intros z' H. eapply Rle_trans. apply cl_l. now apply H. Qed.
(* composition de fonctions de quatre parametres *)
Lemma ct_comp (f:nat->(nat->R)->R) g z : (forall i, (i<4)%nat -> ct (f i) z) -> ct g (fun i => f i z) -> ct (fun z => g (fun i => f i z)) z.
Proof. intros F G h Hh. destruct (G h Hh) as [r [r0 H]]. destruct (ct_fin f z 4 F r r0) as [r' [r0' H']]. exists r'. split; auto. Qed.
Lemma majore (x:nat->R) n : exists R0, 0<=R0 /\ forall i, (i<n)%nat -> Rabs (x i)+1<=R0.
Proof. induction n as [|n [R0 [H0 H]]]. exists 0. split. lra. intros; lia. exists (R0+(Rabs (x n)+1)). pose proof (Rabs_pos (x n)). split. lra. intros i Hi. destruct (Nat.eq_dec i n) as [->|G]. lra. specialize (H i ltac:(lia)). lra. Qed.
Section Cx2.
Variables m1 m2 m3 sg X0 Y0 l1 l2 : R.
Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3) (Hsg : sg = 1 \/ sg = -1) (Hb : bon m1 m2 m3 X0 Y0).
Variables S1 S2 k db de CF CP et eps c K : R.
Hypotheses (k0 : 0<k) (db0 : 0<db) (de0 : 0<de) (et0 : 0<et) (ep0 : 0<eps) (Hc : 0<c) (HK : 0<=K) (et1 : 4*et<=de) (et2 : CF*(4*et)<=db/2) (et3 : CP*(4*et)<=db/2).
Notation MM := (m1+m2+m3).
Notation Pxy := (Px m1 m2 m3). Notation Pyy := (Py m1 m2 m3 sg). Notation Wxy := (Wx m1 m2 m3). Notation Wyy := (Wy m1 m2 m3 sg). Notation r1y := (r1 m1 m2 m3). Notation r2y := (r2 m1 m2 m3 sg).
Notation P10 := (Pxy X0 Y0). Notation P20 := (Pyy X0 Y0). Notation W10 := (Wxy X0 Y0). Notation W20 := (Wyy X0 Y0).
Notation aF1 := (Z1 (m2+m3) P10 P20 l2). Notation aF2 := (Z2 (m2+m3) P10 P20 l2). Notation aP1 := (Z1 (m2+m1) (-W10) (-W20) l1). Notation aP2 := (Z2 (m2+m1) (-W10) (-W20) l1).
Notation kPF := (m2*m3/(m2+m3)). Notation kVF := (m1*MM/(m2+m3)). Notation kPP := (m1*m2/(m2+m1)). Notation kVP := (m3*MM/(m2+m1)).
Hypotheses (BF : BordF m1 m2 m3 sg X0 Y0 l2 k de CF) (BP : BordP m1 m2 m3 sg X0 Y0 l1 k de CP).
Notation bo := (boite X0 Y0 l1 l2 db k). Notation Fam := (FamB m1 m2 m3 sg X0 Y0 l1 l2 S1 S2 db k).
Hypothesis Bo : forall y, bo y -> bon m1 m2 m3 (y 0%nat) (y 1%nat) /\ (Rabs (Pxy (y 0%nat) (y 1%nat)-P10)<=de /\ Rabs (Pyy (y 0%nat) (y 1%nat)-P20)<=de /\ Rabs (Wxy (y 0%nat) (y 1%nat)-W10)<=de /\ Rabs (Wyy (y 0%nat) (y 1%nat)-W20)<=de /\ Rabs (sqrt (y 1%nat)-sqrt Y0)<=de /\ Rabs (r1y (y 0%nat) (y 1%nat)-r1y X0 Y0)<=de /\ Rabs (r2y (y 0%nat) (y 1%nat)-r2y X0 Y0)<=de) /\
   -beF m1 m2 m3 sg S2 y*(Pxy (y 0%nat) (y 1%nat)^2+Pyy (y 0%nat) (y 1%nat)^2)+S2 = y 3%nat /\ --beP m1 m2 m3 sg S1 y*((-Wxy (y 0%nat) (y 1%nat))^2+(-Wyy (y 0%nat) (y 1%nat))^2)+S1 = y 2%nat.
Hypothesis No : forall P1 P2 W1 W2 be be', Fam P1 P2 W1 W2 be be' -> 0<nr (W1-eps*be'*W2) (W2+eps*be'*W1) /\ 0<nr (-P1-eps*be*P2) (-P2+eps*be*P1) /\ 0<nr (W1-eps*be'*W2-(-P1-eps*be*P2)) (W2+eps*be'*W1-(-P2+eps*be*P1)).
Hypothesis Av : forall P1 P2 W1 W2 be be', Fam P1 P2 W1 W2 be be' -> forall T0 a1 a2 b1 b2 w1 w2 u1 u2, Sol m1 m2 m3 eps T0 a1 a2 b1 b2 w1 w2 u1 u2 -> Dep eps P1 P2 W1 W2 be be' a1 a2 b1 b2 w1 w2 u1 u2 -> Borne c K T0 a1 a2 b1 b2 w1 w2 u1 u2 /\ Taux K T0 w1 w2 u1 u2.
Hypothesis Pa : forall P1 P2 W1 W2 be be', Fam P1 P2 W1 W2 be be' -> forall T0 a1 a2 b1 b2 w1 w2 u1 u2, Sol m3 m2 m1 eps T0 a1 a2 b1 b2 w1 w2 u1 u2 -> Dep eps (-W1) (-W2) (-P1) (-P2) (-be') (-be) a1 a2 b1 b2 w1 w2 u1 u2 -> Borne c K T0 a1 a2 b1 b2 w1 w2 u1 u2 /\ Taux K T0 w1 w2 u1 u2.
Hypothesis Av2 : forall P1 P2 W1 W2 be be', Fam P1 P2 W1 W2 be be' -> forall T0 a1 a2 b1 b2 w1 w2 u1 u2, Sol m1 m2 m3 eps T0 a1 a2 b1 b2 w1 w2 u1 u2 -> Dep eps P1 P2 W1 W2 be be' a1 a2 b1 b2 w1 w2 u1 u2 -> exists q1 q2 q3 q4, PrF m2 m3 S2 k P1 P2 W1 W2 be be' q1 q2 q3 q4 /\ Pres et T0 w1 w2 u1 u2 q1 q2 q3 q4.
Hypothesis Pa2 : forall P1 P2 W1 W2 be be', Fam P1 P2 W1 W2 be be' -> forall T0 a1 a2 b1 b2 w1 w2 u1 u2, Sol m3 m2 m1 eps T0 a1 a2 b1 b2 w1 w2 u1 u2 -> Dep eps (-W1) (-W2) (-P1) (-P2) (-be') (-be) a1 a2 b1 b2 w1 w2 u1 u2 -> exists q1 q2 q3 q4, PrP m1 m2 S1 k P1 P2 W1 W2 be be' q1 q2 q3 q4 /\ Pres et T0 w1 w2 u1 u2 q1 q2 q3 q4.
Notation InvF := (Inv m1 m2 m3 eps Fam).
(* le point de la boite qui correspond a z dans le cube *)
Definition yz (z:nat->R) : nat->R := fun i => match i with 0%nat => X0+db*(2*cl (z 0%nat)-1) | 1%nat => Y0+db*(2*cl (z 1%nat)-1) | 2%nat => l1+k*(2*cl (z 2%nat)-1) | 3%nat => l2+k*(2*cl (z 3%nat)-1) | _ => 0 end.
Definition xx (z:nat->R) : vec := xy m1 m2 m3 sg S1 S2 eps (yz z).
Lemma yz_b z : bo (yz z).
Proof. unfold boite, yz. pose proof (cl_b (z 0%nat)). pose proof (cl_b (z 1%nat)). pose proof (cl_b (z 2%nat)). pose proof (cl_b (z 3%nat)). repeat split; match goal with |- Rabs (?a+?b*?q-?a)<=_ => replace (a+b*q-a) with (b*q) by ring; replace b with (b*1) at 2 by ring; apply abm end; try (rewrite Rabs_right; lra); apply Rabs_le; lra. Qed.
Lemma Fxx z : Fam (Pxy (yz z 0%nat) (yz z 1%nat)) (Pyy (yz z 0%nat) (yz z 1%nat)) (Wxy (yz z 0%nat) (yz z 1%nat)) (Wyy (yz z 0%nat) (yz z 1%nat)) (beF m1 m2 m3 sg S2 (yz z)) (beP m1 m2 m3 sg S1 (yz z)).
Proof. exists (yz z). split. apply yz_b. repeat split; reflexivity. Qed.
Lemma Ixx z : InvF (xx z). Proof. do 6 eexists. split. apply Fxx. intros i _. reflexivity. Qed.
Lemma ct_yz z i : (i<4)%nat -> ct (fun z => yz z i) z.
Proof. intro Hi. do 4 (destruct i as [|i]; [cbn [yz]; apply ct_cl; lia|]). lia. Qed.
Lemma ct_xx z i : (i<14)%nat -> ct (fun z => xx z i) z.
Proof. intro Hi. unfold xx. apply (ct_comp (fun i z => yz z i) (fun y => xy m1 m2 m3 sg S1 S2 eps y i) z). intros; now apply ct_yz.
 destruct (Bo _ (yz_b z)) as [B _]. pose proof (No _ _ _ _ _ _ (Fxx z)) as N. apply (ct_xy m1 m2 m3 sg M2 M3 Hsg S1 S2 eps (fun i => yz z i) B N i Hi). Qed.
Lemma ct_v z i : (4<=i<8)%nat -> ct (fun z => vf (xx z) i) z /\ ct (fun z => vp (xx z) i) z.
Proof. intro Hi. destruct (majore (xx z) 14) as [R0 [R1 R2]].
 assert (H: forall h, 0<h -> exists r, 0<r /\ forall z', (forall i, (i<4)%nat -> Rabs (z' i-z i)<=r) -> Rabs (vf (xx z') i-vf (xx z) i)<=h /\ Rabs (vp (xx z') i-vp (xx z) i)<=h).
 { intros h Hh. destruct (v_cont m1 m2 m3 eps c K Hc HK Fam No Av Pa R0 h R1 Hh) as [d [d0 H]]. destruct (ct_fin (fun i z => xx z i) z 14 (ct_xx z) (Rmin d 1)) as [r [r0 Hr]]. apply Rmin_glb_lt; lra. exists r. split; auto. intros z' Hz. specialize (Hr z' Hz). pose proof (Rmin_l d 1). pose proof (Rmin_r d 1). apply H; auto; try apply Ixx.
  - intros j Hj. specialize (Hr j Hj). specialize (R2 j Hj). cbv beta in Hr. replace (xx z' j) with ((xx z' j-xx z j)+xx z j) by ring. eapply Rle_trans. apply Rabs_triang. lra. - intros j Hj. specialize (R2 j Hj). lra. - intros j Hj. specialize (Hr j Hj). cbv beta in Hr. lra. }
 split; intros h Hh; destruct (H h Hh) as [r [r0 Hr]]; exists r; split; auto; intros z' Hz; apply (Hr z' Hz). Qed.
(* les vitesses finales, vues de chaque cote *)
Definition Vf1 x := (m2+m3)/MM*(vf x 4%nat-m3/(m2+m3)*vf x 6%nat). Definition Vf2 x := (m2+m3)/MM*(vf x 5%nat-m3/(m2+m3)*vf x 7%nat).
Definition Vp1 x := (m2+m1)/MM*(-vp x 6%nat-m1/(m2+m1)*-vp x 4%nat). Definition Vp2 x := (m2+m1)/MM*(-vp x 7%nat-m1/(m2+m1)*-vp x 5%nat).
Definition eF x := ecart kPF kVF (sqrt Y0) 0 (vf x 6%nat) (vf x 7%nat) (Vf1 x) (Vf2 x).
Definition eP x := ecart kPP kVP (-r1y X0 Y0) (-r2y X0 Y0) (-vp x 4%nat) (-vp x 5%nat) (Vp1 x) (Vp2 x).
Definition iF x := im_ aF1 aF2 (sqrt Y0) 0 (vf x 6%nat) (vf x 7%nat) (Vf1 x) (Vf2 x). Definition rF x := re_ aF1 aF2 (sqrt Y0) 0 (vf x 6%nat) (vf x 7%nat) (Vf1 x) (Vf2 x).
Definition iP x := im_ aP1 aP2 (-r1y X0 Y0) (-r2y X0 Y0) (-vp x 4%nat) (-vp x 5%nat) (Vp1 x) (Vp2 x). Definition rP x := re_ aP1 aP2 (-r1y X0 Y0) (-r2y X0 Y0) (-vp x 4%nat) (-vp x 5%nat) (Vp1 x) (Vp2 x).
Lemma ct_all z : ct (fun z => eF (xx z)) z /\ ct (fun z => eP (xx z)) z /\ ct (fun z => iF (xx z)) z /\ ct (fun z => iP (xx z)) z.
Proof. destruct (ct_v z 4 ltac:(lia)) as [f4 p4]. destruct (ct_v z 5 ltac:(lia)) as [f5 p5]. destruct (ct_v z 6 ltac:(lia)) as [f6 p6]. destruct (ct_v z 7 ltac:(lia)) as [f7 p7]. apply ct_opp in p4,p5,p6,p7.
 assert (Cm: forall a f, ct f z -> ct (fun z => a*f z) z) by (intros a f F; apply (ct_mult (fun _ => a) f); auto; apply ct_c).
 assert (V1: ct (fun z => Vf1 (xx z)) z) by (apply Cm; apply ct_minus; auto). assert (V2: ct (fun z => Vf2 (xx z)) z) by (apply Cm; apply ct_minus; auto). assert (V3: ct (fun z => Vp1 (xx z)) z) by (apply Cm; apply ct_minus; auto). assert (V4: ct (fun z => Vp2 (xx z)) z) by (apply Cm; apply ct_minus; auto).
 assert (Ec: forall kP kV b1 b2 u1 u2 V1 V2, ct u1 z -> ct u2 z -> ct V1 z -> ct V2 z -> ct (fun z => ecart kP kV b1 b2 (u1 z) (u2 z) (V1 z) (V2 z)) z). { intros. unfold ecart. apply ct_minus. apply ct_plus; now apply ct_sq. apply Cm. apply ct_plus; apply Cm; apply ct_plus; now apply ct_sq. }
 assert (Im: forall a1 a2 b1 b2 u1 u2 V1 V2, ct u1 z -> ct u2 z -> ct V1 z -> ct V2 z -> ct (fun z => im_ a1 a2 b1 b2 (u1 z) (u2 z) (V1 z) (V2 z)) z). { intros. unfold im_. apply ct_minus; (apply (ct_mult (fun z => _) (fun _ => _)); [|apply ct_c]). apply ct_minus; now apply ct_mult. apply ct_plus; now apply ct_mult. }
 split; [|split; [|split]]. now apply Ec. now apply Ec. now apply Im. now apply Im. Qed.
(* ce que l'on sait de chaque mouvement de la famille : les deux signes sont les bons, et les quatre conditions changent de signe d'un bord a l'autre de la boite *)
Lemma avenir z : let y := yz z in let x := xx z in 0<rF x /\ Rabs (eF x-(y 1%nat-Y0))<=db/2 /\ (y 3%nat = l2-k -> 0<iF x) /\ (y 3%nat = l2+k -> iF x<0).
Proof. intros y x. destruct (Bo y (yz_b z)) as [B0 [[B1 [B2 [_ [_ [B5 _]]]]] [B6 _]]]. destruct (rr m1 m2 m3 sg Hsg _ _ B0) as [_ [Sq _]]. destruct (rr m1 m2 m3 sg Hsg _ _ Hb) as [_ [Sq0 _]].
 destruct (predites m1 m2 m3 eps c K Hc HK Fam No Av Pa et et0 (PrF m2 m3 S2 k) (PrP m1 m2 S1 k) Av2 Pa2 _ _ _ _ _ _ (Fxx z)) as [[q1 [q2 [q3 [q4 [[l [L1_ [-> [-> [-> ->]]]]] [D1 [D2 [D3 D4]]]]]]]] _].
 change (etat m1 m2 m3 eps (Pxy (yz z 0%nat) (yz z 1%nat)) (Pyy (yz z 0%nat) (yz z 1%nat)) (Wxy (yz z 0%nat) (yz z 1%nat)) (Wyy (yz z 0%nat) (yz z 1%nat)) (beF m1 m2 m3 sg S2 (yz z)) (beP m1 m2 m3 sg S1 (yz z))) with x in *. fold y in L1_,D1,D2,D3,D4. rewrite B6 in L1_.
 destruct (centre_f m1 m2 m3 sg M1 M2 M3 (y 0%nat) (y 1%nat)) as [Cx Cy]. assert (N3: 0<m3/(m2+m3)<1) by (split; [apply Rdiv_lt_0_compat; lra|apply Rmult_lt_reg_r with (m2+m3); [lra|unfold Rdiv; rewrite Rmult_assoc,Rinv_l; lra]]). assert (N4: 0<(m2+m3)/MM<1) by (split; [apply Rdiv_lt_0_compat; lra|apply Rmult_lt_reg_r with MM; [lra|unfold Rdiv; rewrite Rmult_assoc,Rinv_l; lra]]).
 set (nn := m3/(m2+m3)) in *. set (mm := (m2+m3)/MM) in *.
 assert (Vv: forall v w W P Z s, mm*(W-nn*P) = s -> Rabs (v-(W-nn*P+nn*Z))<=2*et -> Rabs (w-Z)<=2*et -> Rabs (mm*(v-nn*w)-s)<=4*et).
 { intros v w W P Z s <- H1 H2. replace (mm*(v-nn*w)-mm*(W-nn*P)) with (mm*((v-(W-nn*P+nn*Z))+-nn*(w-Z))) by ring. replace (4*et) with (1*(2*et+1*(2*et))) by ring. apply abm. rewrite Rabs_right; lra. apply ab2; auto. apply abm; auto. rewrite Rabs_Ropp,Rabs_right; lra. }
 assert (Yb := yz_b z). fold y in Yb. destruct Yb as [_ [_ [_ Y3]]].
 destruct (BF (Pxy (y 0%nat) (y 1%nat)) (Pyy (y 0%nat) (y 1%nat)) (sqrt (y 1%nat)) 0 l (vf x 6%nat) (vf x 7%nat) (Vf1 x) (Vf2 x) (4*et)) as [T1 [T2 [T3 T4]]]; auto; try lra.
 - rewrite Rminus_diag_eq,Rabs_R0; lra. - replace (sqrt (y 1%nat)^2+0^2) with (y 1%nat) by (rewrite <- Sq at 1; ring). apply (cote_f m1 m2 m3 sg); auto.
 - unfold Vf1. fold nn mm. eapply Vv; eauto. - unfold Vf2. fold nn mm. eapply Vv; eauto. - replace (l-l2) with ((l-y 3%nat)+(y 3%nat-l2)) by ring. replace (3/2*k) with (k/2+k) by field. now apply ab2.
 - split. exact T1. split. unfold eF. replace (y 1%nat-Y0) with (sqrt (y 1%nat)^2+0^2-(sqrt Y0^2+0^2)). lra. replace (sqrt (y 1%nat)^2+0^2) with (sqrt (y 1%nat)*sqrt (y 1%nat)) by ring. replace (sqrt Y0^2+0^2) with (sqrt Y0*sqrt Y0) by ring. lra. split; intro E; rewrite E in L1_; [now apply T2|now apply T3]. Qed.
Lemma passe z : let y := yz z in let x := xx z in 0<rP x /\ Rabs (eP x-(y 0%nat-X0))<=db/2 /\ (y 2%nat = l1-k -> 0<iP x) /\ (y 2%nat = l1+k -> iP x<0).
Proof. intros y x. destruct (Bo y (yz_b z)) as [B0 [[_ [_ [B3 [B4 [_ [B7 B8]]]]]] [_ B6]]]. destruct (rr m1 m2 m3 sg Hsg _ _ B0) as [Rq _]. destruct (rr m1 m2 m3 sg Hsg _ _ Hb) as [Rq0 _].
 destruct (predites m1 m2 m3 eps c K Hc HK Fam No Av Pa et et0 (PrF m2 m3 S2 k) (PrP m1 m2 S1 k) Av2 Pa2 _ _ _ _ _ _ (Fxx z)) as [_ [q1 [q2 [q3 [q4 [[l [L1_ [-> [-> [-> ->]]]]] [D1 [D2 [D3 D4]]]]]]]]].
 change (etat m1 m2 m3 eps (Pxy (yz z 0%nat) (yz z 1%nat)) (Pyy (yz z 0%nat) (yz z 1%nat)) (Wxy (yz z 0%nat) (yz z 1%nat)) (Wyy (yz z 0%nat) (yz z 1%nat)) (beF m1 m2 m3 sg S2 (yz z)) (beP m1 m2 m3 sg S1 (yz z))) with x in *. fold y in L1_,D1,D2,D3,D4. rewrite B6 in L1_.
 destruct (centre_p m1 m2 m3 sg M1 M2 M3 (y 0%nat) (y 1%nat)) as [Cx Cy]. rewrite (Rplus_comm m1 m2) in Cx,Cy. assert (N3: 0<m1/(m2+m1)<1) by (split; [apply Rdiv_lt_0_compat; lra|apply Rmult_lt_reg_r with (m2+m1); [lra|unfold Rdiv; rewrite Rmult_assoc,Rinv_l; lra]]). replace (m2+m1+m3) with MM in Cx,Cy by ring. assert (N4: 0<(m2+m1)/MM<1) by (split; [apply Rdiv_lt_0_compat; lra|apply Rmult_lt_reg_r with MM; [lra|unfold Rdiv; rewrite Rmult_assoc,Rinv_l; lra]]).
 set (nn := m1/(m2+m1)) in *. set (mm := (m2+m1)/MM) in *.
 assert (Vv: forall v w W P Z s, mm*(P-nn*W) = s -> Rabs (v-(-P-nn*-W+nn*Z))<=2*et -> Rabs (w-Z)<=2*et -> Rabs (mm*(v-nn*w)--s)<=4*et).
 { intros v w W P Z s <- H1 H2. replace (mm*(v-nn*w)--(mm*(P-nn*W))) with (mm*((v-(-P-nn*-W+nn*Z))+-nn*(w-Z))) by ring. replace (4*et) with (1*(2*et+1*(2*et))) by ring. apply abm. rewrite Rabs_right; lra. apply ab2; auto. apply abm; auto. rewrite Rabs_Ropp,Rabs_right; lra. }
 assert (Yb := yz_b z). fold y in Yb. destruct Yb as [_ [_ [Y2 _]]]. assert (Ng: forall a b, Rabs (a-b)<=de -> Rabs (-a--b)<=de) by (intros a b Hab; replace (-a--b) with (-(a-b)) by ring; now rewrite Rabs_Ropp).
 destruct (BP (-Wxy (y 0%nat) (y 1%nat)) (-Wyy (y 0%nat) (y 1%nat)) (-r1y (y 0%nat) (y 1%nat)) (-r2y (y 0%nat) (y 1%nat)) l (-vp x 4%nat) (-vp x 5%nat) (Vp1 x) (Vp2 x) (4*et)) as [T1 [T2 [T3 T4]]]; auto; try lra.
 - replace ((-r1y (y 0%nat) (y 1%nat))^2+(-r2y (y 0%nat) (y 1%nat))^2) with (y 0%nat) by (rewrite <- Rq at 1; ring). replace ((-Wxy (y 0%nat) (y 1%nat))^2+(-Wyy (y 0%nat) (y 1%nat))^2) with (Wxy (y 0%nat) (y 1%nat)^2+Wyy (y 0%nat) (y 1%nat)^2) by ring. rewrite (Rplus_comm m2 m1). apply (cote_p m1 m2 m3 sg); auto.
 - unfold Vp1. fold nn mm. eapply Vv; eauto. - unfold Vp2. fold nn mm. eapply Vv; eauto. - replace (l-l1) with ((l-y 2%nat)+(y 2%nat-l1)) by ring. replace (3/2*k) with (k/2+k) by field. now apply ab2.
 - split. exact T1. split. unfold eP. replace (y 0%nat-X0) with ((-r1y (y 0%nat) (y 1%nat))^2+(-r2y (y 0%nat) (y 1%nat))^2-((-r1y X0 Y0)^2+(-r2y X0 Y0)^2)). lra. transitivity ((r1y (y 0%nat) (y 1%nat)^2+r2y (y 0%nat) (y 1%nat)^2)-(r1y X0 Y0^2+r2y X0 Y0^2)). ring. rewrite Rq,Rq0. reflexivity. split; intro E; rewrite E in L1_; [now apply T2|now apply T3]. Qed.
Theorem annule : exists x, InvF x /\ (eF x = 0 /\ iF x = 0 /\ 0<rF x) /\ (eP x = 0 /\ iP x = 0 /\ 0<rP x).
Proof. set (F := fun z i => match i with 0%nat => eP (xx z) | 1%nat => eF (xx z) | 2%nat => -iP (xx z) | _ => -iF (xx z) end).
 assert (Cf_: forall z i, (i<4)%nat -> ct (fun z => F z i) z). { intros z i Hi. destruct (ct_all z) as [A1 [A2 [A3 A4]]]. apply ct_opp in A3,A4. do 4 (destruct i as [|i]; [assumption|]). lia. }
 destruct (miranda 4 F) as [z [_ Hz]].
 - intros z _ eta He. destruct (ct_fin (fun i z => F z i) z 4 (Cf_ z) eta He) as [r [r0 Hr]]. exists r. split; auto.
 - intros z _ i Hi. pose proof (avenir z) as Q1. pose proof (passe z) as Q2. cbv zeta in Q1,Q2. destruct Q1 as [_ [Q1 [Q3 Q4]]]. destruct Q2 as [_ [Q2 [Q5 Q6]]]. apply ab_ in Q1. apply ab_ in Q2.
   destruct i as [|[|[|[|i]]]]; [| | | |lia]; cbn [F]; cbn [yz] in *; split; intro E; rewrite E in *; rewrite ?cl_0,?cl_1 in *.
   lra. lra. lra. lra.
   + assert (0<iP (xx z)) by (apply Q5; ring). lra. + assert (iP (xx z)<0) by (apply Q6; ring). lra. + assert (0<iF (xx z)) by (apply Q3; ring). lra. + assert (iF (xx z)<0) by (apply Q4; ring). lra.
 - exists (xx z). split. apply Ixx. pose proof (Hz 0%nat ltac:(lia)) as Z0. pose proof (Hz 1%nat ltac:(lia)) as Z1_. pose proof (Hz 2%nat ltac:(lia)) as Z2_. pose proof (Hz 3%nat ltac:(lia)) as Z3_. cbn [F] in *. pose proof (avenir z) as [Q1 _]. pose proof (passe z) as [Q2 _]. cbv zeta in Q1,Q2. repeat split; auto; lra. Qed.
End Cx2.
