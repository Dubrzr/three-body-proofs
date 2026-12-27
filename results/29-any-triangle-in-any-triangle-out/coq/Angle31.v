(* Les six intervalles d'angles couvrent tout le tour ; puis on passe au point equilateral exact, a tous les angles et aux trois faces voisines. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Relie31 Coupe31 Deck31 RotS31 Seg31 Tour31 Cert31 Iso31 Hopf31 Data31 Lagr31. Import ListNotations. Open Scope R_scope.
Lemma cs_b x : 0<=x<=3/2 -> 1-x*x/2<=cos x<=1-x*x/2+x*x*(x*x)/24 /\ x-x*x*x/6<=sin x.
Proof. intro Hx. pose proof PI2_3_2 as P. pose proof PI_RGT_0 as P0.
 destruct (cos_bound x 0 ltac:(lra) ltac:(lra)) as [A B]. destruct (sin_bound x 0 ltac:(lra) ltac:(lra)) as [C _].
 unfold cos_approx,cos_term,sin_approx,sin_term in A,B,C. cbn [sum_f_R0 Nat.mul Nat.add pow fact] in A,B,C. cbn in A,B,C. split; [split|]; [eapply Rle_trans; [|exact A]|eapply Rle_trans; [exact B|]|eapply Rle_trans; [|exact C]]; right; field. Qed.
Lemma enc a b x cb sb : 0<=a<=PI -> 0<=b<=PI -> 0<=x<=3/2 -> cos b = cb -> sin b = sb -> 0<=sb -> cb*cos x-sb*sin x<=cos a -> a<=b+x.
Proof. intros Ha Hb Hx <- <- s0 H. apply Rnot_lt_le. intro N. assert (cos a<cos (b+x)). { apply cos_decreasing_1; lra. } rewrite cos_plus in H0. lra. Qed.
Lemma ac c s f : (0<f)%Z -> (c*c+s*s = f*f)%Z -> (0<=s)%Z -> cos (acos (IZR c/IZR f)) = IZR c/IZR f /\ sin (acos (IZR c/IZR f)) = IZR s/IZR f /\ 0<=acos (IZR c/IZR f)<=PI.
Proof. intros f0 E s0. apply IZR_lt in f0. apply IZR_le in s0. apply (f_equal IZR) in E. rewrite plus_IZR,!mult_IZR in E. set (F := IZR f) in *. set (C := IZR c) in *. set (S := IZR s) in *.
 assert (Q: (C/F)*(C/F)+(S/F)*(S/F) = 1). { replace ((C/F)*(C/F)+(S/F)*(S/F)) with ((C*C+S*S)/(F*F)) by (field; lra). rewrite E. field. lra. } assert (s1': 0<=S/F) by (apply Rmult_le_pos; [exact s0|left; now apply Rinv_0_lt_compat]).
 assert (B: -1<=C/F<=1). { assert (0<=S/F*(S/F)) by (apply Rmult_le_pos; auto). split; apply Rnot_lt_le; intro N. assert (1*1<(-(C/F))*(-(C/F))) by (apply Rmult_le_0_lt_compat; lra). lra. assert (1*1<(C/F)*(C/F)) by (apply Rmult_le_0_lt_compat; lra). lra. }
 split; [now apply cos_acos|]. split; [|apply acos_bound]. rewrite sin_acos by exact B. replace (1-Rsqr (C/F)) with ((S/F)^2) by (unfold Rsqr; lra). now apply sqrt_pow2. Qed.
Definition a0 := acos (21/29). Definition a1 := acos (-5/13). Definition a2 := acos (-20/29). Definition a3 := acos (-45/53). Definition a4 := acos (-35/37). Definition a5 := acos (-112/113).
Lemma A0 : cos a0 = 21/29 /\ sin a0 = 20/29 /\ 0<=a0<=PI. Proof. exact (ac 21 20 29 ltac:(lia) ltac:(lia) ltac:(lia)). Qed.
Lemma A1 : cos a1 = -5/13 /\ sin a1 = 12/13 /\ 0<=a1<=PI. Proof. exact (ac (-5) 12 13 ltac:(lia) ltac:(lia) ltac:(lia)). Qed.
Lemma A2 : cos a2 = -20/29 /\ sin a2 = 21/29 /\ 0<=a2<=PI. Proof. exact (ac (-20) 21 29 ltac:(lia) ltac:(lia) ltac:(lia)). Qed.
Lemma A3 : cos a3 = -45/53 /\ sin a3 = 28/53 /\ 0<=a3<=PI. Proof. exact (ac (-45) 28 53 ltac:(lia) ltac:(lia) ltac:(lia)). Qed.
Lemma A4 : cos a4 = -35/37 /\ sin a4 = 12/37 /\ 0<=a4<=PI. Proof. exact (ac (-35) 12 37 ltac:(lia) ltac:(lia) ltac:(lia)). Qed.
Lemma A5 : cos a5 = -112/113 /\ sin a5 = 15/113 /\ 0<=a5<=PI. Proof. exact (ac (-112) 15 113 ltac:(lia) ltac:(lia) ltac:(lia)). Qed.
Ltac tr x := destruct (cs_b x ltac:(lra)) as [[?u ?v] ?w].
Lemma r0_ : a0<=1.02. Proof. destruct A0 as [c [s b]]. rewrite <- (Rplus_0_l 1.02). apply (enc a0 0 1.02 1 0); try lra. apply cos_0. apply sin_0. rewrite c. tr 1.02. lra. Qed.
Lemma r1_ : a1<=a0+1.35. Proof. destruct A0 as [c [s b]]. destruct A1 as [c' [s' b']]. apply (enc a1 a0 1.35 _ _ b' b ltac:(lra) c s ltac:(lra)). rewrite c'. tr 1.35. lra. Qed.
Lemma r2_ : a2<=a1+0.455. Proof. destruct A1 as [c [s b]]. destruct A2 as [c' [s' b']]. apply (enc a2 a1 0.455 _ _ b' b ltac:(lra) c s ltac:(lra)). rewrite c'. tr 0.455. lra. Qed.
Lemma r3_ : a3<=a2+0.36. Proof. destruct A2 as [c [s b]]. destruct A3 as [c' [s' b']]. apply (enc a3 a2 0.36 _ _ b' b ltac:(lra) c s ltac:(lra)). rewrite c'. tr 0.36. lra. Qed.
Lemma r4_ : a4<=a3+0.345. Proof. destruct A3 as [c [s b]]. destruct A4 as [c' [s' b']]. apply (enc a4 a3 0.345 _ _ b' b ltac:(lra) c s ltac:(lra)). rewrite c'. tr 0.345. lra. Qed.
Lemma r5_ : a5<=a4+0.342. Proof. destruct A4 as [c [s b]]. destruct A5 as [c' [s' b']]. apply (enc a5 a4 0.342 _ _ b' b ltac:(lra) c s ltac:(lra)). rewrite c'. tr 0.342. lra. Qed.
Lemma r6_ : PI-a5<=0+0.159. Proof. destruct A5 as [c [s b]]. apply (enc (PI-a5) 0 0.159 1 0); try lra. apply cos_0. apply sin_0. replace (cos (PI-a5)) with (112/113). 2:{ rewrite cos_minus,cos_PI,sin_PI,c. lra. } tr 0.159. lra. Qed.
Ltac dernier := match goal with |- relS (rv _ (last ?P ?v)) => let p := eval vm_compute in (last P v) in change (last P v) with p; apply rv_relS; [reflexivity|intros [|[|[|e]]] He; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|lia]] end.
Lemma tour1 : exists Mc, 0<=Mc /\ forall dl h psi, 0<=dl -> 0<=h -> 0<=psi<=4*PI -> atteintS 1 1 1 dl h EE (gm 1 1 (rotS psi EE)) (IZR BZ/10^9+Mc*(dl+h)).
Proof. destruct A0 as [c0 [s0 _]]. destruct A1 as [c1 [s1_ _]]. destruct A2 as [c2 [s2_ _]]. destruct A3 as [c3 [s3 _]]. destruct A4 as [c4 [s4 _]]. destruct A5 as [c5 [s5 _]].
 destruct (bon31_ok M0 ta0 tb0 29 3489796 P0 a0 eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) b0) as [m0 [p0 K0]]. apply (bout31 M0 29 _ a0 21 20); auto; reflexivity. dernier.
 destruct (bon31_ok M1 ta1 tb1 13 6607357 P1 a1 eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) b1) as [m1 [p1 K1']]. apply (bout31 M1 13 _ a1 (-5) 12); auto; reflexivity. dernier.
 destruct (bon31_ok M2 ta2 tb2 29 13653246 P2 a2 eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) b2) as [m2 [p2 K2]]. apply (bout31 M2 29 _ a2 (-20) 21); auto; reflexivity. dernier.
 destruct (bon31_ok M3 ta3 tb3 53 17660292 P3 a3 eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) b3) as [m3 [p3 K3]]. apply (bout31 M3 53 _ a3 (-45) 28); auto; reflexivity. dernier.
 destruct (bon31_ok M4 ta4 tb4 37 19864689 P4 a4 eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) b4) as [m4 [p4 K4]]. apply (bout31 M4 37 _ a4 (-35) 12); auto; reflexivity. dernier.
 destruct (bon31_ok M5 ta5 tb5 113 20627403 P5 a5 eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) b5) as [m5 [p5 K5]]. apply (bout31 M5 113 _ a5 (-112) 15); auto; reflexivity. dernier.
 exists (m0+m1+m2+m3+m4+m5). split. lra. intros dl h psi d0 h0 Hp. assert (dh: 0<=dl+h) by lra.
 assert (U: forall m, 0<=m -> m<=m0+m1+m2+m3+m4+m5 -> atteintS 1 1 1 dl h EE (gm 1 1 (rotS psi EE)) (IZR BZ/10^9+m*(dl+h)) -> atteintS 1 1 1 dl h EE (gm 1 1 (rotS psi EE)) (IZR BZ/10^9+(m0+m1+m2+m3+m4+m5)*(dl+h))).
 { intros m _ Hm K. eapply aS_le; [|exact K]. apply Rplus_le_compat_l. now apply Rmult_le_compat_r. }
 pose proof r0_. pose proof r1_. pose proof r2_. pose proof r3_. pose proof r4_. pose proof r5_. pose proof r6_.
 unfold ta0,tb0 in K0. unfold ta1,tb1 in K1'. unfold ta2,tb2 in K2. unfold ta3,tb3 in K3. unfold ta4,tb4 in K4. unfold ta5,tb5 in K5.
 destruct (Rle_dec psi (4*a0+621*3489796/10^9)). apply (U m0); try lra. apply K0; auto; lra.
 destruct (Rle_dec psi (4*a1+90*6607357/10^9)). apply (U m1); try lra. apply K1'; auto; lra.
 destruct (Rle_dec psi (4*a2+44*13653246/10^9)). apply (U m2); try lra. apply K2; auto; lra.
 destruct (Rle_dec psi (4*a3+37*17660292/10^9)). apply (U m3); try lra. apply K3; auto; lra.
 destruct (Rle_dec psi (4*a4+33*19864689/10^9)). apply (U m4); try lra. apply K4; auto; lra.
 apply (U m5); try lra. apply K5; auto; lra. Qed.
