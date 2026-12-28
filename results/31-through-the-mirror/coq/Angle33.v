(* Les intervalles d'angles couvrent tout le tour. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Relie31 Coupe31 Deck31 RotS31 Seg31 Tour31 Cert31 Iso31 Hopf31 Lagr31 Angle31 Data33 Lagr33. Import ListNotations. Open Scope R_scope.
Notation aS := (atteintS 1 1 1).
Definition be_ := acos (24/25). Definition ga_ := acos (15/17). Definition al_ := acos (33/65).
Lemma Be : cos be_ = 24/25 /\ sin be_ = 7/25 /\ 0<=be_<=PI. Proof. exact (ac 24 7 25 ltac:(lia) ltac:(lia) ltac:(lia)). Qed.
Lemma Ga : cos ga_ = 15/17 /\ sin ga_ = 8/17 /\ 0<=ga_<=PI. Proof. exact (ac 15 8 17 ltac:(lia) ltac:(lia) ltac:(lia)). Qed.
Lemma Al : cos al_ = 33/65 /\ sin al_ = 56/65 /\ 0<=al_<=PI. Proof. exact (ac 33 56 65 ltac:(lia) ltac:(lia) ltac:(lia)). Qed.
Ltac tr x := destruct (cs_b x ltac:(lra)) as [[?u ?v] ?w].
Lemma encb a x q : 0<=a<=PI -> 0<=x<=3/2 -> cos a = q -> q<=1-x*x/2 -> x<=a.
Proof. intros Ha Hx E H. pose proof PI2_3_2 as P. apply Rnot_lt_le. intro N. assert (cos x<cos a) by (apply cos_decreasing_1; lra). destruct (cs_b x Hx) as [[u v] w]. lra. Qed.
Lemma be_b : 0.28<=be_<=0.29. Proof. destruct Be as [c [s b]]. split. apply (encb be_ 0.28 _ b ltac:(lra) c). lra. rewrite <- (Rplus_0_l 0.29). apply (enc be_ 0 0.29 1 0); try lra. apply cos_0. apply sin_0. rewrite c. tr 0.29. lra. Qed.
Lemma ga_b : 0.48<=ga_<=0.50. Proof. destruct Ga as [c [s b]]. split. apply (encb ga_ 0.48 _ b ltac:(lra) c). lra. rewrite <- (Rplus_0_l 0.50). apply (enc ga_ 0 0.50 1 0); try lra. apply cos_0. apply sin_0. rewrite c. tr 0.50. lra. Qed.
Lemma PI_b : 3<PI<=3.18.
Proof. pose proof PI2_3_2 as P. split. lra. apply Rnot_lt_le. intro N. assert (D: 0<cos (2*0.795)) by (apply cos_gt_0; lra). rewrite cos_2a_sin in D. destruct (cs_b 0.795 ltac:(lra)) as [_ B]. assert (S: 0.711*0.711<=sin 0.795*sin 0.795) by (apply Rmult_le_compat; lra). lra. Qed.
Lemma al_b : 1.024<=al_<=1.05. Proof. pose proof PI_b as P. destruct Al as [c [s b]]. split.
 - apply Rnot_lt_le. intro N. assert (K: cos (2*0.512)<cos al_) by (apply cos_decreasing_1; lra). rewrite c,cos_2a_cos in K. destruct (cs_b 0.512 ltac:(lra)) as [[B _] _]. assert (S: 0.8689*0.8689<=cos 0.512*cos 0.512) by (apply Rmult_le_compat; lra). lra.
 - rewrite <- (Rplus_0_l 1.05). apply (enc al_ 0 1.05 1 0); try lra. apply cos_0. apply sin_0. rewrite c. tr 1.05. lra. Qed.
Ltac fin33 := match goal with |- relS (rv _ (last ?P ?v)) => let p := eval vm_compute in (last P v) in change (last P v) with p; apply rv_relS; [reflexivity|intros [|[|[|e]]] He; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|lia]] end.
Lemma csn a : cos (-a) = cos a /\ sin (-a) = -sin a. Proof. split; [apply cos_neg|apply sin_neg]. Qed.
Lemma mi_EE : relS (mi EE). Proof. apply mi_relS,EE_relS. Qed.
Lemma an_EE : relS (an EE). Proof. apply an_relS,EE_relS. Qed.
(* la face voisine : un demi-tour du spineur *)
Lemma tourV : exists Mc, 0<=Mc /\ forall dl h psi, 0<=dl -> 0<=h -> 4*(be_-PI)<=psi<=4*be_ -> aS dl h EE (rotS psi (mi EE)) (IZR BZ/10^9+Mc*(dl+h)).
Proof. destruct Be as [c0 [s0 _]]. destruct Ga as [c1 [s1_ _]]. pose proof be_b as Bb. pose proof ga_b as Gb. pose proof PI_b as Pb.
 destruct (bon33_ok (mi EE) MV0 aV0 bV0 25 HV0 PV0 (be_-PI) mi_EE eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) v0) as [m0 [p0 K0]]. { apply (boutV MV0 25 _ (be_-PI) (-24) (-7)); try reflexivity. rewrite cos_minus,cos_PI,sin_PI,c0. lra. rewrite sin_minus,cos_PI,sin_PI,s0. lra. } fin33.
 destruct (bon33_ok (mi EE) MV1 aV1 bV1 17 HV1 PV1 (-(PI/2+ga_)) mi_EE eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) v1) as [m1 [p1 K1']]. { apply (boutV MV1 17 _ (-(PI/2+ga_)) (-8) (-15)); try reflexivity. rewrite cos_neg,cos_plus,cos_PI2,sin_PI2,s1_. lra. rewrite sin_neg,sin_plus,cos_PI2,sin_PI2,c1. lra. } fin33.
 destruct (bon33_ok (mi EE) MV2 aV2 bV2 17 HV2 PV2 (-ga_) mi_EE eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) v2) as [m2 [p2 K2]]. { apply (boutV MV2 17 _ (-ga_) 15 (-8)); try reflexivity. rewrite cos_neg,c1. lra. rewrite sin_neg,s1_. lra. } fin33.
 destruct (bon33_ok (mi EE) MV3 aV3 bV3 25 HV3 PV3 be_ mi_EE eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) v3) as [m3 [p3 K3]]. { apply (boutV MV3 25 _ be_ 24 7); try reflexivity. exact c0. exact s0. } fin33.
 exists (m0+m1+m2+m3). split. lra. intros dl h psi d0 h0 Hp. assert (dh: 0<=dl+h) by lra.
 assert (U: forall m, 0<=m -> m<=m0+m1+m2+m3 -> aS dl h EE (rotS psi (mi EE)) (IZR BZ/10^9+m*(dl+h)) -> aS dl h EE (rotS psi (mi EE)) (IZR BZ/10^9+(m0+m1+m2+m3)*(dl+h))).
 { intros m _ Hm K. eapply aS_le; [|exact K]. apply Rplus_le_compat_l. now apply Rmult_le_compat_r. }
 unfold aV0,bV0,HV0 in K0. unfold aV1,bV1,HV1 in K1'. unfold aV2,bV2,HV2 in K2. unfold aV3,bV3,HV3 in K3.
 destruct (Rle_dec psi (4*(be_-PI)+3.6)). apply (U m0); try lra. apply K0; auto; lra.
 destruct (Rle_dec psi (4*(-(PI/2+ga_))+5)). apply (U m1); try lra. apply K1'; auto; lra.
 destruct (Rle_dec psi (4*(-ga_)+1.3)). apply (U m2); try lra. apply K2; auto; lra.
 apply (U m3); try lra. apply K3; auto; lra. Qed.
(* la face opposee : un tour complet du spineur *)
Lemma tourA : exists Mc, 0<=Mc /\ forall dl h psi, 0<=dl -> 0<=h -> -2<=psi<=8*PI-2 -> aS dl h EE (rotS psi (an EE)) (IZR BZ/10^9+Mc*(dl+h)).
Proof. destruct Al as [c [s _]]. pose proof al_b as Ab. pose proof PI_b as Pb.
 destruct (bon33_ok (an EE) MA0 aA0 bA0 25 HA0 PA0 0 an_EE eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) u0) as [m0 [p0 K0]]. { apply (boutA MA0 25 _ 0 25 0); try reflexivity. rewrite cos_0. lra. rewrite sin_0. lra. } fin33.
 destruct (bon33_ok (an EE) MA1 aA1 bA1 65 HA1 PA1 al_ an_EE eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) u1) as [m1 [p1 K1']]. { apply (boutA MA1 65 _ al_ 33 56); try reflexivity. exact c. exact s. } fin33.
 destruct (bon33_ok (an EE) MA2 aA2 bA2 65 HA2 PA2 (PI-al_) an_EE eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) u2) as [m2 [p2 K2]]. { apply (boutA MA2 65 _ (PI-al_) (-33) 56); try reflexivity. rewrite cos_minus,cos_PI,sin_PI,c. lra. rewrite sin_minus,cos_PI,sin_PI,s. lra. } fin33.
 destruct (bon33_ok (an EE) MA3 aA3 bA3 25 HA3 PA3 PI an_EE eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) u3) as [m3 [p3 K3]]. { apply (boutA MA3 25 _ PI (-25) 0); try reflexivity. rewrite cos_PI. lra. rewrite sin_PI. lra. } fin33.
 destruct (bon33_ok (an EE) MA4 aA4 bA4 65 HA4 PA4 (PI+al_) an_EE eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) u4) as [m4 [p4 K4]]. { apply (boutA MA4 65 _ (PI+al_) (-33) (-56)); try reflexivity. rewrite cos_plus,cos_PI,sin_PI,c. lra. rewrite sin_plus,cos_PI,sin_PI,s. lra. } fin33.
 destruct (bon33_ok (an EE) MA5 aA5 bA5 65 HA5 PA5 (2*PI-al_) an_EE eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) u5) as [m5 [p5 K5]]. { apply (boutA MA5 65 _ (2*PI-al_) 33 (-56)); try reflexivity. rewrite cos_minus,cos_2PI,sin_2PI,c. lra. rewrite sin_minus,cos_2PI,sin_2PI,s. lra. } fin33.
 exists (m0+m1+m2+m3+m4+m5). split. lra. intros dl h psi d0 h0 Hp. assert (dh: 0<=dl+h) by lra.
 assert (U: forall m, 0<=m -> m<=m0+m1+m2+m3+m4+m5 -> aS dl h EE (rotS psi (an EE)) (IZR BZ/10^9+m*(dl+h)) -> aS dl h EE (rotS psi (an EE)) (IZR BZ/10^9+(m0+m1+m2+m3+m4+m5)*(dl+h))).
 { intros m _ Hm K. eapply aS_le; [|exact K]. apply Rplus_le_compat_l. now apply Rmult_le_compat_r. }
 unfold aA0,bA0,HA0 in K0. unfold aA1,bA1,HA1 in K1'. unfold aA2,bA2,HA2 in K2. unfold aA3,bA3,HA3 in K3. unfold aA4,bA4,HA4 in K4. unfold aA5,bA5,HA5 in K5.
 destruct (Rle_dec psi 2.4). apply (U m0); try lra. apply K0; auto; lra.
 destruct (Rle_dec psi (4*al_+2.59)). apply (U m1); try lra. apply K1'; auto; lra.
 destruct (Rle_dec psi (4*(PI-al_)+2.5)). apply (U m2); try lra. apply K2; auto; lra.
 destruct (Rle_dec psi (4*PI+2.5)). apply (U m3); try lra. apply K3; auto; lra.
 destruct (Rle_dec psi (4*(PI+al_)+2.59)). apply (U m4); try lra. apply K4; auto; lra.
 apply (U m5); try lra. apply K5; auto; lra. Qed.
