(* Le dernier trajet, seconde partie : mouvement pour tous les temps, vitesses finales, et le theorem de depart de la recurrence. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot Prog26 Outil26 Kep Cote Cote2 Demi Passage27 Flot26 Fam26 Leg27 Vol27 Lip27 Reg27 Fut27 Outil27 Pas27 Base27. Import ListNotations. Open Scope R_scope.
Section Inf.
Variables m1 m2 m3 eps c K : R. Variable In : vec->Prop.
Hypotheses (c0 : 0<c) (K0 : 0<=K) (e0 : 0<=eps) (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Hypothesis No : forall x, In x -> c<=nr (x 0%nat) (x 1%nat) /\ c<=nr (x 2%nat) (x 3%nat) /\ c<=nr (x 0%nat-x 2%nat) (x 1%nat-x 3%nat) /\ forall i, (i<8)%nat -> Rabs (x i)<=K.
Hypothesis Av : forall x, In x -> forall T0 f, SolV m1 m2 m3 eps T0 f -> (forall i, (i<8)%nat -> f 0 i = x i) -> BorneV c K T0 f.
Notation vo := (vol m1 m2 m3 eps).
Lemma ex_H H : 0<H -> exists h, 0<h /\ forall x, In x -> exists f, svq f (-h) H /\ eqd 14 (f 0) (x14 eps m1 m2 m3 x) /\ (forall t, 0<=t<H -> forall i, (i<14)%nat -> vo x t i = f t i).
Proof. intro H0. apply (vol_ex m1 m2 m3 eps c K H In c0 K0 H0 e0 M1 M2 M3 No). intros x Ix T0 f _. now apply Av. Qed.
Theorem infini x : In x -> exists h f, 0<h /\ (forall B, svq f (-h) B) /\ eqd 14 (f 0) (x14 eps m1 m2 m3 x) /\ forall t, 0<=t -> forall i, (i<14)%nat -> f t i = vo x t i.
Proof. intro Ix. destruct (ex_H 1 ltac:(lra)) as [h [h0 E1]]. destruct (E1 x Ix) as [f1 [S1 [F1 V1]]]. exists h,(fun t => if Rle_dec t (1/2) then f1 t else vo x t). split; auto. split; [|split].
 - intro B. set (B' := Rabs B+2). assert (B1: B<=B') by (unfold B'; pose proof (Rle_abs B); lra). assert (B2: 2<=B') by (unfold B'; pose proof (Rabs_pos B); lra). apply (sv_inc 14 p_pl oq_ _ (-h) B'); try lra. destruct (ex_H B' ltac:(lra)) as [h2 [h20 E2]]. destruct (E2 x Ix) as [f2 [S2 [F2 V2]]].
   destruct (sv_colle 14 p_pl oq_ Oq_ Oqo Pq_ f1 f2 (1/2) (-h) B' (1/4) ltac:(lra) ltac:(lra)) as [k [Sk [K1 K2]]]. eapply sv_inc; [| |exact S1]; lra. eapply sv_inc; [| |exact S2]; lra. intros i Hi. rewrite <- V1,<- V2 by (auto; lra). auto.
   apply (sv_ext 14 p_pl oq_ Oq_ Oqo Pq_ k); auto. intros t Ht i Hi. destruct (Rle_dec t (1/2)). now rewrite K1. rewrite K2 by lra. rewrite V2 by (auto; lra). auto.
 - intros i Hi. destruct (Rle_dec 0 (1/2)); [|lra]. now apply F1.
 - intros t Ht i Hi. destruct (Rle_dec t (1/2)); auto. rewrite V1 by (auto; lra). auto. Qed.
Variable Ks : R. Hypothesis Ks0 : 0<=Ks.
Hypothesis Ta : forall x, In x -> forall s t i, 2<=s<=t -> (4<=i<8)%nat -> Rabs (vo x t i-vo x s i)<=Ks/s.
Definition vin (x:vec) : vec := fun i => li (fun t => vo x t (4+i)%nat).
Lemma vin_ x s i : In x -> 2<=s -> (i<4)%nat -> Rabs (vin x i-vo x s (4+i)%nat)<=Ks/s.
Proof. intros Ix Hs Hi. apply (li_ (fun t => vo x t (4+i)%nat) Ks Ks0); auto. intros a b Hab. apply Ta; auto. lia. Qed.
Lemma decr h : 0<h -> exists s, 2<=s /\ Ks/s<=h.
Proof. intro Hh. exists (2+Ks/h). assert (0<=Ks/h) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; auto]). split. lra. apply Rmult_le_reg_r with (2+Ks/h). lra. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. replace (h*(2+Ks/h)) with (2*h+Ks) by (field; lra). lra. Qed.
Theorem vin_c i : (i<4)%nat -> cs In (fun x => vin x i).
Proof. intros Hi x Ix h Hh. destruct (decr (h/3) ltac:(lra)) as [s [s2 Hs]]. destruct (vol_lip m1 m2 m3 eps c K (s+1) In c0 K0 ltac:(lra) e0 M1 M2 M3 No (fun x Ix T0 f _ => Av x Ix T0 f) s ltac:(lra)) as [L [L0 HL]]. exists (h/3/(L+1)). assert (d0: 0<h/3/(L+1)) by (apply Rdiv_lt_0_compat; lra). split; auto. intros y Iy Hy.
 pose proof (vin_ x s i Ix s2 Hi) as A1. pose proof (vin_ y s i Iy s2 Hi) as A2. pose proof (HL y x _ Iy Ix (Rlt_le _ _ d0) Hy s ltac:(lra) (4+i)%nat ltac:(lia)) as A3. assert (Ld: L*(h/3/(L+1))<=h/3). { apply Rle_trans with ((L+1)*(h/3/(L+1))). apply Rmult_le_compat_r; lra. right. field. lra. }
 replace (vin y i-vin x i) with ((vin y i-vo y s (4+i)%nat)+(vo y s (4+i)%nat-vo x s (4+i)%nat)+-(vin x i-vo x s (4+i)%nat)) by ring. replace h with (h/3+h/3+h/3) by field. apply ab2; [apply ab2|rewrite Rabs_Ropp]; lra. Qed.
Theorem arrive x T r cc ss : In x -> 0<r -> cc^2+ss^2 = 1 -> (forall i, (i<4)%nat -> vin x i = tour r cc ss T i) -> Arrive m1 m2 m3 eps x T.
Proof. intros Ix Hr Hcs E. destruct (infini x Ix) as [h [f [h0 [Sf [Ef Vf]]]]]. exists h,f,r,cc,ss. split; auto. split; auto. split; auto. split; auto. intros i Hi. rewrite <- (E i Hi).
 assert (R1: forall t, 2<=t -> Rabs (vin x i-f t (4+i)%nat)<=Ks/t) by (intros t Ht; rewrite Vf by (try lia; lra); now apply vin_). split.
 - intros e He. destruct (decr e He) as [s [s2 Hs]]. exists s. intros t Ht. rewrite Rabs_minus_sym. eapply Rle_trans. apply R1. lra. eapply Rle_trans; [|exact Hs]. unfold Rdiv. apply Rmult_le_compat_l; auto. apply Rinv_le_contravar; lra.
 - apply (moy' (fun t => f t i) (fun t => f t (4+i)%nat) (vin x i) Ks); auto. intros t Ht. pose proof (svq_1 f _ _ (Sf (t+1)) t ltac:(lra) i ltac:(lia)) as D. revert i Hi E R1 D. intros i Hi _ _ D. do 4 (destruct i as [|i]; [exact D|]). lia. Qed.
End Inf.
Section Ba.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Mb := (m2+m3). Notation MM := (m1+m2+m3). Notation nu := (m3/(m2+m3)).
Notation va_ := (va m1 m2 m3).
Definition sov (z:vec) : vec := fun i => so m2 m3 z (z 8%nat) (4+i)%nat.
Lemma tour_im r c s T v : c^2+s^2 = 1 -> im_ (tour r c s T 2) (tour r c s T 3) (va_ (tour r c s T 0) (tour r c s T 2)) (va_ (tour r c s T 1) (tour r c s T 3)) (v 2%nat) (v 3%nat) (va_ (v 0%nat) (v 2%nat)) (va_ (v 1%nat) (v 3%nat)) = r^2*imz m1 m2 m3 v T.
Proof. intro H. unfold imz. cbn [tour]. assert (V1: va_ (r*(c*T 0%nat-s*T 1%nat)) (r*(c*T 2%nat-s*T 3%nat)) = r*(c*va_ (T 0%nat) (T 2%nat)-s*va_ (T 1%nat) (T 3%nat))) by (unfold va; ring). assert (V2: va_ (r*(s*T 0%nat+c*T 1%nat)) (r*(s*T 2%nat+c*T 3%nat)) = r*(s*va_ (T 0%nat) (T 2%nat)+c*va_ (T 1%nat) (T 3%nat))) by (unfold va; ring). rewrite V1,V2.
 generalize (va_ (T 0%nat) (T 2%nat)) (va_ (T 1%nat) (T 3%nat)) (va_ (v 0%nat) (v 2%nat)) (va_ (v 1%nat) (v 3%nat)). intros b1 b2 V W. unfold im_. transitivity (r^2*(c^2+s^2)*((v 3%nat*V-v 2%nat*W)*(T 2%nat*b1+T 3%nat*b2)-(v 2%nat*V+v 3%nat*W)*(T 3%nat*b1-T 2%nat*b2))). ring. rewrite H. ring. Qed.
Lemma tour_re r c s T : c^2+s^2 = 1 -> rez m1 m2 m3 (tour r c s T) T = r^2*((T 2%nat^2+T 3%nat^2)*n2 m1 m2 m3 T).
Proof. intro H. unfold rez,n2. cbn [tour]. assert (V1: va_ (r*(c*T 0%nat-s*T 1%nat)) (r*(c*T 2%nat-s*T 3%nat)) = r*(c*va_ (T 0%nat) (T 2%nat)-s*va_ (T 1%nat) (T 3%nat))) by (unfold va; ring). assert (V2: va_ (r*(s*T 0%nat+c*T 1%nat)) (r*(s*T 2%nat+c*T 3%nat)) = r*(s*va_ (T 0%nat) (T 2%nat)+c*va_ (T 1%nat) (T 3%nat))) by (unfold va; ring). rewrite V1,V2.
 generalize (va_ (T 0%nat) (T 2%nat)) (va_ (T 1%nat) (T 3%nat)). intros b1 b2. unfold re_. transitivity (r^2*(c^2+s^2)*((T 2%nat^2+T 3%nat^2)*(b1^2+b2^2))). ring. rewrite H. ring. Qed.
Theorem base Y1 Y2 Q1 Q2 lc D0 T r0 cc ss : 0<Q1^2+Q2^2 -> lc<>0 -> 0<D0 ->
 (forall t, 0<=t -> 8*D0*(1+t)<=nr (al1 m2 m3 Q1 Q2 Y1 Y1 lc t) (al2 m2 m3 Q1 Q2 Y2 Y2 lc t) /\ 8*D0*(1+t)<=nr (al1 m2 m3 Q1 Q2 Y1 Y1 lc t-bl1 m2 m3 Q1 Q2 lc t) (al2 m2 m3 Q1 Q2 Y2 Y2 lc t-bl2 m2 m3 Q1 Q2 lc t)) ->
 0<r0 -> cc^2+ss^2 = 1 -> 0<n2 m1 m2 m3 T -> (forall i, (i<4)%nat -> so m2 m3 (ide Y1 Y2 Q1 Q2) lc (4+i) = tour r0 cc ss T i) -> Fut m1 m2 m3 Y1 Y2 Q1 Q2 lc T (pho m1 m2 m3 T).
Proof. intros HQ Hlc HD Geo Hr0 Hcs Hn2 Hid. set (id := ide Y1 Y2 Q1 Q2) in *.
 assert (Hz': exists r0, 0<r0 /\ forall tau t, Rabs (tau-1)<=r0 -> 0<=t -> (fun _ => True) (tau*t) -> (fun _:R => True) t) by (exists 1; split; [lra|auto]).
 destruct (leg m1 m2 m3 M1 M2 M3 Q1 Q2 Y1 Y2 lc D0 HQ Hlc HD (fun _ => True) (fun _ => True) (fun _ _ => I) 2 ltac:(lra) Hz' (fun t H _ => Geo t H)) as [S [k0 [k00 LEG]]].
 set (L := Rabs lc+k0+2). pose proof (Rabs_pos lc) as lcp_. assert (HL: 0<=L) by (unfold L; lra). assert (o: 1<=1) by lra. set (z0 := mk id lc). assert (r02: 0<r0^2) by now apply pow_lt. assert (Mb0: 0<Mb) by lra.
 assert (So: forall i, (i<4)%nat -> LB 9 (Rg Y1 Y2 Q1 Q2 L 1) (fun z => sov z i)) by (intros i Hi; unfold sov; apply LB_so; auto; lia).
 assert (GiL: LB 9 (Rg Y1 Y2 Q1 Q2 L 1) (fun z => imz m1 m2 m3 (sov z) T) /\ LB 9 (Rg Y1 Y2 Q1 Q2 L 1) (fun z => rez m1 m2 m3 (sov z) T)). { unfold imz,rez,im_,re_,va. split; repeat first [apply LB_c|apply So; lia|apply LB_plus|apply LB_minus|apply LB_opp|apply LB_mult]; try exact n9. } destruct GiL as [GiL GrL].
 set (Gr0 := rez m1 m2 m3 (sov z0) T). assert (Sz0: forall i, (i<4)%nat -> sov z0 i = tour r0 cc ss T i) by (intros i Hi; rewrite <- (Hid i Hi); revert i Hi; apply c4; reflexivity).
 assert (Ext: forall v v', (forall i, (i<4)%nat -> v i = v' i) -> imz m1 m2 m3 v T = imz m1 m2 m3 v' T /\ rez m1 m2 m3 v T = rez m1 m2 m3 v' T) by (intros v v' H; unfold imz,rez; rewrite !H by lia; auto).
 assert (idu: tour r0 cc ss T 2^2+tour r0 cc ss T 3^2 = Q1^2+Q2^2). { rewrite <- !Hid by lia. unfold id. cbn [Nat.add]. rewrite so_n by auto. reflexivity. }
 assert (Tu: r0^2*(T 2%nat^2+T 3%nat^2) = Q1^2+Q2^2). { rewrite <- idu. cbn [tour]. transitivity (r0^2*((T 2%nat^2+T 3%nat^2)*(cc^2+ss^2))). rewrite Hcs. ring. ring. }
 assert (Gr00: 0<Gr0). { unfold Gr0. rewrite (proj2 (Ext _ _ Sz0)),tour_re by auto. rewrite <- Rmult_assoc,Tu. now apply Rmult_lt_0_compat. }
 destruct (LB_petit 9 _ _ GrL (Gr0/4) ltac:(lra)) as [d1 [d10 Hd1]].
 (* la troisieme vitesse *)
 set (b1 := va_ Y1 Q1). set (b2 := va_ Y2 Q2). assert (Vs: forall l, va_ (so m2 m3 id l 4) (so m2 m3 id l 6) = b1 /\ va_ (so m2 m3 id l 5) (so m2 m3 id l 7) = b2) by (intro l; destruct (va_so m1 m2 m3 id l) as [E1 E2]; split; [exact E1|exact E2]).
 assert (Hb: 0<b1^2+b2^2). { destruct (Vs lc) as [E1 E2]. pose proof (Hid 0%nat ltac:(lia)) as I0. pose proof (Hid 1%nat ltac:(lia)) as I1. pose proof (Hid 2%nat ltac:(lia)) as I2. pose proof (Hid 3%nat ltac:(lia)) as I3. cbn [Nat.add] in I0,I1,I2,I3. rewrite I0,I2 in E1. rewrite I1,I3 in E2. rewrite <- E1,<- E2. cbn [tour]. replace (va_ (r0*(cc*T 0%nat-ss*T 1%nat)) (r0*(cc*T 2%nat-ss*T 3%nat))^2+va_ (r0*(ss*T 0%nat+cc*T 1%nat)) (r0*(ss*T 2%nat+cc*T 3%nat))^2) with (r0^2*(cc^2+ss^2)*n2 m1 m2 m3 T) by (unfold n2,va; ring). rewrite Hcs,Rmult_1_r. now apply Rmult_lt_0_compat. }
 destruct (face Mb Q1 Q2 b1 b2 lc Mb0 HQ Hb) as [kf [kf0 HF]]. set (k := Rmin (Rmin k0 kf) (Rmin (d1/2) 1)). assert (Kk: 0<k /\ k<=k0 /\ k<=kf /\ k<=d1/2 /\ k<=1). { unfold k. pose proof (Rmin_l (Rmin k0 kf) (Rmin (d1/2) 1)). pose proof (Rmin_r (Rmin k0 kf) (Rmin (d1/2) 1)). pose proof (Rmin_l k0 kf). pose proof (Rmin_r k0 kf). pose proof (Rmin_l (d1/2) 1). pose proof (Rmin_r (d1/2) 1). split. repeat apply Rmin_glb_lt; lra. lra. } destruct Kk as [k_0 [k_1 [k_2 [k_3 k_4]]]]. clearbody k.
 destruct (HF (3*k/4) ltac:(lra)) as [mu [mu0 Hmu]]. clear HF. set (mu' := mu/r0^2). assert (mu'0: 0<mu') by (now apply Rdiv_lt_0_compat).
 assert (Face: forall l, (k/2-k/8<=l-lc<=k+k/8 -> imz m1 m2 m3 (sov (mk id l)) T<= -mu') /\ (-(k+k/8)<=l-lc<= -(k/2-k/8) -> mu'<=imz m1 m2 m3 (sov (mk id l)) T)).
 { intro l. assert (E: im_ (Z1 Mb Q1 Q2 lc) (Z2 Mb Q1 Q2 lc) b1 b2 (Z1 Mb Q1 Q2 l) (Z2 Mb Q1 Q2 l) b1 b2 = r0^2*imz m1 m2 m3 (sov (mk id l)) T). { rewrite <- (tour_im r0 cc ss T (sov (mk id l)) Hcs). rewrite <- !Hid by lia. cbn [Nat.add]. destruct (Vs lc) as [-> ->]. destruct (Vs l) as [E1 E2]. change (sov (mk id l) 0%nat) with (so m2 m3 id l 4). change (sov (mk id l) 1%nat) with (so m2 m3 id l 5). change (sov (mk id l) 2%nat) with (so m2 m3 id l 6). change (sov (mk id l) 3%nat) with (so m2 m3 id l 7). rewrite E1,E2. reflexivity. }
   destruct (Hmu l) as [F1 F2]. rewrite E in F1,F2. assert (Em: r0^2*mu' = mu) by (unfold mu'; field; lra). split; intro H.
   - assert (Q: r0^2*imz m1 m2 m3 (sov (mk id l)) T<= -mu) by (apply F2; apply ab_; lra). apply Rmult_le_reg_l with (r0^2); auto. lra.
   - assert (Q: mu<=r0^2*imz m1 m2 m3 (sov (mk id l)) T) by (apply F1; apply ab_; lra). apply Rmult_le_reg_l with (r0^2); auto. lra. }
 destruct (LB_petit 9 _ _ GiL (mu'/4) ltac:(lra)) as [d2 [d20 Hd2]].
 (* etats separes *)
 set (d0 := Rmin (nr Q1 Q2) (8*D0)). assert (d00: 0<d0) by (apply Rmin_glb_lt; [now apply nr_p|lra]). pose proof (Rmin_l (nr Q1 Q2) (8*D0)) as da. pose proof (Rmin_r (nr Q1 Q2) (8*D0)) as db. fold d0 in da,db.
 destruct (Geo 0 ltac:(lra)) as [G1 G2]. assert (Zz0: al1 m2 m3 Q1 Q2 Y1 Y1 lc 0 = Y1 /\ al2 m2 m3 Q1 Q2 Y2 Y2 lc 0 = Y2 /\ bl1 m2 m3 Q1 Q2 lc 0 = -Q1 /\ bl2 m2 m3 Q1 Q2 lc 0 = -Q2) by (unfold al1,al2,bl1,bl2; destruct (Rle_dec 0 1); [repeat split; ring|lra]). destruct Zz0 as [g1 [g2 [g3 g4]]]. rewrite g1,g2 in G1. rewrite g1,g2,g3,g4 in G2. replace (Y1--Q1) with (Y1+Q1) in G2 by ring. replace (Y2--Q2) with (Y2+Q2) in G2 by ring.
 destruct (sepx Y1 Y2 Q1 Q2 d0 d00 ltac:(lra) da ltac:(lra)) as [rs [N [rs0 [N0 SX]]]]. clear g1 g2 g3 g4 G1 G2.
 destruct (LEG (k/8) ltac:(lra)) as [rho0 [[rh0 rh1] LEG2]]. clear LEG. set (rho := Rmin (Rmin rho0 rs) (Rmin (Rmin d1 d2) 1)). assert (Rh: 0<rho /\ rho<=rho0 /\ rho<=rs /\ rho<=d1 /\ rho<=d2 /\ rho<=1). { unfold rho. pose proof (Rmin_l (Rmin rho0 rs) (Rmin (Rmin d1 d2) 1)). pose proof (Rmin_r (Rmin rho0 rs) (Rmin (Rmin d1 d2) 1)). pose proof (Rmin_l rho0 rs). pose proof (Rmin_r rho0 rs). pose proof (Rmin_l (Rmin d1 d2) 1). pose proof (Rmin_r (Rmin d1 d2) 1). pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2). split. repeat apply Rmin_glb_lt; lra. lra. } destruct Rh as [rho00 [rho1 [rho2 [rho3 [rho4 rho5]]]]]. clearbody rho.
 assert (Pm: forall r' x, rho<=r' -> pres rho x id -> pres r' x id) by (intros r' x H P i Hi; specialize (P i Hi); lra).
 exists S,rho,k. split; auto. split; auto.
 (* une boite pour les fins *)
 destruct (LB_fam_b 9 _ (fun i z => sov z i) 4 So) as [Ms [Ms0 HMs]]. set (NT := Rabs (T 0%nat)+Rabs (T 1%nat)+Rabs (T 2%nat)+Rabs (T 3%nat)). assert (HNT: 0<=NT /\ forall i, (i<4)%nat -> Rabs (T i)<=NT). { pose proof (Rabs_pos (T 0%nat)). pose proof (Rabs_pos (T 1%nat)). pose proof (Rabs_pos (T 2%nat)). pose proof (Rabs_pos (T 3%nat)). split. unfold NT; lra. apply c4; unfold NT; lra. } destruct HNT as [NT0 HNT].
 set (Nb_ := Ms+NT+N+2). assert (Nb0: 0<=Nb_) by (unfold Nb_; lra). destruct (lip3 m1 m2 m3 Nb_ Nb0) as [C [C0 HC]]. split.
 { intros e He. exists (e/(C+1)). assert (q: 0<e/(C+1)) by (apply Rdiv_lt_0_compat; lra). split; auto. intros x y Px Py Hxy. unfold pho. destruct (HC (fin x) (fin y) T T (e/(C+1))) as [_ [_ H]].
   - intros i Hi. destruct (SX x (Pm rs x rho2 Px)) as [_ [_ [_ Bx]]]. destruct (SX y (Pm rs y rho2 Py)) as [_ [_ [_ By]]]. specialize (Bx (4+i)%nat ltac:(lia)). specialize (By (4+i)%nat ltac:(lia)). specialize (HNT i Hi). unfold fin,Nb_. repeat split; lra.
   - intros i Hi. split. unfold fin. apply Hxy. lia. rewrite Rminus_diag_eq,Rabs_R0; auto; lra.
   - eapply Rle_trans. exact H. apply Rle_trans with ((C+1)*(e/(C+1))). apply Rmult_le_compat_r; lra. right. field. lra. }
 intros err Herr. set (h := Rmin (Rmin 1 (err/(C+1))) (Rmin (mu'/4/(C+1)) (Gr0/4/(C+1)))). assert (Hh: 0<h /\ h<=1 /\ C*h<=err /\ C*h<=mu'/4 /\ C*h<=Gr0/4).
 { unfold h. assert (q1: 0<err/(C+1)) by (apply Rdiv_lt_0_compat; lra). assert (q2: 0<mu'/4/(C+1)) by (apply Rdiv_lt_0_compat; lra). assert (q3: 0<Gr0/4/(C+1)) by (apply Rdiv_lt_0_compat; lra). pose proof (Rmin_l (Rmin 1 (err/(C+1))) (Rmin (mu'/4/(C+1)) (Gr0/4/(C+1)))) as a1. pose proof (Rmin_r (Rmin 1 (err/(C+1))) (Rmin (mu'/4/(C+1)) (Gr0/4/(C+1)))) as a2. pose proof (Rmin_l 1 (err/(C+1))) as a3. pose proof (Rmin_r 1 (err/(C+1))) as a4. pose proof (Rmin_l (mu'/4/(C+1)) (Gr0/4/(C+1))) as a5. pose proof (Rmin_r (mu'/4/(C+1)) (Gr0/4/(C+1))) as a6. set (hh := Rmin (Rmin 1 (err/(C+1))) (Rmin (mu'/4/(C+1)) (Gr0/4/(C+1)))) in *. assert (p: 0<hh) by (unfold hh; repeat apply Rmin_glb_lt; lra).
   assert (G: forall v, hh<=v/(C+1) -> C*hh<=v). { intros v Hv. apply Rle_trans with ((C+1)*(v/(C+1))). apply Rle_trans with ((C+1)*hh). apply Rmult_le_compat_r; lra. apply Rmult_le_compat_l; lra. right. field. lra. } split; auto. split. lra. repeat split; apply G; lra. }
 destruct Hh as [h0 [h1 [h2 [h3 h4]]]]. clearbody h. destruct (LEG2 (h/4) ltac:(lra)) as [ep1 [ep10 LEG3]]. clear LEG2. exists 1,h,ep1. split. lra. split; auto. split; auto. intros eps T' Heps HT' KT. destruct (LEG3 eps Heps) as [c [K [c0 [K0 LEG4]]]]. clear LEG3. set (D := Dom Y1 Y2 Q1 Q2 lc S rho k 1 eps).
 set (c' := Rmin c (d0/2)). assert (Cc: 0<c' /\ c'<=c /\ c'<=d0/2) by (unfold c'; split; [apply Rmin_glb_lt; lra|split; [apply Rmin_l|apply Rmin_r]]). destruct Cc as [c'0 [c'1 c'2]]. clearbody c'. set (K' := K+N). assert (K'0: 0<=K') by (unfold K'; lra). assert (eps1: 0<=eps) by lra.
 assert (No: forall x, D x -> c'<=nr (x 0%nat) (x 1%nat) /\ c'<=nr (x 2%nat) (x 3%nat) /\ c'<=nr (x 0%nat-x 2%nat) (x 1%nat-x 3%nat) /\ forall i, (i<8)%nat -> Rabs (x i)<=K'). { intros x [Px _]. destruct (SX x (Pm rs x rho2 Px)) as [A1 [A2 [A3 A4]]]. split; [lra|split; [lra|split; [lra|]]]. intros i Hi. specialize (A4 i Hi). unfold K'. lra. }
 assert (Av0: forall x, D x -> forall T0 f, SolV m1 m2 m3 eps T0 f -> (forall i, (i<8)%nat -> f 0 i = x i) -> BorneV c K T0 f /\ Rabs (tens x-1)<=k/8 /\ exists l, Rabs (l-(momb x/eps+S))<=k/8 /\ forall s t, 2<=s<=t -> t<T0 -> (forall i, (4<=i<8)%nat -> Rabs (f t i-so m2 m3 x l i)<=h/4 /\ Rabs (f t i-f s i)<=K/s) /\ (forall i, (i<4)%nat -> Rabs (f t i-sop m2 m3 x l t i)<=h/4*(1+t))).
 { intros x [Px [Wx _]] T0 f SO Ix. apply LEG4; auto. lra. }
 assert (Av: forall x, D x -> forall T0 f, SolV m1 m2 m3 eps T0 f -> (forall i, (i<8)%nat -> f 0 i = x i) -> BorneV c' K' T0 f).
 { intros x Dx T0 f SO Ix t Ht. destruct (proj1 (Av0 x Dx T0 f SO Ix) t Ht) as [[g1 [g2 [g3 g4]]] [g5 g6]]. assert (J: c'*(1+t)<=c*(1+t)) by (apply Rmult_le_compat_r; lra). assert (J2: K*(1+t)<=K'*(1+t)) by (apply Rmult_le_compat_r; unfold K'; lra). split; [|split]. split; [lra|split; [lra|split; [lra|]]]. intro H3t. specialize (g4 H3t). lra. intros i Hi. specialize (g5 i Hi). lra. intros i Hi. specialize (g6 i Hi). unfold K'. lra. }
 clear LEG4.
 (* le mouvement, jusqu'a un temps quelconque *)
 assert (Vt: forall x, D x -> forall t, 2<=t -> exists l, Rabs (l-(momb x/eps+S))<=k/8 /\ (forall i, (4<=i<8)%nat -> Rabs (vol m1 m2 m3 eps x t i-so m2 m3 x l i)<=h/4) /\ forall s i, 2<=s<=t -> (4<=i<8)%nat -> Rabs (vol m1 m2 m3 eps x t i-vol m1 m2 m3 eps x s i)<=K/s).
 { intros x Dx t Ht. destruct (ex_H m1 m2 m3 eps c' K' D c'0 K'0 eps1 M1 M2 M3 No Av (t+1) ltac:(lra)) as [h' [h'0 VE]]. destruct (VE x Dx) as [f [Sf [Ef Vf]]]. destruct (apv m1 m2 m3 eps c' K' (t+1) D c'0 K'0 ltac:(lra) eps1 M1 M2 M3 No (fun x Ix T0 f _ => Av x Ix T0 f) x f h' (t+1) Dx h'0 ltac:(lra) Sf Ef) as [SO _]. assert (Ix: forall i, (i<8)%nat -> f 0 i = x i) by (intros i Hi; rewrite Ef by lia; now apply x14_8).
   destruct (Av0 x Dx (t+1) f SO Ix) as [_ [_ [l [L1 L2]]]]. exists l. split; auto. split. intros i Hi. rewrite Vf by (try lia; lra). apply (L2 t t ltac:(lra) ltac:(lra)). auto. intros s i Hs Hi. rewrite !Vf by (try lia; lra). apply (L2 s t ltac:(lra) ltac:(lra)). auto. }
 assert (Ta: forall x, D x -> forall s t i, 2<=s<=t -> (4<=i<8)%nat -> Rabs (vol m1 m2 m3 eps x t i-vol m1 m2 m3 eps x s i)<=K/s) by (intros x Dx s t i Hs Hi; destruct (Vt x Dx t ltac:(lra)) as [l [_ [_ H]]]; now apply H).
 set (vf := vin m1 m2 m3 eps). assert (Vi: forall x, D x -> exists l, Rabs (l-(momb x/eps+S))<=k/8 /\ forall i, (i<4)%nat -> Rabs (vf x i-so m2 m3 x l (4+i)%nat)<=h/2).
 { intros x Dx. destruct (decr K K0 (h/4) ltac:(lra)) as [s [s2 Hs]]. destruct (Vt x Dx s s2) as [l [L1 [L2 _]]]. exists l. split; auto. intros i Hi. replace (vf x i-so m2 m3 x l (4+i)%nat) with ((vf x i-vol m1 m2 m3 eps x s (4+i)%nat)+(vol m1 m2 m3 eps x s (4+i)%nat-so m2 m3 x l (4+i)%nat)) by ring. replace (h/2) with (h/4+h/4) by field. apply ab2. eapply Rle_trans; [|exact Hs]. apply (vin_ m1 m2 m3 eps D K K0 Ta); auto. apply L2. lia. }
 exists (fun x => -imz m1 m2 m3 (vf x) T'),(fun x => ecz m1 m2 m3 (vf x) T'). cbv zeta. fold D.
 assert (Cv: forall i, (i<4)%nat -> cs D (fun x => vf x i)) by (intros i Hi; apply (vin_c m1 m2 m3 eps c' K' D c'0 K'0 eps1 M1 M2 M3 No Av K K0 Ta i Hi)).
 assert (Sq: forall f, cs D f -> cs D (fun x => f x^2)) by (intros f F; apply (cs_ext D (fun x => f x*f x)); [intros; ring|now apply cs_mult]).
 split; [|split].
 - unfold imz,im_,va. repeat first [apply cs_c|apply Cv; lia|apply cs_opp|apply cs_plus|apply cs_minus|apply cs_mult].
 - unfold ecz,n2,va. repeat first [apply cs_c|apply Cv; lia|apply Sq|apply cs_opp|apply cs_plus|apply cs_minus|apply cs_mult].
 - intros x Dx. destruct (Vi x Dx) as [l [L1 L2]]. destruct Dx as [Px [Wx Mx]]. assert (Dx: D x) by (split; auto). apply ab_ in L1. assert (Wx' := Wx). apply ab_ in Wx'. assert (Ll: Rabs l<=L). { replace l with (lc+(l-lc)) by ring. eapply Rle_trans. apply Rabs_triang. assert (Rabs (l-lc)<=k+k/8) by (apply ab_; lra). unfold L. lra. }
   assert (Gx: Rg Y1 Y2 Q1 Q2 L 1 (mk x l)) by (apply mk_Rg; auto). assert (Gi: Rg Y1 Y2 Q1 Q2 L 1 (mk id l)) by (apply ide_Rg; auto; lra). assert (G0: Rg Y1 Y2 Q1 Q2 L 1 z0) by (apply ide_Rg; [lra|unfold L; lra]).
   assert (E1: Rabs (imz m1 m2 m3 (sov (mk x l)) T-imz m1 m2 m3 (sov (mk id l)) T)<=mu'/4). { apply Hd2; auto. intros i Hi. destruct (Nat.eq_dec i 8) as [->|Ni]. cbn [mk]. rewrite Rminus_diag_eq,Rabs_R0; auto; lra. rewrite !mk_x by lia. specialize (Px i ltac:(lia)). fold id in Px. lra. }
   assert (E2: Rabs (rez m1 m2 m3 (sov (mk x l)) T-Gr0)<=Gr0/4). { unfold Gr0. apply Hd1; auto. intros i Hi. destruct (Nat.eq_dec i 8) as [->|Ni]. unfold z0. cbn [mk]. apply ab_. lra. unfold z0. rewrite !mk_x by lia. specialize (Px i ltac:(lia)). fold id in Px. lra. }
   assert (L2': forall i, (i<4)%nat -> Rabs (vf x i-sov (mk x l) i)<=h/2) by (apply c4; [apply (L2 0%nat)|apply (L2 1%nat)|apply (L2 2%nat)|apply (L2 3%nat)]; lia).
   assert (BB: forall i, (i<4)%nat -> Rabs (vf x i)<=Nb_ /\ Rabs (sov (mk x l) i)<=Nb_ /\ Rabs (T' i)<=Nb_ /\ Rabs (T i)<=Nb_). { intros i Hi. pose proof (HMs (mk x l) Gx i Hi) as b_1. cbv beta in b_1. pose proof (HNT i Hi) as b_2. pose proof (HT' i Hi) as b_3. pose proof (L2' i Hi) as b_5.
     unfold Nb_. split; [|split; [|split]]; try lra. replace (vf x i) with (sov (mk x l) i+(vf x i-sov (mk x l) i)) by ring. eapply Rle_trans. apply Rabs_triang. lra. replace (T' i) with (T i+(T' i-T i)) by ring. eapply Rle_trans. apply Rabs_triang. lra. }
   assert (DD: forall i, (i<4)%nat -> Rabs (vf x i-sov (mk x l) i)<=h /\ Rabs (T' i-T i)<=h). { intros i Hi. split; auto. apply Rle_trans with (h/2); [|lra]. now apply L2'. }
   destruct (HC (vf x) (sov (mk x l)) T' T h BB DD) as [F1 [F2 F3]]. destruct (Face l) as [Fa Fb]. apply ab_ in E1. apply ab_ in E2. apply ab_ in F1. apply ab_ in F2.
   split; [|split; [|split]].
   + intro H. specialize (Fa ltac:(lra)). lra.
   + intro H. specialize (Fb ltac:(lra)). lra.
   + assert (Ep: ecz m1 m2 m3 (sov (mk x l)) T = pho m1 m2 m3 T x). { rewrite <- (pho_so m1 m2 m3 M2 M3 T x l). unfold ecz,n2. reflexivity. } rewrite <- Ep. lra.
   + intros Z3 Z4. destruct (juste m1 m2 m3 M1 M2 M3 (vf x) T' KT ltac:(lra) ltac:(lra) Z4) as [r [c1 [s1 [R1 [R2 R3]]]]]. exact (arrive m1 m2 m3 eps c' K' D c'0 K'0 eps1 M1 M2 M3 No Av K K0 Ta x T' r c1 s1 Dx R1 R2 R3). Qed.
End Ba.
