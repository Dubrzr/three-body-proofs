(* Le theoreme d'assemblage. C'est le fichier Chemin27c.v du resultat XXVI, ou l'on compte en plus les visites. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Kep Couvre Fam26 Cote2 Milieu Croix Vol27 Leg27 Reg27 Fut27 Outil27 Rebond27 Pas27 Pas27b Base27 Suite27 Chaine27 Vise27 Joint27 Viser27 Chemin27 Chemin27b Visite28 Chaine28 Viser28. Import ListNotations. Open Scope R_scope.
Definition arr (y1 y2 u1 u2:R) : vec := fun i => match i with 0%nat => y1 | 1%nat => y2 | 2%nat => u1 | _ => u2 end.
Lemma sq0 x y : x^2+y^2<=0 -> x = 0 /\ y = 0. Proof. intro H. split; nra. Qed.
Lemma Crs' w1 w2 p1 p2 : cr w1 w2 p1 p2<>0 -> cr (-p1) (-p2) (-w1) (-w2)<>0. Proof. intros H Z. apply H. unfold cr in *. lra. Qed.
Section Ch.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation MM := (m1+m2+m3). Notation I0 := (MM/(m1*m3)). Notation mu := (m1/(m1+m2)).
(* l'energie ne depend de la vitesse relative de la paire 1-2 que par sa longueur *)
Lemma kin_g w1 w2 g1 g2 : kin m1 m2 m3 w1 w2 (g1+mu*w1) (g2+mu*w2) = m1*m2/(m1+m2)*(w1^2+w2^2)+m3*(m1+m2)/MM*(g1^2+g2^2).
Proof. unfold kin. field. lra. Qed.
(* sur les etats st, a est fixe et b^2 est une fonction affine de Y *)
Lemma st_ab sg X Y a : (sg=1\/sg=-1) -> bon m1 m2 m3 X Y -> 0<a -> m1*m2/(m1+m2)*(m3*a^2/(m2+m3))+m3*MM/(m1+m2)*X = 1 -> exists b, 0<b /\ b^2 = (1-m1*MM/(m2+m3)*Y)/(m2*m3/(m2+m3))*((m1+m2)/m1) /\
 abc m1 m2 m3 (Wx m1 m2 m3 X Y) (Wy m1 m2 m3 sg X Y) (Px m1 m2 m3 X Y) (Py m1 m2 m3 sg X Y) a b (cq I0 a b).
Proof. intros Hs Hb a0 Ha. destruct (PW m1 m2 m3 sg M2 M3 Hs X Y Hb) as [Pp [Wp _]]. pose proof (cote_f m1 m2 m3 sg M1 M2 M3 Hs X Y Hb) as E1. pose proof (cote_p m1 m2 m3 sg M1 M2 M3 Hs X Y Hb) as E2. destruct (st_kin m1 m2 m3 M1 M2 M3 sg X Y Hs Hb) as [K _]. destruct (kP0 m1 m2 m3 M1 M2 M3) as [k1 [k2 _]].
 set (PP := Px m1 m2 m3 X Y^2+Py m1 m2 m3 sg X Y^2) in *. set (WW := Wx m1 m2 m3 X Y^2+Wy m1 m2 m3 sg X Y^2) in *. exists (sqrt (PP*(m1+m2)/m1)). assert (B0: 0<PP*(m1+m2)/m1) by (apply Rdiv_lt_0_compat; [apply Rmult_lt_0_compat; lra|lra]). assert (BB: sqrt (PP*(m1+m2)/m1)^2 = PP*(m1+m2)/m1) by (rewrite <- Rsqr_pow2; apply Rsqr_sqrt; lra).
 assert (b0: 0<sqrt (PP*(m1+m2)/m1)) by now apply sqrt_lt_R0. split; auto. split. { rewrite BB. replace (1-m1*MM/(m2+m3)*Y) with (m2*m3/(m2+m3)*PP) by lra. field. repeat split; lra. }
 apply (abc_of m1 m2 m3 M1 M2 M3); auto. 2: { fold PP. rewrite BB. field. lra. } fold WW. assert (k3: 0<m1*m2/(m1+m2)) by (apply Rdiv_lt_0_compat; [now apply Rmult_lt_0_compat|lra]). assert (EW: WW = m3*a^2/(m2+m3)) by (apply Rmult_eq_reg_l with (m1*m2/(m1+m2)); lra). rewrite EW. field. lra. Qed.
Theorem cheminV etv n y1 y2 u1 u2 W1 W2 a b c T0 : 0<etv -> kin m1 m2 m3 y1 y2 u1 u2 = 1 -> 0<u1^2+u2^2 -> 0<(u1-y1)^2+(u2-y2)^2 -> W1^2+W2^2 = y1^2+y2^2 -> 0<(u1-mu*y1)^2+(u2-mu*y2)^2 ->
 abc m1 m2 m3 W1 W2 (u1-mu*y1+mu*W1) (u2-mu*y2+mu*W2) a b c -> pos c a b (S n) -> ((0<n)%nat -> 0<c) -> kT m1 m2 m3 T0 = 1 -> el c a b (S n)^2 = tb n m1 m2 m3 T0*(a^2+b^2-2*c*a*b) ->
 forall eta, 0<eta -> exists T2 d, kT m1 m2 m3 T2 = 1 /\ (forall i, (i<4)%nat -> Rabs (T2 i-T0 i)<=eta) /\ 0<d /\
 forall T', kT m1 m2 m3 T' = 1 -> (forall i, (i<4)%nat -> Rabs (T' i-T2 i)<=d) -> exists eps x, 0<eps /\ sep3 x /\ ArriveV 0 etv m3 m2 m1 eps (rev x) (revT (arr y1 y2 u1 u2)) /\ ArriveV n etv m1 m2 m3 eps x T'.
Proof. intros Hev KA U0 V0 HW G0 HA P Hc0 KT0 Hel eta He. set (g1 := u1-mu*y1) in *. set (g2 := u2-mu*y2) in *. destruct (I00 m1 m2 m3 M1 M2 M3) as [i0 I0p].
 assert (a0: 0<a) by (apply (P 0%nat); lia). assert (b0: 0<b) by (apply (P 1%nat); lia). assert (mu0: 0<mu) by (apply Rdiv_lt_0_compat; lra). assert (mu1: mu*(m1+m2) = m1) by (field; lra).
 assert (W0: 0<W1^2+W2^2). { apply Rmult_lt_reg_r with (m2+m3). lra. rewrite Rmult_0_l,(proj1 HA). apply Rmult_lt_0_compat; auto. now apply pow_lt. } assert (Y0_: 0<y1^2+y2^2) by lra.
 (* l'energie est la meme pour toutes les directions de W *)
 assert (KW: forall w1 w2, w1^2+w2^2 = W1^2+W2^2 -> kin m1 m2 m3 w1 w2 (g1+mu*w1) (g2+mu*w2) = 1). { intros w1 w2 Hw. rewrite kin_g,Hw,HW,<- KA. replace u1 with (g1+mu*y1) by (unfold g1; ring). replace u2 with (g2+mu*y2) by (unfold g2; ring). rewrite kin_g. reflexivity. }
 pose proof (KW W1 W2 eq_refl) as K0. pose proof (abc_I m1 m2 m3 M1 M2 M3 _ _ _ _ _ _ _ K0 HA) as EI. assert (Ec: c = cq I0 a b) by (apply cq_u; auto; rewrite <- EI; ring).
 destruct (vise n m1 m2 m3 T0 eta M1 M2 M3 KT0 He) as [nu [nu0 Hvi]].
 destruct (voisin I0 a b n (nu*I0) a0 b0 ltac:(rewrite <- Ec; exact P) ltac:(rewrite <- Ec; exact Hc0) ltac:(now apply Rmult_lt_0_compat)) as [r [r0 Hr]].
 (* l'angle de W *)
 set (La := Rabs (g1*W1+g2*W2)+Rabs (g2*W1-g1*W2)). assert (La0: 0<=La) by (unfold La; pose proof (Rabs_pos (g1*W1+g2*W2)); pose proof (Rabs_pos (g2*W1-g1*W2)); lra). set (dl := Rmin (r^2) (b^2/2)). assert (dl0: 0<dl) by (unfold dl; apply Rmin_glb_lt; [now apply pow_lt|assert (0<b^2) by (now apply pow_lt); lra]).
 set (dt := dl/(2*(La+1))). assert (dt0: 0<dt) by (apply Rdiv_lt_0_compat; lra). set (v1 := u1-y1) in *. set (v2 := u2-y2) in *.
 destruct (evite [(0,W1*g2-W2*g1,-(W1*g1+W2*g2));(0,W1*y2-W2*y1,-(W1*y1+W2*y2));(g1*u2-g2*u1,mu*(W1*u2-W2*u1),-(mu*(W1*u1+W2*u2)));(g1*v2-g2*v1,mu*(W1*v2-W2*v1),-(mu*(W1*v1+W2*v2)))]) with (c:=0) (d:=dt) as [th [dd_ [dd0 [It Nt]]]]; auto.
 { assert (Nl: forall k p1 p2, 0<k -> 0<p1^2+p2^2 -> (k*(W1*p2-W2*p1))^2+(-(k*(W1*p1+W2*p2)))^2<>0). { intros k p1 p2 Hk Hp. replace ((k*(W1*p2-W2*p1))^2+(-(k*(W1*p1+W2*p2)))^2) with (k^2*((W1^2+W2^2)*(p1^2+p2^2))) by ring. assert (0<k^2*((W1^2+W2^2)*(p1^2+p2^2))) by (apply Rmult_lt_0_compat; [now apply pow_lt|now apply Rmult_lt_0_compat]). lra. }
   assert (Nl1: forall p1 p2, 0<p1^2+p2^2 -> (W1*p2-W2*p1)^2+(-(W1*p1+W2*p2))^2<>0). { intros p1 p2 Hp E. apply (Nl 1 p1 p2); auto. lra. rewrite <- E. ring. } intros q Hq. cbn [In] in Hq. destruct Hq as [<-|[<-|[<-|[<-|[]]]]]; cbn [fst snd]; auto. }
 assert (Dd0: forall d, 0<=d -> Rabs (th-th)<=d) by (intros d Hd; rewrite Rminus_diag_eq,Rabs_R0; auto). assert (ths: Rabs th<=dt) by (replace th with (th-0) by ring; apply It; apply Dd0; lra). specialize (Nt th (Dd0 dd_ ltac:(lra))).
 set (w1 := cos th*W1-sin th*W2). set (w2 := sin th*W1+cos th*W2). assert (cs1: sin th^2+cos th^2 = 1) by (pose proof (sin2_cos2 th) as Q; unfold Rsqr in Q; lra).
 assert (Hw: w1^2+w2^2 = W1^2+W2^2) by (transitivity ((sin th^2+cos th^2)*(W1^2+W2^2)); [unfold w1,w2; ring|rewrite cs1; ring]). pose proof (KW w1 w2 Hw) as Kw.
 pose proof (Nt _ (or_introl eq_refl)) as N1. pose proof (Nt _ (or_intror (or_introl eq_refl))) as N2. pose proof (Nt _ (or_intror (or_intror (or_introl eq_refl)))) as N3. pose proof (Nt _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) as N4. unfold ligne in N1,N2,N3,N4. cbn [fst snd] in N1,N2,N3,N4. clear Nt It.
 set (p1 := g1+mu*w1) in *. set (p2 := g2+mu*w2) in *.
 assert (Cr: cr w1 w2 p1 p2<>0). { intro Z. apply N1. eapply eq_trans; [|exact Z]. unfold cr,p1,p2,w1,w2. ring. }
 assert (C2: w1*y2-w2*y1<>0). { intro Z. apply N2. eapply eq_trans; [|exact Z]. unfold w1,w2. ring. }
 assert (C3: p1*u2-p2*u1<>0). { intro Z. apply N3. eapply eq_trans; [|exact Z]. unfold p1,p2,w1,w2. ring. }
 assert (C4: p1*v2-p2*v1<>0). { intro Z. apply N4. eapply eq_trans; [|exact Z]. unfold p1,p2,w1,w2. ring. } clear N1 N2 N3 N4.
 (* la longueur b change peu *)
 set (Bw := (p1^2+p2^2)*(m1+m2)/m1). assert (EB: Bw-b^2 = 2*(g1*w1+g2*w2-(g1*W1+g2*W2))). { assert (Eb: b^2 = ((g1+mu*W1)^2+(g2+mu*W2)^2)*(m1+m2)/m1) by (rewrite (proj1 (proj2 HA)); field; lra). rewrite Eb. unfold Bw,p1,p2. transitivity ((2*mu*(g1*w1+g2*w2-(g1*W1+g2*W2))+mu^2*(w1^2+w2^2-(W1^2+W2^2)))*(m1+m2)/m1). field. lra. rewrite Hw. field. lra. }
 assert (Ln: Rabs (Bw-b^2)<=dl). { pose proof (ligne_l (0,g1*W1+g2*W2,g2*W1-g1*W2) th 0) as L. unfold ligne in L. cbn [fst snd] in L. rewrite cos_0,sin_0 in L. fold La in L. rewrite EB,Rabs_mult,(Rabs_right 2) by lra.
   replace (g1*w1+g2*w2-(g1*W1+g2*W2)) with (0+(g1*W1+g2*W2)*cos th+(g2*W1-g1*W2)*sin th-(0+(g1*W1+g2*W2)*1+(g2*W1-g1*W2)*0)) by (unfold w1,w2; ring). rewrite Rminus_0_r in L. assert (Q: La*Rabs th<=La*dt) by (apply Rmult_le_compat_l; auto). assert (Q2: 2*((La+1)*dt) = dl) by (unfold dt; field; lra). lra. }
 pose proof (Rmin_l (r^2) (b^2/2)) as dl1. pose proof (Rmin_r (r^2) (b^2/2)) as dl2. fold dl in dl1,dl2. assert (b20: 0<b^2) by now apply pow_lt. assert (Bw0: 0<Bw) by (apply ab_ in Ln; lra).
 set (b' := sqrt Bw). assert (b'0: 0<b') by now apply sqrt_lt_R0. assert (b'2: b'^2 = Bw) by (unfold b'; rewrite <- Rsqr_pow2; apply Rsqr_sqrt; lra). assert (Db: Rabs (b'-b)<=r) by (apply sq_pr; try lra; rewrite b'2; lra).
 destruct (Hr b' Db) as [_ [P' [Hc' De]]]. set (c' := cq I0 a b') in *.
 assert (HA': abc m1 m2 m3 w1 w2 p1 p2 a b' c'). { apply (abc_of m1 m2 m3 M1 M2 M3); auto. rewrite Hw. apply HA. rewrite b'2. unfold Bw. field. lra. }
 (* le repere ou la vitesse du corps 1 est horizontale *)
 destruct (repere m1 m2 m3 w1 w2 p1 p2 M1 M2 M3 Kw Cr) as [sg [k [s [Hsg [Hks [Hbon [[Ew1 Ew2] [Ep1 Ep2]]]]]]]]. set (X := (p1-(m1*w1+m3*p1)/MM)^2+(p2-(m1*w2+m3*p2)/MM)^2) in *. set (Y := (w1-(m1*w1+m3*p1)/MM)^2+(w2-(m1*w2+m3*p2)/MM)^2) in *.
 set (Wa := Wx m1 m2 m3 X Y) in *. set (Wb := Wy m1 m2 m3 sg X Y) in *. set (Pa := Px m1 m2 m3 X Y) in *. set (Pb := Py m1 m2 m3 sg X Y) in *.
 assert (HAs: abc m1 m2 m3 Wa Wb Pa Pb a b' c'). { rewrite Ew1,Ew2,Ep1,Ep2. destruct HA' as [A1 [A2 A3]]. split; [|split]. - rewrite <- A1. transitivity ((k^2+s^2)*((w1^2+w2^2)*(m2+m3))). ring. rewrite Hks. ring. - rewrite <- A2. transitivity ((k^2+s^2)*((p1^2+p2^2)*(m1+m2))). ring. rewrite Hks. ring. - rewrite <- A3. transitivity ((k^2+s^2)*(w1*p1+w2*p2)). ring. rewrite Hks. ring. }
 assert (Crs: cr Wa Wb Pa Pb<>0). { rewrite Ew1,Ew2,Ep1,Ep2. intro Z. apply Cr. rewrite <- Z. unfold cr. transitivity ((k^2+s^2)*(w1*p2-w2*p1)). rewrite Hks. ring. ring. }
 assert (EI': a^2+b'^2-2*c'*a*b' = I0) by (apply (abc_I m1 m2 m3 M1 M2 M3 _ _ _ _ _ _ _ Kw HA')).
 (* la forme finale *)
 destruct (Hvi Wa Wb Pa Pb a b' c' HAs Crs P' Hc') as [T2 [KT2 [Cl HB]]]. { rewrite EI'. rewrite EI in Hel. rewrite <- Hel. rewrite Ec. exact De. }
 (* le passe *)
 assert (KR: kT m3 m2 m1 (revT (arr y1 y2 u1 u2)) = 1). { rewrite <- KA. unfold kT,kin. cbn [revT arr]. field. lra. }
 assert (Fp: fini m3 m2 m1 (-p1) (-p2) (-w1) (-w2) (revT (arr y1 y2 u1 u2))). { exists 1,1,0. split. lra. split. ring. cbv zeta. cbn [tour revT arr]. split; [|split; [split|split; [|split]]].
   - transitivity (y1^2+y2^2). ring. rewrite <- HW,<- Hw. ring. - unfold p1,g1. field. lra. - unfold p2,g2. field. lra. - intro Z. apply C3. rewrite <- Z. ring. - intro Z. apply C4. rewrite <- Z. unfold v1,v2. ring. - intro Z. apply C2. rewrite <- Z. ring. }
 apply (fini_rot _ _ _ _ _ _ _ _ k s Hks) in Fp. replace (k*-p1+s*-p2) with (-Pa) in Fp by (rewrite Ep1; ring). replace (k*-p2-s*-p1) with (-Pb) in Fp by (rewrite Ep2; ring). replace (k*-w1+s*-w2) with (-Wa) in Fp by (rewrite Ew1; ring). replace (k*-w2-s*-w1) with (-Wb) in Fp by (rewrite Ew2; ring).
 destruct (fin_base m3 m2 m1 (-Pa) (-Pb) (-Wa) (-Wb) (revT (arr y1 y2 u1 u2)) M3 M2 M1) as [l1 F1_]; auto. { intro Z. apply Crs. rewrite <- Z. unfold cr. ring || idtac. unfold cr in Z. lra. }
 assert (F1 := fut_0 _ _ _ _ _ _ _ _ _ _ etv M3 M2 M1 (Crs' Wa Wb Pa Pb Crs) Hev F1_). destruct (chaineV n etv m1 m2 m3 Wa Wb Pa Pb T2 M1 M2 M3 Hev Crs HB) as [l2 F2]. destruct (PH_val n m1 m2 m3 Wa Wb Pa Pb T2 M1 M2 M3 HB) as [K [G [Kp HK]]]. pose proof (PH_zero n m1 m2 m3 Wa Wb Pa Pb T2 M1 M2 M3 KT2 HB) as Z0.
 assert (Vz: G*I0 = el c' a b' (S n)^2). { rewrite (HK (ide Wa Wb Pa Pb) a b' c') in Z0; auto. 2: { apply (pos_m _ _ _ (S n)); auto. } rewrite EI' in Z0. apply Rmult_integral in Z0. destruct Z0; lra. }
 assert (HX: n2 m3 m2 m1 (revT (arr y1 y2 u1 u2)) = X). { unfold n2,va. cbn [revT arr]. unfold X,p1,p2,g1,g2. field. lra. }
 assert (Ha: m1*m2/(m1+m2)*(m3*a^2/(m2+m3))+m3*MM/(m1+m2)*X = 1). { pose proof (cote_p m1 m2 m3 sg M1 M2 M3 Hsg X Y Hbon) as E. fold Wa Wb in E. replace (m3*a^2/(m2+m3)) with (Wa^2+Wb^2); auto. rewrite <- (proj1 HAs). field. lra. }
 destruct (viserV m1 m2 m3 sg X Y l1 l2 M2 M3 Hsg Hbon 0%nat n etv (revT (arr y1 y2 u1 u2)) T2 (pho m3 m2 m1 (revT (arr y1 y2 u1 u2))) (PH n m1 m2 m3 Wa Wb Pa Pb T2) 1) as [d [dp Hd]]; auto.
 - fold Wa Wb Pa Pb. apply nr_p. pose proof (pow2_ge_0 (Wa+Pa)). pose proof (pow2_ge_0 (Wb+Pb)). destruct (Rle_or_lt ((Wa+Pa)^2+(Wb+Pb)^2) 0) as [L|L]; auto. exfalso. destruct (sq0 _ _ L) as [E1 E2]. apply Crs. unfold cr. replace Pa with (-Wa) by lra. replace Pb with (-Wb) by lra. ring.
 - intros X' Y' Hb'. destruct (st_kin m1 m2 m3 M1 M2 M3 sg X' Y' Hsg Hb') as [_ [S1 S2]]. unfold pho,ecz. rewrite <- (kin_n m3 m2 m1 M3 M2 M1),S1,S2,HX. ring.
 - (* le signe de part et d'autre *)
   intros dy Hdy. destruct (voisin I0 a b' n 1 a0 b'0 P' Hc' ltac:(lra)) as [r1 [r10 Hr1]]. destruct (ct_bon m1 m2 m3 (yc X Y l1 l2) Hbon) as [rc [rc0 Rc0]].
   set (ka := m1*MM/(m2+m3)/(m2*m3/(m2+m3))*((m1+m2)/m1)). destruct (kP0 m1 m2 m3 M1 M2 M3) as [k1 [k2 _]]. assert (ka0: 0<ka) by (unfold ka; apply Rmult_lt_0_compat; [now apply Rdiv_lt_0_compat|apply Rdiv_lt_0_compat; lra]).
   set (e := Rmin dy (Rmin rc (r1^2/ka))). assert (E0: 0<e /\ e<=dy /\ e<=rc /\ e<=r1^2/ka). { unfold e. pose proof (Rmin_l dy (Rmin rc (r1^2/ka))). pose proof (Rmin_r dy (Rmin rc (r1^2/ka))). pose proof (Rmin_l rc (r1^2/ka)). pose proof (Rmin_r rc (r1^2/ka)). split. repeat apply Rmin_glb_lt; auto. apply Rdiv_lt_0_compat; auto. now apply pow_lt. lra. } destruct E0 as [e0 [e1 [e2 e3]]]. clearbody e.
   assert (Ke: ka*e<=r1^2) by (apply Rle_trans with (ka*(r1^2/ka)); [apply Rmult_le_compat_l; lra|right; field; lra]).
   assert (Bn: forall t, Rabs (t-Y)<=e -> bon m1 m2 m3 X t). { intros t Ht. apply (Rc0 (fun i => match i with 0%nat => X | 1%nat => t | 2%nat => l1 | _ => l2 end)). intros i Hi. destruct i as [|[|[|[|i]]]]; [| | | |lia]; cbn [yc]; try (rewrite Rminus_diag_eq,Rabs_R0; auto; lra). lra. }
   assert (Tv: forall t, Rabs (t-Y)<=e -> exists bt, 0<bt /\ bt^2-b'^2 = ka*(Y-t) /\ pos (cq I0 a bt) a bt (S n) /\ cq I0 a bt<1 /\ PH n m1 m2 m3 Wa Wb Pa Pb T2 (st m1 m2 m3 sg X t) = K*(el c' a b' (S n)^2-el (cq I0 a bt) a bt (S n)^2)).
   { intros t Ht. destruct (st_ab sg X t a Hsg (Bn t Ht) a0 Ha) as [bt [bt0 [Eb Ht']]]. destruct (st_ab sg X Y a Hsg Hbon a0 Ha) as [by_ [by0 [Eby _]]]. assert (E1: b'^2 = (1-m1*MM/(m2+m3)*Y)/(m2*m3/(m2+m3))*((m1+m2)/m1)). { rewrite <- Eby. pose proof (cote_f m1 m2 m3 sg M1 M2 M3 Hsg X Y Hbon) as E. fold Pa Pb in E. assert (E2: b'^2 = (Pa^2+Pb^2)*(m1+m2)/m1) by (rewrite (proj1 (proj2 HAs)); field; lra). rewrite E2,Eby. replace (1-m1*MM/(m2+m3)*Y) with (m2*m3/(m2+m3)*(Pa^2+Pb^2)) by lra. field. repeat split; lra. }
     assert (D: bt^2-b'^2 = ka*(Y-t)) by (rewrite Eb,E1; unfold ka; field; repeat split; lra). exists bt. split; auto. split; auto.
     assert (Dr: Rabs (bt-b')<=r1). { apply sq_pr; try lra. rewrite D,Rabs_mult,(Rabs_right ka) by lra. eapply Rle_trans; [|exact Ke]. apply Rmult_le_compat_l. lra. rewrite Rabs_minus_sym. auto. }
     destruct (Hr1 bt Dr) as [_ [Pt [Ct _]]]. split; auto. split. now apply (abc_c m1 m2 m3 M1 M2 M3 _ _ _ _ a bt _ a0 bt0 Ht'). rewrite (HK (st m1 m2 m3 sg X t) a bt (cq I0 a bt)); auto. 2: { apply (pos_m _ _ _ (S n)); auto. } destruct (st_kin m1 m2 m3 M1 M2 M3 sg X t Hsg (Bn t Ht)) as [Kt _]. rewrite (abc_I m1 m2 m3 M1 M2 M3 _ _ _ _ _ _ _ Kt Ht'). rewrite Vz. reflexivity. }
   exists e. split. lra. rewrite !Rmult_1_l. assert (S1: Rabs (Y-e-Y)<=e) by (replace (Y-e-Y) with (-e) by ring; rewrite Rabs_Ropp,Rabs_right; lra). assert (S2: Rabs (Y+e-Y)<=e) by (replace (Y+e-Y) with e by ring; rewrite Rabs_right; lra).
   assert (Nn: (1<S n)%nat \/ S n = 1%nat) by lia. assert (c1: c'<1) by (apply (abc_c m1 m2 m3 M1 M2 M3 _ _ _ _ a b' c' a0 b'0 HAs)). assert (ke0: 0<ka*e) by now apply Rmult_lt_0_compat.
   assert (Lt: forall x y, 0<x -> 0<y -> x^2<y^2 -> x<y) by (intros x y Hx Hy H; apply Rnot_le_lt; intro L; assert (y^2<=x^2) by (apply pow_incr; lra); lra). assert (Lt2: forall x y, 0<x -> x<y -> x^2<y^2) by (intros x y Hx H; assert (0<(y-x)*(y+x)) by (apply Rmult_lt_0_compat; lra); lra).
   split.
   + destruct (Tv _ S1) as [bt [bt0 [D [Pt [Ct ->]]]]]. assert (Q: b'<bt) by (apply Lt; auto; replace (ka*(Y-(Y-e))) with (ka*e) in D by ring; lra). pose proof (croit I0 a b' bt (S n) a0 b'0 Q Nn P' c1) as Z. fold c' in Z. apply Lt2 in Z. 2: { apply P'. lia. } assert (0<K*(el (cq I0 a bt) a bt (S n)^2-el c' a b' (S n)^2)) by (apply Rmult_lt_0_compat; lra). lra.
   + destruct (Tv _ S2) as [bt [bt0 [D [Pt [Ct ->]]]]]. assert (Q: bt<b') by (apply Lt; auto; replace (ka*(Y-(Y+e))) with (-(ka*e)) in D by ring; lra). pose proof (croit I0 a bt b' (S n) a0 bt0 Q Nn Pt Ct) as Z. fold c' in Z. apply Lt2 in Z. 2: { apply Pt. lia. } apply Rmult_lt_0_compat; lra.
 - exists T2,d. split; auto. split; auto. split; auto. intros T' KT' HT'. apply (Hd (revT (arr y1 y2 u1 u2)) T'); auto. intros i Hi. rewrite Rminus_diag_eq,Rabs_R0; auto. lra. Qed.
End Ch.
