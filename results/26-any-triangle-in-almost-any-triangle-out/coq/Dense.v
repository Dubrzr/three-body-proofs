(* q = A2, y = A0-A1 (l'arrivee) ; b = B0, e = B2-B1 (le depart). E est la somme des m|v|^2, le double de l'energie.
   Aussi pres que l'on veut de (b,e), il y a un depart pour lequel la condition Bon est vraie. *)
From Coq Require Import Reals Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep Milieu Croix2 Couvre Paire. Import ListNotations. Open Scope R_scope.
Lemma norme2 a b c d : 0<a^2+b^2 -> 0<c^2+d^2 -> (a*d-b*c)^2+(a*c+b*d)^2<>0.
Proof. intros H1 H2. replace ((a*d-b*c)^2+(a*c+b*d)^2) with ((a^2+b^2)*(c^2+d^2)) by ring. assert (0<(a^2+b^2)*(c^2+d^2)) by now apply Rmult_lt_0_compat. lra. Qed.
(* la rotation qui amene la direction de b sur celle de p *)
Lemma rot_ b1 b2 p1 p2 : 0<b1^2+b2^2 -> p1^2+p2^2 = b1^2+b2^2 -> let k := (b1*p1+b2*p2)/(b1^2+b2^2) in let s := (b1*p2-b2*p1)/(b1^2+b2^2) in k^2+s^2 = 1 /\ p1 = k*b1-s*b2 /\ p2 = s*b1+k*b2.
Proof. intros H0 H k s. unfold k,s. set (Y := b1^2+b2^2) in *. split; [|split].
 - transitivity ((p1^2+p2^2)*(b1^2+b2^2)/(Y*Y)). field. lra. rewrite H. fold Y. field. lra. - transitivity (p1*(b1^2+b2^2)/Y). fold Y. field. lra. field. lra. - transitivity (p2*(b1^2+b2^2)/Y). fold Y. field. lra. field. lra. Qed.
Section De.
Variables m0 m1 m2 E q1 q2 y1 y2 b1 b2 e1 e2 : R. Hypotheses (M0 : 0<m0) (M1 : 0<m1) (M2 : 0<m2).
Notation MM := (m0+m1+m2). Notation X := (q1^2+q2^2). Notation Y0 := (b1^2+b2^2).
Hypotheses (HX : 0<X) (HY : 0<Y0) (Hy : m0*m1*(y1^2+y2^2) = (m0+m1)*E-m2*MM*X) (He : m1*m2*(e1^2+e2^2) = (m1+m2)*E-m0*MM*Y0) (Hy0 : 0<y1^2+y2^2) (He0 : 0<e1^2+e2^2).
Definition d0 := (m1^2*(y1^2+y2^2)+m2^2*X-(m0+m1)^2*Y0)/(2*m1*m2).
Hypotheses (HR : 0<=X*(y1^2+y2^2)-d0^2) (Hv3 : 0<(MM*q1+m0*y1)^2+(MM*q2+m0*y2)^2) (Hv4 : 0<(MM*q1-m1*y1)^2+(MM*q2-m1*y2)^2).
Definition r0 := sqrt (X*(y1^2+y2^2)-d0^2).
Definition W01 := (d0*q1-r0*q2)/X. Definition W02 := (d0*q2+r0*q1)/X.
Lemma W0n : W01^2+W02^2 = y1^2+y2^2 /\ W01*q1+W02*q2 = d0.
Proof. assert (rr: r0*r0 = X*(y1^2+y2^2)-d0^2) by (apply sqrt_sqrt; exact HR). unfold W01,W02. split. transitivity ((d0^2+r0*r0)/X). field. lra. rewrite rr. field. lra. field. lra. Qed.
Definition Wa (z:nat->R) := cos (z 0%nat)*W01-sin (z 0%nat)*W02. Definition Wb (z:nat->R) := sin (z 0%nat)*W01+cos (z 0%nat)*W02.
Definition pa z := (m1*Wa z-m2*q1)/(m0+m1). Definition pb z := (m1*Wb z-m2*q2)/(m0+m1). Definition Yz z := pa z^2+pb z^2.
Notation Ne z := ((m1+m2)*E-m0*MM*z).
Definition ra_ z := sqrt (Yz z/Y0). Definition va_ z := sqrt (Ne (Yz z)/Ne Y0).
Definition b1' z := ra_ z*b1. Definition b2' z := ra_ z*b2. Definition e1' z := va_ z*(cos (z 1%nat)*e1-sin (z 1%nat)*e2). Definition e2' z := va_ z*(sin (z 1%nat)*e1+cos (z 1%nat)*e2).
Notation o := (fun _:nat => 0).
Lemma m12 : 0<m1*m2. Proof. now apply Rmult_lt_0_compat. Qed.
Lemma Ne0 : 0<Ne Y0. Proof. rewrite <- He. apply Rmult_lt_0_compat; auto. apply m12. Qed.
Lemma Yz0 : Yz o = Y0.
Proof. destruct W0n as [A B]. unfold Yz,pa,pb,Wa,Wb. rewrite cos_0,sin_0. transitivity ((m1^2*(W01^2+W02^2)+m2^2*X-2*m1*m2*(W01*q1+W02*q2))/(m0+m1)^2). field. lra. rewrite A,B. unfold d0. field. repeat split; lra. Qed.
Lemma ct_cs i : (i<4)%nat -> ct (fun z => cos (z i)) o /\ ct (fun z => sin (z i)) o.
Proof. intro Hi. split; [apply (ct_f cos (fun z => z i))|apply (ct_f sin (fun z => z i))]; try (now apply ct_p). apply (ex_derive_continuous cos). eexists. apply is_derive_cos. apply (ex_derive_continuous sin). eexists. apply is_derive_sin. Qed.
Lemma ct_YZ : ct Yz o.
Proof. destruct (ct_cs 0 ltac:(lia)) as [C S]. assert (Cm: forall a f, ct f o -> ct (fun z => f z*a) o) by (intros a f F; apply (ct_mult f (fun _ => a)); auto; apply ct_c). assert (Cn: forall a f, ct f o -> ct (fun z => a*f z) o) by (intros a f F; apply (ct_mult (fun _ => a) f); auto; apply ct_c).
 assert (A: ct pa o) by (unfold pa,Rdiv; apply Cm; apply ct_minus; [|apply ct_c]; apply Cn; unfold Wa; apply ct_minus; now apply Cm). assert (B: ct pb o) by (unfold pb,Rdiv; apply Cm; apply ct_minus; [|apply ct_c]; apply Cn; unfold Wb; apply ct_plus; now apply Cm). unfold Yz. apply ct_plus; now apply ct_sq. Qed.
Lemma ct_be : ct b1' o /\ ct b2' o /\ ct e1' o /\ ct e2' o.
Proof. destruct (ct_cs 1 ltac:(lia)) as [C S]. pose proof ct_YZ as Y. assert (Cm: forall a f, ct f o -> ct (fun z => f z*a) o) by (intros a f F; apply (ct_mult f (fun _ => a)); auto; apply ct_c).
 assert (A: ct ra_ o) by (unfold ra_,Rdiv; apply (ct_sqrt (fun z => Yz z*/Y0)); now apply Cm). assert (V: ct va_ o) by (unfold va_,Rdiv; apply (ct_sqrt (fun z => Ne (Yz z)*/Ne Y0)); apply Cm; apply ct_minus; [apply ct_c|apply (ct_mult (fun _ => m0*MM) Yz); auto; apply ct_c]).
 split; [now apply Cm|split; [now apply Cm|split]]; (apply (ct_mult va_ (fun z => _)); [exact V|]); [apply ct_minus|apply ct_plus]; now apply Cm. Qed.
Lemma ra0 : ra_ o = 1 /\ va_ o = 1.
Proof. pose proof Ne0. unfold ra_,va_. rewrite Yz0. split. replace (Y0/Y0) with 1 by (field; lra). apply sqrt_1. replace (Ne Y0/Ne Y0) with 1 by (field; lra). apply sqrt_1. Qed.
Theorem dense_ eta : 0<eta -> exists b1_ b2_ e1_ e2_, (Rabs (b1_-b1)<=eta /\ Rabs (b2_-b2)<=eta /\ Rabs (e1_-e1)<=eta /\ Rabs (e2_-e2)<=eta) /\ (0<b1_^2+b2_^2 /\ 0<e1_^2+e2_^2 /\ m1*m2*(e1_^2+e2_^2) = Ne (b1_^2+b2_^2)) /\ Bon m0 m1 m2 q1 q2 y1 y2 b1_ b2_ e1_ e2_.
Proof. intro Ht. destruct W0n as [N0 D0_]. destruct ra0 as [R0 V0]. destruct ct_be as [T1 [T2 [T3 T4]]]. pose proof ct_YZ as T5. pose proof Ne0 as NE. pose proof m12 as M12. assert (Km: 0<m0*MM) by (apply Rmult_lt_0_compat; lra).
 destruct (T1 eta Ht) as [s1 [s10 S1]]. destruct (T2 eta Ht) as [s2 [s20 S2]]. destruct (T3 eta Ht) as [s3 [s30 S3]]. destruct (T4 eta Ht) as [s4 [s40 S4]]. set (h5 := Rmin (Y0/2) (Ne Y0/(2*(m0*MM)))). assert (h50: 0<h5) by (apply Rmin_glb_lt; [lra|apply Rdiv_lt_0_compat; lra]). destruct (T5 h5 h50) as [s5 [s50 S5]].
 assert (B1: b1' o = b1) by (unfold b1'; rewrite R0; ring). assert (B2: b2' o = b2) by (unfold b2'; rewrite R0; ring). assert (E1: e1' o = e1) by (unfold e1'; rewrite V0,cos_0,sin_0; ring). assert (E2: e2' o = e2) by (unfold e2'; rewrite V0,cos_0,sin_0; ring). rewrite B1 in S1. rewrite B2 in S2. rewrite E1 in S3. rewrite E2 in S4. rewrite Yz0 in S5.
 set (r := Rmin (Rmin s1 s2) (Rmin s3 (Rmin s4 s5))). assert (Rr: 0<r /\ r<=s1 /\ r<=s2 /\ r<=s3 /\ r<=s4 /\ r<=s5). { unfold r. pose proof (Rmin_l (Rmin s1 s2) (Rmin s3 (Rmin s4 s5))). pose proof (Rmin_r (Rmin s1 s2) (Rmin s3 (Rmin s4 s5))). pose proof (Rmin_l s1 s2). pose proof (Rmin_r s1 s2). pose proof (Rmin_l s3 (Rmin s4 s5)). pose proof (Rmin_r s3 (Rmin s4 s5)). pose proof (Rmin_l s4 s5). pose proof (Rmin_r s4 s5). split. repeat apply Rmin_glb_lt; auto. lra. }
 destruct Rr as [r00 [r1_ [r2_ [r3_ [r4_ r5_]]]]]. clearbody r.
 assert (W0p: 0<W01^2+W02^2) by (rewrite N0; auto).
 (* premier angle *)
 destruct (evite [(0,W01*q2-W02*q1,-(W01*q1+W02*q2));(0,W01*y2-W02*y1,-(W01*y1+W02*y2));(MM*(q1*y2-q2*y1),W01*(MM*q2+m0*y2)-W02*(MM*q1+m0*y1),-(W01*(MM*q1+m0*y1)+W02*(MM*q2+m0*y2)));(-(MM*m1/m0*(q1*y2-q2*y1)),W01*(MM*q2-m1*y2)-W02*(MM*q1-m1*y1),-(W01*(MM*q1-m1*y1)+W02*(MM*q2-m1*y2)))]) with (c:=0) (d:=r) as [th [dt [dt0 [I1 N1]]]]; auto.
 { assert (Nl: forall c d, 0<c^2+d^2 -> (W01*d-W02*c)^2+(-(W01*c+W02*d))^2<>0) by (intros c d Hcd; replace ((-(W01*c+W02*d))^2) with ((W01*c+W02*d)^2) by ring; now apply norme2). intros q Hq. cbn [In] in Hq. repeat destruct Hq as [<-|Hq]; cbn [fst snd]; try (now apply Nl). destruct Hq. }
 assert (Dd0: forall t d, 0<=d -> Rabs (t-t)<=d) by (intros t d Hd; rewrite Rminus_diag_eq,Rabs_R0; auto). assert (thr: Rabs th<=r) by (replace th with (th-0) by ring; apply I1; apply Dd0; lra). specialize (N1 th (Dd0 th dt ltac:(lra))).
 set (W1 := cos th*W01-sin th*W02). set (W2 := sin th*W01+cos th*W02).
 assert (Nm: forall x m, 0<m -> x/m = 0 -> x = 0). { intros x m Hm Z. replace x with (x/m*m) by (field; lra). rewrite Z. ring. }
 assert (C1: cx W1 W2 q1 q2<>0). { pose proof (N1 _ (or_introl eq_refl)) as Q. unfold ligne in Q. cbn [fst snd] in Q. unfold cx. intro Z. apply Q. eapply eq_trans; [|exact Z]. unfold W1,W2. ring. }
 assert (C2: cx W1 W2 y1 y2<>0). { pose proof (N1 _ (or_intror (or_introl eq_refl))) as Q. unfold ligne in Q. cbn [fst snd] in Q. unfold cx. intro Z. apply Q. eapply eq_trans; [|exact Z]. unfold W1,W2. ring. }
 assert (C3: cx (MM*q1+m0*W1) (MM*q2+m0*W2) (MM*q1+m0*y1) (MM*q2+m0*y2)<>0). { pose proof (N1 _ (or_intror (or_intror (or_introl eq_refl)))) as Q. unfold ligne in Q. cbn [fst snd] in Q. unfold cx. intro Z. apply Q. apply (Rmult_eq_reg_l m0); [|lra]. rewrite Rmult_0_r. eapply eq_trans; [|exact Z]. unfold W1,W2. ring. }
 assert (C4: cx (MM*q1+m0*W1) (MM*q2+m0*W2) (MM*q1-m1*y1) (MM*q2-m1*y2)<>0). { pose proof (N1 _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) as Q. unfold ligne in Q. cbn [fst snd] in Q. unfold cx. intro Z. apply Q. apply (Rmult_eq_reg_l m0); [|lra]. rewrite Rmult_0_r. eapply eq_trans; [|exact Z]. unfold W1,W2. field. lra. }
 clear N1. assert (cs1: sin th^2+cos th^2 = 1) by (pose proof (sin2_cos2 th) as Q; unfold Rsqr in Q; lra).
 assert (NW: W1^2+W2^2 = y1^2+y2^2). { rewrite <- N0. unfold W1,W2. transitivity ((sin th^2+cos th^2)*(W01^2+W02^2)). ring. rewrite cs1. ring. } assert (NW0: 0<W1^2+W2^2) by (rewrite NW; auto).
 set (zz := fun ph:R => fun i:nat => match i with 0%nat => th | 1%nat => ph | _ => 0 end). assert (Zr: forall ph, Rabs ph<=r -> forall i, (i<4)%nat -> Rabs (zz ph i-0)<=r) by (intros ph Hp i Hi; rewrite Rminus_0_r; destruct i as [|[|i]]; cbn [zz]; auto; rewrite Rabs_R0; lra).
 set (p1 := (m1*W1-m2*q1)/(m0+m1)). set (p2 := (m1*W2-m2*q2)/(m0+m1)). set (Y := p1^2+p2^2). assert (EY: forall ph, Yz (zz ph) = Y) by (intro ph; reflexivity).
 assert (Yn: Rabs (Y-Y0)<=h5). { rewrite <- (EY 0). apply S5. intros i Hi. eapply Rle_trans. apply (Zr 0). rewrite Rabs_R0; lra. auto. auto. } pose proof (Rmin_l (Y0/2) (Ne Y0/(2*(m0*MM)))) as m1_. pose proof (Rmin_r (Y0/2) (Ne Y0/(2*(m0*MM)))) as m2_. fold h5 in m1_,m2_. apply ab_ in Yn. assert (Yp: 0<Y) by lra.
 assert (Zp: 0<Ne Y). { assert (Q: m0*MM*(Y-Y0)<=Ne Y0/2). { apply Rle_trans with (m0*MM*(Ne Y0/(2*(m0*MM)))). apply Rmult_le_compat_l; lra. right. field. lra. } lra. }
 set (R_ := sqrt (Y/Y0)). set (V_ := sqrt (Ne Y/Ne Y0)). assert (R_0: 0<R_) by (apply sqrt_lt_R0; now apply Rdiv_lt_0_compat). assert (V_0: 0<V_) by (apply sqrt_lt_R0; now apply Rdiv_lt_0_compat). assert (RR: R_*R_ = Y/Y0) by (apply sqrt_sqrt; apply Rlt_le; now apply Rdiv_lt_0_compat). assert (VV: V_*V_ = Ne Y/Ne Y0) by (apply sqrt_sqrt; apply Rlt_le; now apply Rdiv_lt_0_compat).
 assert (NB: (R_*b1)^2+(R_*b2)^2 = Y) by (transitivity (R_*R_*Y0); [ring|rewrite RR; field; lra]).
 destruct (rot_ (R_*b1) (R_*b2) p1 p2) as [Hk [Ek1 Ek2]]. rewrite NB; auto. rewrite NB; reflexivity. set (k := (R_*b1*p1+R_*b2*p2)/((R_*b1)^2+(R_*b2)^2)) in *. set (s := (R_*b1*p2-R_*b2*p1)/((R_*b1)^2+(R_*b2)^2)) in *. clearbody k s.
 set (f1 := k*e1-s*e2). set (f2 := s*e1+k*e2). assert (Nf: 0<f1^2+f2^2) by (replace (f1^2+f2^2) with ((k^2+s^2)*(e1^2+e2^2)) by (unfold f1,f2; ring); rewrite Hk; lra).
 assert (Nu: 0<(MM*q1+m0*W1)^2+(MM*q2+m0*W2)^2). { assert (Q: (m0+m1)^2*Y = m1^2*(W1^2+W2^2)+m2^2*X-2*m1*m2*(W1*q1+W2*q2)) by (unfold Y,p1,p2; field; lra). assert (Hw: m0*m1*(W1^2+W2^2) = (m0+m1)*E-m2*MM*X) by (rewrite NW; exact Hy).
   assert (G: m1*m2*((MM*q1+m0*W1)^2+(MM*q2+m0*W2)^2) = (m0+m1)^2*Ne Y). { transitivity (m1*m2*(MM^2*X)+MM*m0*(2*m1*m2*(W1*q1+W2*q2))+m2*m0*(m0*m1*(W1^2+W2^2))). ring. replace (2*m1*m2*(W1*q1+W2*q2)) with (m1^2*(W1^2+W2^2)+m2^2*X-(m0+m1)^2*Y) by lra. transitivity (m1*m2*(MM^2*X)+MM*m0*(m2^2*X-(m0+m1)^2*Y)+(MM*m1+m2*m0)*(m0*m1*(W1^2+W2^2))). ring. rewrite Hw. ring. }
   apply Rmult_lt_reg_l with (m1*m2); auto. rewrite Rmult_0_r,G. apply Rmult_lt_0_compat; auto. apply pow_lt. lra. }
 (* second angle *)
 destruct (evite [(0,(MM*q1+m0*W1)*f2-(MM*q2+m0*W2)*f1,(MM*q1+m0*W1)*f1+(MM*q2+m0*W2)*f2);(MM/m2*(W1*p2-W2*p1),V_*(W1*f2-W2*f1),V_*(W1*f1+W2*f2));(MM/m1*(W1*p2-W2*p1),-(V_*(W1*f2-W2*f1)),-(V_*(W1*f1+W2*f2)))]) with (c:=0) (d:=r) as [ph [dp [dp0 [I2 N2]]]]; auto.
 { assert (Nl: (V_*(W1*f2-W2*f1))^2+(V_*(W1*f1+W2*f2))^2<>0). { replace ((V_*(W1*f2-W2*f1))^2+(V_*(W1*f1+W2*f2))^2) with (V_*V_*((W1*f2-W2*f1)^2+(W1*f1+W2*f2)^2)) by ring. pose proof (norme2 _ _ _ _ NW0 Nf) as Q. intro Z. apply Rmult_integral in Z. destruct Z as [Z|Z]; auto. assert (0<V_*V_) by now apply Rmult_lt_0_compat. lra. }
   intros q Hq. cbn [In] in Hq. destruct Hq as [<-|[<-|[<-|[]]]]; cbn [fst snd]. now apply norme2. exact Nl. intro Z. apply Nl. eapply eq_trans; [|exact Z]. ring. }
 assert (phr: Rabs ph<=r) by (replace ph with (ph-0) by ring; apply I2; apply Dd0; lra). specialize (N2 ph (Dd0 ph dp ltac:(lra))).
 set (g1 := V_*(cos ph*e1-sin ph*e2)). set (g2 := V_*(sin ph*e1+cos ph*e2)). assert (cs2: sin ph^2+cos ph^2 = 1) by (pose proof (sin2_cos2 ph) as Q; unfold Rsqr in Q; lra).
 assert (Ng: m1*m2*(g1^2+g2^2) = Ne Y). { transitivity (V_*V_*((sin ph^2+cos ph^2)*(m1*m2*(e1^2+e2^2)))). unfold g1,g2. ring. rewrite cs2,VV,He. field. lra. } assert (Ng0: 0<g1^2+g2^2) by (apply Rmult_lt_reg_l with (m1*m2); auto; rewrite Rmult_0_r,Ng; auto).
 exists (R_*b1),(R_*b2),g1,g2. split; [|split].
 - assert (Zz := Zr ph phr). assert (Le: forall s0, r<=s0 -> forall i, (i<4)%nat -> Rabs (zz ph i-0)<=s0) by (intros s0 Hs i Hi; specialize (Zz i Hi); lra). split; [exact (S1 (zz ph) (Le s1 r1_))|split; [exact (S2 (zz ph) (Le s2 r2_))|split; [exact (S3 (zz ph) (Le s3 r3_))|exact (S4 (zz ph) (Le s4 r4_))]]].
 - rewrite NB,Ng. auto.
 - exists W1,W2,k,s. cbv zeta. fold p1 p2. split. exact Hk. split. exact NW. split. split; assumption. split. auto.
   assert (Z1_: k*g1-s*g2 = V_*(cos ph*f1-sin ph*f2)) by (unfold g1,g2,f1,f2; ring). assert (Z2_: s*g1+k*g2 = V_*(sin ph*f1+cos ph*f2)) by (unfold g1,g2,f1,f2; ring). rewrite Z1_,Z2_.
   pose proof (N2 _ (or_introl eq_refl)) as Q1. pose proof (N2 _ (or_intror (or_introl eq_refl))) as Q2. pose proof (N2 _ (or_intror (or_intror (or_introl eq_refl)))) as Q3. unfold ligne in Q1,Q2,Q3. cbn [fst snd] in Q1,Q2,Q3. unfold cx. split; [|split].
   + intro Z. apply Q1. apply Rmult_eq_reg_l with V_; [|lra]. rewrite Rmult_0_r. eapply eq_trans; [|exact Z]. ring. + intro Z. apply Q2. apply (Rmult_eq_reg_l m2); [|lra]. rewrite Rmult_0_r. eapply eq_trans; [|exact Z]. field. lra. + intro Z. apply Q3. apply (Rmult_eq_reg_l m1); [|lra]. rewrite Rmult_0_r. eapply eq_trans; [|exact Z]. field. lra. Qed.
End De.
