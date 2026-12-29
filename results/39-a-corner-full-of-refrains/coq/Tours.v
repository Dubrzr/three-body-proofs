(* Pres d'un etat << good >>, vu pour un parametre l : un mouvement qui part de l'arret et retrouve l'arret apres N tours. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List FunctionalExtensionality. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat Kam2 Tore Proche Retour. Open Scope R_scope.
Lemma pos3 a b c : 0<=a -> 0<=b -> 0<=c -> 0<=a*b*c. Proof. intros. apply Rmult_le_pos; auto. now apply Rmult_le_pos. Qed.
Section R.
Context {L:Type} {cb:(L->R)->R->Prop}. Hypothesis C : calg cb.
Notation bd := (@bd L cb).
Variables (om:L->R*R)(s:R)(Ps:nat->nat->list mot)(rho a e:R)(W:nat->R)(r1 B1 Wm:R).
Hypotheses (Hs:0<s<=1)(HW:forall j, ser (fun n => wps rho (Ps j n)) (W j))(HWm:forall j, (j<4)%nat -> W j<=Wm)(e0:0<e)(ap:0<=a)(ar:a+2*e<=rho)(r10:0<r1)(B10:1<=B1).
Definition Dm := 2/r1*(B1+a). Definition Yb := 4*B1+7*Dm. Definition Cq := (/e*/e*(Yb*Yb)+/e*(7*Dm))*Wm. Definition Cc := 1+B1+B1*/(s*s)+Cq. Definition Ke := 3+4/r1.
Definition kk := Rmin 1 (Rmin (e/Yb) (e/(2*B1))).
Lemma W0 j : 0<=W j. Proof. eapply ser_pos; [|apply (HW j)]. intro n. apply wps0. lra. Qed.
Lemma csts : (0<=Dm /\ 0<Yb /\ 0<=Wm /\ 0<=Cq) /\ (1<=Cc /\ B1<=Cc /\ B1*/(s*s)<=Cc /\ Cq<=Cc) /\ 3<=Ke /\ (0<kk<=1 /\ Yb*kk<=e /\ 2*B1*kk<=e).
Proof. assert (d0: 0<=Dm). { unfold Dm. apply Rmult_le_pos; [|lra]. apply Rlt_le,Rdiv_lt_0_compat; lra. } assert (y0: 0<Yb) by (unfold Yb; lra). assert (w0: 0<=Wm) by (eapply Rle_trans; [apply (W0 0%nat)|apply HWm; lia]). assert (i0: 0</e) by now apply Rinv_0_lt_compat.
 assert (q0: 0<=Cq). { unfold Cq. apply Rmult_le_pos; auto. assert (0<=Yb*Yb) by (apply Rmult_le_pos; lra). apply Rplus_le_le_0_compat. apply pos3; lra. apply Rmult_le_pos; lra. } assert (s0: 0<=B1*/(s*s)). { apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. nra. }
 split; [auto|]. split. unfold Cc. repeat split; lra. split. unfold Ke. assert (0<4/r1) by (apply Rdiv_lt_0_compat; lra). lra.
 assert (h1: 0<e/Yb) by now apply Rdiv_lt_0_compat. assert (h2: 0<e/(2*B1)) by (apply Rdiv_lt_0_compat; lra). pose proof (Rmin_l 1 (Rmin (e/Yb) (e/(2*B1)))) as m1. pose proof (Rmin_r 1 (Rmin (e/Yb) (e/(2*B1)))) as m2. pose proof (Rmin_l (e/Yb) (e/(2*B1))) as m3. pose proof (Rmin_r (e/Yb) (e/(2*B1))) as m4. fold kk in m1,m2.
 split. split; auto. unfold kk. apply Rmin_glb_lt. lra. now apply Rmin_glb_lt. split.
 apply Rle_trans with (Yb*(e/Yb)). apply Rmult_le_compat_l; lra. right. field. lra. apply Rle_trans with (2*B1*(e/(2*B1))). apply Rmult_le_compat_l; lra. right. field. lra. Qed.
Section S.
Variables (r B a0 xi:R)(S:stt L)(l:L). Hypotheses (Hr:r1<=r)(HB:0<=B<=B1)(Ha:0<=a0<=a)(Hx:0<=xi<=1)(G:good (cb:=cb) Ps om s r B a0 xi S).
Definition Pf (X:vec) (j:nat) := val (Ps j) X.
Definition k0 (i:nat) (x:R*R) := K0 S i (l,x). Definition k1 (i:nat) (x:R*R) := K1 S i (l,x).
Definition u1 (i c:nat) (x:R*R) := U1 S i c (l,x). Definition n0 (i c:nat) (x:R*R) := N0 S i c (l,x). Definition n1 (i c:nat) (x:R*R) := N1 S i c (l,x).
Definition q (i c:nat) (x:R*R) := Q S i c (l,x). Definition t (c c':nat) := T S c c' l. Definition ti (c c':nat) := Ti S c c' l.
Lemma up F m : bd r F m -> m<=B1+a -> bd r1 F (B1+a). Proof. intros H Hm. apply (b_le_ (cb:=cb) _ _ m); auto. apply (bd_r C r); auto. lra. Qed.
Lemma ups F m : bd r F m -> m<=B1+a -> flip F Dm. Proof. intros H Hm. unfold Dm. apply (lipF C r1); auto. now apply (up F m). Qed.
Lemma ab F m p : bd r F m -> Rabs (F p)<=m. Proof. intro H. apply (bd_abs C r); auto. lra. Qed.
Lemma l1 F m : bd r F m -> m<=B1+a -> lip1 (fun x => F (l,x)).
Proof. intros H Hm. pose proof csts as [[d0 _] _]. exists (B1+a+Dm). split. lra. split. intro x. pose proof (ab F m (l,x) H). lra. intros x y. eapply Rle_trans. apply (ups F m H Hm). apply Rmult_le_compat_r. pose proof (Rabs_pos (fst x-fst y)). pose proof (Rabs_pos (snd x-snd y)). lra. lra. Qed.
Lemma psiA x J i : b2 J kk -> Rabs (psi k0 n0 x J i)<=a+e.
Proof. intros [j1 j2]. pose proof csts as [_ [_ [_ [[k0' k1'] [_ k3']]]]]. unfold psi. destruct (i<?4)%nat eqn:E; [|rewrite Rabs_R0; lra]. apply Nat.ltb_lt in E. apply Rle_trans with (a+(B1*kk+B1*kk)); [|lra]. apply ab_pl. unfold k0. pose proof (ab _ _ (l,x) (g_K0 _ _ _ _ _ _ _ _ G i E)). lra.
 apply ab_pl; apply ab_mul; auto; unfold n0. pose proof (ab _ _ (l,x) (g_N0 _ _ _ _ _ _ _ _ G i 0%nat E ltac:(lia))). lra. pose proof (ab _ _ (l,x) (g_N0 _ _ _ _ _ _ _ _ G i 1%nat E ltac:(lia))). lra. Qed.
Lemma s3x : s*s*s*xi<=xi /\ s*s*xi<=xi. Proof. assert (s*s<=1) by nra. assert (0<=s*s) by nra. assert (s*s*s<=1) by nra. assert (0<=s*s*s) by nra. split; nra. Qed.
(* derivee de l'erreur eK *)
Lemma eU j c p : (j<4)%nat -> (c<2)%nat -> Rabs (PD Ps j (K0 S) (fun i => U0 S i c) p-U1 S j c p)<=2/r1*xi.
Proof. intros Hj Hc. pose proof s3x as [z1 _]. pose proof (g_eK _ _ _ _ _ _ _ _ G j Hj) as H. assert (H': bd r1 (eK Ps S j) xi). { apply (b_le_ (cb:=cb) _ _ (s*s*s*xi)); auto. apply (bd_r C r); auto. lra. } destruct (cau C r1 _ xi c r10 H') as [G' [B' D']].
 assert (I: isd c (eK Ps S j) (fun p => PD Ps j (K0 S) (fun i => U0 S i c) p-U1 S j c p)).
 { unfold eK. apply isd_n; [|now apply (g_d1 _ _ _ _ _ _ _ _ G)]. apply (pv_ch Ps rho a e W HW e0 ap ar j c (K0 S) (fun i => U0 S i c) B). - intros i p' Hi. pose proof (ab _ _ p' (g_K0 _ _ _ _ _ _ _ _ G i Hi)). lra. - intros i p' Hi. now apply ab,(g_U0 _ _ _ _ _ _ _ _ G). - intros i Hi. now apply (g_d0 _ _ _ _ _ _ _ _ G). }
 rewrite (isd_uni c _ _ _ I D' p). apply (bd_abs C (r1/2)); auto. lra. Qed.
Lemma eN_ j c p : (j<4)%nat -> (c<2)%nat -> Rabs (PD Ps j (K0 S) (fun i => N0 S i c) p-(N1 S j c p+(U1 S j 0%nat p*T S 0%nat c (fst p)+U1 S j 1%nat p*T S 1%nat c (fst p))))<=xi.
Proof. intros Hj Hc. pose proof s3x as [_ z1]. pose proof (ab _ _ p (g_eN _ _ _ _ _ _ _ _ G j c Hj Hc)) as H. eapply Rle_trans; [|exact z1]. eapply Rle_trans; [|exact H]. right. f_equal. unfold eN,s2. ring. Qed.
Theorem local x D J ka j : (j<4)%nat -> 0<=ka<=kk -> b2 D ka -> b2 J ka -> Rabs (Pf (psi k0 n0 (pls x D) J) j-lin k1 u1 n1 j x (pls D (tj t 0 J,tj t 1 J)) J)<=Cc*(ka*ka)+Ke*xi.
Proof. intros Hj [kp kq] HD HJ. pose proof HD as [d1 d2]. pose proof HJ as [j1 j2]. pose proof csts as [[dm0 [yb0 [wm0 cq0]]] [[_ [_ [_ cc4]]] [_ [[k0' k1'] [k2' k3']]]]]. assert (i0: 0</e) by now apply Rinv_0_lt_compat. set (p := (l,x)). set (X0 := at4 (K0 S) p).
 set (Y1f := fun (i:nat) (p:L*(R*R)) => fst D*U0 S i 0%nat p+snd D*U0 S i 1%nat p+(fst J*N0 S i 0%nat p+snd J*N0 S i 1%nat p)). set (Y1 := at4 Y1f p). set (Rr := fun i => psi k0 n0 (pls x D) J i-X0 i-Y1 i).
 assert (ka2: 0<=ka*ka) by now apply Rmult_le_pos. assert (kak: ka*ka<=ka) by nra.
 assert (bR: bv Rr (7*Dm*(ka*ka))).
 { intro i. unfold Rr,X0,Y1,psi,at4. destruct (i<?4)%nat eqn:E; [|rewrite !Rminus_0_r,Rabs_R0; apply Rmult_le_pos; lra]. apply Nat.ltb_lt in E. unfold Y1f,k0,n0,p.
   assert (T1: Rabs (K0 S i (l,pls x D)-K0 S i (l,x)-(U0 S i 0%nat (l,x)*fst D+U0 S i 1%nat (l,x)*snd D))<=3*Dm*(ka*ka)). { apply taylor; auto. apply (g_d0 _ _ _ _ _ _ _ _ G); auto. apply (g_d0 _ _ _ _ _ _ _ _ G); auto. apply (ups _ B); [apply (g_U0 _ _ _ _ _ _ _ _ G); auto|lra]. apply (ups _ B); [apply (g_U0 _ _ _ _ _ _ _ _ G); auto|lra]. }
   assert (T2: forall c, (c<2)%nat -> Rabs (N0 S i c (l,pls x D)-N0 S i c (l,x))<=Dm*(2*ka)). { intros c Hc. eapply Rle_trans. apply (ups _ B); [apply (g_N0 _ _ _ _ _ _ _ _ G); auto|lra]. apply Rmult_le_compat_l; auto. unfold pls. cbn [fst snd]. replace (fst x+fst D-fst x) with (fst D) by ring. replace (snd x+snd D-snd x) with (snd D) by ring. lra. }
   pose proof (ab_mul _ _ _ _ (T2 0%nat ltac:(lia)) j1) as T3. pose proof (ab_mul _ _ _ _ (T2 1%nat ltac:(lia)) j2) as T4.
   replace (K0 S i (l,pls x D)+(N0 S i 0%nat (l,pls x D)*fst J+N0 S i 1%nat (l,pls x D)*snd J)-K0 S i (l,x)-(fst D*U0 S i 0%nat (l,x)+snd D*U0 S i 1%nat (l,x)+(fst J*N0 S i 0%nat (l,x)+snd J*N0 S i 1%nat (l,x)))) with ((K0 S i (l,pls x D)-K0 S i (l,x)-(U0 S i 0%nat (l,x)*fst D+U0 S i 1%nat (l,x)*snd D))+((N0 S i 0%nat (l,pls x D)-N0 S i 0%nat (l,x))*fst J+(N0 S i 1%nat (l,pls x D)-N0 S i 1%nat (l,x))*snd J)) by ring.
   eapply Rle_trans. apply (ab_pl _ _ _ _ T1 (ab_pl _ _ _ _ T3 T4)). right. ring. }
 assert (bY: bv Y1 (4*B1*ka)).
 { intro i. unfold Y1,at4. destruct (i<?4)%nat eqn:E; [|rewrite Rabs_R0; apply Rmult_le_pos; lra]. apply Nat.ltb_lt in E. unfold Y1f. replace (4*B1*ka) with (ka*B1+ka*B1+(ka*B1+ka*B1)) by ring.
   assert (u: forall c, (c<2)%nat -> Rabs (U0 S i c p)<=B1) by (intros c Hc; pose proof (ab _ _ p (g_U0 _ _ _ _ _ _ _ _ G i c E Hc)); lra). assert (v: forall c, (c<2)%nat -> Rabs (N0 S i c p)<=B1) by (intros c Hc; pose proof (ab _ _ p (g_N0 _ _ _ _ _ _ _ _ G i c E Hc)); lra).
   apply ab_pl; apply ab_pl; apply ab_mul; auto. }
 assert (Dk: 7*Dm*(ka*ka)<=7*Dm*ka) by (apply Rmult_le_compat_l; lra). set (m := Yb*ka). assert (B1k: 0<=4*B1*ka) by (apply Rmult_le_pos; lra). assert (Dk0: 0<=7*Dm*ka) by (apply Rmult_le_pos; lra).
 assert (bR': bv Rr m) by (intro i; eapply Rle_trans; [apply bR|]; unfold m,Yb; lra). assert (bY': bv Y1 m) by (intro i; eapply Rle_trans; [apply bY|]; unfold m,Yb; lra). assert (bZ: bv (vad Y1 Rr) m). { intro i. unfold vad. eapply Rle_trans. apply (ab_pl _ _ _ _ (bY i) (bR i)). unfold m,Yb. lra. }
 assert (bX: bv X0 a). { intro i. apply (at4_all _ (fun z => Rabs z<=a)). intros i' Hi'. pose proof (ab _ _ p (g_K0 _ _ _ _ _ _ _ _ G i' Hi')). lra. now rewrite Rabs_R0. }
 assert (me: m<=e). { unfold m. eapply Rle_trans; [|exact k2']. apply Rmult_le_compat_l; lra. } pose proof (W0 j) as wj. pose proof (HWm j Hj) as wj'.
 pose proof (val_rem (Ps j) rho (W j) a e X0 (vad Y1 Rr) m (HW j) e0 ap ltac:(lra) bX bZ) as V1. rewrite (der_ad (Ps j) rho (W j) a e (HW j) e0 ap ltac:(lra) X0 Y1 Rr m bX bY' bR') in V1.
 destruct (derS (Ps j) rho (W j) a e (HW j) e0 ap ltac:(lra) X0 Rr _ bX bR) as [_ V2].
 replace (val (Ps j) (vad X0 (vad Y1 Rr))) with (Pf (psi k0 n0 (pls x D) J) j) in V1 by (unfold Pf; apply val_ext; intro i; unfold vad,Rr; ring).
 assert (V3: der (Ps j) X0 Y1 = fst D*PD Ps j (K0 S) (fun i => U0 S i 0%nat) p+snd D*PD Ps j (K0 S) (fun i => U0 S i 1%nat) p+(fst J*PD Ps j (K0 S) (fun i => N0 S i 0%nat) p+snd J*PD Ps j (K0 S) (fun i => N0 S i 1%nat) p)).
 { apply (PD_4 Ps rho a e W HW e0 ap ar (K0 S) p) with (g1 := fun _ => fst D) (g2 := fun _ => snd D) (g3 := fun _ => fst J) (g4 := fun _ => snd J) (D := Y1f). intros i Hi. pose proof (ab _ _ p (g_K0 _ _ _ _ _ _ _ _ G i Hi)). lra. intros i Hi. reflexivity. }
 pose proof (ab _ _ p (g_eK _ _ _ _ _ _ _ _ G j Hj)) as V4. unfold eK in V4. change (PV Ps j (K0 S) p) with (val (Ps j) X0) in V4. pose proof s3x as [z1 z2].
 pose proof (eU j 0 p Hj ltac:(lia)) as q0'. pose proof (eU j 1 p Hj ltac:(lia)) as q1'. pose proof (eN_ j 0 p Hj ltac:(lia)) as q2'. pose proof (eN_ j 1 p Hj ltac:(lia)) as q3'. cbn [fst] in q2',q3'.
 set (d0 := PD Ps j (K0 S) (fun i => U0 S i 0%nat) p) in *. set (d1' := PD Ps j (K0 S) (fun i => U0 S i 1%nat) p) in *. set (d2' := PD Ps j (K0 S) (fun i => N0 S i 0%nat) p) in *. set (d3' := PD Ps j (K0 S) (fun i => N0 S i 1%nat) p) in *.
 set (w0 := d0-U1 S j 0%nat p) in *. set (w1 := d1'-U1 S j 1%nat p) in *. set (w2 := d2'-_) in *. set (w3 := d3'-_) in *.
 assert (E: Pf (psi k0 n0 (pls x D) J) j-lin k1 u1 n1 j x (pls D (tj t 0 J,tj t 1 J)) J = (Pf (psi k0 n0 (pls x D) J) j-val (Ps j) X0-(der (Ps j) X0 Y1+der (Ps j) X0 Rr))+der (Ps j) X0 Rr+(val (Ps j) X0-K1 S j p)+((fst D*w0+snd D*w1)+(fst J*w2+snd J*w3))).
 { rewrite V3. unfold lin,k1,u1,n1,tj,t,pls,w0,w1,w2,w3. cbn [fst snd]. fold p. change (fst p) with l. ring. }
 rewrite E. assert (r2: 0<=2/r1) by (apply Rlt_le,Rdiv_lt_0_compat; lra). assert (rx: 0<=2/r1*xi) by (apply Rmult_le_pos; lra).
 assert (Z: Rabs ((fst D*w0+snd D*w1)+(fst J*w2+snd J*w3))<=(1*(2/r1*xi)+1*(2/r1*xi))+(1*xi+1*xi)) by (apply ab_pl; apply ab_pl; apply ab_mul; auto; lra).
 eapply Rle_trans. apply (ab_pl _ _ _ _ (ab_pl _ _ _ _ (ab_pl _ _ _ _ V1 V2) V4) Z). unfold Ke. replace ((3+4/r1)*xi) with (3*xi+2*(2/r1*xi)) by (field; lra).
 assert (F1: /e*/e*(m*m)*W j+/e*(7*Dm*(ka*ka))*W j<=Cq*(ka*ka)). { replace (Cq*(ka*ka)) with ((/e*/e*(m*m)+/e*(7*Dm*(ka*ka)))*Wm) by (unfold Cq,m; ring). rewrite <- Rmult_plus_distr_r. apply Rmult_le_compat_l; auto. assert (m00: 0<=m) by (unfold m; apply Rmult_le_pos; lra). assert (0<=m*m) by now apply Rmult_le_pos. assert (0<=7*Dm*(ka*ka)) by (apply Rmult_le_pos; lra). apply Rplus_le_le_0_compat. apply pos3; lra. apply Rmult_le_pos; lra. }
 assert (F2: Cq*(ka*ka)<=Cc*(ka*ka)) by (apply Rmult_le_compat_r; lra). lra. Qed.
Lemma Plip j : (j<4)%nat -> exists M, 0<=M /\ forall X Y d, (forall i, Rabs (X i)<=a+e) -> (forall i, Rabs (Y i)<=a+e) -> (forall i, Rabs (X i-Y i)<=d) -> Rabs (Pf X j-Pf Y j)<=M*d.
Proof. intro Hj. pose proof (W0 j) as wj. assert (i0: 0</e) by now apply Rinv_0_lt_compat. exists (4*/e*W j). split. repeat apply Rmult_le_pos; lra. intros X Y d HX HY Hd. assert (d0: 0<=d) by (eapply Rle_trans; [apply Rabs_pos|apply (Hd 0%nat)]). destruct (Rle_or_lt d (e/2)) as [h|h].
 - pose proof (val_cont (Ps j) rho (W j) (a+e) (e/2) Y (fun i => X i-Y i) d (HW j) ltac:(lra) ltac:(lra) ltac:(lra) HY Hd) as K. unfold Pf. rewrite (val_ext (Ps j) X (vad Y (fun i => X i-Y i))) by (intro i; unfold vad; ring). eapply Rle_trans. exact K. replace (4*/e*W j*d) with ((4*/e*d)*W j) by ring. apply Rmult_le_compat_r; auto. replace (/(e/2)*d+/(e/2)*/(e/2)*(d*d)) with (2*/e*d+(4*/e*/e*d)*d) by (field; lra). assert ((4*/e*/e*d)*d<=(4*/e*/e*d)*(e/2)) by (apply Rmult_le_compat_l; [repeat apply Rmult_le_pos; lra|lra]). replace ((4*/e*/e*d)*(e/2)) with (2*/e*d) in H by (field; lra). lra.
 - assert (K: forall Z, (forall i, Rabs (Z i)<=a+e) -> Rabs (val (Ps j) Z)<=W j). { intros Z HZ. pose proof (val_b (bsup_ok unit) (Ps j) rho (W j) (HW j) (fun i _ => Z i) (a+e) (bvs _ _ HZ) ltac:(lra)) as [_ K]. exact (K tt). }
   unfold Pf. eapply Rle_trans. apply (ab_mi _ _ _ _ (K X HX) (K Y HY)). assert (1<=2*/e*d). { apply Rmult_le_reg_l with e; auto. replace (e*(2*/e*d)) with (2*d) by (field; lra). lra. } replace (4*/e*W j*d) with ((2*/e*d)*(2*W j)) by ring. rewrite <- (Rmult_1_l (W j+W j)). replace (W j+W j) with (2*W j) by ring. apply Rmult_le_compat_r; lra. Qed.
Theorem tours N p2 et : (1<=N)%nat -> 0<et -> 153600*(Cc*Cc*Cc*Cc*Cc*Cc*Cc)*et<=1 -> 20*(Cc*Cc)*(et/INR N)<=kk -> Ke*xi<=1/16 -> Ke*xi<=Cc*((20*(Cc*Cc)*(et/INR N))*(20*(Cc*Cc)*(et/INR N))) -> b2 (INR N*fst (om l)-fst p2,INR N*snd (om l)-snd p2) et ->
 exists (b J:nat->R*R), b 0%nat = (0,0) /\ b N = p2 /\ (forall j, (j<=N)%nat -> b2 (J j) (4*(Cc*(et/INR N)))) /\ forall j i, (j<N)%nat -> (i<4)%nat -> val (Ps i) (psi k0 n0 (neg (b (Datatypes.S j))) (J (Datatypes.S j))) = sig i*val (Ps i) (psi k0 n0 (b j) (J j)).
Proof. intros HN Het H1 H2 H3 H4 H5. pose proof csts as [[dm0 [yb0 [wm0 cq0]]] [[cc1 [cc2 [cc3 cc4]]] [ke [[k0' k1'] [k2' k3']]]]].
 apply (proche Pf k0 k1 u1 n0 n1 q t ti (om l) Cc (Ke*xi) kk (a+e)); auto.
 - exact local.
 - intros i x Hi. now apply (g_p1 _ _ _ _ _ _ _ _ G).
 - intros i c x Hi Hc. now apply (g_q1 _ _ _ _ _ _ _ _ G).
 - intros i c x Hi Hc. unfold u1. apply (isd_par c (K1 S i) (U1 S i c) om (sig i)). now apply (g_d1 _ _ _ _ _ _ _ _ G). intros l' x'. now apply (g_p1 _ _ _ _ _ _ _ _ G).
 - intros h i x Hh Hi. unfold q. pose proof (ab _ _ (l,x) (g_Q _ _ _ _ _ _ _ _ G h i Hh Hi)). lra.
 - intros c c' Hc Hc'. assert (s2: 0<s*s<=1) by nra. split.
   + unfold t. pose proof (ca_abs _ C _ _ l (g_T _ _ _ _ _ _ _ _ G c c' Hc Hc')) as h. assert (B*(s*s)<=B1*1) by (apply Rmult_le_compat; lra). lra.
   + unfold ti. pose proof (ca_abs _ C _ _ l (g_Ti _ _ _ _ _ _ _ _ G c c' Hc Hc')) as h. cbv beta in h. rewrite Rabs_mult,(Rabs_right (s*s)) in h by lra. apply Rle_trans with (B1*/(s*s)); auto. apply Rmult_le_reg_l with (s*s). lra. replace (s*s*(B1*/(s*s))) with B1 by (field; lra). lra.
 - intros i j x Hi Hj. pose proof (ab _ _ (l,x) (g_eQ _ _ _ _ _ _ _ _ G i j Hi Hj)) as h. assert (xi<=Ke*xi) by nra. eapply Rle_trans; [|exact H]. eapply Rle_trans; [|exact h]. right. f_equal. unfold eQ,s4,M1,u1,n1,q. ring.
 - intros c c' Hc Hc'. pose proof (ca_abs _ C _ _ l (g_eT _ _ _ _ _ _ _ _ G c c' Hc Hc')) as h. assert (xi<=Ke*xi) by nra. eapply Rle_trans; [|exact H]. eapply Rle_trans; [|exact h]. right. f_equal.
 - intros i Hi. apply (l1 _ a0). now apply (g_K0 _ _ _ _ _ _ _ _ G). lra.
 - intros i c Hi Hc. apply (l1 _ B). now apply (g_N0 _ _ _ _ _ _ _ _ G). lra.
 - intros h i Hh Hi. apply (l1 _ B). now apply (g_Q _ _ _ _ _ _ _ _ G). lra.
 - intros x J i HJ. now apply psiA.
 - exact Plip. Qed.
End S.
End R.
Print Assumptions tours.
