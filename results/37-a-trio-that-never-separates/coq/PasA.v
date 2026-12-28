(* Premiere moitie d'un pas de Newton : corriger K0 et K1. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat. Import ListNotations. Open Scope R_scope.
Section A.
Context {L:Type} {cb:(L->R)->R->Prop}. Hypothesis C : calg cb.
Variables (om:L->R*R)(Gm:R)(tau:nat)(Y s xi:R).
Hypotheses (Ht:(1<=tau)%nat)(G0:0<=Gm)(HsD:forall k l, k<>(0,0)%Z -> sin (ph k (om l)/2)<>0)(Hc:forall k, k<>(0,0)%Z -> cb (ct om k) (Gm*nf k^tau)).
Hypotheses (HY:4<=Y)(Hs:0<s<=1)(Hx:0<=xi<=1).
Notation mo := (mo Y s xi). Notation bd := (@bd L cb).
Variables (Ps:nat->nat->list mot)(rho a e:R)(W:nat->R).
Hypotheses (HW:forall j, ser (fun n => wps rho (Ps j n)) (W j))(e0:0<e)(ap:0<=a)(ar:a+2*e<=rho)(C1:forall j, /e*W j<=Y)(C2:forall j, 2*(/e*/e)*W j<=Y*s).
Variables (r d B a0:R)(S:stt L).
Hypotheses (Hd:0<d)(Hr:5*d<=r)(d1:d<=1)(dY:/d<=Y)(KY:Kd Gm tau d*(s*s)<=Y)(BY:0<=B<=Y)(aa:0<=a0<=a)(G:good (cb:=cb) Ps om s r B a0 xi S)(petit:mo 12 1 1<=e).
Notation CA r := (bd_calg C r).
Lemma rr k : 0<=k<=5 -> 0<=r-k*d. Proof. intro H. assert (k*d<=5*d) by (apply Rmult_le_compat_r; lra). lra. Qed.
Definition w (h:nat) p := s4 (fun j p => Q S h j p*eK Ps S j p) p.
Lemma BO : B<=mo 1 0 0. Proof. unfold Ordre.mo. cbn. lra. Qed.
Lemma bB q f : bd q f B -> bd q f (mo 1 0 0). Proof. apply b_le_. exact BO. Qed.
Lemma m031 : s*s*s*xi = mo 0 3 1. Proof. unfold Ordre.mo. cbn. ring. Qed. Lemma m021 : s*s*xi = mo 0 2 1. Proof. unfold Ordre.mo. cbn. ring. Qed. Lemma m001 : xi = mo 0 0 1. Proof. unfold Ordre.mo. cbn. ring. Qed.
Lemma r0' : 0<=r. Proof. lra. Qed.
Lemma eKO j : (j<4)%nat -> bd r (eK Ps S j) (mo 0 3 1). Proof. intro H. rewrite <- m031. now apply (g_eK _ _ _ _ _ _ _ _ G). Qed.
Lemma w_b h : (h<4)%nat -> bd r (w h) (mo 2 3 1).
Proof. intro H. unfold w. apply (O_4 Y s xi HY Hs Hx (CA r r0')). intros j Hj. apply (O_m Y s xi (CA r r0') _ _ 1 0 0 0 3 1). apply bB. now apply (g_Q _ _ _ _ _ _ _ _ G). now apply eKO. Qed.
Lemma TO c c' : (c<2)%nat -> (c'<2)%nat -> cb (T S c c') (mo 1 2 0). Proof. intros H K. apply (b_le C _ (B*(s*s))). unfold Ordre.mo. cbn. replace (Y*1*(s*(s*1))*1) with (Y*(s*s)) by ring. apply Rmult_le_compat_r; nra. now apply (g_T _ _ _ _ _ _ _ _ G). Qed.
Lemma TiO c c' f k m j : (c<2)%nat -> (c'<2)%nat -> cb f (mo k (Datatypes.S (Datatypes.S m)) j) -> cb (fun l => Ti S c c' l*f l) (mo (Datatypes.S k) m j).
Proof. intros H K Hf. assert (s0: 0<s*s) by nra. apply (b_eq C (fun l => (s*s*Ti S c c' l)*(/(s*s)*f l))). intro l. field. lra. apply (b_le C _ (B*(Rabs (/(s*s))*mo k (Datatypes.S (Datatypes.S m)) j))).
 rewrite Rabs_right by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). replace (/(s*s)*mo k (Datatypes.S (Datatypes.S m)) j) with (mo k m j) by (unfold Ordre.mo; cbn [pow]; field; lra). rewrite <- mo_S. apply Rmult_le_compat_r. now apply mo0. lra. apply (ca_mul _ C). now apply (g_Ti _ _ _ _ _ _ _ _ G). now apply (b_scal C). Qed.
Lemma bdr k m f M : 0<=k -> m<=5 -> k<=m -> bd (r-k*d) f M -> bd (r-m*d) f M.
Proof. intros H1 H2 H3. apply (bd_r C). split. apply rr. lra. assert (k*d<=m*d) by (apply Rmult_le_compat_r; lra). lra. Qed.
Lemma bdr0 m f M : 0<=m<=5 -> bd r f M -> bd (r-m*d) f M. Proof. intros H K. apply (bdr 0 m); try lra. now replace (r-0*d) with r by ring. Qed.
(* les quatre corrections elementaires *)
Theorem corrA : exists a_0 a_1 b_0 b_1 er:nat->L*(R*R)->R, (forall c, (c<2)%nat ->
 bd (r-2*d) (a_0 c) (mo 7 1 1) /\ bd (r-2*d) (a_1 c) (mo 7 1 1) /\ bd (r-2*d) (b_0 c) (mo 9 1 1) /\ bd (r-2*d) (b_1 c) (mo 9 1 1) /\ bd (r-2*d) (er c) (mo 7 3 2) /\
 pairs (fun _ => (0,0)) (-1) (a_0 c) /\ pairs om (-1) (a_1 c) /\ pairs (fun _ => (0,0)) 1 (b_0 c) /\ pairs om 1 (b_1 c)) /\
 forall c p, (c<2)%nat -> b_1 c p = b_0 c p+w (2+c) p /\ a_1 c p = a_0 c p+w c p+s2 (fun c' p => T S c c' (fst p)*b_0 c' p) p-er c p.
Proof. assert (D1: 0<d<=r) by lra. destruct (SDe2 C om Gm tau Y s xi Ht G0 HsD Hc HY Hs Hx r d D1 d1 KY (fun c => w (2+c)) 2 1 1) as [b0 [b1 Hb]]. intros c Hc'. apply w_b. lia.
 assert (CB1: calg (bd (r-d))) by (apply (bd_calg C); lra). set (h := fun c p => w c p+s2 (fun c' p => T S c c' (fst p)*b0 c' p) p).
 assert (Bh: forall c, (c<2)%nat -> bd (r-d) (h c) (mo 6 3 1)). { intros c Hc'. unfold h. apply (O_p Y s xi HY Hs Hx CB1 (w c) (s2 (fun c' p => T S c c' (fst p)*b0 c' p))). apply (O_w Y s xi HY Hs Hx CB1 _ 2 3 1); try lia. apply (bd_r C r). lra. apply w_b. lia. apply (O_2 Y s xi HY Hs Hx CB1). intros c' Hc''. apply (O_m Y s xi CB1 _ _ 1 2 0 3 1 1). apply (bd_co C). now apply TO. now apply Hb. }
 assert (D2: 0<d<=r-d) by lra. destruct (SDo2 C om Gm tau Y s xi Ht G0 HsD Hc HY Hs Hx (r-d) d D2 d1 KY h 6 1 1 Bh) as [eta [a_0 [a_1 Ha]]].
 set (k := fun c l => -s2 (fun c' l => Ti S c c' l*eta c' l) l). assert (Bk: forall c, (c<2)%nat -> cb (k c) (mo 8 1 1)). { intros c Hc'. unfold k. apply (O_o Y s xi C). apply (O_2 Y s xi HY Hs Hx C). intros c' Hc''. apply TiO; auto. now apply Ha. }
 set (er := fun (c:nat) (p:L*(R*R)) => s2 (fun c' p => eT S c c' (fst p)*eta c' (fst p)) p). replace (r-d-d) with (r-2*d) in Ha by ring. pose proof (bd_calg C (r-2*d) ltac:(lra)) as CB2.
 exists a_0,a_1,(fun c p => b0 c p+k c (fst p)),(fun c p => b1 c p+k c (fst p)),er. split.
 - intros c Hc'. destruct (Hb c Hc') as [B0 [B1 [Eb [P0 P1]]]]. destruct (Ha c Hc') as [Be [A0 [A1 [Ea [P2 P3]]]]]. split; auto. split; auto.
   assert (BB: forall u, bd (r-d) u (mo 3 1 1) -> bd (r-2*d) (fun p => u p+k c (fst p)) (mo 9 1 1)). { intros u Hu. apply (O_p Y s xi HY Hs Hx CB2 u (fun p => k c (fst p))). apply (O_w Y s xi HY Hs Hx CB2 _ 3 1 1); try lia. apply (bd_r C (r-d)); auto; lra. apply (bd_co C). now apply Bk. }
   split. now apply BB. split. now apply BB. split. { unfold er. apply (O_2 Y s xi HY Hs Hx CB2). intros c' Hc''. apply (O_m Y s xi CB2 _ _ 0 0 1 6 3 1). apply (bd_co C). rewrite <- m001. now apply (g_eT _ _ _ _ _ _ _ _ G). apply (bd_co C). now apply Ha. }
   split; auto. split; auto. split; intros l x; cbn [fst]. rewrite P0. ring. rewrite P1. ring.
 - intros c p Hc'. destruct (Hb c Hc') as [_ [_ [Eb _]]]. destruct (Ha c Hc') as [_ [_ [_ [Ea _]]]]. split. specialize (Eb p). cbn [Nat.add] in *. lra.
   specialize (Ea p). unfold h in Ea. replace (a_1 c p) with (a_0 c p+(a_1 c p-a_0 c p)) by ring. rewrite Ea. unfold er,k,eT,s2. destruct c as [|[|c]]; [| |lia]; unfold dl; cbn [Nat.eqb]; ring. Qed.
Lemma K0a q i p : 0<=q -> q<=r -> (i<4)%nat -> Rabs (K0 S i p)<=a.
Proof. intros q0 q1 H. eapply Rle_trans; [|apply (proj2 aa)]. apply (ca_abs _ (CA r r0') _ _ p (g_K0 _ _ _ _ _ _ _ _ G i H)). Qed.
Lemma B0' : 0<=B. Proof. lra. Qed.
Lemma cbB (f:L*(R*R)->R) p : bd r f B -> Rabs (f p)<=B. Proof. intro H. exact (ca_abs _ (CA r r0') _ _ p H). Qed.
Lemma PDU j c p dE : (j<4)%nat -> (c<2)%nat -> isd c (eK Ps S j) dE -> PD Ps j (K0 S) (fun i => U0 S i c) p = dE p+U1 S j c p.
Proof. intros Hj Hc' HE. assert (Q: isd c (eK Ps S j) (fun p => PD Ps j (K0 S) (fun i => U0 S i c) p-U1 S j c p)). { unfold eK. apply (isd_n c (PV Ps j (K0 S)) (PD Ps j (K0 S) (fun i => U0 S i c)) (K1 S j) (U1 S j c)).
 - apply (pv_ch Ps rho a e W HW e0 ap ar j c (K0 S) (fun i => U0 S i c) B). intros i q Hi. now apply (K0a r); try lra. intros i q Hi. apply cbB. now apply (g_U0 _ _ _ _ _ _ _ _ G). intros i Hi. now apply (g_d0 _ _ _ _ _ _ _ _ G).
 - now apply (g_d1 _ _ _ _ _ _ _ _ G). } rewrite (isd_uni c _ _ _ HE Q p). ring. Qed.
Theorem pasA : exists D0 D1:nat->L*(R*R)->R, (forall i, (i<4)%nat -> bd (r-2*d) (D0 i) (mo 12 1 1) /\ bd (r-2*d) (D1 i) (mo 12 1 1) /\ pairs (fun _ => (0,0)) (sig i) (D0 i) /\ pairs om (sig i) (D1 i)) /\
 forall j, (j<4)%nat -> bd (r-2*d) (fun p => PV Ps j (fun i p => K0 S i p+D0 i p) p-(K1 S j p+D1 j p)) (mo 30 3 2).
Proof. destruct corrA as [a_0 [a_1 [b_0 [b_1 [er [H1 H2]]]]]]. pose proof (bd_calg C (r-2*d) ltac:(lra)) as CB.
 set (D0 := fun (i:nat) (p:L*(R*R)) => s2 (fun c p => U0 S i c p*a_0 c p) p+s2 (fun c p => N0 S i c p*b_0 c p) p). set (D1 := fun (i:nat) (p:L*(R*R)) => s2 (fun c p => U1 S i c p*a_1 c p) p+s2 (fun c p => N1 S i c p*b_1 c p) p).
 assert (BD: forall (U N:nat->L*(R*R)->R) (u v:nat->L*(R*R)->R), (forall c, (c<2)%nat -> bd r (U c) B /\ bd r (N c) B /\ bd (r-2*d) (u c) (mo 7 1 1) /\ bd (r-2*d) (v c) (mo 9 1 1)) -> bd (r-2*d) (fun p => s2 (fun c p => U c p*u c p) p+s2 (fun c p => N c p*v c p) p) (mo 12 1 1)).
 { intros U N u v H. apply (O_p Y s xi HY Hs Hx CB). apply (O_w Y s xi HY Hs Hx CB _ 9 1 1); try lia. apply (O_2 Y s xi HY Hs Hx CB). intros c Hc'. apply (O_m Y s xi CB _ _ 1 0 0 7 1 1). apply bB. apply (bdr0 2); try lra. now apply H. now apply H. apply (O_2 Y s xi HY Hs Hx CB). intros c Hc'. apply (O_m Y s xi CB _ _ 1 0 0 9 1 1). apply bB. apply (bdr0 2); try lra. now apply H. now apply H. }
 assert (Bd0: forall i, (i<4)%nat -> bd (r-2*d) (D0 i) (mo 12 1 1)). { intros i Hi. apply (BD (U0 S i) (N0 S i) a_0 b_0). intros c Hc'. split. now apply (g_U0 _ _ _ _ _ _ _ _ G). split. now apply (g_N0 _ _ _ _ _ _ _ _ G). split; now apply H1. }
 assert (Bd1: forall i, (i<4)%nat -> bd (r-2*d) (D1 i) (mo 12 1 1)). { intros i Hi. apply (BD (U1 S i) (N1 S i) a_1 b_1). intros c Hc'. split. now apply (g_U1 _ _ _ _ _ _ _ _ G). split. now apply (g_N1 _ _ _ _ _ _ _ _ G). split; now apply H1. }
 exists D0,D1. split.
 - intros i Hi. split; auto. split; auto.
   assert (Pu0: forall c, (c<2)%nat -> pairs (fun _ => (0,0)) (-sig i) (U0 S i c)). { intros c Hc'. unfold pairs. apply (isd_par c (K0 S i) (U0 S i c) (fun _ => (0,0)) (sig i)). now apply (g_d0 _ _ _ _ _ _ _ _ G). intros l x. rewrite ref0. now apply (g_p0 _ _ _ _ _ _ _ _ G). }
   assert (Pu1: forall c, (c<2)%nat -> pairs om (-sig i) (U1 S i c)). { intros c Hc'. unfold pairs. apply (isd_par c (K1 S i) (U1 S i c) om (sig i)). now apply (g_d1 _ _ _ _ _ _ _ _ G). intros l x. now apply (g_p1 _ _ _ _ _ _ _ _ G). }
   split; intros l x; unfold D0,D1,s2.
   + rewrite !Pu0 by lia. destruct (H1 0%nat ltac:(lia)) as [_ [_ [_ [_ [_ [P0 [_ [P1 _]]]]]]]]. destruct (H1 1%nat ltac:(lia)) as [_ [_ [_ [_ [_ [P2 [_ [P3 _]]]]]]]]. rewrite P0,P1,P2,P3. rewrite !ref0,!(g_q0 _ _ _ _ _ _ _ _ G) by lia. ring.
   + rewrite !Pu1 by lia. destruct (H1 0%nat ltac:(lia)) as [_ [_ [_ [_ [_ [_ [P0 [_ P1]]]]]]]]. destruct (H1 1%nat ltac:(lia)) as [_ [_ [_ [_ [_ [_ [P2 [_ P3]]]]]]]]. rewrite P0,P1,P2,P3. rewrite !(g_q1 _ _ _ _ _ _ _ _ G) by lia. ring.
 - intros j Hj. assert (Dr: 0<d<=r) by lra. destruct (O_d Y s xi HY Hs Hx C r d 0 (eK Ps S j) 0 3 1 Dr dY (eKO j Hj)) as [E0 [BE0 IE0]]. destruct (O_d Y s xi HY Hs Hx C r d 1 (eK Ps S j) 0 3 1 Dr dY (eKO j Hj)) as [E1 [BE1 IE1]].
   assert (Rem: bd (r-2*d) (fun p => PV Ps j (fun i p => K0 S i p+D0 i p) p-PV Ps j (K0 S) p-PD Ps j (K0 S) D0 p) (mo 25 3 2)). { apply (pv_rem Ps rho a e W Y s xi HW e0 ap ar C2 HY Hs Hx CB j (K0 S) D0 12 1 1); auto. intros i Hi. apply (b_le_ _ _ a0). lra. apply (bdr0 2); try lra. now apply (g_K0 _ _ _ _ _ _ _ _ G). }
   set (R1 := fun p => E0 p*a_0 0%nat p+E1 p*a_0 1%nat p). set (R2 := s2 (fun c p => eN Ps S j c p*b_0 c p)). set (R3 := s4 (fun i p => eQ S j i p*eK Ps S i p)). set (R4 := s2 (fun c p => U1 S j c p*er c p)).
   assert (BR1: bd (r-2*d) R1 (mo 26 3 2)). { unfold R1. apply (O_w Y s xi HY Hs Hx CB _ 9 3 2); try lia. apply (O_p Y s xi HY Hs Hx CB); (apply (O_w Y s xi HY Hs Hx CB _ (1+7) (3+1) (1+1)); [|lia|lia|lia]); apply (O_m Y s xi CB); try (apply H1; lia); replace (r-d) with (r-1*d) in * by ring; apply (bdr 1 2); auto; lra. }
   assert (BR2: bd (r-2*d) R2 (mo 26 3 2)). { unfold R2. apply (O_w Y s xi HY Hs Hx CB _ 10 3 2); try lia. apply (O_2 Y s xi HY Hs Hx CB). intros c Hc'. apply (O_m Y s xi CB _ _ 0 2 1 9 1 1). apply (bdr0 2); try lra. rewrite <- m021. now apply (g_eN _ _ _ _ _ _ _ _ G). now apply H1. }
   assert (BR3: bd (r-2*d) R3 (mo 26 3 2)). { unfold R3. apply (O_w Y s xi HY Hs Hx CB _ 1 3 2); try lia. apply (O_4 Y s xi HY Hs Hx CB). intros c Hc'. apply (O_m Y s xi CB _ _ 0 0 1 0 3 1). apply (bdr0 2); try lra. rewrite <- m001. now apply (g_eQ _ _ _ _ _ _ _ _ G). apply (bdr0 2); try lra. now apply eKO. }
   assert (BR4: bd (r-2*d) R4 (mo 26 3 2)). { unfold R4. apply (O_w Y s xi HY Hs Hx CB _ 9 3 2); try lia. apply (O_2 Y s xi HY Hs Hx CB). intros c Hc'. apply (O_m Y s xi CB _ _ 1 0 0 7 3 2). apply bB. apply (bdr0 2); try lra. now apply (g_U1 _ _ _ _ _ _ _ _ G). now apply H1. }
   apply (b_eq CB (fun p => (PV Ps j (fun i p => K0 S i p+D0 i p) p-PV Ps j (K0 S) p-PD Ps j (K0 S) D0 p)+R1 p+(R2 p+(R3 p+R4 p)))).
   2:{ apply (O_p Y s xi HY Hs Hx CB _ _ 29). apply (O_w Y s xi HY Hs Hx CB _ 27 3 2); try lia. apply (O_p Y s xi HY Hs Hx CB); auto. apply (O_w Y s xi HY Hs Hx CB _ 25 3 2); auto; lia. apply (O_p Y s xi HY Hs Hx CB _ _ 28). apply (O_w Y s xi HY Hs Hx CB _ 26 3 2); auto; lia. apply (O_w Y s xi HY Hs Hx CB _ 27 3 2); try lia. now apply (O_p Y s xi HY Hs Hx CB). }
   intro p. rewrite (PD_4 Ps rho a e W HW e0 ap ar (K0 S) p (fun i Hi => K0a r i p r0' (Rle_refl r) Hi) j (a_0 0%nat) (a_0 1%nat) (b_0 0%nat) (b_0 1%nat) (fun i => U0 S i 0%nat) (fun i => U0 S i 1%nat) (fun i => N0 S i 0%nat) (fun i => N0 S i 1%nat) D0) by (intros i Hi; unfold D0,s2; ring).
   rewrite (PDU j 0%nat p E0 Hj ltac:(lia) IE0),(PDU j 1%nat p E1 Hj ltac:(lia) IE1).
   assert (N_: forall c, PD Ps j (K0 S) (fun i => N0 S i c) p = eN Ps S j c p+N1 S j c p+s2 (fun c' p => U1 S j c' p*T S c' c (fst p)) p) by (intro c; unfold eN; ring). rewrite !N_.
   replace (PV Ps j (K0 S) p) with (eK Ps S j p+K1 S j p) by (unfold eK; ring).
   destruct (H2 0%nat p ltac:(lia)) as [b10 a10]. destruct (H2 1%nat p ltac:(lia)) as [b11 a11]. unfold D1. unfold s2. rewrite b10,b11,a10,a11. cbn [Nat.add].
   unfold R1,R2,R3,R4,w,eQ,s2,s4,M1. set (P0 := PV Ps j (fun i p => K0 S i p+D0 i p) p). clearbody P0. destruct j as [|[|[|[|j]]]]; try lia; unfold dl; cbn [Nat.eqb]; ring. Qed.
End A.
