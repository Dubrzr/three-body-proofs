(* Deuxieme moitie d'un pas de Newton : corriger les reperes N0, N1 et la torsion T, apres K0 -> K0+D0, K1 -> K1+D1. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List ClassicalChoice. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat PasA. Import ListNotations. Open Scope R_scope.
Section B.
Context {L:Type} {cb:(L->R)->R->Prop}. Hypothesis C : calg cb.
Variables (om:L->R*R)(Gm:R)(tau:nat)(Y s xi:R).
Hypotheses (Ht:(1<=tau)%nat)(G0:0<=Gm)(HsD:forall k l, k<>(0,0)%Z -> sin (ph k (om l)/2)<>0)(Hc:forall k, k<>(0,0)%Z -> cb (ct om k) (Gm*nf k^tau)).
Hypotheses (HY:4<=Y)(Hs:0<s<=1)(Hx:0<=xi<=1).
Notation mo := (mo Y s xi). Notation bd := (@bd L cb).
Variables (Ps:nat->nat->list mot)(rho a e:R)(W:nat->R).
Hypotheses (HW:forall j, ser (fun n => wps rho (Ps j n)) (W j))(e0:0<e)(ap:0<=a)(ar:a+2*e<=rho)(C1:forall j, /e*W j<=Y)(C2:forall j, 2*(/e*/e)*W j<=Y*s).
Variables (r d B a0:R)(S:stt L).
Hypotheses (Hd:0<d)(Hr:5*d<=r)(d1:d<=1)(dY:/d<=Y)(KY:Kd Gm tau d*(s*s)<=Y)(BY:0<=B<=Y)(aa:0<=a0)(ab:a0+mo 12 1 1<=a)(G:good (cb:=cb) Ps om s r B a0 xi S)(petit:mo 12 1 1<=e).
Variables (D0 D1:nat->L*(R*R)->R).
Hypotheses (H0:forall i, (i<4)%nat -> bd (r-2*d) (D0 i) (mo 12 1 1) /\ bd (r-2*d) (D1 i) (mo 12 1 1) /\ pairs (fun _ => (0,0)) (sig i) (D0 i) /\ pairs om (sig i) (D1 i))
 (HE:forall j, (j<4)%nat -> bd (r-2*d) (fun p => PV Ps j (fun i p => K0 S i p+D0 i p) p-(K1 S j p+D1 j p)) (mo 30 3 2)).
Notation F := (L*(R*R)->R).
Lemma r0B : 0<=r. Proof. lra. Qed.
Lemma M12 : 0<=mo 12 1 1. Proof. now apply mo0. Qed.
Notation bdr := (bdr C r d Hd Hr). Notation bdr0 := (bdr0 C r d Hd Hr).
Notation bB := (bB (cb:=cb) Y s xi B BY).
Lemma CAk k : 0<=k<=5 -> calg (bd (r-k*d)). Proof. intro H. apply (bd_calg C). now apply (rr r d Hd Hr). Qed.
(* derivees des corrections *)
Lemma derD : exists E0 E1:nat->nat->F, forall i c, (i<4)%nat -> (c<2)%nat -> bd (r-3*d) (E0 i c) (mo 13 1 1) /\ bd (r-3*d) (E1 i c) (mo 13 1 1) /\ isd c (D0 i) (E0 i c) /\ isd c (D1 i) (E1 i c).
Proof. assert (X: forall ic:nat*nat, exists g:F*F, (fst ic<4)%nat -> (snd ic<2)%nat -> bd (r-3*d) (fst g) (mo 13 1 1) /\ bd (r-3*d) (snd g) (mo 13 1 1) /\ isd (snd ic) (D0 (fst ic)) (fst g) /\ isd (snd ic) (D1 (fst ic)) (snd g)).
 { intros [i c]. cbn [fst snd]. destruct (Nat.lt_ge_cases i 4) as [Hi|Hi]; [|exists ((fun _ => 0),(fun _ => 0)); intro; lia]. destruct (H0 i Hi) as [B0 [B1 _]]. assert (Dr: 0<d<=r-2*d) by lra. destruct (O_d Y s xi HY Hs Hx C (r-2*d) d c (D0 i) 12 1 1 Dr dY B0) as [g0 [b0 i0]]. destruct (O_d Y s xi HY Hs Hx C (r-2*d) d c (D1 i) 12 1 1 Dr dY B1) as [g1 [b1 i1]]. exists (g0,g1). intros _ _. cbn [fst snd]. replace (r-3*d) with (r-2*d-d) by ring. auto. }
 apply choice in X as [f Hf]. exists (fun i c => fst (f (i,c))),(fun i c => snd (f (i,c))). intros i c Hi Hc'. apply (Hf (i,c) Hi Hc'). Qed.
Variables (E0 E1:nat->nat->F). Hypothesis HD : forall i c, (i<4)%nat -> (c<2)%nat -> bd (r-3*d) (E0 i c) (mo 13 1 1) /\ bd (r-3*d) (E1 i c) (mo 13 1 1) /\ isd c (D0 i) (E0 i c) /\ isd c (D1 i) (E1 i c).
Definition K0' i p := K0 S i p+D0 i p. Definition K1' i p := K1 S i p+D1 i p.
Definition U0' i c p := U0 S i c p+E0 i c p. Definition U1' i c p := U1 S i c p+E1 i c p.
Lemma K0'b i : (i<4)%nat -> bd (r-2*d) (K0' i) (a0+mo 12 1 1).
Proof. intro Hi. apply (ca_add _ (CAk 2 ltac:(lra))). apply (bdr0 2); try lra. now apply (g_K0 _ _ _ _ _ _ _ _ G). now apply H0. Qed.
Lemma K0'a i p : (i<4)%nat -> Rabs (K0' i p)<=a. Proof. intro Hi. eapply Rle_trans; [|exact ab]. apply (ca_abs _ (CAk 2 ltac:(lra)) _ _ p). now apply K0'b. Qed.
Lemma U0'd i c : (i<4)%nat -> (c<2)%nat -> isd c (K0' i) (U0' i c). Proof. intros Hi Hc'. apply isd_p. now apply (g_d0 _ _ _ _ _ _ _ _ G). now apply HD. Qed.
Lemma U1'd i c : (i<4)%nat -> (c<2)%nat -> isd c (K1' i) (U1' i c). Proof. intros Hi Hc'. apply isd_p. now apply (g_d1 _ _ _ _ _ _ _ _ G). now apply HD. Qed.
Lemma U0'b i c : (i<4)%nat -> (c<2)%nat -> bd (r-3*d) (U0' i c) (B+mo 13 1 1). Proof. intros Hi Hc'. apply (ca_add _ (CAk 3 ltac:(lra))). apply (bdr0 3); try lra. now apply (g_U0 _ _ _ _ _ _ _ _ G). now apply HD. Qed.
Lemma U1'b i c : (i<4)%nat -> (c<2)%nat -> bd (r-3*d) (U1' i c) (B+mo 13 1 1). Proof. intros Hi Hc'. apply (ca_add _ (CAk 3 ltac:(lra))). apply (bdr0 3); try lra. now apply (g_U1 _ _ _ _ _ _ _ _ G). now apply HD. Qed.
Lemma B14 : B+mo 13 1 1<=mo 14 0 0. Proof. pose proof (mo_4 Y s xi HY Hs Hx 13 0 0) as Q1. pose proof (mo_le Y s xi HY Hs Hx 13 1 1 13 0 0 ltac:(lia) ltac:(lia) ltac:(lia)) as Q2. pose proof (mo_le Y s xi HY Hs Hx 1 0 0 13 0 0 ltac:(lia) ltac:(lia) ltac:(lia)) as Q3. pose proof (BO Y s xi B BY) as Q4. pose proof (mo0 Y s xi HY Hs Hx 13 0 0). lra. Qed.
(* l'erreur des reperes apres la premiere correction *)
Definition eN' j c p := PD Ps j K0' (fun i => N0 S i c) p-N1 S j c p-s2 (fun c' p => U1' j c' p*T S c' c (fst p)) p.
Lemma eN'b j c : (j<4)%nat -> (c<2)%nat -> bd (r-3*d) (eN' j c) (mo 17 2 1).
Proof. intros Hj Hc'. pose proof (CAk 3 ltac:(lra)) as CB. apply (b_eq CB (fun p => (eN Ps S j c p+(PD Ps j K0' (fun i => N0 S i c) p-PD Ps j (K0 S) (fun i => N0 S i c) p))-s2 (fun c' p => E1 j c' p*T S c' c (fst p)) p)). intro p. unfold eN,eN',U1',s2. ring.
 apply (O_n Y s xi HY Hs Hx CB _ _ 16). apply (O_w Y s xi HY Hs Hx CB _ 15 2 1); try lia. apply (O_p Y s xi HY Hs Hx CB _ _ 14).
 - apply (O_w Y s xi HY Hs Hx CB _ 0 2 1); try lia. apply (bdr0 3); try lra. rewrite <- m021. now apply (g_eN _ _ _ _ _ _ _ _ G).
 - apply (pv_var Ps rho a e W Y s xi HW e0 ap ar C2 HY Hs Hx CB j (K0 S) D0 (fun i => N0 S i c) 12 1 1 1 0 0); auto.
   + intros i Hi. apply (b_le_ _ _ a0). pose proof M12. lra. apply (bdr0 3); try lra. now apply (g_K0 _ _ _ _ _ _ _ _ G).
   + intros i Hi. apply (bdr 2 3); try lra. now apply H0.
   + intros i Hi. apply bB. apply (bdr0 3); try lra. now apply (g_N0 _ _ _ _ _ _ _ _ G).
 - apply (O_w Y s xi HY Hs Hx CB _ 15 3 1); try lia. apply (O_2 Y s xi HY Hs Hx CB). intros c' Hc''. apply (O_m Y s xi CB _ _ 13 1 1 1 2 0). now apply HD. apply (bd_co C). now apply (TO C om Y s xi Ps r B a0 S BY G). Qed.
Lemma E'd j c : (j<4)%nat -> (c<2)%nat -> exists dE, bd (r-3*d) dE (mo 31 3 2) /\ forall p, PD Ps j K0' (fun i => U0' i c) p = dE p+U1' j c p.
Proof. intros Hj Hc'. assert (Dr: 0<d<=r-2*d) by lra. destruct (O_d Y s xi HY Hs Hx C (r-2*d) d c _ 30 3 2 Dr dY (HE j Hj)) as [dE [BE IE]]. exists dE. split. replace (r-3*d) with (r-2*d-d) by ring. exact BE.
 intro p. assert (Q: isd c (fun p => PV Ps j (fun i p => K0 S i p+D0 i p) p-(K1 S j p+D1 j p)) (fun p => PD Ps j K0' (fun i => U0' i c) p-U1' j c p)). { apply (isd_n c (PV Ps j K0') (PD Ps j K0' (fun i => U0' i c)) (K1' j) (U1' j c)). 2:now apply U1'd.
 apply (pv_ch Ps rho a e W HW e0 ap ar j c K0' (fun i => U0' i c) (B+mo 13 1 1)). intros i q Hi. now apply K0'a. intros i q Hi. apply (ca_abs _ (CAk 3 ltac:(lra)) _ _ q). now apply U0'b. intros i Hi. now apply U0'd. } rewrite (isd_uni c _ _ _ IE Q p). ring. Qed.
Definition w' h c p := s4 (fun j p => Q S h j p*eN' j c p) p.
Lemma w'b h c : (h<4)%nat -> (c<2)%nat -> bd (r-3*d) (w' h c) (mo 19 2 1).
Proof. intros Hh Hc'. pose proof (CAk 3 ltac:(lra)) as CB. unfold w'. apply (O_4 Y s xi HY Hs Hx CB). intros j Hj. apply (O_m Y s xi CB _ _ 1 0 0 17 2 1). apply bB. apply (bdr0 3); try lra. now apply (g_Q _ _ _ _ _ _ _ _ G). now apply eN'b. Qed.
(* corrections des reperes : q (paires), p (impaires), H (constantes) *)
Theorem corrB : exists (q0 q1 p0 p1:nat->nat->F) (H:nat->nat->L->R), forall c' c, (c'<2)%nat -> (c<2)%nat ->
 (bd (r-5*d) (q0 c' c) (mo 20 0 1) /\ bd (r-5*d) (q1 c' c) (mo 20 0 1) /\ bd (r-5*d) (p0 c' c) (mo 24 0 1) /\ bd (r-5*d) (p1 c' c) (mo 24 0 1) /\ cb (H c' c) (mo 23 2 1)) /\
 (pairs (fun _ => (0,0)) 1 (q0 c' c) /\ pairs om 1 (q1 c' c) /\ pairs (fun _ => (0,0)) (-1) (p0 c' c) /\ pairs om (-1) (p1 c' c)) /\
 forall p, q1 c' c p = q0 c' c p+w' (2+c') c p /\ p1 c' c p = p0 c' c p+w' c' c p+s2 (fun e p => T S c' e (fst p)*q0 e c p) p-H c' c (fst p).
Proof. assert (D3: 0<d<=r-3*d) by lra. assert (D4: 0<d<=r-4*d) by lra. pose proof (CAk 4 ltac:(lra)) as CB4.
 assert (X: forall c, exists g:(nat->F)*(nat->F)*(nat->F)*(nat->F)*(nat->L->R), (c<2)%nat -> forall c', (c'<2)%nat -> let '(q0,q1,p0,p1,H) := g in
  (bd (r-5*d) (q0 c') (mo 20 0 1) /\ bd (r-5*d) (q1 c') (mo 20 0 1) /\ bd (r-5*d) (p0 c') (mo 24 0 1) /\ bd (r-5*d) (p1 c') (mo 24 0 1) /\ cb (H c') (mo 23 2 1)) /\
  (pairs (fun _ => (0,0)) 1 (q0 c') /\ pairs om 1 (q1 c') /\ pairs (fun _ => (0,0)) (-1) (p0 c') /\ pairs om (-1) (p1 c')) /\
  forall p, q1 c' p = q0 c' p+w' (2+c') c p /\ p1 c' p = p0 c' p+w' c' c p+s2 (fun e p => T S c' e (fst p)*q0 e p) p-H c' (fst p)).
 { intro c. destruct (Nat.lt_ge_cases c 2) as [Hc'|Hc']; [|exists ((fun _ _ => 0),(fun _ _ => 0),(fun _ _ => 0),(fun _ _ => 0),(fun _ _ => 0)); intro; lia].
  destruct (SDe2 C om Gm tau Y s xi Ht G0 HsD Hc HY Hs Hx (r-3*d) d D3 d1 KY (fun c' => w' (2+c') c) 19 0 1) as [q0 [q1 Hq]]. intros c' Hc''. apply w'b; lia.
  set (h := fun c' p => w' c' c p+s2 (fun e p => T S c' e (fst p)*q0 e p) p). replace (r-3*d-d) with (r-4*d) in Hq by ring.
  destruct (SDo2 C om Gm tau Y s xi Ht G0 HsD Hc HY Hs Hx (r-4*d) d D4 d1 KY h 23 0 1) as [H [p0 [p1 Hp]]].
  { intros c' Hc''. unfold h. apply (O_p Y s xi HY Hs Hx CB4 (w' c' c)). apply (O_w Y s xi HY Hs Hx CB4 _ 19 2 1); try lia. apply (bdr 3 4); try lra. apply w'b; lia. apply (O_2 Y s xi HY Hs Hx CB4). intros e' He'. apply (O_m Y s xi CB4 _ _ 1 2 0 20 0 1). apply (bd_co C). now apply (TO C om Y s xi Ps r B a0 S BY G). now apply Hq. }
  replace (r-4*d-d) with (r-5*d) in Hp by ring. exists (q0,q1,p0,p1,H). intros _ c' Hc''. destruct (Hq c' Hc'') as [A1 [A2 [A3 [A4 A5]]]]. destruct (Hp c' Hc'') as [E1' [E2 [E3 [E4 [E5 E6]]]]]. repeat split; auto; try (apply (bdr 4 5); auto; lra).
  specialize (A3 p). lra. specialize (E4 p). unfold h in E4. lra. }
 apply choice in X as [g Hg]. exists (fun c' c => fst (fst (fst (fst (g c)))) c'),(fun c' c => snd (fst (fst (fst (g c)))) c'),(fun c' c => snd (fst (fst (g c))) c'),(fun c' c => snd (fst (g c)) c'),(fun c' c => snd (g c) c').
 intros c' c Hc' Hc''. specialize (Hg c Hc'' c' Hc'). destruct (g c) as [[[[q0 q1] p0] p1] H]. exact Hg. Qed.
Variables (q0 q1 p0 p1:nat->nat->F)(H:nat->nat->L->R).
Hypothesis HB : forall c' c, (c'<2)%nat -> (c<2)%nat ->
 (bd (r-5*d) (q0 c' c) (mo 20 0 1) /\ bd (r-5*d) (q1 c' c) (mo 20 0 1) /\ bd (r-5*d) (p0 c' c) (mo 24 0 1) /\ bd (r-5*d) (p1 c' c) (mo 24 0 1) /\ cb (H c' c) (mo 23 2 1)) /\
 (pairs (fun _ => (0,0)) 1 (q0 c' c) /\ pairs om 1 (q1 c' c) /\ pairs (fun _ => (0,0)) (-1) (p0 c' c) /\ pairs om (-1) (p1 c' c)) /\
 forall p, q1 c' c p = q0 c' c p+w' (2+c') c p /\ p1 c' c p = p0 c' c p+w' c' c p+s2 (fun e p => T S c' e (fst p)*q0 e c p) p-H c' c (fst p).
Definition Z0 j c p := s2 (fun c' p => U0' j c' p*p0 c' c p) p+s2 (fun c' p => N0 S j c' p*q0 c' c p) p.
Definition Z1 j c p := s2 (fun c' p => U1' j c' p*p1 c' c p) p+s2 (fun c' p => N1 S j c' p*q1 c' c p) p.
Definition N0' j c p := N0 S j c p+Z0 j c p. Definition N1' j c p := N1 S j c p+Z1 j c p.
Definition T' c c' l := T S c c' l+H c c' l.
Lemma Zb j c : (j<4)%nat -> (c<2)%nat -> bd (r-5*d) (Z0 j c) (mo 40 0 1) /\ bd (r-5*d) (Z1 j c) (mo 40 0 1).
Proof. intros Hj Hc'. pose proof (CAk 5 ltac:(lra)) as CB. split; unfold Z0,Z1; apply (O_p Y s xi HY Hs Hx CB _ _ 39).
 - apply (O_2 Y s xi HY Hs Hx CB). intros c' Hc''. apply (O_m Y s xi CB _ _ 14 0 0 24 0 1). apply (b_le_ _ _ _ _ B14). apply (bdr 3 5); try lra. now apply U0'b. now apply HB.
 - apply (O_w Y s xi HY Hs Hx CB _ 22 0 1); try lia. apply (O_2 Y s xi HY Hs Hx CB). intros c' Hc''. apply (O_m Y s xi CB _ _ 1 0 0 20 0 1). apply bB. apply (bdr0 5); try lra. now apply (g_N0 _ _ _ _ _ _ _ _ G). now apply HB.
 - apply (O_2 Y s xi HY Hs Hx CB). intros c' Hc''. apply (O_m Y s xi CB _ _ 14 0 0 24 0 1). apply (b_le_ _ _ _ _ B14). apply (bdr 3 5); try lra. now apply U1'b. now apply HB.
 - apply (O_w Y s xi HY Hs Hx CB _ 22 0 1); try lia. apply (O_2 Y s xi HY Hs Hx CB). intros c' Hc''. apply (O_m Y s xi CB _ _ 1 0 0 20 0 1). apply bB. apply (bdr0 5); try lra. now apply (g_N1 _ _ _ _ _ _ _ _ G). now apply HB. Qed.
Lemma K0'p i : (i<4)%nat -> pairs (fun _ => (0,0)) (sig i) (K0' i). Proof. intros Hi l x. unfold K0'. destruct (H0 i Hi) as [_ [_ [P0 _]]]. rewrite P0,ref0,(g_p0 _ _ _ _ _ _ _ _ G) by auto. ring. Qed.
Lemma K1'p i : (i<4)%nat -> pairs om (sig i) (K1' i). Proof. intros Hi l x. unfold K1'. destruct (H0 i Hi) as [_ [_ [_ P0]]]. rewrite P0,(g_p1 _ _ _ _ _ _ _ _ G) by auto. ring. Qed.
Lemma Np j c : (j<4)%nat -> (c<2)%nat -> pairs (fun _ => (0,0)) (sig j) (N0' j c) /\ pairs om (sig j) (N1' j c).
Proof. intros Hj Hc'. assert (Pu0: forall c, (c<2)%nat -> pairs (fun _ => (0,0)) (-sig j) (U0' j c)). { intros c' Hc''. unfold pairs. apply (isd_par c' (K0' j) (U0' j c') (fun _ => (0,0)) (sig j)). now apply U0'd. now apply K0'p. } assert (Pu1: forall c, (c<2)%nat -> pairs om (-sig j) (U1' j c)). { intros c' Hc''. unfold pairs. apply (isd_par c' (K1' j) (U1' j c') om (sig j)). now apply U1'd. now apply K1'p. }
 destruct (HB 0%nat c ltac:(lia) Hc') as [_ [[a1 [a2 [a3 a4]]] _]]. destruct (HB 1%nat c ltac:(lia) Hc') as [_ [[b1 [b2 [b3 b4]]] _]].
 split; intros l x; unfold N0',N1',Z0,Z1,s2. rewrite !Pu0,a1,a3,b1,b3,!ref0,!(g_q0 _ _ _ _ _ _ _ _ G) by lia. ring. rewrite !Pu1,a2,a4,b2,b4,!(g_q1 _ _ _ _ _ _ _ _ G) by lia. ring. Qed.
(* la nouvelle erreur des reperes *)
Theorem eNn j c : (j<4)%nat -> (c<2)%nat -> bd (r-5*d) (fun p => PD Ps j K0' (fun i => N0' i c) p-N1' j c p-s2 (fun c' p => U1' j c' p*T' c' c (fst p)) p) (mo 58 2 2).
Proof. intros Hj Hc'. pose proof (CAk 5 ltac:(lra)) as CB. destruct (E'd j 0%nat Hj ltac:(lia)) as [G0' [BG0 EG0]]. destruct (E'd j 1%nat Hj ltac:(lia)) as [G1 [BG1 EG1]].
 apply (b_eq CB (fun p => ((p0 0%nat c p*G0' p+p0 1%nat c p*G1 p)+s2 (fun c' p => q0 c' c p*eN' j c' p) p)+(s4 (fun i p => eQ S j i p*eN' i c p) p-s2 (fun c' p => E1 j c' p*w' c' c p) p))).
 2:{ apply (O_p Y s xi HY Hs Hx CB _ _ 57). apply (O_p Y s xi HY Hs Hx CB _ _ 56). apply (O_p Y s xi HY Hs Hx CB _ _ 55); (apply (O_w Y s xi HY Hs Hx CB _ (24+31) (0+3) (1+2)); try lia); apply (O_m Y s xi CB); try (apply HB; lia); apply (bdr 3 5); auto; lra.
  apply (O_w Y s xi HY Hs Hx CB _ 38 2 2); try lia. apply (O_2 Y s xi HY Hs Hx CB). intros c' Hc''. apply (O_m Y s xi CB _ _ 20 0 1 17 2 1). now apply HB. apply (bdr 3 5); try lra. now apply eN'b.
  apply (O_n Y s xi HY Hs Hx CB _ _ 56). apply (O_w Y s xi HY Hs Hx CB _ 18 2 2); try lia. apply (O_4 Y s xi HY Hs Hx CB). intros i Hi. apply (O_m Y s xi CB _ _ 0 0 1 17 2 1). apply (bdr0 5); try lra. rewrite <- m001. now apply (g_eQ _ _ _ _ _ _ _ _ G). apply (bdr 3 5); try lra. now apply eN'b.
  apply (O_w Y s xi HY Hs Hx CB _ 33 3 2); try lia. apply (O_2 Y s xi HY Hs Hx CB). intros c' Hc''. apply (O_m Y s xi CB _ _ 13 1 1 19 2 1). apply (bdr 3 5); try lra. now apply HD. apply (bdr 3 5); try lra. apply w'b; lia. }
 intro p. rewrite (PD_ad Ps rho a e W HW e0 ap ar K0' p (fun i Hi => K0'a i p Hi) j (fun i => N0 S i c) (fun i => Z0 i c) (fun i => N0' i c)) by reflexivity.
 rewrite (PD_4 Ps rho a e W HW e0 ap ar K0' p (fun i Hi => K0'a i p Hi) j (p0 0%nat c) (p0 1%nat c) (q0 0%nat c) (q0 1%nat c) (fun i => U0' i 0%nat) (fun i => U0' i 1%nat) (fun i => N0 S i 0%nat) (fun i => N0 S i 1%nat) (fun i => Z0 i c)) by (intros i Hi; unfold Z0,s2; ring).
 rewrite EG0,EG1. assert (N_: forall c, PD Ps j K0' (fun i => N0 S i c) p = eN' j c p+N1 S j c p+s2 (fun c' p => U1' j c' p*T S c' c (fst p)) p) by (intro c0; unfold eN'; ring). rewrite !N_.
 destruct (HB 0%nat c ltac:(lia) Hc') as [_ [_ E0q]]. destruct (HB 1%nat c ltac:(lia) Hc') as [_ [_ E1q]]. destruct (E0q p) as [q10 p10]. destruct (E1q p) as [q11 p11]. unfold N1',Z1,T'. unfold s2 in *. rewrite q10,q11,p10,p11. cbn [Nat.add].
 unfold w',eQ,s4,M1,U1'. set (F0 := eN' 0%nat c p). set (F1 := eN' 1%nat c p). set (F2 := eN' 2%nat c p). set (F3 := eN' 3%nat c p). assert (Fj: eN' j c p = match j with 0%nat => F0 | 1%nat => F1 | 2%nat => F2 | _ => F3 end). { destruct j as [|[|[|[|j]]]]; try lia; reflexivity. } rewrite Fj.
 set (H0' := eN' j 0%nat p). set (H1' := eN' j 1%nat p). clearbody F0 F1 F2 F3 H0' H1'. destruct j as [|[|[|[|j]]]]; try lia; unfold dl; cbn [Nat.eqb]; ring. Qed.
End B.
