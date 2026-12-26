(* Le temps de retour, plafonne, depend continument du depart. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Outils Topo1 Phy Loin Orb Depart Passage Fen Chemin. Open Scope R_scope.
Lemma unif_n n (Q:nat->R->Prop) : (forall i d d', Q i d -> 0<d'<=d -> Q i d') -> (forall i, (i<n)%nat -> exists d, 0<d /\ Q i d) -> exists d, 0<d /\ forall i, (i<n)%nat -> Q i d.
Proof. intros M. induction n as [|n IH]; intro H'. exists 1. split. lra. intros; lia. destruct IH as [d [d0 Hd]]. intros; apply H'; lia. destruct (H' n ltac:(lia)) as [e [e0 He]]. exists (Rmin d e). pose proof (Rmin_l d e). pose proof (Rmin_r d e). assert (0<Rmin d e) by (apply Rmin_pos; auto). split; auto. intros i Hi. destruct (Nat.eq_dec i n) as [->|N]. apply (M n e). exact He. lra. apply (M i d). apply Hd; lia. lra. Qed.
Lemma lim_pos g a b : a<b -> continuous g b -> (forall t, a<=t<b -> 0<g t) -> 0<=g b.
Proof. intros ab C P. apply Rnot_lt_le. intro N. destruct (cont_ouv (fun t => -g t) b 0) as [d [d0 Hd]]. now apply (continuous_opp g). lra. set (t := Rmax a (b-d/2)). assert (Ht: t<b /\ a<=t /\ b-d/2<=t) by (unfold t; split; [apply Rmax_lub_lt; lra|split; [apply Rmax_l|apply Rmax_r]]). pose proof (P t ltac:(lra)). specialize (Hd t). rewrite Rabs_left in Hd by lra. specialize (Hd ltac:(lra)). lra. Qed.
Section Ch.
Variables gr gp : R->R.
Hypothesis Cr : forall s, continuous gr s. Hypothesis Cp : forall s, continuous gp s. Hypothesis Bx : forall s, Box (gr s) (gp s).
Notation X s := (Dep (gr s) (gp s)). Notation m s := (mv (X s)).
Lemma Ix s : Inv (X s). Proof. apply Inv_Dep,Bx. Qed.
Lemma taille_X s i : (i<8)%nat -> Rabs (X s i)<=200.
Proof. pose proof (bornes (X s) (Ix s)) as [B1 [B2 [B3 [B4 B5]]]]. revert i. apply c8; try (apply Rabs_le; lra); unfold Dep; apply Rabs_le; lra. Qed.
Lemma proche s0 T e : 0<T -> 0<e -> exists d, 0<d /\ forall s, Rabs (s-s0)<d -> forall t, -T<=t<=T -> forall i, (i<8)%nat -> Rabs (m s t i-m s0 t i)<e.
Proof. intros T0 e0. destruct (mv_cont 200 T ltac:(lra) T0) as [K [K0 HK]]. set (D := e/(2*(K+1))). assert (D0: 0<D) by (unfold D; apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]).
 destruct (unif_n 8 (fun i d => forall s, Rabs (s-s0)<d -> Rabs (X s i-X s0 i)<D)) as [d [d0 Hd]]. intros i d d' Q Hd s Hs. apply Q. lra. intros i Hi. exact (cont_eps (fun s => X s i) s0 D (Dep_c gr gp s0 (Cr s0) (Cp s0) (Bx s0) i Hi) D0).
 exists d. split; auto. intros s Hs t Ht i Hi. apply Rle_lt_trans with (K*D). apply HK; auto; try apply Ix; try (intros; now apply taille_X). lra. intros j Hj. apply Rlt_le. now apply Hd. unfold D. apply Rmult_lt_reg_r with (2*(K+1)). lra. replace (K*(e/(2*(K+1)))*(2*(K+1))) with (K*e) by (field; lra). nra. Qed.
Variable T : R. Hypothesis HT : T1<T.
Lemma T0_ : 0<T. Proof. pose proof T1_pos. lra. Qed.
Definition Sp s tau := T1<=tau<=T /\ (forall u, T1<=u<tau -> 0<Gx (X s) u) /\ (tau<T -> Gx (X s) tau = 0).
Lemma G1 s : 0<Gx (X s) T1. Proof. destruct (sortie _ _ (Bx s)) as [_ [W _]]. unfold G. pose proof (Rmax_r (cz (X s) T1-142) (cw (X s) T1)). lra. Qed.
Lemma Sp_ex s : exists tau, Sp s tau.
Proof. destruct (classic (exists u, T1<=u<=T /\ Gx (X s) u<=0)) as [[u [Hu Gu]]|N].
 - destruct (premier (Gx (X s)) T1 u ltac:(lra) (cG _ _ _ _ (Dcz _ (Ix s)) (Dcw _ (Ix s)) _ _) (G1 s) Gu) as [c [Hc [E P]]]. exists c. split. lra. split; auto.
 - exists T. split. lra. split. intros u Hu. apply Rnot_le_lt. intro Q. apply N. exists u. split; auto. lra. lra. Qed.
Lemma Sp_u s a b : Sp s a -> Sp s b -> a = b.
Proof. intros [A1 [A2 A3]] [B1 [B2 B3]]. destruct (Rtotal_order a b) as [L|[E|L]]; auto. specialize (A3 ltac:(lra)). specialize (B2 a ltac:(lra)). lra. specialize (B3 ltac:(lra)). specialize (A2 b ltac:(lra)). lra. Qed.
Definition ta s := iota (Sp s).
Lemma ta_sp s : Sp s (ta s). Proof. apply (iota_correct (V:=R_CompleteNormedModule) (Sp s)). destruct (Sp_ex s) as [a Ha]. exists a. split; auto. intros b Hb. now apply (Sp_u s). Qed.
Lemma cGx s t : continuous (Gx (X s)) t. Proof. apply (cG _ _ _ _ (Dcz _ (Ix s)) (Dcw _ (Ix s)) t t). lra. Qed.
Lemma ta_1 s : T1<ta s. Proof. destruct (ta_sp s) as [A1 [A2 A3]]. destruct (Req_dec (ta s) T1) as [E|n]; [|lra]. rewrite E in A3. specialize (A3 HT). pose proof (G1 s). lra. Qed.
Lemma ta_Ab s : Ax (X s) (ta s).
Proof. pose proof (ta_1 s) as L. destruct (ta_sp s) as [A1 [A2 A3]]. split. lra. intros u Hu. destruct (Req_dec u (ta s)) as [->|n]. apply (lim_pos (Gx (X s)) T1); auto. apply cGx. apply Rlt_le,A2; lra. Qed.
Lemma ta_R s : ta s<T -> Rx (X s) (ta s). Proof. intro L. split. apply ta_Ab. now apply (ta_sp s). Qed.
Lemma Rmax_lip a b a' b' e : Rabs (a-a')<e -> Rabs (b-b')<e -> Rabs (Rmax a b-Rmax a' b')<e.
Proof. intros H1 H2. apply Rabs_lt_between in H1. apply Rabs_lt_between in H2. apply Rabs_lt_between. unfold Rmax. destruct (Rle_dec a b),(Rle_dec a' b'); lra. Qed.
Lemma proche_G s0 e : 0<e -> exists d, 0<d /\ forall s, Rabs (s-s0)<d -> forall t, 0<=t<=T -> Rabs (Gx (X s) t-Gx (X s0) t)<e.
Proof. intro e0. pose proof T0_ as T0. destruct (proche s0 T e T0 e0) as [d [d0 Hd]]. exists d. split; auto. intros s Hs t Ht. unfold G. apply Rmax_lip. replace (cz (X s) t-142-(cz (X s0) t-142)) with (cz (X s) t-cz (X s0) t) by ring. apply (Hd s Hs t ltac:(lra) 2%nat ltac:(lia)). apply (Hd s Hs t ltac:(lra) 3%nat ltac:(lia)). Qed.
(* juste apres le retour, l'astre est sous la hauteur 142 et descend *)
Lemma apres s e : ta s<T -> 0<e -> exists u, ta s<u<ta s+e /\ Gx (X s) u<0.
Proof. intros L e0. pose proof (ta_R s L) as R. destruct (sortie _ _ (Bx s)) as [Z1 [W1 [H1 _]]]. destruct (retour _ _ _ _ _ _ (Dcz _ (Ix s)) (Dcw _ (Ix s)) (Iv_ _ (Ix s)) T1 Z1 ltac:(lra) (ta s) R H1) as [c [_ [_ [Zb [Wb _]]]]]. set (t0 := ta s) in *.
 destruct (cont_ouv (fun t => -cw (X s) t) t0 0) as [d [d0 Hd]]. apply (continuous_opp (cw (X s))). apply (ex_derive_continuous (cw (X s))). eexists. apply Dcw,Ix. lra. set (y := Rmin d e/2). assert (Hy: 0<y /\ y<d /\ y<e). { unfold y. pose proof (Rmin_l d e). pose proof (Rmin_r d e). assert (0<Rmin d e) by (apply Rmin_pos; auto). lra. }
 exists (t0+y). split. lra. assert (Wn: forall t, t0<=t<=t0+y -> cw (X s) t<0). { intros t Ht. specialize (Hd t). rewrite Rabs_right in Hd by lra. specialize (Hd ltac:(lra)). lra. }
 destruct (MVT_cor2 (cz (X s)) (fun t => 2*cr (X s) t*cw (X s) t) t0 (t0+y) ltac:(lra)) as [c' [E Hc']]. intros c' _. apply is_derive_Reals. apply Dcz,Ix. pose proof (Wn c' ltac:(lra)). destruct (Iv_ _ (Ix s) c') as [_ [r0 _]]. assert (0<2*cr (X s) c'*-cw (X s) c'*y) by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra|lra]).
 unfold G. apply Rmax_lub_lt. replace (t0+y-t0) with y in E by ring. lra. apply Wn. lra. Qed.
Theorem ta_c s0 : continuous ta s0.
Proof. pose proof T1_pos as TP. apply eps_cont. intros e e0. pose proof (ta_sp s0) as [A1 [A2 A3]]. assert (Lo: exists d, 0<d /\ forall s, Rabs (s-s0)<d -> ta s0-e<ta s).
 { destruct (Rle_dec (ta s0-e/2) T1) as [L|L]. exists 1. split. lra. intros s _. pose proof (ta_1 s). lra. set (t1 := ta s0-e/2) in *. destruct (mini (Gx (X s0)) T1 t1 ltac:(lra)) as [mi [m0 Hm]]. intros t _. apply cGx. intros t Ht. apply A2. unfold t1 in Ht. lra.
   destruct (proche_G s0 mi m0) as [d [d0 Hd]]. exists d. split; auto. intros s Hs. apply Rnot_le_lt. intro N. destruct (ta_sp s) as [B1 [B2 B3]]. pose proof (ta_1 s). assert (ta s<T) by lra. specialize (B3 H0). specialize (Hd s Hs (ta s) ltac:(lra)). specialize (Hm (ta s) ltac:(unfold t1; lra)). rewrite B3 in Hd. apply Rabs_lt_between in Hd. lra. }
 assert (Up: exists d, 0<d /\ forall s, Rabs (s-s0)<d -> ta s<ta s0+e).
 { destruct (Rle_dec T (ta s0+e/2)) as [L|L]. exists 1. split. lra. intros s _. destruct (ta_sp s) as [B1 _]. lra. destruct (apres s0 (e/2) ltac:(lra) ltac:(lra)) as [u [Hu Gu]]. destruct (proche_G s0 (-Gx (X s0) u) ltac:(lra)) as [d [d0 Hd]]. exists d. split; auto. intros s Hs. apply Rnot_le_lt. intro N. destruct (ta_sp s) as [B1 [B2 B3]]. specialize (B2 u ltac:(lra)). specialize (Hd s Hs u ltac:(lra)). apply Rabs_lt_between in Hd. lra. }
 destruct Lo as [d1 [d1p Lo]]. destruct Up as [d2 [d2p Up]]. exists (Rmin d1 d2). split. apply Rmin_pos; auto. pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2). intros s Hs. specialize (Lo s ltac:(lra)). specialize (Up s ltac:(lra)). apply Rabs_lt_between. lra. Qed.
(* toute grandeur du mouvement, lue a ce temps, en depend continument aussi *)
Theorem obs_c i : (i<8)%nat -> forall s0, continuous (fun s => m s (ta s) i) s0.
Proof. intros Hi s0. pose proof T1_pos as TP. pose proof T0_ as T0. apply eps_cont. intros e e0. destruct (proche s0 T (e/2) T0 ltac:(lra)) as [d1 [d1p H1]].
 destruct (cont_eps _ _ (e/2) (mv_c (X s0) (ta s0) i (Ix s0) Hi) ltac:(lra)) as [d2 [d2p H2]]. destruct (cont_eps ta s0 d2 (ta_c s0) d2p) as [d3 [d3p H3]]. exists (Rmin d1 d3). split. apply Rmin_pos; auto. pose proof (Rmin_l d1 d3). pose proof (Rmin_r d1 d3). intros s Hs. destruct (ta_sp s) as [B1 _].
 specialize (H1 s ltac:(lra) (ta s) ltac:(lra) i Hi). specialize (H2 (ta s) (H3 s ltac:(lra))). replace (m s (ta s) i-m s0 (ta s0) i) with ((m s (ta s) i-m s0 (ta s) i)+(m s0 (ta s) i-m s0 (ta s0) i)) by ring. eapply Rle_lt_trans; [apply Rabs_triang|]. lra. Qed.
Theorem obs1_c i : (i<8)%nat -> forall s0, continuous (fun s => m s T1 i) s0.
Proof. intros Hi s0. pose proof T1_pos as TP. pose proof T0_ as T0. apply eps_cont. intros e e0. destruct (proche s0 T e T0 e0) as [d1 [d1p H1]]. exists d1. split; auto. intros s Hs. apply H1; auto. lra. Qed.
End Ch.
