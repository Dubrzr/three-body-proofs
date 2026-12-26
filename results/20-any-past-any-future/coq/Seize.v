(* Les quatre destins dans le passe et les quatre dans l'avenir, dans toutes les combinaisons (horloge du calcul). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Outils Topo1 Phy Loin Orb Depart Passage Fen Chemin Chemin2 Chemin3 Orbite Absence Limite2 Suites. Import ListNotations. Open Scope R_scope.
Inductive sort := Bo | Pa | Hy | Os. (* borne, parabolique, hyperbolique, oscillant *)
Section S.
Variable N0:nat.
Definition A2 (z w:R->R) (a0:R) (Edge:Prop) (F:sort) (k:nat) : Prop := match F with
 | Bo => forall E, 0<=E<=INR k -> Rabs (z E)<=Mb N0
 | Pa => forall t, a0<=t<=a0+INR k -> Loi z w t
 | Hy => Edge
 | Os => forall j, (j<k)%nat -> (exists E, INR j<=E<=Sm N0 0 j /\ INR j<=Rabs (z E)) /\ (exists E, INR j<=E<=Sm N0 0 j /\ Rabs (z E)<=142) end.
Definition L2 (z w:R->R) (a0:R) (Edge:Prop) (F:sort) : Prop := match F with
 | Bo => exists M, forall E, 0<=E -> Rabs (z E)<=M
 | Pa => forall t, a0<=t -> Loi z w t
 | Hy => Edge
 | Os => forall j:nat, (exists E, INR j<=E /\ INR j-1<=Rabs (z E)) /\ (exists E, INR j<=E /\ Rabs (z E)<=143) end.
Lemma A2_mon z w a0 Ed F k j : (j<=k)%nat -> A2 z w a0 Ed F k -> A2 z w a0 Ed F j.
Proof. intro H'. pose proof (le_INR _ _ H') as L. destruct F; cbn [A2]; intro Q. intros E HE. apply Q. lra. intros t Ht. apply Q. lra. exact Q. intros i Hi. apply Q. lia. Qed.
Lemma A2_ed z w a0 Ed Ed' F k : F<>Hy -> A2 z w a0 Ed F k -> A2 z w a0 Ed' F k. Proof. destruct F; auto. now intro N. Qed.
Lemma lim2 z0 w0 a0 F Ed : 0<=a0 -> F<>Hy -> (forall T e k, 0<T -> 0<e -> exists z w, (forall t, 0<=t<=T -> Rabs (z t-z0 t)<e /\ Rabs (w t-w0 t)<e) /\ A2 z w a0 Ed F k) -> L2 z0 w0 a0 Ed F.
Proof. intros a0p NF Q. assert (Nk: forall x, 0<=x -> exists k:nat, x<=INR k). { intros x Hx. destruct (nfloor_ex x Hx) as [n [_ Hn]]. exists (S n). rewrite S_INR. lra. } destruct F; cbn [L2].
 - exists (Mb N0+1). intros E HE. destruct (Nk E HE) as [k Hk]. destruct (Q (E+1) 1 k ltac:(lra) ltac:(lra)) as [z [w [C A]]]. destruct (C E ltac:(lra)) as [C1 _]. pose proof (A E ltac:(lra)). replace (z0 E) with (z E+-(z E-z0 E)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra.
 - intros t Ht. destruct (Nk (t-a0) ltac:(lra)) as [k Hk]. assert (G: forall e, 0<e -> exists z w, Rabs (z-z0 t)<e /\ Rabs (w-w0 t)<e /\ 0<=w /\ 95.8<=z /\ w^2/6-4/z<=0). { intros e He. destruct (Q (t+1) e k ltac:(lra) He) as [z [w [C A]]]. destruct (C t ltac:(lra)) as [C1 C2]. destruct (A t ltac:(lra)) as [B1 [B2 B3]]. exists (z t),(w t). repeat split; auto. }
   assert (W: 0<=w0 t). { apply Rnot_lt_le. intro N. destruct (G (-w0 t) ltac:(lra)) as [z [w [C1 [C2 [B1 _]]]]]. apply Rabs_lt_between in C2. lra. } assert (Z: 95.8<=z0 t). { apply Rnot_lt_le. intro N. destruct (G (95.8-z0 t) ltac:(lra)) as [z [w [C1 [C2 [B1 [B2 _]]]]]]. apply Rabs_lt_between in C1. lra. }
   split; auto. split; auto. unfold H. apply Rnot_lt_le. intro N. set (eta := w0 t^2/6-4/z0 t) in *. set (e := Rmin 1 (eta/(2*w0 t+3))). assert (D0: 0<eta/(2*w0 t+3)) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]). assert (e0: 0<e) by (apply Rmin_pos; lra). assert (e1: e<=1) by apply Rmin_l. assert (e2: e*(2*w0 t+3)<=eta). { apply Rle_trans with (eta/(2*w0 t+3)*(2*w0 t+3)). apply Rmult_le_compat_r. lra. apply Rmin_r. right. field. lra. }
   destruct (G e e0) as [z [w [C1 [C2 [B1 [B2 B3]]]]]]. apply Rabs_lt_between in C1. apply Rabs_lt_between in C2. assert (P1: w0 t^2-w^2<=e*(2*w0 t+1)) by nra. assert (P2: 4/z-4/z0 t<=e). { replace (4/z-4/z0 t) with (4*(z0 t-z)*(/z*/z0 t)) by (field; lra). assert (I1: 0</z<=/95.8) by (split; [apply Rinv_0_lt_compat; lra|apply Rinv_le_contravar; lra]). assert (I2: 0</z0 t<=/95.8) by (split; [apply Rinv_0_lt_compat; lra|apply Rinv_le_contravar; lra]). assert (I3: 0</z*/z0 t<=0.01) by (split; nra). destruct (Rle_dec 0 (z0 t-z)); nra. } unfold eta in *. nra.
 - now contradiction NF.
 - intro j. destruct (Q (Sm N0 0 j+1) 1 (S j)) as [z [w [C A]]]; [|lra|]. assert (S0: forall j i, 0<=Sm N0 i j) by (clear; induction j as [|j IH]; intro i; cbn [Sm]; [apply hi0|pose proof (hi0 (nu N0 i)); pose proof (IH (S i)); lra]). pose proof (S0 j 0%nat). lra. destruct (A j ltac:(lia)) as [[E1 [H1 Z1]] [E2 [H2 Z2]]]. pose proof (pos_INR j). split.
   exists E1. split. lra. destruct (C E1 ltac:(lra)) as [C1 _]. assert (Rabs (z E1)<=Rabs (z0 E1)+Rabs (z E1-z0 E1)) by (replace (z E1) with (z0 E1+(z E1-z0 E1)) at 1 by ring; apply Rabs_triang). lra.
   exists E2. split. lra. destruct (C E2 ltac:(lra)) as [C1 _]. assert (Rabs (z0 E2)<=Rabs (z E2)+Rabs (z E2-z0 E2)) by (replace (z0 E2) with (z E2+-(z E2-z0 E2)) at 1 by ring; eapply Rle_trans; [apply Rabs_triang|]; rewrite Rabs_Ropp; lra). lra. Qed.
Hypothesis PCh : forall n, (N0<=n)%nat -> forall gr gp, Chem gr gp -> exists sg gr' gp', (forall t, 0<=sg t<=1) /\ (forall t, continuous sg t) /\ Chem gr' gp' /\ forall t, Exc n (gr (sg t)) (gp (sg t)) (gr' t) (gp' t).
Lemma inR (n k x:nat) : In x (repeat n k) -> x = n. Proof. apply repeat_spec. Qed.
Lemma approx G F k : exists r p, Box r p /\ A2 (zb r p) (wb r p) 0 (r = rc-dl) G k /\ A2 (zx r p) (wx r p) T1 (p = p0+Pp) F k.
Proof. pose proof (pos_INR k) as K0. assert (Past: exists gr gp, Chem gr gp /\ forall t, A2 (zb (gr t) (gp t)) (wb (gr t) (gp t)) 0 (gr t = rc-dl) G k).
 { destruct G; cbn [A2].
   - destruct (passe N0 PCh (repeat (n1 N0) k)) as [gr [gp [C P]]]. intros n Hn. rewrite (inR _ _ _ Hn). unfold n1. lia. exists gr,gp. split; auto. intros t E HE. apply (PC_B N0 k); auto. apply C.
   - destruct (passe N0 PCh [nk N0 (INR k)]) as [gr [gp [C P]]]. intros n [<-|[]]. apply nk_ok. exists gr,gp. split; auto. intros t s Hs. apply (PC_P N0 (INR k)); auto. apply C. lra.
   - exists (fun _ => rc-dl),gp0. split. apply base. auto.
   - destruct (passe N0 PCh (map (nu N0) (seq 0 k))) as [gr [gp [C P]]]. intros n Hn. apply in_map_iff in Hn as [j [<- _]]. apply nu_ok. exists gr,gp. split; auto. intros t. apply (PC_O N0 k 0); auto. apply C. }
 destruct Past as [gr [gp [C P]]]. destruct F; cbn [A2].
 - destruct (futur N0 PCh (repeat (n1 N0) k)) with (gr:=gr) (gp:=gp) as [sg Q]; auto. intros n Hn. rewrite (inR _ _ _ Hn). unfold n1. lia. exists (gr (sg 0)),(gp (sg 0)). split. apply C. split. apply P. apply (FC_B N0 k); auto. apply C.
 - destruct (futur N0 PCh [nk N0 (INR k)]) with (gr:=gr) (gp:=gp) as [sg Q]; auto. intros n [<-|[]]. apply nk_ok. exists (gr (sg 0)),(gp (sg 0)). split. apply C. split. apply P. intros t Ht. apply (FC_P N0 (INR k)); auto. apply C.
 - exists (gr 1),(gp 1). split. apply C. split. apply P. apply C.
 - destruct (futur N0 PCh (map (nu N0) (seq 0 k))) with (gr:=gr) (gp:=gp) as [sg Q]; auto. intros n Hn. apply in_map_iff in Hn as [j [<- _]]. apply nu_ok. exists (gr (sg 0)),(gp (sg 0)). split. apply C. split. apply P. apply (FC_O N0 k 0); auto. apply C. Qed.
Theorem limite G F : exists r p, Box r p /\ L2 (zb r p) (wb r p) 0 (r = rc-dl) G /\ L2 (zx r p) (wx r p) T1 (p = p0+Pp) F.
Proof. destruct (accu2 (fun k r p => Box r p /\ A2 (zb r p) (wb r p) 0 (r = rc-dl) G k /\ A2 (zx r p) (wx r p) T1 (p = p0+Pp) F k) 7 8 0 1) as [r0 [q0 Ac]].
 - intro k. exact (approx G F k). - intros k r p [B _]. apply box_b in B. lra. - intros k j r p Hj [B [H1 H2]]. split; auto. split; eapply A2_mon; eauto.
 - assert (B0: Box r0 q0). { apply box_lim. intros e He. destruct (Ac e 0%nat He) as [r [p [[B _] [H1 H2]]]]. now exists r,p. } exists r0,q0. split; auto.
   assert (Cl: forall T e k, 0<T -> 0<e -> exists r p, Box r p /\ A2 (zb r p) (wb r p) 0 (r = rc-dl) G k /\ A2 (zx r p) (wx r p) T1 (p = p0+Pp) F k /\ forall t, -T<=t<=T -> Rabs (zx r p t-zx r0 q0 t)<e /\ Rabs (wx r p t-wx r0 q0 t)<e).
   { intros T e k T0 e0. destruct (proche2 r0 q0 T e B0 T0 e0) as [d [d0 Hd]]. destruct (Ac d k d0) as [r [p [[B [H1 H2]] [C1 C2]]]]. exists r,p. split; auto. split; auto. split; auto. intros t Ht. split. apply (Hd r p B C1 C2 t Ht 2%nat); lia. apply (Hd r p B C1 C2 t Ht 3%nat); lia. }
   assert (Cs: forall x c, (forall e, 0<e -> Rabs (c-x)<e) -> x = c). { intros x c Q. destruct (Req_dec x c) as [|n]; auto. exfalso. assert (0<Rabs (c-x)) by (apply Rabs_pos_lt; lra). pose proof (Q _ H). lra. }
   split.
   + assert (DG: {G=Hy}+{G<>Hy}) by decide equality. destruct DG as [->|NG]. cbn [L2]. apply Cs. intros e He. destruct (Ac e 0%nat He) as [r [p [[_ [Er _]] [C1 _]]]]. cbn [A2] in Er. rewrite Er in C1. exact C1.
     apply lim2; auto. lra. intros T e k T0 e0. destruct (Cl T e k T0 e0) as [r [p [B [H1 [_ C]]]]]. exists (zb r p),(wb r p). split; [|exact (A2_ed _ _ _ _ _ _ _ NG H1)]. intros t Ht. rewrite !zb_eq,!wb_eq by auto. destruct (C (-t) ltac:(lra)) as [C1 C2]. split; auto. replace (-zx r p (-t)--zx r0 q0 (-t)) with (-(zx r p (-t)-zx r0 q0 (-t))) by ring. now rewrite Rabs_Ropp.
   + assert (DF: {F=Hy}+{F<>Hy}) by decide equality. destruct DF as [->|NF]. cbn [L2]. apply Cs. intros e He. destruct (Ac e 0%nat He) as [r [p [[_ [_ Er]] [_ C1]]]]. cbn [A2] in Er. rewrite Er in C1. exact C1.
     apply lim2; auto. apply T1_pos. intros T e k T0 e0. destruct (Cl T e k T0 e0) as [r [p [B [_ [H2 C]]]]]. exists (zx r p),(wx r p). split; [|exact (A2_ed _ _ _ _ _ _ _ NF H2)]. intros t Ht. apply C. lra. Qed.
End S.
Theorem seize G F : exists r p, Box r p /\ L2 (zb r p) (wb r p) 0 (r = rc-dl) G /\ L2 (zx r p) (wx r p) T1 (p = p0+Pp) F.
Proof. destruct pas_chem as [N0 H']. exact (limite N0 H' G F). Qed.
