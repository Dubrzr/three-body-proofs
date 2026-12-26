(* Une equation donnee par un programme a une solution pendant un temps qui ne depend que de la taille du depart. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2. Import ListNotations. Open Scope R_scope.
Lemma opS_b o n M : okop n o -> 0<=M -> exists M', M<=M' /\ forall (e:env (nat->R)) N, (forall i s, (i<n)%nat -> Nf (e i s) N<=M) -> forall s, Nf (opS o e s) N<=M'.
Proof. intros O M0. assert (Q: 0<=M*M) by nra.
 assert (P: forall (e:env (nat->R)) N i j s t, (i<n)%nat -> (j<n)%nat -> (forall i s, (i<n)%nat -> Nf (e i s) N<=M) -> Nf (PS_mult (e i s) (e j t)) N<=M*M).
 { intros e N i j s t Hi Hj H. eapply Rle_trans; [apply Nf_mult|]. apply Rmult_le_compat; auto using Nf_pos. }
 destruct o as [i j|i j|i j|i j|i j|c i]; cbn in O; try destruct O as [O1 O2].
 - exists (M+M). split. lra. intros e N H s. cbn. eapply Rle_trans; [apply Nf_plus|]. pose proof (H i s O1). pose proof (H j s O2). lra.
 - exists (M+M). split. lra. intros e N H s. cbn. eapply Rle_trans; [apply Nf_moins|]. pose proof (H i s O1). pose proof (H j s O2). lra.
 - exists (M+M*M). split. lra. intros e N H s. cbn. pose proof (P e N i j s s O1 O2 H). lra.
 - exists (M+M*M). split. lra. intros e N H s. cbn. pose proof (P e N i j false s O1 O2 H). lra.
 - exists (M+M*M). split. lra. intros e N H s. cbn. pose proof (P e N i j s true O1 O2 H). lra.
 - exists (M+Rabs (IZR c)*M). pose proof (Rabs_pos (IZR c)). split. nra. intros e N H' s. cbn. unfold sfa. rewrite Nf_scal. pose proof (Rmult_le_compat_l _ _ _ H (H' i s O)). lra. Qed.
Lemma evS_b p : forall n M, okp n p -> 0<=M -> exists M', 0<=M' /\ forall (e:env (nat->R)) N, (forall i s, (i<n)%nat -> Nf (e i s) N<=M) -> forall i s, (i<length p+n)%nat -> Nf (evS p e i s) N<=M'.
Proof. induction p as [|o p IH]; intros n M O M0. - exists M. split; auto.
 - destruct O as [O1 O2]. destruct (opS_b o n M O1 M0) as [M1 [m1 H1]]. destruct (IH (S n) M1 O2 ltac:(lra)) as [M' [m' H']]. exists M'. split; auto. intros e N H i s Hi. simpl length in Hi. unfold evS. cbn [ev]. apply H'; [|lia].
   intros [|j] t Hj. cbn [cs]. apply (H1 e N H). cbn [cs]. pose proof (H j t ltac:(lia)). lra. Qed.
Section Loc.
Variables (d:nat)(p:list op)(out:nat->nat).
Hypothesis Op : okp d p. Hypothesis Oo : forall i, (i<d)%nat -> (out i<length p+d)%nat.
Theorem existe_local M : 0<=M -> exists h, 0<h /\ forall x0:env R, (forall i s, (i<d)%nat -> Rabs (x0 i s)<=M) -> exists z, sol d p out z (-h) h /\ forall i s, z 0 i s = x0 i s.
Proof. intro M0. destruct (evS_b p d (M+1) Op ltac:(lra)) as [M' [M1 H]]. set (h := /(M'+1)). assert (h0: 0<h) by (unfold h; apply Rinv_0_lt_compat; lra). assert (hM: h*M'<=1). { assert (h*(M'+1) = 1) by (unfold h; field; lra). lra. }
 exists h. split; auto. intros x0 X0. set (c := coef d p out h x0).
 assert (B: forall N i s, (i<d)%nat -> Nf (c i s) N<=M+1).
 { induction N as [|N IH]; intros i s Hi. - unfold Nf. simpl. unfold c. rewrite coef_0. pose proof (X0 i s Hi). lra.
   - unfold Nf. rewrite decomp_sum by lia. simpl pred. unfold c at 1. rewrite coef_0.
     assert (K: sum_f_R0 (fun k => Rabs (c i s (S k))) N<=h*Nf (evS p c (out i) s) N).
     { unfold Nf. rewrite scal_sum. apply sum_Rle. intros k _. unfold c at 1. rewrite coef_S by auto. fold c. set (y := evS p c (out i) s k). pose proof (pos_INR k) as Pk. rewrite S_INR. unfold Rdiv. rewrite !Rabs_mult,(Rabs_right h) by lra. rewrite (Rabs_right (/(INR k+1))) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra).
       assert (I1: /(INR k+1)<=1) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra). assert (Q: 0<=h*Rabs y) by (apply Rmult_le_pos; [lra|apply Rabs_pos]). rewrite (Rmult_comm (Rabs y) h). rewrite <- (Rmult_1_r (h*Rabs y)) at 2. now apply Rmult_le_compat_l. }
     pose proof (H c N IH (out i) s (Oo i Hi)) as L. pose proof (Rmult_le_compat_l h _ _ ltac:(lra) L). pose proof (X0 i s Hi). lra. }
 exists (fun t => Y d p out h x0 (t/h)). split. - apply (sol_Y d p out Op Oo h x0); auto. intros i s Hi. exists (M+1). intro N. now apply B.
 - intros i s. replace (0/h) with 0 by (unfold Rdiv; ring). apply Y0. Qed.
End Loc.
