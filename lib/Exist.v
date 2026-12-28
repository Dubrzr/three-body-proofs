(* Existence d'une solution pendant un temps commun a tous les departs d'une region bornee. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot. Import ListNotations. Open Scope R_scope.
Lemma opS_b o n M : okop n o -> 0<=M -> exists L, 0<=L /\ forall (e:env (nat->R)) k, (forall i s, (i<n)%nat -> Nf (e i s) k<=M) -> forall s, Nf (opS o e s) k<=L.
Proof. intros O HM. exists (2*M+M*M+Rabs (match o with Fa c _ => IZR c | _ => 0 end)*M). split. { pose proof (Rabs_pos (match o with Fa c _ => IZR c | _ => 0 end)). nra. }
 intros e k H s. assert (MM: 0<=M*M) by nra. assert (CC: 0<=Rabs (match o with Fa c _ => IZR c | _ => 0 end)*M) by (apply Rmult_le_pos; [apply Rabs_pos|auto]).
 assert (P: forall i j s t, (i<n)%nat -> (j<n)%nat -> Nf (PS_mult (e i s) (e j t)) k<=M*M). { intros i j s0 t Hi Hj. eapply Rle_trans; [apply Nf_mult|]. apply Rmult_le_compat; auto using Nf_pos. }
 destruct o as [i j|i j|i j|i j|i j|c i]; cbn [okop] in O; unfold opS; cbn [opA].
 - pose proof (Nf_plus (e i s) (e j s) k) as Q. pose proof (H i s ltac:(tauto)). pose proof (H j s ltac:(tauto)). unfold sad. lra.
 - pose proof (Nf_moins (e i s) (e j s) k) as Q. pose proof (H i s ltac:(tauto)). pose proof (H j s ltac:(tauto)). unfold ssu. lra.
 - pose proof (P i j s s ltac:(tauto) ltac:(tauto)). lra. - pose proof (P i j false s ltac:(tauto) ltac:(tauto)). lra. - pose proof (P i j s true ltac:(tauto) ltac:(tauto)). lra.
 - unfold sfa. rewrite Nf_scal. pose proof (H i s O) as Q. assert (Rabs (IZR c)*Nf (e i s) k<=Rabs (IZR c)*M) by (apply Rmult_le_compat_l; auto using Rabs_pos). lra. Qed.
Lemma evS_b p : forall n M, okp n p -> 0<=M -> exists L, 0<=L /\ forall (e:env (nat->R)) k, (forall i s, (i<n)%nat -> Nf (e i s) k<=M) -> forall i s, (i<length p+n)%nat -> Nf (evS p e i s) k<=L.
Proof. induction p as [|o p IH]; intros n M O HM. { exists M. split; auto. } destruct O as [O1 O2]. destruct (opS_b o n M O1 HM) as [L1 [H1 K1]]. destruct (IH (S n) (M+L1) O2 ltac:(lra)) as [L [H2 K2]]. exists L. split; auto. intros e k H i s Hi. unfold evS. cbn [ev length] in *. apply K2. 2:lia. intros [|j] t Hj; cbn [cs]. pose proof (K1 e k H t). unfold opS in *. lra. pose proof (H j t ltac:(lia)). lra. Qed.
Lemma Nf_S (f:nat->R) n : Nf f (S n) = Rabs (f 0%nat)+Nf (fun k => f (S k)) n.
Proof. unfold Nf. rewrite decomp_sum by lia. reflexivity. Qed.
Section U.
Variables (d:nat)(p:list op)(out:nat->nat).
Hypothesis Op : okp d p. Hypothesis Oo : forall i, (i<d)%nat -> (out i<length p+d)%nat.
Lemma coef_b M : 0<=M -> exists h, 0<h /\ forall x0:env R, (forall i s, (i<d)%nat -> Rabs (x0 i s)<=M) -> bde d (coef d p out h x0).
Proof. intro HM. destruct (evS_b p d (M+1) Op ltac:(lra)) as [L [HL K]]. assert (HL1: 0<L+1) by lra. exists (/(L+1)). split. now apply Rinv_0_lt_compat. intros x0 H0. set (h := /(L+1)) in *. assert (h0: 0<h) by (now apply Rinv_0_lt_compat). assert (hL: h*L<=1). { apply Rle_trans with (h*(L+1)). nra. unfold h. rewrite Rinv_l; lra. }
 assert (G: forall n i s, (i<d)%nat -> Nf (coef d p out h x0 i s) n<=M+1). { induction n as [|n IH]; intros i s Hi. unfold Nf. cbn [sum_f_R0]. rewrite coef_0. pose proof (H0 i s Hi). lra.
  rewrite Nf_S,coef_0. pose proof (H0 i s Hi) as A. assert (B: Nf (fun k => coef d p out h x0 i s (S k)) n<=h*Nf (evS p (coef d p out h x0) (out i) s) n). { replace (h*Nf (evS p (coef d p out h x0) (out i) s) n) with (Nf (fun k => h*evS p (coef d p out h x0) (out i) s k) n) by (rewrite Nf_scal,(Rabs_right h) by lra; reflexivity). apply Nf_le. intros k Hk. rewrite coef_S by exact Hi. unfold Rdiv. rewrite Rabs_mult. rewrite <- (Rmult_1_r (Rabs (h*evS p (coef d p out h x0) (out i) s k))) at 2. apply Rmult_le_compat_l. apply Rabs_pos. pose proof (lt_0_INR (S k) ltac:(lia)) as P. rewrite Rabs_right by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). rewrite <- Rinv_1. apply Rinv_le_contravar. lra. rewrite S_INR. pose proof (pos_INR k). lra. }
  pose proof (K (coef d p out h x0) n (fun i s Hi => IH i s Hi) (out i) s (Oo i Hi)) as C. pose proof (Nf_pos (evS p (coef d p out h x0) (out i) s) n). nra. }
 intros i s Hi. exists (M+1). intro k. now apply G. Qed.
End U.
Theorem existe M : 0<=M -> exists h, 0<h /\ forall x:vec, (forall i, (i<9)%nat -> Rabs (x i)<=M) -> exists f, solB f (-h) h /\ forall i, (i<9)%nat -> f 0 i = x i.
Proof. intro HM. destruct (coef_b 9 p_base (oo o_base) opB ooB M HM) as [h [h0 H]]. exists h. split; auto. intros x Hx. set (x0 := fun (i:nat) (_:bool) => x i). pose proof (H x0 (fun i s Hi => Hx i Hi)) as Bc.
 pose proof (sol_Y 9 p_base (oo o_base) opB ooB h x0 Bc h0) as S. exists (fun t i => Y 9 p_base (oo o_base) h x0 (t/h) i false). split. now apply (sol_comp _ _ _ false) in S. intros i Hi. replace (0/h) with 0 by (unfold Rdiv; ring). now rewrite Y0. Qed.
