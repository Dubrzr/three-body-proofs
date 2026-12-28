(* Resultat VI : deux suites de vols, vers le futur et vers le passe, donnent une solution definie pour tout temps, et tous ses alignements. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import SuiteM FlotM ArcM BoutsM SymM Code6M Depart6M Vol6M Appli6M Norm6M Forme6M Unic6M Vols6M.
Import ListNotations. Open Scope R_scope.
Section G.
Variables (mm mb:nat->ms) (w wb:nat->v4) (ks kb:nat->nat) (TT Tb:nat->R) (tm:R). Hypothesis t0m : 0<tm.
Hypothesis Hm : forall l, mm (S l) = pms (ks l) (mm l). Hypothesis Hmb : forall l, mb (S l) = pms (kb l) (mb l). Hypothesis H0m : mb O = rms (mm O).
Hypothesis HV : forall l, vol (mm l) tm (ks l) (w l) (w (S l)) (TT l). Hypothesis HB : forall l, vol (mb l) tm (kb l) (wb l) (wb (S l)) (Tb l). Hypothesis H0 : wb O = RR (w O).
Notation tf := (tt6 TT). Notation tb := (tt6 Tb).
Definition Bonne N (F:R->etat) := exists d, 0<d /\ sol (mm O) F (-(tb N+d)) (tf N+d) /\ F 0 = S6 (mm O) (w O).
Lemma tfp N : 0<=tf N. Proof. pose proof (tt_big mm w ks TT tm HV N). pose proof (pos_INR N). nra. Qed.
Lemma tbp N : 0<=tb N. Proof. pose proof (tt_big mb wb kb Tb tm HB N). pose proof (pos_INR N). nra. Qed.
Lemma deux_cotes N : exists F, Bonne N F /\
 (forall l, (l<=N)%nat -> exists c s, c^2+s^2 = 1 /\ F (tf l) = rot c s (Pm ks l (S6 (mm l) (w l)))) /\ (forall l t, (l<N)%nat -> tf l<t<tf (S l) -> aire (F t)<>0) /\
 (forall l, (l<=N)%nat -> exists c s, c^2+s^2 = 1 /\ ren (F (-tb l)) = rot c s (Pm kb l (S6 (mb l) (wb l)))) /\ (forall l t, (l<N)%nat -> tb l<t<tb (S l) -> aire (F (-t))<>0).
Proof. destruct (recolle mm w ks TT tm t0m Hm HV N) as [f [d [d0 [Sf [F0 [FL NZ]]]]]]. destruct (recolle mb wb kb Tb tm t0m Hmb HB N) as [g [e [e0 [Sg [G0 [GL NG]]]]]]. pose proof (tfp N) as p1. pose proof (tbp N) as p2.
 set (r := Rmin d e). assert (R0: 0<r /\ r<=d /\ r<=e) by (unfold r; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]).
 set (h := fun t => ren (g (-t))). assert (h0: h 0 = S6 (mm O) (w O)). { unfold h. rewrite Ropp_0,G0,H0,H0m,<- ren_S6. apply ren_ren. }
 rewrite H0m in Sg. pose proof (sol_ren (rms (mm O)) g _ _ Sg) as Sh. rewrite rms_rms in Sh. fold h in Sh. rewrite <- H0m in Sg. rewrite Ropp_involutive in Sh.
 set (F := fun t => if Rle_dec t 0 then h t else f t). assert (E1: forall t, 0<=t -> F t = f t). { intros t Ht. unfold F. destruct (Rle_dec t 0); auto. replace t with 0 by lra. now rewrite h0,F0. } assert (E2: forall t, t<=0 -> F t = h t). { intros t Ht. unfold F. destruct (Rle_dec t 0); auto. lra. }
 exists F. split; [|split; [|split; [|split]]].
 - exists r. split. lra. split. { apply (colle_sol (mm O) h f 0 (-(tb N+r)) (tf N+r) r); try lra. eapply sol_inc; [| |exact Sh]; lra. eapply sol_inc; [| |exact Sf]; lra. now rewrite h0,F0. } rewrite E1 by lra. exact F0.
 - intros l Hl. rewrite E1 by apply tfp. now apply FL. - intros l t Hl Ht. pose proof (tfp l). rewrite E1 by lra. now apply (NZ l).
 - intros l Hl. pose proof (tbp l). rewrite E2 by lra. unfold h. rewrite ren_ren,Ropp_involutive. now apply GL.
 - intros l t Hl Ht. pose proof (tbp l). rewrite E2 by lra. unfold h. rewrite Ropp_involutive. pose proof (tt_mon mb wb kb Tb tm t0m HB (S l) N ltac:(lia)). destruct (Sg t ltac:(lra)) as [B _]. rewrite aire_ren by auto. pose proof (NG l t Hl Ht). lra. Qed.
Lemma bonne_unique N M F G : Bonne N F -> Bonne M G -> forall t, -tb N<=t<=tf N -> -tb M<=t<=tf M -> F t = G t.
Proof. intros [d [d0 [SF F0]]] [e [e0 [SG G0]]] t Ht Ht'. pose proof (tfp N). pose proof (tbp N). pose proof (tfp M). pose proof (tbp M). set (A := Rmax (-(tb N+d)) (-(tb M+e))). set (B := Rmin (tf N+d) (tf M+e)).
 assert (HA: A<0 /\ A<t /\ -(tb N+d)<=A /\ -(tb M+e)<=A) by (unfold A; repeat split; try (apply Rmax_lub_lt; lra); [apply Rmax_l|apply Rmax_r]). assert (HBb: 0<B /\ t<B /\ B<=tf N+d /\ B<=tf M+e) by (unfold B; repeat split; try (apply Rmin_glb_lt; lra); [apply Rmin_l|apply Rmin_r]).
 apply (unicite (mm O) F G A B 0); try lra. eapply sol_inc; [| |exact SF]; lra. eapply sol_inc; [| |exact SG]; lra. now rewrite F0,G0. Qed.
Definition Val t p c (r:R) := exists N F, Bonne N F /\ -tb N<=t<=tf N /\ F t p c = r.
Definition Q6 (t:R) : etat := fun p c => iota (Val t p c).
Lemma Q6_ok N F t : Bonne N F -> -tb N<=t<=tf N -> Q6 t = F t.
Proof. intros HF Ht. apply etat_ext. intros p c. unfold Q6. assert (U: Val t p c (iota (Val t p c))). { apply (iota_correct (V := R_CompleteNormedModule) (Val t p c)). exists (F t p c). split. exists N,F. auto. intros r [M [G [HG [Ht' <-]]]]. now rewrite (bonne_unique N M F G HF HG t Ht Ht'). }
 destruct U as [M [G [HG [Ht' <-]]]]. now rewrite (bonne_unique N M F G HF HG t Ht Ht'). Qed.
Lemma loin T : exists N, T<tf N /\ T<tb N.
Proof. destruct (nfloor_ex (Rmax 0 (T/tm)) (Rmax_l _ _)) as [n [_ Hn]]. exists (S n). rewrite <- S_INR in Hn. pose proof (Rmax_r 0 (T/tm)). assert (T<INR (S n)*tm). { apply Rmult_lt_reg_r with (/tm). now apply Rinv_0_lt_compat. rewrite Rmult_assoc,Rinv_r,Rmult_1_r by lra. unfold Rdiv in H. lra. }
 pose proof (tt_big mm w ks TT tm HV (S n)). pose proof (tt_big mb wb kb Tb tm HB (S n)). lra. Qed.
Theorem globale : (forall A B, sol (mm O) Q6 A B) /\ Q6 0 = S6 (mm O) (w O) /\ (forall l, exists c s, c^2+s^2 = 1 /\ Q6 (tf l) = rot c s (Pm ks l (S6 (mm l) (w l)))) /\ (forall l t, tf l<t<tf (S l) -> aire (Q6 t)<>0) /\
 (forall l, exists c s, c^2+s^2 = 1 /\ ren (Q6 (-tb l)) = rot c s (Pm kb l (S6 (mb l) (wb l)))) /\ (forall l t, tb l<t<tb (S l) -> aire (Q6 (-t))<>0).
Proof. split; [|split; [|split; [|split; [|split]]]].
 - intros A B t _. destruct (loin (Rabs t)) as [N [n1 n2]]. destruct (deux_cotes N) as [F [HF _]]. assert (Ht: -tb N<t<tf N) by (pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra). destruct HF as [d [d0 [SF F0]]]. assert (HF: Bonne N F) by (exists d; auto).
   destruct (SF t ltac:(lra)) as [b0 D]. rewrite (Q6_ok N F t HF) by lra. split; auto. intros p c. assert (P: 0<Rmin (t+tb N) (tf N-t)) by (apply Rmin_pos; lra). apply (is_derive_ext_loc (fun t => F t p c)); auto. exists (mkposreal _ P). intros z Hz. apply Rabs_lt_between' in Hz. simpl in Hz. pose proof (Rmin_l (t+tb N) (tf N-t)). pose proof (Rmin_r (t+tb N) (tf N-t)). now rewrite (Q6_ok N F z HF) by lra.
 - destruct (deux_cotes O) as [F [HF _]]. rewrite (Q6_ok O F 0 HF) by (simpl; lra). destruct HF as [d [_ [_ F0]]]. exact F0.
 - intro l. destruct (deux_cotes l) as [F [HF [H1 _]]]. pose proof (tfp l). pose proof (tbp l). rewrite (Q6_ok l F _ HF) by lra. now apply H1.
 - intros l t Ht. destruct (deux_cotes (S l)) as [F [HF [_ [H1 _]]]]. pose proof (tfp l). pose proof (tbp (S l)). rewrite (Q6_ok (S l) F _ HF) by lra. apply (H1 l); auto.
 - intro l. destruct (deux_cotes l) as [F [HF [_ [_ [H1 _]]]]]. pose proof (tfp l). pose proof (tbp l). rewrite (Q6_ok l F _ HF) by lra. now apply H1.
 - intros l t Ht. destruct (deux_cotes (S l)) as [F [HF [_ [_ [_ H1]]]]]. pose proof (tfp (S l)). pose proof (tbp l). rewrite (Q6_ok (S l) F _ HF) by lra. apply (H1 l); auto. Qed.
End G.
