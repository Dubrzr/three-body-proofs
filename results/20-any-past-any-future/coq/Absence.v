(* Ce que l'on sait d'une absence : sa duree, la hauteur atteinte, et le fait qu'une tres longue absence ressemble a un depart sans retour. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Outils Topo1 Phy Loin Orb Depart Passage Fen Chemin Chemin2 Chemin3 Orbite. Open Scope R_scope.
Definition lo (n:nat) := T1+(INR n*(2*PI)-PI/6)/20. Definition hi (n:nat) := T1+20*(INR n*(2*PI)+PI/6).
Notation zx r p := (cz (Dep r p)). Notation wx r p := (cw (Dep r p)).
Lemma z_lip x a b : Inv x -> a<=b -> -720*(b-a)<=cz x b-cz x a<=720*(b-a).
Proof. intros I ab. assert (Bz: forall t, -720<=2*cr x t*cw x t<=720). { intro t. destruct (Bn_ x I t) as [_ [Rb [_ [Wb _]]]]. split; nra. } split.
 - assert (Q: cz x a+720*a<=cz x b+720*b); [|lra]. apply (croit (fun t => cz x t+720*t) (fun t => 2*cr x t*cw x t+720)); auto. intros t _. pose proof (Dcz x I t) as D1. dv. ring. intros t _. pose proof (Bz t). lra.
 - assert (Q: 720*a-cz x a<=720*b-cz x b); [|lra]. apply (croit (fun t => 720*t-cz x t) (fun t => 720-2*cr x t*cw x t)); auto. intros t _. pose proof (Dcz x I t) as D1. dv. ring. intros t _. pose proof (Bz t). lra. Qed.
Lemma z0_ r p : Box r p -> zx r p 0 = -142. Proof. intro B. exact (mv_0 _ (Inv_Dep _ _ B) 2%nat ltac:(lia)). Qed.
Lemma passage_z r p : Box r p -> zx r p T1<=97.
Proof. intro B. pose proof B as [Hr Hp]. assert (Pp0: 0<Pp) by (unfold Pp; lra). assert (dl0: 0<dl) by (unfold dl; lra). set (a := (p-p0)/Pp). set (b := (r-rc)/dl).
 assert (Ha: Rabs a<=1) by (unfold a,Rdiv; rewrite Rabs_mult,(Rabs_right (/Pp)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto); apply Rmult_le_reg_r with Pp; auto; rewrite Rmult_assoc,Rinv_l by lra; lra).
 assert (Hb: Rabs b<=1) by (unfold b,Rdiv; rewrite Rabs_mult,(Rabs_right (/dl)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto); apply Rmult_le_reg_r with dl; auto; rewrite Rmult_assoc,Rinv_l by lra; lra).
 destruct (passage a b Ha Hb r p ltac:(unfold b; field; lra) ltac:(unfold a; field; lra)) as [Z _]. unfold cz. lra. Qed.
Theorem absence n r p r' p' : (4<=n)%nat -> Box r p -> Box r' p' -> Exc n r p r' p' -> exists tau, 1<=tau /\ lo n<=tau<=hi n /\ (forall E, zx r' p' E = -zx r p (E+tau)) /\ (forall E, wx r' p' E = -wx r p (E+tau)) /\
 (forall E, 0<=E<=tau -> Rabs (zx r p E)<=142+720*hi n) /\ (forall m, 1100000<=m -> 18/cst_c m<lo n-T1 -> exists c, 0<=c<=tau /\ m<=zx r p c) /\
 (forall K, 0<=K -> 18/cst_c (142+720*K)<lo n-T1 -> (forall t, T1<=t<=T1+K -> 0<=wx r p t /\ 95.8<=zx r p t /\ Hx (Dep r p) t<=0) /\ (forall t, tau-K<=t<=tau -> wx r p t<=0 /\ 142<=zx r p t /\ Hx (Dep r p) t<=0)).
Proof. intros Hn B B' [tau [L [Th [Rv [Zb [Wb [-> ->]]]]]]]. set (x := Dep r p) in *. pose proof (Inv_Dep _ _ B) as I. fold x in I. pose proof T1_pos as TP. pose proof PI_RGT_0 as PP. pose proof PI2_3_2 as P3. exists tau.
 pose proof (angle (cr x) (cp_ x) (cw x) (cu x) (ck x) (cth x) (Dcth _ I) (Bn_ _ I) T1 tau ltac:(lra)) as An. assert (Lh: lo n<=tau<=hi n) by (unfold lo,hi; lra).
 assert (L1: 1<=tau). { assert (4<=INR n) by (replace 4 with (INR 4) by (simpl; ring); now apply le_INR). assert (INR n*6<=INR n*(2*PI)) by (apply Rmult_le_compat_l; [apply pos_INR|lra]). pose proof PI_4. unfold lo in Lh. lra. }
 destruct (sortie _ _ B) as [Z1 [W1 [H1 _]]]. fold x in Z1,W1,H1. destruct (retour _ _ _ _ _ _ (Dcz _ I) (Dcw _ I) (Iv_ _ I) T1 Z1 ltac:(lra) tau Rv H1) as [c [Hc [Ec [_ [_ [Wp [Wn [Zc Z8]]]]]]]]. pose proof (loin _ _ _ _ _ _ (Dcz _ I) (Dcw _ I) (Iv_ _ I) T1 Z1 tau (proj1 Rv)) as Lo.
 pose proof (passage_z r p B) as Zt. fold x in Zt.
 split; auto. split; auto. split. { intro E. pose proof (recul r p tau B Zb Wb B' E 2%nat ltac:(lia)) as Q. cbn [tr] in Q. rewrite Rmult_1_l in Q. exact Q. } split. { intro E. pose proof (recul r p tau B Zb Wb B' E 3%nat ltac:(lia)) as Q. cbn [tr] in Q. rewrite Rmult_1_l in Q. exact Q. }
 split. { intros E HE. pose proof (z_lip x 0 E I ltac:(lra)) as Q. pose proof (z0_ r p B) as Q0. fold x in Q0. rewrite Q0 in Q. apply Rabs_le. lra. }
 split. { intros m Hm Lm. destruct (loin_ret _ _ _ _ _ _ (Dcz _ I) (Dcw _ I) (Iv_ _ I) (Bn_ _ I) T1 Z1 ltac:(lra) m tau Hm H1 Rv ltac:(lra)) as [[d [Hd Zd]] _]. exists d. split. lra. exact Zd. }
 intros K K0 LK. assert (Zg: 142+720*K<cz x c). { apply Rnot_le_lt. intro N. assert (tau-T1<=18/cst_c (142+720*K)); [|lra]. apply (duree_b _ _ _ _ _ _ (Dcz _ I) (Dcw _ I) (Iv_ _ I) (Bn_ _ I) T1 Z1); [apply Rv|]. intros s Hs. apply Rle_trans with (cz x c); auto. }
 pose proof (hz (cz x) (cw x) c Ec) as Hc0. assert (Hn0: Hx x c<=0) by (rewrite Hc0; assert (0<4/cz x c) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]); lra).
 split.
 - intros t Ht. assert (tc: t<=c). { apply Rnot_lt_le. intro N. pose proof (z_lip x T1 c I ltac:(lra)). assert (c-T1<=K) by lra. nra. } split. apply Wp. lra. split. apply Rle_trans with (cz x T1); auto. apply (z_cr _ _ _ _ _ _ (Dcz _ I) (Iv_ _ I)). lra. intros s Hs. apply Wp. lra.
   apply Rle_trans with (Hx x c); auto. apply (h_out _ _ _ _ _ _ (Dcz _ I) (Dcw _ I) (Iv_ _ I)). lra. intros s Hs. split. apply Lo. lra. apply Wp. lra.
 - intros t Ht. assert (tc: c<=t). { apply Rnot_lt_le. intro N. pose proof (z_lip x c tau I ltac:(lra)) as Zl. rewrite Zb in Zl. assert (tau-c<=K) by lra. nra. } split. apply Wn. lra. split. rewrite <- Zb. apply (z_dec _ _ _ _ _ _ (Dcz _ I) (Iv_ _ I)). lra. intros s Hs. apply Wn. lra.
   apply Rle_trans with (Hx x c); auto. apply (h_in _ _ _ _ _ _ (Dcz _ I) (Dcw _ I) (Iv_ _ I)). lra. intros s Hs. split. apply Lo. lra. apply Wn. lra. Qed.
