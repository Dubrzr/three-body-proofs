(* La vitesse finale depend continument du depart. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Conti Mouv Asy Fin25. Open Scope R_scope.
Lemma ouvU (U:UniformSpace) (f:U->R) q c : continuous f q -> c<f q -> locally q (fun y => c<f y).
Proof. intros C H. generalize (proj1 (filterlim_locally f (f q)) C (mkposreal (f q-c) ltac:(lra))). apply filter_imp. intros y Hy. change (Rabs (f y-f q)<f q-c) in Hy. apply Rabs_lt_between in Hy. lra. Qed.
Lemma fermU (U:UniformSpace) (f:U->R) q c : continuous f q -> f q<c -> locally q (fun y => f y<c).
Proof. intros C H. generalize (proj1 (filterlim_locally f (f q)) C (mkposreal (c-f q) ltac:(lra))). apply filter_imp. intros y Hy. change (Rabs (f y-f q)<c-f q) in Hy. apply Rabs_lt_between in Hy. lra. Qed.
Lemma presU (U:UniformSpace) (f:U->R) q d : 0<d -> continuous f q -> locally q (fun y => Rabs (f y-f q)<d).
Proof. intros H C. exact (proj1 (filterlim_locally f (f q)) C (mkposreal d H)). Qed.
Lemma fand (U:UniformSpace) (q:U) (P Q:U->Prop) : locally q P -> locally q Q -> locally q (fun y => P y /\ Q y). Proof. intros H K. now apply filter_and. Qed.
Lemma huitU (U:UniformSpace) (q:U) (P:nat->U->Prop) : (forall i, (i<8)%nat -> locally q (P i)) -> locally q (fun y => forall i, (i<8)%nat -> P i y).
Proof. intro H. pose proof (fun i Hi => H i Hi) as G. generalize (fand U _ _ _ (H 0%nat ltac:(lia)) (fand U _ _ _ (H 1%nat ltac:(lia)) (fand U _ _ _ (H 2%nat ltac:(lia)) (fand U _ _ _ (H 3%nat ltac:(lia)) (fand U _ _ _ (H 4%nat ltac:(lia)) (fand U _ _ _ (H 5%nat ltac:(lia)) (fand U _ _ _ (H 6%nat ltac:(lia)) (H 7%nat ltac:(lia))))))))). apply filter_imp. intros y [H0 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]]. apply c8; auto. Qed.
Section E.
Variables e mm : R. Hypotheses (He : 1/2<e<=1) (Hmm : 0<mm).
Notation Inv := (Mouv.Inv e mm).
Variables (U:UniformSpace) (X:U->vec) (q0:U).
Hypotheses (JX : forall q, Inv (X q)) (CX : forall i, (i<8)%nat -> continuous (fun q => X q i) q0).
Lemma mv_cU T i : (i<8)%nat -> continuous (fun q => mv (X q) T i) q0.
Proof. intro Hi. apply filterlim_locally. intros [h h0]. destruct (taille 8 (X q0)) as [R0 [R00 HR]]. set (T1 := Rabs T+1). assert (T0: 0<T1 /\ -T1<=T<=T1) by (unfold T1; pose proof (Rle_abs T); pose proof (Rle_abs (-T)); rewrite Rabs_Ropp in *; pose proof (Rabs_pos T); lra).
 destruct (mv_cont e mm He Hmm (R0+1) T1 ltac:(lra) ltac:(lra)) as [K [K0 HK]]. set (D := Rmin 1 (h/2/(K+1))). assert (H1: 0<h/2/(K+1)) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]).
 assert (D0: 0<D /\ D<=1 /\ D<=h/2/(K+1)) by (unfold D; split; [apply Rmin_pos; lra|split; [apply Rmin_l|apply Rmin_r]]).
 generalize (huitU U q0 (fun i y => Rabs (X y i-X q0 i)<D) (fun i Hi => presU U (fun q => X q i) q0 D (proj1 D0) (CX i Hi))). apply filter_imp. intros y Hy. change (Rabs (mv (X y) T i-mv (X q0) T i)<h).
 apply Rle_lt_trans with (K*D). apply (HK (X y) (X q0) D); auto; try lra; intros j Hj; specialize (Hy j Hj); specialize (HR j Hj). replace (X y j) with ((X y j-X q0 j)+X q0 j) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. lra. lra.
 apply Rle_lt_trans with (K*(h/2/(K+1))). apply Rmult_le_compat_l; lra. replace (K*(h/2/(K+1))) with (h/2*(K/(K+1))) by (field; lra). assert (K/(K+1)<=1) by (apply Rmult_le_reg_r with (K+1); [lra|]; unfold Rdiv; rewrite Rmult_assoc,Rinv_l by lra; lra). assert (h/2*(K/(K+1))<=h/2*1) by (apply Rmult_le_compat_l; lra). lra. Qed.
Lemma kap_c : continuous (fun q => kap (X q)) q0.
Proof. unfold kap. pose proof (CX 6%nat ltac:(lia)) as C6. pose proof (JX q0) as [_ [_ [_ [_ [[m0 _] _]]]]]. apply cmu; auto. apply cinv. apply cpl; auto. apply cco. lra. Qed.
Lemma sqr_c (f:U->R) : continuous f q0 -> continuous (fun q => f q^2) q0. Proof. intro C. simpl. apply cmu; auto. apply cmu; auto. apply cco. Qed.
Lemma g_cU T : continuous (fun q => g_ (X q) T) q0.
Proof. unfold g_,Gk. apply cpl. apply sqr_c,mv_cU; lia. apply cmu. exact kap_c. apply sqr_c,mv_cU; lia. Qed.
Lemma g1_cU T : continuous (fun q => g1 (X q) T) q0.
Proof. unfold g1,G1k. apply cmu. apply cco. apply cpl. apply cmu; apply mv_cU; lia. apply cmu. exact kap_c. apply cmu; apply mv_cU; lia. Qed.
Theorem om_c : continuous (fun q => om (X q)) q0.
Proof. apply filterlim_locally. intros [h h0]. pose proof (JX q0) as J. pose proof (eta0 e He) as e0. destruct (tard e mm He Hmm (X q0) (h/8) J ltac:(lra)) as [T [T0 [G H]]].
 assert (Cs: continuous (fun q => Cq e mm/sqrt (g_ (X q) T)) q0). { apply cmu. apply cco. apply cinv. apply csq,g_cU. pose proof (sg e mm He Hmm (X q0) T J). lra. }
 generalize (fand U _ _ _ (fermU U _ q0 (h/4) Cs ltac:(cbv beta; lra)) (fand U _ _ _ (ouvU U _ q0 0 (g1_cU T) ltac:(cbv beta; lra)) (presU U _ q0 (h/4) ltac:(lra) (mv_cU T 3 ltac:(lia))))). apply filter_imp. intros y [A1 [A2 A3]]. change (Rabs (om (X y)-om (X q0))<h).
 pose proof (om_q e mm He Hmm (X y) T (JX y) ltac:(lra)) as B1. pose proof (om_q e mm He Hmm (X q0) T J ltac:(lra)) as B2. rewrite Rabs_minus_sym in B2. pose proof (ab3 _ _ _ _ _ (ab3 _ _ _ _ _ B1 (Rlt_le _ _ A3)) B2). lra. Qed.
End E.
