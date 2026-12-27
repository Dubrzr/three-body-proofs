(* Fonctions bornees et lipschitziennes sur un ensemble B de points a n coordonnees : une petite boite a outils pour les estimations. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep. Open Scope R_scope.
Section L.
Variables (n:nat) (B:(nat->R)->Prop). Hypothesis Hn : (0<n)%nat.
Definition LB (g:(nat->R)->R) := exists C M, 0<=C /\ 0<=M /\ (forall z, B z -> Rabs (g z)<=M) /\ forall z z' D, B z -> B z' -> (forall i, (i<n)%nat -> Rabs (z i-z' i)<=D) -> Rabs (g z-g z')<=C*D.
Lemma D0_ (z z':nat->R) D : (forall i, (i<n)%nat -> Rabs (z i-z' i)<=D) -> 0<=D. Proof. intro H. eapply Rle_trans; [|apply (H 0%nat Hn)]. apply Rabs_pos. Qed.
Lemma LB_c c : LB (fun _ => c). Proof. exists 0,(Rabs c). split. lra. split. apply Rabs_pos. split. intros; lra. intros z z' D _ _ _. rewrite Rminus_diag_eq,Rabs_R0 by auto. lra. Qed.
Lemma LB_ext f g : (forall z, B z -> f z = g z) -> LB f -> LB g. Proof. intros E [C [M [C0 [M0 [H1 H2]]]]]. exists C,M. split; auto. split; auto. split. intros z Hz. rewrite <- E by auto. auto. intros z z' D Hz Hz' H. rewrite <- !E by auto. auto. Qed.
Lemma LB_plus f g : LB f -> LB g -> LB (fun z => f z+g z).
Proof. intros [C [M [C0 [M0 [H1 H2]]]]] [C' [M' [C0' [M0' [H1' H2']]]]]. exists (C+C'),(M+M'). split. lra. split. lra. split. intros z Hz. apply ab2; auto. intros z z' D Hz Hz' H. replace (f z+g z-(f z'+g z')) with ((f z-f z')+(g z-g z')) by ring. rewrite Rmult_plus_distr_r. apply ab2; auto. Qed.
Lemma LB_opp f : LB f -> LB (fun z => -f z).
Proof. intros [C [M [C0 [M0 [H1 H2]]]]]. exists C,M. split; auto. split; auto. split. intros z Hz. rewrite Rabs_Ropp. auto. intros z z' D Hz Hz' H. replace (-f z--f z') with (-(f z-f z')) by ring. rewrite Rabs_Ropp. auto. Qed.
Lemma LB_minus f g : LB f -> LB g -> LB (fun z => f z-g z). Proof. intros F G. apply (LB_plus f (fun z => -g z)); auto. now apply LB_opp. Qed.
Lemma LB_mult f g : LB f -> LB g -> LB (fun z => f z*g z).
Proof. intros [C [M [C0 [M0 [H1 H2]]]]] [C' [M' [C0' [M0' [H1' H2']]]]]. exists (C*M'+M*C'),(M*M'). split. assert (0<=C*M') by now apply Rmult_le_pos. assert (0<=M*C') by now apply Rmult_le_pos. lra. split. now apply Rmult_le_pos. split. intros z Hz. apply abm; auto.
 intros z z' D Hz Hz' H. replace (f z*g z-f z'*g z') with ((f z-f z')*g z+f z'*(g z-g z')) by ring. replace ((C*M'+M*C')*D) with (C*D*M'+M*(C'*D)) by ring. apply ab2; apply abm; auto. Qed.
Lemma LB_sq f : LB f -> LB (fun z => f z^2). Proof. intro F. apply (LB_ext (fun z => f z*f z)). intros; ring. now apply LB_mult. Qed.
Lemma LB_inv f m : 0<m -> (forall z, B z -> m<=Rabs (f z)) -> LB f -> LB (fun z => /f z).
Proof. intros m0 Hm [C [M [C0 [M0 [H1 H2]]]]]. assert (I: 0</m) by now apply Rinv_0_lt_compat. assert (N: forall z, B z -> f z<>0). { intros z Hz E. specialize (Hm z Hz). rewrite E,Rabs_R0 in Hm. lra. } assert (J: forall z, B z -> Rabs (/f z)<=/m). { intros z Hz. rewrite Rabs_inv. apply Rinv_le_contravar; auto. }
 exists (C*(/m*/m)),(/m). split. apply Rmult_le_pos; auto. apply Rlt_le. now apply Rmult_lt_0_compat. split. lra. split; auto. intros z z' D Hz Hz' H. replace (/f z-/f z') with (-(f z-f z')*(/f z*/f z')) by (field; auto). replace (C*(/m*/m)*D) with (C*D*(/m*/m)) by ring. apply abm. rewrite Rabs_Ropp. auto. apply abm; auto. Qed.
Lemma LB_div f g m : 0<m -> (forall z, B z -> m<=Rabs (g z)) -> LB f -> LB g -> LB (fun z => f z/g z). Proof. intros m0 Hm F G. apply (LB_mult f (fun z => /g z)); auto. now apply (LB_inv g m). Qed.
Lemma LB_nr f g : LB f -> LB g -> LB (fun z => nr (f z) (g z)).
Proof. intros [C [M [C0 [M0 [H1 H2]]]]] [C' [M' [C0' [M0' [H1' H2']]]]]. exists (C+C'),(M+M'). split. lra. split. lra. split. intros z Hz. rewrite Rabs_right by (apply Rle_ge,nr0). eapply Rle_trans. apply nr_s. specialize (H1 z Hz). specialize (H1' z Hz). lra.
 intros z z' D Hz Hz' H. eapply Rle_trans. apply nr_ec. eapply Rle_trans. apply nr_s. rewrite Rmult_plus_distr_r. specialize (H2 z z' D Hz Hz' H). specialize (H2' z z' D Hz Hz' H). lra. Qed.
Lemma LB_p i M : 0<=M -> (forall z, B z -> Rabs (z i)<=M) -> (i<n)%nat -> LB (fun z => z i).
Proof. intros M0 H Hi. exists 1,M. split. lra. split; auto. split; auto. intros z z' D _ _ K. rewrite Rmult_1_l. auto. Qed.
(* petites variations *)
Lemma LB_petit f : LB f -> forall h, 0<h -> exists r, 0<r /\ forall z z', B z -> B z' -> (forall i, (i<n)%nat -> Rabs (z i-z' i)<=r) -> Rabs (f z-f z')<=h.
Proof. intros [C [M [C0 [M0 [H1 H2]]]]] h Hh. exists (h/(C+1)). split. apply Rdiv_lt_0_compat; lra. intros z z' Hz Hz' H. eapply Rle_trans. apply (H2 z z' _ Hz Hz' H). apply Rle_trans with ((C+1)*(h/(C+1))). apply Rmult_le_compat_r. apply Rlt_le,Rdiv_lt_0_compat; lra. lra. right. field. lra. Qed.
Lemma LB_borne f : LB f -> exists M, 0<M /\ forall z, B z -> Rabs (f z)<=M. Proof. intros [C [M [C0 [M0 [H1 H2]]]]]. exists (M+1). split. lra. intros z Hz. specialize (H1 z Hz). lra. Qed.
End L.
Lemma LB_sub n (B B':(nat->R)->Prop) f : (forall z, B' z -> B z) -> LB n B f -> LB n B' f.
Proof. intros H [C [M [C0 [M0 [H1 H2]]]]]. exists C,M. split. exact C0. split. exact M0. split. intros z Hz. apply H1. auto. intros z z' D Hz Hz' K. apply H2; auto. Qed.
