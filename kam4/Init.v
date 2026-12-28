(* Le depart de l'iteration : pres du point fixe, les cercles R_c (cos, sin) sont presque invariants. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat Echelle. Import ListNotations. Open Scope R_scope.
(* coordonnee c d'un couple *)
Definition co (c:nat) (z:R*R) : R := match c with O => fst z | _ => snd z end.
(* frequence au rayon s R : al + s^2 b (R1^2, R2^2) *)
Definition om (al:R*R) (b:nat->nat->R) (s:R) (z:R*R) : R*R := (fst al+s*s*(b 0%nat 0%nat*(fst z*fst z)+b 0%nat 1%nat*(snd z*snd z)),snd al+s*s*(b 1%nat 0%nat*(fst z*fst z)+b 1%nat 1%nat*(snd z*snd z))).
Section I.
Variables (al:R*R)(b:nat->nat->R)(s:R)(D:R*R->Prop).
Hypotheses (Hs:0<s<=1)(HD:forall z, D z -> 1<=fst z<=2 /\ 1<=snd z<=2).
Definition Lam := {z:R*R | D z}. Definition pr (l:Lam) : R*R := proj1_sig l.
Definition dist (l l':Lam) : R := Rabs (fst (pr l)-fst (pr l'))+Rabs (snd (pr l)-snd (pr l')).
Definition cb := blip dist 1.
Lemma dist0 l l' : 0<=dist l l'. Proof. unfold dist. pose proof (Rabs_pos (fst (pr l)-fst (pr l'))). pose proof (Rabs_pos (snd (pr l)-snd (pr l'))). lra. Qed.
Lemma CB : calg cb. Proof. apply blip_ok. lra. exact dist0. Qed.
Lemma cbi (f:Lam->R) m n : (forall l, Rabs (f l)<=m) -> 0<=n -> (forall l l', Rabs (f l-f l')<=n*dist l l') -> 0<=m -> cb f (m+n).
Proof. intros H n0 K m0. split. lra. split. intro l. specialize (H l). lra. intros l l1 l2. specialize (H l). specialize (K l1 l2). pose proof (dist0 l1 l2). assert (dist l1 l2*Rabs (f l)<=dist l1 l2*m) by (apply Rmult_le_compat_l; auto). lra. Qed.
Definition rad (c:nat) (l:Lam) : R := co c (pr l).
Lemma rad_b c l : 1<=rad c l<=2. Proof. unfold rad,co. destruct (HD _ (proj2_sig l)) as [H K]. destruct c; auto. Qed.
Lemma rad_l c l l' : Rabs (rad c l-rad c l')<=dist l l'. Proof. unfold rad,co,dist. pose proof (Rabs_pos (fst (pr l)-fst (pr l'))). pose proof (Rabs_pos (snd (pr l)-snd (pr l'))). destruct c; lra. Qed.
Lemma cb_rad c : cb (rad c) 3. Proof. replace 3 with (2+1) by ring. apply cbi; try lra. intro l. pose proof (rad_b c l). rewrite Rabs_right; lra. intros. rewrite Rmult_1_l. apply rad_l. Qed.
Lemma cb_inv c : cb (fun l => /rad c l) 2.
Proof. replace 2 with (1+1) by ring. apply cbi; try lra. intro l. pose proof (rad_b c l). rewrite Rabs_right. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. apply Rle_ge,Rlt_le,Rinv_0_lt_compat. lra.
 intros l l'. pose proof (rad_b c l). pose proof (rad_b c l'). replace (/rad c l-/rad c l') with ((rad c l'-rad c l)*(/rad c l*/rad c l')) by (field; lra). rewrite Rabs_mult. pose proof (rad_l c l' l) as Q. assert (dist l' l = dist l l') by (unfold dist; rewrite (Rabs_minus_sym (fst (pr l'))),(Rabs_minus_sym (snd (pr l'))); reflexivity). rewrite H1 in Q.
 assert (P: 0<=/rad c l*/rad c l'<=1). { assert (0</rad c l<=1). split. apply Rinv_0_lt_compat; lra. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. assert (0</rad c l'<=1). split. apply Rinv_0_lt_compat; lra. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. split. apply Rmult_le_pos; lra. rewrite <- (Rmult_1_r 1). apply Rmult_le_compat; lra. }
 rewrite (Rabs_right (/rad c l*/rad c l')) by lra. rewrite Rmult_comm. apply Rmult_le_compat; try lra. apply Rabs_pos. Qed.
Definition Bb := Rabs (b 0%nat 0%nat)+Rabs (b 0%nat 1%nat)+Rabs (b 1%nat 0%nat)+Rabs (b 1%nat 1%nat).
Lemma Bb0 : 0<=Bb. Proof. unfold Bb. pose proof (Rabs_pos (b 0%nat 0%nat)). pose proof (Rabs_pos (b 0%nat 1%nat)). pose proof (Rabs_pos (b 1%nat 0%nat)). pose proof (Rabs_pos (b 1%nat 1%nat)). lra. Qed.
Definition omL (l:Lam) := om al b s (pr l).
(* la frequence varie peu avec le rayon *)
Lemma om_l c l l' : Rabs (co c (omL l)-co c (omL l'))<=4*(s*s)*Bb*dist l l'.
Proof. assert (Sq: forall c, Rabs (rad c l*rad c l-rad c l'*rad c l')<=4*dist l l'). { intro e. pose proof (rad_b e l). pose proof (rad_b e l'). replace (rad e l*rad e l-rad e l'*rad e l') with ((rad e l+rad e l')*(rad e l-rad e l')) by ring. rewrite Rabs_mult,(Rabs_right (rad e l+rad e l')) by lra. apply Rmult_le_compat; try lra. apply Rabs_pos. apply rad_l. }
 pose proof (Sq 0%nat) as S0. pose proof (Sq 1%nat) as S1. unfold rad in S0,S1. cbn [co] in S0,S1. set (x := fst (pr l)*fst (pr l)-fst (pr l')*fst (pr l')) in *. set (y := snd (pr l)*snd (pr l)-snd (pr l')*snd (pr l')) in *. pose proof (dist0 l l') as d0. assert (s2: 0<=s*s) by nra.
 assert (G: forall u v, Rabs u+Rabs v<=Bb -> Rabs (s*s*(u*x+v*y))<=4*(s*s)*Bb*dist l l'). { intros u v H. rewrite Rabs_mult,(Rabs_right (s*s)) by lra. replace (4*(s*s)*Bb*dist l l') with (s*s*(Bb*(4*dist l l'))) by ring. apply Rmult_le_compat_l; auto. eapply Rle_trans. apply Rabs_triang. rewrite !Rabs_mult. assert (Rabs u*Rabs x<=Rabs u*(4*dist l l')) by (apply Rmult_le_compat_l; auto; apply Rabs_pos). assert (Rabs v*Rabs y<=Rabs v*(4*dist l l')) by (apply Rmult_le_compat_l; auto; apply Rabs_pos). apply Rle_trans with ((Rabs u+Rabs v)*(4*dist l l')). lra. apply Rmult_le_compat_r; lra. }
 pose proof (Rabs_pos (b 0%nat 0%nat)). pose proof (Rabs_pos (b 0%nat 1%nat)). pose proof (Rabs_pos (b 1%nat 0%nat)). pose proof (Rabs_pos (b 1%nat 1%nat)).
 unfold omL,om. destruct c; cbn [co fst snd]. replace (_-_) with (s*s*(b 0%nat 0%nat*x+b 0%nat 1%nat*y)) by (unfold x,y; ring). apply G. unfold Bb. lra. replace (_-_) with (s*s*(b 1%nat 0%nat*x+b 1%nat 1%nat*y)) by (unfold x,y; ring). apply G. unfold Bb. lra. Qed.
Lemma cos_l u v : Rabs (cos u-cos v)<=Rabs (u-v).
Proof. rewrite <- (Rmult_1_l (Rabs (u-v))). apply (bounded_variation cos (fun x => -sin x)). intros t _. split. apply is_derive_cos. rewrite Rabs_Ropp. apply Rabs_le. apply SIN_bound. Qed.
Lemma sin_l u v : Rabs (sin u-sin v)<=Rabs (u-v).
Proof. rewrite <- (Rmult_1_l (Rabs (u-v))). apply (bounded_variation sin (fun x => cos x)). intros t _. split. apply is_derive_sin. apply Rabs_le. apply COS_bound. Qed.
Lemma ss1 : 0<s*s<=1. Proof. nra. Qed.
Lemma cb_cs c : cb (fun l => cos (co c (omL l)/2)) (1+2*Bb) /\ cb (fun l => sin (co c (omL l)/2)) (1+2*Bb).
Proof. pose proof Bb0 as B0. pose proof ss1 as s1. assert (H: forall l l', Rabs (co c (omL l)/2-co c (omL l')/2)<=2*Bb*dist l l'). { intros l l'. replace (co c (omL l)/2-co c (omL l')/2) with (/2*(co c (omL l)-co c (omL l'))) by field. rewrite Rabs_mult,Rabs_right by lra. pose proof (om_l c l l') as Q. pose proof (dist0 l l') as d0. assert (s*s*(Bb*dist l l')<=1*(Bb*dist l l')) by (apply Rmult_le_compat_r; [now apply Rmult_le_pos|lra]). lra. }
 split; apply cbi; try lra; try (intro l; apply Rabs_le; first [apply COS_bound|apply SIN_bound]); intros l l'; eapply Rle_trans; try apply H. apply cos_l. apply sin_l. Qed.
End I.
