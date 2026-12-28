(* Changement d'echelle : P_s(X) = P(sX)/s, au niveau des series. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Deriv Subst Subst2. Import ListNotations. Open Scope R_scope.
Definition sc (s:R) (l:list mot) : list mot := map (fun t:mot => (fst t*(s^length (snd t)*/s),snd t)) l.
Lemma valS q rho W x : ser (fun n => wps rho (q n)) W -> bv x rho -> ser (fun n => pl (fun w => mon w x) (q n)) (val q x).
Proof. intros H Hx. pose proof (bv0 _ _ Hx) as r0. destruct (Vser (bsup_ok unit) q rho W H (fun i _ => x i) rho (bvs _ _ Hx) ltac:(lra)) as [S1 _]. exact (S1 tt). Qed.
Section E.
Variables (s:R). Hypothesis s0 : 0<s.
Lemma mon_s w x : mon w (fun i => s*x i) = s^length w*mon w x. Proof. induction w as [|i w IH]; cbn [mon length pow]. ring. rewrite IH. ring. Qed.
Lemma dmon_s w x y : dmon w (fun i => s*x i) (fun i => s*y i) = s^length w*dmon w x y. Proof. induction w as [|i w IH]; cbn [dmon length pow]. ring. rewrite IH,mon_s. ring. Qed.
Lemma wps_sc rho l : wps (rho/s) (sc s l) = /s*wps rho l.
Proof. unfold wps,sc. induction l as [|t l IH]; cbn [map fold_right]. ring. rewrite IH. cbn [fst snd]. rewrite Rabs_mult,(Rabs_right (s^length (snd t)*/s)) by (apply Rle_ge,Rmult_le_pos; [apply pow_le; lra|apply Rlt_le,Rinv_0_lt_compat; auto]). unfold Rdiv. rewrite Rpow_mult_distr,pow_inv. field. split. lra. apply pow_nonzero. lra. Qed.
Lemma pl_sc2 g l : pl (fun w => s^length w*g w) l = s*pl g (sc s l).
Proof. unfold pl,sc. induction l as [|t l IH]; cbn [map fold_right]. ring. rewrite IH. cbn [fst snd]. field. lra. Qed.
Lemma ser_sc q rho W : ser (fun n => wps rho (q n)) W -> ser (fun n => wps (rho/s) (sc s (q n))) (/s*W).
Proof. intro H. apply (ser_ext (fun n => /s*wps rho (q n))). intro n. now rewrite wps_sc. now apply ser_scal. Qed.
Lemma val_sc q rho W x : ser (fun n => wps rho (q n)) W -> bv (fun i => s*x i) rho -> val q (fun i => s*x i) = s*val (fun n => sc s (q n)) x.
Proof. intros H Hx. pose proof (bv0 _ _ Hx) as r0. assert (B: bv x (rho/s)). { intro i. specialize (Hx i). cbv beta in Hx. rewrite Rabs_mult,(Rabs_right s) in Hx by lra. apply Rmult_le_reg_l with s; auto. unfold Rdiv. replace (s*(rho*/s)) with rho by (field; lra). exact Hx. }
 assert (r1: 0<=rho/s) by (apply Rmult_le_pos; auto; apply Rlt_le,Rinv_0_lt_compat; auto).
 eapply ser_uni. apply (valS q rho W); auto. eapply ser_ext; [|apply ser_scal; apply (valS (fun n => sc s (q n)) (rho/s) (/s*W) x); auto; now apply ser_sc]. intro n. cbv beta. rewrite <- pl_sc2. apply pl_ext. intro w. now rewrite <- mon_s. Qed.
Lemma der_sc2 q rho W x y m : ser (fun n => wps rho (q n)) W -> bv y m -> (exists d, 0<d /\ bv (fun i => s*x i) (rho-d) /\ 0<=rho-d) -> der q (fun i => s*x i) (fun i => s*y i) = s*der (fun n => sc s (q n)) x y.
Proof. intros H Hy [d [d0 [Hx r0]]]. assert (is0: 0</s) by (apply Rinv_0_lt_compat; auto). assert (B: bv x ((rho-d)/s)). { intro i. specialize (Hx i). cbv beta in Hx. rewrite Rabs_mult,(Rabs_right s) in Hx by lra. apply Rmult_le_reg_l with s; auto. unfold Rdiv. replace (s*((rho-d)*/s)) with (rho-d) by (field; lra). exact Hx. }
 assert (B2: bv (fun i => s*y i) (s*m)). { intro i. cbv beta. rewrite Rabs_mult,(Rabs_right s) by lra. apply Rmult_le_compat_l; auto. lra. }
 eapply ser_uni. apply (derS q rho W (rho-d) d H d0 r0 ltac:(lra) (fun i => s*x i) (fun i => s*y i) (s*m)); auto. eapply ser_ext; [|apply ser_scal; apply (derS (fun n => sc s (q n)) (rho/s) (/s*W) ((rho-d)/s) (d/s) (ser_sc q rho W H) ltac:(apply Rdiv_lt_0_compat; auto) ltac:(apply Rmult_le_pos; lra) ltac:(unfold Rdiv; right; ring) x y m); auto]. intro n. cbv beta. rewrite <- pl_sc2. apply pl_ext. intro w. now rewrite <- dmon_s. Qed.
(* serie dont tous les mots ont au moins 5 lettres : petite comme s^4 *)
Definition ord5 (q:nat->list mot) := forall n t, In t (q n) -> (5<=length (snd t))%nat.
Lemma wps5 rho a l : 0<rho -> 0<=a -> s*a<=rho -> s<=1 -> (forall t, In t l -> (5<=length (snd t))%nat) -> wps a (sc s l)<=s^4*(a/rho)^5*wps rho l.
Proof. intros r0 a0 sa s1 H. unfold wps,sc. induction l as [|t l IH]; cbn [map fold_right]. rewrite Rmult_0_r. lra. rewrite Rmult_plus_distr_l. apply Rplus_le_compat; [|apply IH; intros u Hu; apply H; now right]. cbn [fst snd]. pose proof (H t ltac:(now left)) as Hn. set (n := length (snd t)) in *. rewrite Rabs_mult,(Rabs_right (s^n*/s)) by (apply Rle_ge,Rmult_le_pos; [apply pow_le; lra|apply Rlt_le,Rinv_0_lt_compat; auto]).
 replace (s^4*(a/rho)^5*(Rabs (fst t)*rho^n)) with (Rabs (fst t)*(s^4*(a/rho)^5*rho^n)) by ring. rewrite Rmult_assoc. apply Rmult_le_compat_l. apply Rabs_pos. replace n with (5+(n-5))%nat by lia. set (k := (n-5)%nat). rewrite !pow_add. replace (s^5*s^k*/s*(a^5*a^k)) with (s^4*a^5*(s^k*a^k)) by (cbn [pow]; field; lra). replace (s^4*(a/rho)^5*(rho^5*rho^k)) with (s^4*a^5*rho^k) by (cbn [pow]; field; lra). rewrite <- Rpow_mult_distr. apply Rmult_le_compat_l. apply Rmult_le_pos; apply pow_le; lra. apply pow_incr. split; auto. apply Rmult_le_pos; lra. Qed.
Lemma ser5 q rho a V : 0<rho -> 0<=a -> s*a<=rho -> s<=1 -> ord5 q -> ser (fun n => wps rho (q n)) V -> exists V', ser (fun n => wps a (sc s (q n))) V' /\ V'<=s^4*(a/rho)^5*V.
Proof. intros r0 a0 sa s1 H5 HV. destruct (ser_ex (fun n => wps a (sc s (q n))) (fun n => s^4*(a/rho)^5*wps rho (q n)) (s^4*(a/rho)^5*V)) as [V' [H1 H2]]. intro n. rewrite Rabs_right by (apply Rle_ge,wps0; auto). apply wps5; auto. apply H5. now apply ser_scal. exists V'. split; auto. pose proof (Rle_abs V'). lra. Qed.
End E.
