(* Une serie entiere : suite de listes de termes (coefficient, mot). Valeur val, differentielle der, et leurs bornes dans une algebre. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Deriv Subst. Import ListNotations. Open Scope R_scope.
Definition pl (g:list nat->R) (l:list mot) : R := fold_right (fun t a => fst t*g (snd t)+a) 0 l.
Definition wps (rho:R) (l:list mot) : R := fold_right (fun t a => Rabs (fst t)*rho^length (snd t)+a) 0 l.
Definition val (s:nat->list mot) (x:vec) : R := Series (fun n => pl (fun w => mon w x) (s n)).
Definition der (s:nat->list mot) (x y:vec) : R := Series (fun n => pl (fun w => dmon w x y) (s n)).
Lemma pl_ext g h l : (forall w, g w = h w) -> pl g l = pl h l. Proof. intro E. unfold pl. induction l as [|t l IH]; cbn [fold_right]. auto. now rewrite IH,E. Qed.
Lemma pl_ad g h l : pl (fun w => g w+h w) l = pl g l+pl h l. Proof. unfold pl. induction l as [|t l IH]; cbn [fold_right]. ring. rewrite IH. ring. Qed.
Lemma pl_su g h l : pl (fun w => g w-h w) l = pl g l-pl h l. Proof. unfold pl. induction l as [|t l IH]; cbn [fold_right]. ring. rewrite IH. ring. Qed.
Lemma pl_sc c g l : pl (fun w => c*g w) l = c*pl g l. Proof. unfold pl. induction l as [|t l IH]; cbn [fold_right]. ring. rewrite IH. ring. Qed.
Lemma wps0 rho l : 0<=rho -> 0<=wps rho l. Proof. intro r0. unfold wps. induction l as [|t l IH]; cbn [fold_right]. lra. apply Rplus_le_le_0_compat; auto. apply Rmult_le_pos. apply Rabs_pos. now apply pow_le. Qed.
Lemma pl_der (g:R->list nat->R) (h:R->list nat->R) l t : (forall w t, is_derive (fun t => g t w) t (h t w)) -> is_derive (fun t => pl (g t) l) t (pl (h t) l).
Proof. intro D. unfold pl. induction l as [|u l IH]; cbn [fold_right]. apply (is_derive_const (V:=R_NormedModule)). apply (is_derive_plus (V:=R_NormedModule) (fun t => fst u*g t (snd u)) (fun t => fold_right (fun t0 a => fst t0*g t (snd t0)+a) 0 l)); auto. apply (is_derive_scal (fun t => g t (snd u))). apply D. Qed.
Section B.
Context {P:Type} {b:(P->R)->R->Prop}. Hypothesis A : calg b.
Variables (s:nat->list mot)(rho W:R). Hypotheses (r0:0<=rho)(HW:ser (fun n => wps rho (s n)) W).
Lemma pl_b (f:list nat->P->R) K l : (forall w, b (f w) (K*rho^length w)) -> b (fun p => pl (fun w => f w p) l) (K*wps rho l).
Proof. intro H. unfold pl,wps. induction l as [|t l IH]; cbn [fold_right]. rewrite Rmult_0_r. apply (b_0 A). rewrite Rmult_plus_distr_l. replace (K*(Rabs (fst t)*rho^length (snd t))) with (Rabs (fst t)*(K*rho^length (snd t))) by ring. apply (ca_add _ A (fun p => fst t*f (snd t) p) (fun p => fold_right (fun t a => fst t*f (snd t) p+a) 0 l)); auto. now apply (b_scal A). Qed.
Lemma som_mot (f:list nat->P->R) K : (forall w, b (f w) (K*rho^length w)) -> (forall p, ser (fun n => pl (fun w => f w p) (s n)) (Series (fun n => pl (fun w => f w p) (s n)))) /\ b (fun p => Series (fun n => pl (fun w => f w p) (s n))) (K*W).
Proof. intro H. pose proof (ser_scal K _ _ HW) as HK. assert (Q: forall p, ser (fun n => pl (fun w => f w p) (s n)) (Series (fun n => pl (fun w => f w p) (s n)))). { intro p. destruct (ser_ex (fun n => pl (fun w => f w p) (s n)) _ _ (fun n => ca_abs _ A _ _ p (pl_b f K (s n) H)) HK) as [v [Hv _]]. unfold ser in *. now rewrite (is_series_unique _ _ Hv). }
 split; auto. apply (ca_ser _ A (fun n p => pl (fun w => f w p) (s n)) (fun n => K*wps rho (s n))); auto. intro n. now apply pl_b. Qed.
Notation at_ X p := (fun i => X i p).
Lemma Vser X a : (forall i, b (X i) a) -> 0<=a<=rho -> (forall p, ser (fun n => pl (fun w => mon w (at_ X p)) (s n)) (val s (at_ X p))) /\ b (fun p => val s (at_ X p)) W.
Proof. intros H Ha. rewrite <- (Rmult_1_l W). apply (som_mot (fun w p => mon w (at_ X p)) 1). intro w. rewrite Rmult_1_l. apply (b_le A _ (a^length w)). apply pow_incr. lra. now apply (mb A). Qed.
Lemma Dser X Y a m d : (forall i, b (X i) a) -> (forall i, b (Y i) m) -> 0<d -> 0<=a -> a+d<=rho -> (forall p, ser (fun n => pl (fun w => dmon w (at_ X p) (at_ Y p)) (s n)) (der s (at_ X p) (at_ Y p))) /\ b (fun p => der s (at_ X p) (at_ Y p)) (/d*m*W).
Proof. intros H K d0 a0 ar. apply (som_mot (fun w p => dmon w (at_ X p) (at_ Y p)) (/d*m)). intro w. replace (/d*m*rho^length w) with (/d*rho^length w*m) by ring. now apply (db A X Y a m d rho). Qed.
Theorem val_b X a : (forall i, b (X i) a) -> 0<=a<=rho -> b (fun p => val s (at_ X p)) W. Proof. intros H K. now apply (Vser X a). Qed.
Theorem der_b X Y a m d : (forall i, b (X i) a) -> (forall i, b (Y i) m) -> 0<d -> 0<=a -> a+d<=rho -> b (fun p => der s (at_ X p) (at_ Y p)) (/d*m*W). Proof. intros. now apply (Dser X Y a m d). Qed.
Theorem rem_b X Y a m d : (forall i, b (X i) a) -> (forall i, b (Y i) m) -> 0<d -> 0<=a -> a+m+d<=rho -> b (fun p => val s (fun i => X i p+Y i p)-val s (at_ X p)-der s (at_ X p) (at_ Y p)) (/d*/d*(m*m)*W).
Proof. intros H K d0 a0 ar. pose proof (m0 A Y m K) as m1. assert (HXY: forall i, b (fun p => X i p+Y i p) (a+m)) by (intro i; now apply (ca_add _ A)). destruct (Vser (fun i p => X i p+Y i p) (a+m) HXY ltac:(lra)) as [S1 _]. destruct (Vser X a H ltac:(lra)) as [S2 _]. destruct (Dser X Y a m d H K d0 a0 ltac:(lra)) as [S3 _].
 destruct (som_mot (fun w p => rmon w (at_ X p) (at_ Y p)) (/d*/d*(m*m))) as [S4 B4]. intro w. replace (/d*/d*(m*m)*rho^length w) with (/d*/d*rho^length w*(m*m)) by ring. now apply (rb A X Y a m d rho).
 eapply (b_eq A); [|exact B4]. intro p. cbv beta. eapply ser_uni. apply S4. eapply ser_ext; [|apply ser_moins; [apply ser_moins; [apply S1|apply S2]|apply S3]]. intro n. cbv beta. rewrite <- !pl_su. apply pl_ext. intro w. change (fun i => X i p+Y i p) with (vad (at_ X p) (at_ Y p)). rewrite rmon_ok. ring. Qed.
Theorem var_b X Y Z a m m' d : (forall i, b (X i) a) -> (forall i, b (Y i) m) -> (forall i, b (Z i) m') -> 0<d -> 0<=a -> a+m'+d<=rho -> b (fun p => der s (fun i => X i p+Z i p) (at_ Y p)-der s (at_ X p) (at_ Y p)) (2*(/d*/d)*(m'*m)*W).
Proof. intros H K J d0 a0 ar. pose proof (m0 A Z m' J) as m1. assert (HXZ: forall i, b (fun p => X i p+Z i p) (a+m')) by (intro i; now apply (ca_add _ A)). destruct (Dser (fun i p => X i p+Z i p) Y (a+m') m d HXZ K d0 ltac:(lra) ltac:(lra)) as [S1 _]. destruct (Dser X Y a m d H K d0 a0 ltac:(lra)) as [S2 _].
 destruct (som_mot (fun w p => emon w (at_ X p) (at_ Z p) (at_ Y p)) (2*(/d*/d)*(m'*m))) as [S4 B4]. intro w. replace (2*(/d*/d)*(m'*m)*rho^length w) with (2*(/d*/d)*rho^length w*(m'*m)) by ring. now apply (eb A X Y Z a m m' d rho).
 eapply (b_eq A); [|exact B4]. intro p. cbv beta. eapply ser_uni. apply S4. eapply ser_ext; [|apply ser_moins; [apply S1|apply S2]]. intro n. cbv beta. rewrite <- !pl_su. apply pl_ext. intro w. change (fun i => X i p+Z i p) with (vad (at_ X p) (at_ Z p)). rewrite emon_ok. ring. Qed.
End B.
(* linearite, extensionalite, derivation composee, pour des vecteurs de nombres *)
Section Pt.
Variables (s:nat->list mot)(rho W a d:R). Hypotheses (HW:ser (fun n => wps rho (s n)) W)(d0:0<d)(a0:0<=a)(ar:a+d<=rho).
Definition bv (x:vec) (m:R) := forall i, Rabs (x i)<=m.
Lemma bv0 x m : bv x m -> 0<=m. Proof. intro H. eapply Rle_trans; [|apply (H 0%nat)]. apply Rabs_pos. Qed.
Lemma bvs x m : bv x m -> forall i, bsup (fun _:unit => x i) m. Proof. intros H i. split. now apply (bv0 x). intros _. apply H. Qed.
Lemma derS x y m : bv x a -> bv y m -> ser (fun n => pl (fun w => dmon w x y) (s n)) (der s x y) /\ Rabs (der s x y)<=/d*m*W.
Proof. intros H K. destruct (Dser (bsup_ok unit) s rho W HW (fun i _ => x i) (fun i _ => y i) a m d) as [S1 B1]; auto using bvs. split. apply (S1 tt). apply (ca_abs _ (bsup_ok unit) _ _ tt B1). Qed.
Lemma der_ad x y y' m : bv x a -> bv y m -> bv y' m -> der s x (vad y y') = der s x y+der s x y'.
Proof. intros H K K'. assert (Kad: bv (vad y y') (m+m)). { intro i. unfold vad. eapply Rle_trans. apply Rabs_triang. specialize (K i). specialize (K' i). lra. } eapply ser_uni. apply (derS x (vad y y') (m+m)); auto. eapply ser_ext; [|apply ser_plus; [apply (derS x y m); auto|apply (derS x y' m); auto]]. intro n. cbv beta. rewrite <- pl_ad. apply pl_ext. intro w. now rewrite dmon_ad. Qed.
Lemma der_sc x c y m : bv x a -> bv y m -> der s x (fun i => c*y i) = c*der s x y.
Proof. intros H K. assert (Kc: bv (fun i => c*y i) (Rabs c*m)). { intro i. rewrite Rabs_mult. apply Rmult_le_compat_l; auto. apply Rabs_pos. } eapply ser_uni. apply (derS x _ (Rabs c*m)); auto. eapply ser_ext; [|apply ser_scal; apply (derS x y m); auto]. intro n. cbv beta. rewrite <- pl_sc. apply pl_ext. intro w. now rewrite dmon_sc. Qed.
Lemma mon_der (X X':R->vec) w t : (forall i t, is_derive (fun t => X t i) t (X' t i)) -> is_derive (fun t => mon w (X t)) t (dmon w (X t) (X' t)).
Proof. intro D. induction w as [|i w IH]; cbn [mon dmon]. apply (is_derive_const (V:=R_NormedModule)). apply (is_derive_mult (fun t => X t i) (fun t => mon w (X t))); auto. intros; apply Rmult_comm. Qed.
Theorem chaine (X X':R->vec) m t : (forall i t, is_derive (fun t => X t i) t (X' t i)) -> (forall t, bv (X t) a) -> (forall t, bv (X' t) m) -> is_derive (fun t => val s (X t)) t (der s (X t) (X' t)).
Proof. intros D HX HX'. assert (K: forall t w, Rabs (dmon w (X t) (X' t))<=/d*m*rho^length w). { intros u w. replace (/d*m*rho^length w) with (/d*rho^length w*m) by ring. apply (ca_abs _ (bsup_ok unit) (fun _ => dmon w (X u) (X' u)) _ tt). apply (db (bsup_ok unit) (fun i _ => X u i) (fun i _ => X' u i) a m d rho); auto using bvs. }
 apply (ser_der (fun n t => pl (fun w => mon w (X t)) (s n)) (fun n t => pl (fun w => dmon w (X t) (X' t)) (s n)) (fun n => /d*m*wps rho (s n)) (/d*m*W)).
 - intros n u. apply (pl_der (fun t w => mon w (X t)) (fun t w => dmon w (X t) (X' t))). intros w v. now apply mon_der.
 - intros n u. apply (ca_abs _ (bsup_ok unit) (fun _ => pl (fun w => dmon w (X u) (X' u)) (s n)) _ tt). apply (pl_b (bsup_ok unit) rho (fun w _ => dmon w (X u) (X' u))). intro w. split. apply Rle_trans with (Rabs (dmon w (X u) (X' u))). apply Rabs_pos. apply K. intros _. apply K.
 - now apply ser_scal.
 - intro u. apply (Vser (bsup_ok unit) s rho W HW (fun i _ => X u i) a). auto using bvs. lra. exact tt.
 - now apply (derS (X t) (X' t) m). Qed.
End Pt.
