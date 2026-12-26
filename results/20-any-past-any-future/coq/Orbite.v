(* Symetries du mouvement : decalage du temps avec echange haut-bas, et retour en arriere. Ce que l'on sait d'une absence. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Outils Topo1 Phy Loin Orb Depart Passage Fen Chemin Chemin2 Chemin3. Open Scope R_scope.
Lemma der_sh (g:R->R) a c t l : is_derive g (a*t+c) l -> is_derive (fun t => g (a*t+c)) t (a*l).
Proof. intro D. evar_last. apply (is_derive_comp g (fun t => a*t+c) t l a D). auto_derive; auto. ring. unfold scal; simpl; unfold mult; simpl. ring. Qed.
Definition tr (x:vec) tau (E:R) : vec := fun i => match i with 2%nat|3%nat => -mv x (1*E+tau) i | 6%nat|7%nat => mv x (1*E+tau) i-mv x tau i | _ => mv x (1*E+tau) i end.
Lemma tr_d x tau A B : Inv x -> derl (tr x tau) A B.
Proof. intros I t _. pose proof (fun i Hi => der_sh _ 1 tau t _ (mv_d x (1*t+tau) i I Hi)) as D. apply c8; cbn [tr].
 - evar_last. exact (D 0%nat ltac:(lia)). cbn [df tr]. ring. - evar_last. exact (D 1%nat ltac:(lia)). cbn [df tr]. ring.
 - evar_last. exact (is_derive_opp _ _ _ (D 2%nat ltac:(lia))). unfold opp; simpl. ring. - evar_last. exact (is_derive_opp _ _ _ (D 3%nat ltac:(lia))). unfold opp; simpl. ring.
 - evar_last. exact (D 4%nat ltac:(lia)). cbn [df tr]. ring. - evar_last. exact (D 5%nat ltac:(lia)). cbn [df tr]. ring.
 - evar_last. exact (is_derive_minus _ _ _ _ _ (D 6%nat ltac:(lia)) (is_derive_const (V:=R_NormedModule) (mv x tau 6%nat) t)). unfold minus,plus,opp,zero; simpl. ring.
 - evar_last. exact (is_derive_minus _ _ _ _ _ (D 7%nat ltac:(lia)) (is_derive_const (V:=R_NormedModule) (mv x tau 7%nat) t)). unfold minus,plus,opp,zero; simpl. ring. Qed.
Lemma Dep_of x : Inv x -> x 2%nat = 142 -> x 3%nat<0 -> Box (x 0%nat) (x 1%nat) -> forall i, (i<8)%nat -> Dep (x 0%nat) (x 1%nat) i = match i with 2%nat|3%nat => -x i | 6%nat|7%nat => 0 | _ => x i end.
Proof. intros I Z W B. pose proof (k_sq x I) as K. rewrite Z in K. destruct I as [E [r0 [k0 [_ J]]]]. assert (U: x 4%nat = /x 0%nat) by (apply Rmult_eq_reg_l with (x 0%nat); [rewrite Rinv_r by lra; exact E|lra]).
 apply c8; cbn [Dep]; auto. rewrite Z. ring. assert (Q: 6*Hw (x 0%nat) (x 1%nat) = (-x 3%nat)^2). { unfold Hw. rewrite <- K,<- U. lra. } rewrite Q. replace ((-x 3%nat)^2) with (Rsqr (-x 3%nat)) by (unfold Rsqr; ring). rewrite sqrt_Rsqr; lra. Qed.
Theorem recul r p tau : Box r p -> cz (Dep r p) tau = 142 -> cw (Dep r p) tau<0 -> Box (cr (Dep r p) tau) (cp_ (Dep r p) tau) -> forall E i, (i<8)%nat -> mv (Dep (cr (Dep r p) tau) (cp_ (Dep r p) tau)) E i = tr (Dep r p) tau E i.
Proof. intros B Z W B' E i Hi. set (x := Dep r p) in *. pose proof (Inv_Dep _ _ B) as I. fold x in I. set (A := Rabs E+1). assert (HA: -A<E<A) by (unfold A; pose proof (Rle_abs E); pose proof (Rle_abs (-E)); rewrite Rabs_Ropp in *; lra).
 apply (mv_u _ (tr x tau) (-A) A (Inv_Dep _ _ B')); auto. apply svp_2. now apply tr_d. lra. intros j Hj. unfold cr,cp_. rewrite (Dep_of (mv x tau) (mv_I x tau I) Z W B' j Hj). unfold tr. replace (1*0+tau) with tau by ring. revert j Hj. apply c8; ring. Qed.
Definition bar (x:vec) : vec := fun i => match i with 1%nat|2%nat|6%nat|7%nat => -x i | _ => x i end.
Lemma bar_I x : Inv x -> Inv (bar x). Proof. unfold Inv,bar. intros [H1 [H2 [H3 [H4 H5]]]]. repeat split; auto. rewrite <- H4. ring. rewrite <- H5. field. Qed.
Theorem bar_mv x E i : Inv x -> (i<8)%nat -> mv (bar x) E i = bar (mv x (-E)) i.
Proof. intros I Hi. set (A := Rabs E+1). assert (HA: -A<E<A) by (unfold A; pose proof (Rle_abs E); pose proof (Rle_abs (-E)); rewrite Rabs_Ropp in *; lra). replace (-E) with (-1*E+0) by ring.
 apply (mv_u _ (fun E => bar (mv x (-1*E+0))) (-A) A (bar_I x I)); auto; try lra. 2: { intros j Hj. replace (-1*0+0) with 0 by ring. pose proof (mv_0 x I) as M. revert j Hj. apply c8; cbn [bar]; now rewrite M by lia. }
 apply svp_2. intros t _. pose proof (fun i Hi => der_sh _ (-1) 0 t _ (mv_d x (-1*t+0) i I Hi)) as D. apply c8; cbn [bar].
 - evar_last. exact (D 0%nat ltac:(lia)). cbn [df bar]. ring. - evar_last. exact (is_derive_opp _ _ _ (D 1%nat ltac:(lia))). unfold opp; simpl. ring.
 - evar_last. exact (is_derive_opp _ _ _ (D 2%nat ltac:(lia))). unfold opp; simpl. ring. - evar_last. exact (D 3%nat ltac:(lia)). cbn [df bar]. ring.
 - evar_last. exact (D 4%nat ltac:(lia)). cbn [df bar]. ring. - evar_last. exact (D 5%nat ltac:(lia)). cbn [df bar]. ring.
 - evar_last. exact (is_derive_opp _ _ _ (D 6%nat ltac:(lia))). unfold opp; simpl. ring. - evar_last. exact (is_derive_opp _ _ _ (D 7%nat ltac:(lia))). unfold opp; simpl. ring. Qed.
