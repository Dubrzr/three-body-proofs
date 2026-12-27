(* Le mouvement special : la paire part de l'infini sur un cercle exact. On l'obtient comme limite de departs circulaires de plus en plus lointains. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Speciale. Open Scope R_scope.
Lemma lipC (g dg:R->R) C a b : a<=b -> (forall t, a<=t<=b -> is_derive g t (dg t)) -> (forall t, a<=t<=b -> Rabs (dg t)<=C) -> Rabs (g b-g a)<=C*(b-a).
Proof. intros ab D B. destruct (Req_dec a b) as [->|n]. { replace (g b-g b) with 0 by ring. rewrite Rabs_R0. lra. } destruct (MVT_cor2 g dg a b ltac:(lra)) as [c [E Hc]]. { intros c Hc. apply is_derive_Reals. now apply D. }
 rewrite E,Rabs_mult,(Rabs_right (b-a)) by lra. apply Rmult_le_compat_r. lra. apply B. lra. Qed.
Lemma limC (u E:nat->R) N0 : (forall h, 0<h -> exists N, forall n, (N<=n)%nat -> E n<h) -> (forall n n', (N0<=n<=n')%nat -> Rabs (u n-u n')<=E n) -> forall n, (N0<=n)%nat -> Rabs (real (Lim_seq u)-u n)<=E n.
Proof. intros HE H. assert (X: ex_finite_lim_seq u).
 { apply ex_lim_seq_cauchy_corr. intros h. destruct (HE h (cond_pos h)) as [N HN]. exists (N+N0)%nat. intros n n' Hn Hn'. destruct (Nat.le_ge_cases n n'). eapply Rle_lt_trans; [apply H; lia|]. apply HN. lia. rewrite Rabs_minus_sym. eapply Rle_lt_trans; [apply H; lia|]. apply HN. lia. }
 apply Lim_seq_correct' in X. intros n Hn. apply Rnot_lt_le. intro G. set (h := Rabs (real (Lim_seq u)-u n)-E n) in *. assert (h0: 0<h) by (unfold h; lra). apply is_lim_seq_spec in X. destruct (X (mkposreal h h0)) as [N HN]. specialize (HN (N+n)%nat ltac:(lia)). simpl in HN. specialize (H n (N+n)%nat ltac:(lia)).
 pose proof (Rabs_triang (real (Lim_seq u)-u (N+n)%nat) (u (N+n)%nat-u n)) as T. replace (real (Lim_seq u)-u (N+n)%nat+(u (N+n)%nat-u n)) with (real (Lim_seq u)-u n) in T by ring. rewrite (Rabs_minus_sym (real (Lim_seq u)) (u (N+n)%nat)) in T. rewrite (Rabs_minus_sym (u (N+n)%nat) (u n)) in T. unfold h in HN. lra. Qed.
Section E.
Variable e : R. Hypothesis He : 0<e<1/2.
Notation Inv := (Inv e). Notation Inc := (Inc e). Notation sg := (sg e).
Definition Kr r z := /sqrt (r^2+z^2).
Definition En z p v m := e+4*m*Kr (/(1+v)) z-(v^2+p^2)/2.
Definition St z p v m : vec := fun i => match i with 0%nat => /(1+v) | 1%nat => p | 2%nat => z | 3%nat => sqrt (2*(2+m)/m*En z p v m) | 4%nat => 1+v | 5%nat => Kr (/(1+v)) z | 6%nat => m | _ => 0 end.
Lemma Kr_ r z : 0<r -> 0<Kr r z /\ Kr r z^2*(r^2+z^2) = 1.
Proof. intro H. assert (P: 0<r^2+z^2) by (pose proof (pow2_ge_0 z); nra). pose proof (sqrt_lt_R0 _ P) as S0. pose proof (sqrt_sqrt _ (Rlt_le _ _ P)) as S2. unfold Kr. split. now apply Rinv_0_lt_compat. rewrite <- S2 at 2. field. lra. Qed.
Lemma cm_ m : 0<m<=2 -> 4<=2*(2+m)/m. Proof. intro H. apply Rmult_le_reg_r with m. lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. lra. Qed.
Lemma St_inv z p v m : -1<v -> 0<m<=2 -> 0<=En z p v m -> Inv (St z p v m).
Proof. intros V M W. assert (R0: 0</(1+v)) by (apply Rinv_0_lt_compat; lra). destruct (Kr_ (/(1+v)) z R0) as [K0 K1]. pose proof (cm_ m M) as C. split; [|split; [|split; [|split; [|split]]]]; cbn [St]; auto.
 - field. lra. - unfold nrj; cbn [St]. assert (E: sqrt (2*(2+m)/m*En z p v m)^2 = 2*(2+m)/m*En z p v m). { simpl. rewrite Rmult_1_r. apply sqrt_sqrt. apply Rmult_le_pos; lra. } rewrite E. unfold En. field. lra. Qed.
Lemma c7 (Q:nat->Prop) : Q 0%nat -> Q 1%nat -> Q 2%nat -> Q 3%nat -> Q 4%nat -> Q 5%nat -> Q 6%nat -> forall i, (i<7)%nat -> Q i.
Proof. intros. do 7 (destruct i as [|i]; [assumption|]). lia. Qed.
Lemma sqrt_u a b : 0<=a -> 0<=b -> a^2 = b^2 -> a = b. Proof. intros H K E. apply Rsqr_inj; auto. unfold Rsqr. lra. Qed.
Lemma St_eq x : Inv x -> 0<=x 3%nat -> 0<=En (x 2%nat) (x 1%nat) (x 4%nat-1) (x 6%nat) /\ forall i, (i<7)%nat -> St (x 2%nat) (x 1%nat) (x 4%nat-1) (x 6%nat) i = x i.
Proof. intros [Ur [r0 [k0 [K1 [M N]]]]] W. assert (U0: 0<x 4%nat) by nra. assert (Er: /(1+(x 4%nat-1)) = x 0%nat). { apply Rmult_eq_reg_r with (x 4%nat); [|lra]. rewrite Ur. field. lra. }
 destruct (Kr_ (x 0%nat) (x 2%nat) r0) as [Q0 Q1]. assert (Ek: Kr (x 0%nat) (x 2%nat) = x 5%nat). { apply sqrt_u; try lra. apply Rmult_eq_reg_r with (x 0%nat^2+x 2%nat^2). lra. pose proof (pow2_ge_0 (x 2%nat)). nra. }
 assert (Ee: 2*(2+x 6%nat)/x 6%nat*En (x 2%nat) (x 1%nat) (x 4%nat-1) (x 6%nat) = x 3%nat^2). { unfold En. rewrite Er,Ek. unfold nrj in N. apply Rmult_eq_reg_l with (x 6%nat/2); [|lra]. field_simplify; [|lra]. field_simplify in N. lra. }
 pose proof (cm_ _ M) as C. pose proof (pow2_ge_0 (x 3%nat)) as w2. split. { apply Rnot_lt_le. intro G. assert (2*(2+x 6%nat)/x 6%nat*En (x 2%nat) (x 1%nat) (x 4%nat-1) (x 6%nat)<0) by nra. lra. }
 apply c7; cbn [St]; auto; try lra. rewrite Ee. replace (x 3%nat^2) with (Rsqr (x 3%nat)) by (unfold Rsqr; ring). now apply sqrt_Rsqr. now rewrite Er. Qed.
(* l'angle n'agit pas sur le reste *)
Lemma mv_th x y : Inv x -> Inv y -> (forall i, (i<7)%nat -> x i = y i) -> forall t i, (i<7)%nat -> mv x t i = mv y t i.
Proof. intros Jx Jy E t i Hi. set (f := fun t => (fun i => if Nat.eqb i 7 then mv y t 7%nat+(x 7%nat-y 7%nat) else mv y t i) : vec). set (T := Rabs t+1). assert (Ht: -T<t<T) by (unfold T; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra).
 assert (F: forall t i, (i<7)%nat -> f t i = mv y t i). { intros s j Hj. unfold f. replace (Nat.eqb j 7) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
 rewrite <- (F t i Hi). apply (mv_u e He x f (-T) T Jx); try lra; try lia.
 - apply svp_2. intros s Hs j Hj. assert (Q: df (f s) j = df (mv y s) j). { assert (G: forall j, (j<7)%nat -> f s j = mv y s j) by (intros; now apply F). do 8 (destruct j as [|j]; [cbn [df]; now rewrite ?G by lia|]). lia. } rewrite Q.
   destruct (Nat.eq_dec j 7) as [->|n]. unfold f. cbn [Nat.eqb]. evar_last. apply (is_derive_plus (V:=R_NormedModule) (fun t => mv y t 7%nat) (fun _ => x 7%nat-y 7%nat)). apply (mv_d e He y s 7 Jy). lia. apply (is_derive_const (V:=R_NormedModule)). unfold plus,zero; simpl. ring.
   apply (is_derive_ext (fun t => mv y t j)). intro a. symmetry. apply F. lia. now apply (mv_d e He).
 - intros j Hj. destruct (Nat.eq_dec j 7) as [->|n]. unfold f. cbn [Nat.eqb]. rewrite (mv_0 e He y Jy) by lia. ring. rewrite F by lia. rewrite (mv_0 e He y Jy) by lia. symmetry. apply E. lia. Qed.
Lemma mv_mv x s t i : Inv x -> (i<8)%nat -> mv (mv x s) t i = mv x (s+t) i.
Proof. intros J Hi. set (T := Rabs t+1). assert (Ht: -T<t<T) by (unfold T; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra). apply (mv_u e He (mv x s) (fun t => mv x (s+t)) (-T) T); try lra; auto.
 - now apply (mv_I e He). - apply svp_2. intros a Ha j Hj. evar_last. apply (is_derive_comp (fun t => mv x t j) (fun t => s+t) a (df (mv x (s+a)) j) 1). now apply (mv_d e He). auto_derive; auto. unfold scal; simpl; unfold mult; simpl. ring. - intros j Hj. now rewrite Rplus_0_r. Qed.
(* bornes a la hauteur z *)
Lemma F_z x a : Inc x -> 0<a -> x 2%nat<=-a -> 0<Fh x<=8/a^3.
Proof. intros Ix a0 Hz. pose proof (Inc_b e x Ix) as [_ [_ [_ [_ [F0 F1]]]]]. pose proof (kz e He x (proj1 Ix)) as K. rewrite Rabs_left in K by lra. destruct Ix as [[_ [_ [k0 [_ [M _]]]]] _]. assert (Ka: x 5%nat<=/a). { apply Rmult_le_reg_r with a; auto. rewrite Rinv_l by lra. nra. }
 split; auto. eapply Rle_trans; [exact F1|]. assert (P: x 5%nat^3<=(/a)^3) by (apply pow_incr; lra). assert (P0: 0<=x 5%nat^3) by (apply pow_le; lra). replace (8/a^3) with (8*(/a)^3) by (field; lra). nra. Qed.
Lemma pv_z x a : Inc x -> 0<a -> x 2%nat<=-a -> x 1%nat^2+(x 4%nat-1)^2<=(18/a^3)^2 /\ Rabs (x 1%nat)<=8/a^3 /\ 0<=x 4%nat-1<=16/a^3.
Proof. intros Ix a0 Hz. pose proof (F_z x a Ix a0 Hz) as F. pose proof (Inc_b e x Ix) as [V [P _]]. assert (A: 0</a^3) by (apply Rinv_0_lt_compat,pow_lt; auto). unfold Rdiv in *. split; [|split; lra].
 assert (P2: x 1%nat^2<=(8*/a^3)^2). { rewrite <- (pow2_abs (x 1%nat)). apply pow_incr. split. apply Rabs_pos. lra. } assert (V2: (x 4%nat-1)^2<=(16*/a^3)^2) by (apply pow_incr; lra). pose proof (pow2_ge_0 (/a^3)). nra. Qed.
End E.
