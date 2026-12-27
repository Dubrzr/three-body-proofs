(* Le mouvement special : existence, comportement dans tout le passe, dependance continue en la masse. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Speciale Limite23 Famille Contin. Open Scope R_scope.
Section E.
Variable e : R. Hypothesis He : 0<e<1/2.
Notation Inv := (Inv e). Notation Inc := (Inc e). Notation sg := (sg e).
Definition pl m := real (Lim_seq (fun n => pc e (INR n) m)).
Definition vl m := real (Lim_seq (fun n => vc e (INR n) m)).
Definition Er n := (1+5/sg)*dl e (INR n).
Lemma I8 n : (8<=n)%nat -> 8<=INR n. Proof. intro H. replace 8 with (INR 8) by (simpl; lra). now apply le_INR. Qed.
Lemma sq0 : 0<1+5/sg. Proof. pose proof (sg0 e He). assert (0<5/sg) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]). lra. Qed.
Lemma dl_dec a b : 0<a<=b -> dl e b<=dl e a.
Proof. intro H. unfold dl. apply Rmult_le_compat_l. apply Rlt_le,exp_pos. unfold Rdiv. apply Rmult_le_compat_l. lra. apply Rinv_le_contravar. apply pow_lt; lra. apply pow_incr; lra. Qed.
Lemma dl_lim h : 0<h -> exists N, (8<=N)%nat /\ forall n, (N<=n)%nat -> dl e (INR n)<h.
Proof. intro h0. set (C := exp (50/e)*18). assert (C0: 0<C) by (unfold C; pose proof (exp_pos (50/e)); lra). destruct (archimed (C/h)) as [A _]. assert (Q: 0<C/h) by (apply Rmult_lt_0_compat; [auto|now apply Rinv_0_lt_compat]). set (N := Z.to_nat (up (C/h))). assert (HN: C/h<INR N). { unfold N. rewrite INR_IZR_INZ,Z2Nat.id. lra. apply le_IZR. lra. }
 exists (N+8)%nat. split. lia. intros n Hn. pose proof (I8 n ltac:(lia)) as I9. assert (In: INR N<=INR n) by (apply le_INR; lia).
 apply Rle_lt_trans with (C/INR n). { unfold dl,C,Rdiv. rewrite Rmult_assoc. apply Rmult_le_compat_l. apply Rlt_le,exp_pos. apply Rmult_le_compat_l. lra. apply Rinv_le_contravar. lra. simpl. nra. }
 apply Rmult_lt_reg_r with (INR n). lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. apply Rmult_lt_reg_r with (/h). now apply Rinv_0_lt_compat. replace (h*INR n*/h) with (INR n) by (field; lra). unfold Rdiv in HN. lra. Qed.
Lemma Er_lim h : 0<h -> exists N, (8<=N)%nat /\ forall n, (N<=n)%nat -> Er n<h.
Proof. intro h0. pose proof sq0 as S. destruct (dl_lim (h/(1+5/sg))) as [N [N8 HN]]. apply Rmult_lt_0_compat; auto. now apply Rinv_0_lt_compat. exists N. split; auto. intros n Hn. specialize (HN n Hn). unfold Er. apply Rmult_lt_compat_l with (r := 1+5/sg) in HN; auto. replace ((1+5/sg)*(h/(1+5/sg))) with h in HN by (field; split; pose proof (sg0 e He); lra). exact HN. Qed.
Theorem limites : exists N0, (8<=N0)%nat /\ forall m, 0<m<=2 -> forall n, (N0<=n)%nat -> Rabs (pl m-pc e (INR n) m)<=Er n /\ Rabs (vl m-vc e (INR n) m)<=Er n.
Proof. destruct (dl_lim 6 ltac:(lra)) as [N0 [N8 HN]]. exists N0. split; auto. intros m Hm n Hn. assert (C: forall n n', (N0<=n<=n')%nat -> Rabs (pc e (INR n) m-pc e (INR n') m)<=Er n /\ Rabs (vc e (INR n) m-vc e (INR n') m)<=Er n).
 { intros k k' Hk. apply (cauchy e He); auto. apply I8. lia. apply le_INR. lia. apply HN. lia. }
 assert (Q: forall h, 0<h -> exists N, forall n, (N<=n)%nat -> Er n<h) by (intros h h0; destruct (Er_lim h h0) as [N [_ H]]; now exists N).
 split. apply (limC (fun n => pc e (INR n) m) Er N0 Q); auto. intros; now apply C. apply (limC (fun n => vc e (INR n) m) Er N0 Q); auto. intros; now apply C. Qed.
Lemma lim_eps u (l:R) D : is_lim_seq u l -> 0<D -> exists N, forall n, (N<=n)%nat -> Rabs (u n-l)<D.
Proof. intros H D0. apply is_lim_seq_spec in H. destruct (H (mkposreal D D0)) as [N HN]. exists N. exact HN. Qed.
Definition Y m := St e (-8) (pl m) (vl m) m.
Definition Dn m n := D0 e (INR n) m.
Definition Xn m n := mv (Dn m n) (Tcx (Dn m n)).
Lemma Dn_inc m n : 0<m<=2 -> (8<=n)%nat -> Inc (Dn m n) /\ Dn m n 2%nat<=-8. Proof. intros M H. pose proof (I8 n H). split. apply (D0_inc e He); lra. unfold Dn,D0. cbn [St]. lra. Qed.
Lemma mu x t : Inv x -> mv x t 6%nat = x 6%nat.
Proof. intro J. rewrite <- (mv_0 e He x J 6%nat ltac:(lia)). set (T := Rabs t+1). assert (Ht: -T<t<T) by (unfold T; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra). apply (cst0 (fun t => mv x t 6%nat) (-T) T); try lra. intros s _. exact (mv_d e He x s 6 J ltac:(lia)). Qed.
Lemma Xn_ok m n : 0<m<=2 -> (8<=n)%nat -> Inc (Xn m n) /\ Xn m n 2%nat = -8 /\ forall i, (i<7)%nat -> St e (-8) (pc e (INR n) m) (vc e (INR n) m) m i = Xn m n i.
Proof. intros M H. destruct (Dn_inc m n M H) as [I0 Z0]. destruct (Tcx_ok e He _ I0 Z0) as [[_ [A2 _]] A3]. split; auto. split; auto. destruct (St_eq e He (Xn m n) (proj1 A3)) as [_ S]. apply Rlt_le. apply A3. unfold Xn at 1 2 3 4 in S. rewrite A2,(mu _ _ (proj1 I0)) in S. exact S. Qed.
(* passage a la limite *)
Lemma vers m i : 0<m<=2 -> (i<8)%nat -> is_lim_seq (fun n => St e (-8) (pc e (INR n) m) (vc e (INR n) m) m i) (Y m i).
Proof. intros M Hi. destruct limites as [N0 [N8 L]]. specialize (L m M). assert (V: -1<vl m).
 { destruct (Er_lim (1/2) ltac:(lra)) as [N [_ HN]]. destruct (L (N0+N)%nat ltac:(lia)) as [_ L2]. specialize (HN (N0+N)%nat ltac:(lia)). destruct (Xn_ok m (N0+N)%nat M ltac:(lia)) as [I1 [Z1 _]]. pose proof (pv_z e He _ 8 I1 ltac:(lra) ltac:(lra)) as [_ [_ V]]. unfold Xn in V. fold (Dn m (N0+N)%nat) in V. unfold vc in L2. fold (Dn m (N0+N)%nat) in L2. apply Rabs_le_between in L2. lra. }
 apply is_lim_seq_spec. intros h. destruct (St_c e (-8) (pl m) (vl m) m i V ltac:(lra) Hi h (cond_pos h)) as [d [d0 Hd]]. destruct (Er_lim d d0) as [N [_ HN]]. exists (N0+N)%nat. intros n Hn. destruct (L n ltac:(lia)) as [L1 L2]. specialize (HN n ltac:(lia)). apply Hd. rewrite Rabs_minus_sym. lra. rewrite Rabs_minus_sym. lra. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. auto. Qed.
Lemma lim_inf u (l:R) c N : is_lim_seq u l -> (forall n, (N<=n)%nat -> c<=u n) -> c<=l.
Proof. intros H K. apply Rnot_lt_le. intro G. apply is_lim_seq_spec in H. destruct (H (mkposreal (c-l) ltac:(lra))) as [N1 HN]. specialize (HN (N+N1)%nat ltac:(lia)). specialize (K (N+N1)%nat ltac:(lia)). simpl in HN. apply Rabs_lt_between in HN. lra. Qed.
Lemma lim_sup u (l:R) c N : is_lim_seq u l -> (forall n, (N<=n)%nat -> u n<=c) -> l<=c.
Proof. intros H K. apply Rnot_lt_le. intro G. apply is_lim_seq_spec in H. destruct (H (mkposreal (l-c) ltac:(lra))) as [N1 HN]. specialize (HN (N+N1)%nat ltac:(lia)). specialize (K (N+N1)%nat ltac:(lia)). simpl in HN. apply Rabs_lt_between in HN. lra. Qed.
Lemma Y_v m : 0<m<=2 -> 0<=vl m /\ 0<En e (-8) (pl m) (vl m) m.
Proof. intro M. pose proof (sg0 e He) as S0. assert (V: 1<=Y m 4%nat). { apply (lim_inf _ _ 1 8 (vers m 4 M ltac:(lia))). intros n Hn. destruct (Xn_ok m n M Hn) as [I1 [Z1 E1]]. rewrite E1 by lia. pose proof (pv_z e He _ 8 I1 ltac:(lra) ltac:(lra)) as [_ [_ V]]. lra. }
 assert (W: 2*sg<=Y m 3%nat). { apply (lim_inf _ _ (2*sg) 8 (vers m 3 M ltac:(lia))). intros n Hn. destruct (Xn_ok m n M Hn) as [I1 [Z1 E1]]. rewrite E1 by lia. apply (a9 _ _ _ _ _ _ _ _ _ _ (app_x e He _ I1 ltac:(lra))). }
 split. unfold Y in V. cbn [St] in V. lra. apply Rnot_le_lt. intro G. unfold Y in W. cbn [St] in W. rewrite (sqrt_neg_0 (2*(2+m)/m*En e (-8) (pl m) (vl m) m)) in W. lra. pose proof (cm_ m M) as C. set (c := 2*(2+m)/m) in *. set (y := En e (-8) (pl m) (vl m) m) in *. assert (0<=c*(-y)) by (apply Rmult_le_pos; lra). lra. Qed.
Theorem Y_inv m : 0<m<=2 -> Inv (Y m). Proof. intro M. destruct (Y_v m M) as [V E]. apply (St_inv e); lra. Qed.
Lemma yn_inv m n : 0<m<=2 -> (8<=n)%nat -> Inv (St e (-8) (pc e (INR n) m) (vc e (INR n) m) m).
Proof. intros M H. destruct (Xn_ok m n M H) as [I1 [Z1 E1]]. destruct I1 as [J _]. unfold Inv,Vis.Inv,nrj in *. rewrite !E1 by lia. exact J. Qed.
(* au temps t <= 0 *)
Lemma vers_t m t i : 0<m<=2 -> (i<7)%nat -> is_lim_seq (fun n => mv (Xn m n) t i) (mv (Y m) t i).
Proof. intros M Hi. set (yn := fun n => St e (-8) (pc e (INR n) m) (vc e (INR n) m) m). apply is_lim_seq_spec. intros h. set (T := Rabs t+1). assert (Ht: -T<=t<=T) by (unfold T; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra). assert (T0: 0<T) by (unfold T; pose proof (Rabs_pos t); lra).
 destruct (taille 8 (Y m)) as [R0 [R00 HR]]. destruct (mv_cont e He (R0+1) T ltac:(lra) T0) as [K [K0 HK]]. set (D := Rmin 1 (h/(2*(K+1)))). assert (H1: 0<h/(2*(K+1))) by (apply Rmult_lt_0_compat; [apply cond_pos|apply Rinv_0_lt_compat; lra]).
 assert (D1: 0<D /\ D<=1 /\ D<=h/(2*(K+1))) by (unfold D; split; [apply Rmin_pos; lra|split; [apply Rmin_l|apply Rmin_r]]).
 assert (C: exists N, forall i, (i<8)%nat -> forall n, (N<=n)%nat -> Rabs (yn n i-Y m i)<D).
 { assert (G: forall k, (k<=8)%nat -> exists N, forall i, (i<k)%nat -> forall n, (N<=n)%nat -> Rabs (yn n i-Y m i)<D). { induction k as [|k IH]; intro Hk. exists 0%nat. intros; lia. destruct IH as [N1 H2]. lia. destruct (lim_eps _ _ D (vers m k M ltac:(lia)) (proj1 D1)) as [N2 H3]. exists (N1+N2)%nat. intros j Hj n Hn. destruct (Nat.eq_dec j k) as [Ejk|]. rewrite Ejk. exact (H3 n ltac:(lia)). apply H2; lia. } apply (G 8%nat). lia. }
 destruct C as [N HN]. exists (N+8)%nat. intros n Hn. destruct (Xn_ok m n M ltac:(lia)) as [I1 [_ E1]]. pose proof (yn_inv m n M ltac:(lia)) as Jn. rewrite <- (mv_th e He (yn n) (Xn m n) Jn (proj1 I1) E1 t i Hi).
 eapply Rle_lt_trans. apply (HK (yn n) (Y m) D Jn (Y_inv m M)); try lra; try lia.
 - intros j Hj. specialize (HN j Hj n ltac:(lia)). specialize (HR j Hj). replace (yn n j) with ((yn n j-Y m j)+Y m j) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. - intros j Hj. specialize (HR j Hj). lra. - intros j Hj. apply Rlt_le. apply HN; auto. lia.
 - apply Rle_lt_trans with (K*(h/(2*(K+1)))). apply Rmult_le_compat_l; lra. pose proof (cond_pos h) as h0. apply Rmult_lt_reg_r with (2*(K+1)). lra. replace (K*(h/(2*(K+1)))*(2*(K+1))) with (K*h) by (field; lra). nra. Qed.
Definition Ap y := y 2%nat<=-8 /\ 2*sg<=y 3%nat /\ Rabs (y 1%nat)*(-y 2%nat)^3<=4*y 6%nat /\ 1<=y 4%nat /\ (y 4%nat-1)*(-y 2%nat)^3<=8*y 6%nat.
Lemma Inc_Ap x : Inc x -> x 2%nat<=-8 -> Ap x.
Proof. intros Ix Hz. pose proof (Inc_b e x Ix) as [V [P [_ [_ [F0 F1]]]]]. pose proof (a9 _ _ _ _ _ _ _ _ _ _ (app_x e He _ Ix ltac:(lra))) as W. pose proof (kz e He x (proj1 Ix)) as K. rewrite Rabs_left in K by lra. destruct (proj1 Ix) as [_ [_ [k0 [_ [M _]]]]].
 assert (Q: Fh x*(-x 2%nat)^3<=4*x 6%nat). { apply Rle_trans with (4*x 6%nat*x 5%nat^3*(-x 2%nat)^3). apply Rmult_le_compat_r. apply pow_le; lra. exact F1. replace (4*x 6%nat*x 5%nat^3*(-x 2%nat)^3) with (4*x 6%nat*(x 5%nat*-x 2%nat)^3) by ring. apply Rle_trans with (4*x 6%nat*1); [|lra]. apply Rmult_le_compat_l. lra. replace 1 with (1^3) by ring. apply pow_incr. split; auto. apply Rmult_le_pos; lra. }
 assert (C0: 0<=(-x 2%nat)^3) by (apply pow_le; lra). split; auto. split; auto. split. eapply Rle_trans; [apply Rmult_le_compat_r; [exact C0|exact P]|exact Q]. split. lra. apply Rle_trans with (2*Fh x*(-x 2%nat)^3). apply Rmult_le_compat_r; auto. lra. lra. Qed.
Lemma lent m n : 0<m<=2 -> (8<=n)%nat -> INR n-8<=(12/m+1)*Tcx (Dn m n).
Proof. intros M H. destruct (Dn_inc m n M H) as [I0 Z0]. destruct (Tcx_ok e He _ I0 Z0) as [[A1 [A2 A3]] _]. set (x := Dn m n) in *. set (T := Tcx x) in *. assert (Zn: x 2%nat = -INR n) by reflexivity.
 pose proof (lipC (fun t => mv x t 2%nat) (fun t => df (mv x t) 2%nat) (12/m+1) 0 T A1) as L. cbv beta in L. rewrite A2,(mv_0 e He x (proj1 I0)),Zn,Rminus_0_r in L by lia. replace (-8--INR n) with (INR n-8) in L by ring. pose proof (I8 n H). rewrite Rabs_right in L by lra. apply L.
 - intros t _. apply (mv_d e He); [exact (proj1 I0)|lia].
 - intros t Ht. cbn [df]. specialize (A3 t Ht). assert (It: Inc (mv x t)). { apply (Inc_mv e He x t I0 (proj1 Ht)). intros s Hs. assert (mv x s 2%nat<=-8) by (apply (proj1 (conj (proj2 (proj2 (proj1 (Tcx_ok e He _ I0 Z0)))) I)); fold x T; lra). lra. }
   pose proof (Inc_w e He _ It ltac:(lra)) as [W1 [W2 _]]. pose proof (kz e He _ (proj1 It)) as K. rewrite Rabs_left in K by lra. rewrite (mu x t (proj1 I0)) in W2. change (x 6%nat) with m in W2. destruct It as [[_ [_ [k0 _]]] [_ [_ [_ w0]]]]. set (w := mv x t 3%nat) in *. set (k := mv x t 5%nat) in *.
   assert (k8: k<=1/8) by nra. assert (B0: 0<=Bb (mv x t)) by (unfold Bb; pose proof (pow2_ge_0 (mv x t 4%nat-1)); pose proof (pow2_ge_0 (mv x t 1%nat)); lra). assert (Q: w^2<=12/m). { rewrite W2. replace (12/m) with (/m*12) by (unfold Rdiv; ring). replace (2*(2+m)/m*(e+4*m*k-Bb (mv x t)/2)) with (/m*(2*(2+m)*(e+4*m*k-Bb (mv x t)/2))) by (unfold Rdiv; ring). apply Rmult_le_compat_l. apply Rlt_le,Rinv_0_lt_compat; lra. assert (m*k<=1/4) by nra. nra. }
   rewrite Rabs_right by lra. nra. Qed.
Theorem passe m t : 0<m<=2 -> t<=0 -> Ap (mv (Y m) t).
Proof. intros M t0. assert (Q: exists N, (8<=N)%nat /\ forall n, (N<=n)%nat -> Ap (mv (Xn m n) t) /\ mv (Xn m n) t 6%nat = m).
 { set (C := 12/m+1). assert (C0: 1<C) by (unfold C; assert (0<12/m) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]); lra). set (N := Z.to_nat (up (C*-t))). assert (HN: C*-t<=INR N). { unfold N. destruct (archimed (C*-t)) as [A _]. rewrite INR_IZR_INZ,Z2Nat.id. lra. apply le_IZR. assert (0<=C*-t) by (apply Rmult_le_pos; lra). lra. }
   exists (N+8)%nat. split. lia. intros n Hn. destruct (Dn_inc m n M ltac:(lia)) as [I0 Z0]. destruct (Tcx_ok e He _ I0 Z0) as [[A1 [A2 A3]] _]. pose proof (lent m n M ltac:(lia)) as Le. fold C in Le. assert (In: INR N+8<=INR n) by (replace (INR N+8) with (INR (N+8)) by (rewrite plus_INR; simpl; lra); now apply le_INR).
   assert (Tt: 0<=Tcx (Dn m n)+t<=Tcx (Dn m n)). { split; [|lra]. apply Rmult_le_reg_l with C. lra. rewrite Rmult_0_r,Rmult_plus_distr_l. lra. }
   assert (Eq: forall i, (i<8)%nat -> mv (Xn m n) t i = mv (Dn m n) (Tcx (Dn m n)+t) i) by (intros i Hi; unfold Xn; now apply (mv_mv e He _ _ _ i (proj1 I0))). split.
   - unfold Ap. rewrite !Eq by lia. apply Inc_Ap. apply (Inc_mv e He _ _ I0 (proj1 Tt)). intros s Hs. specialize (A3 s ltac:(lra)). lra. apply A3. exact Tt.
   - rewrite Eq by lia. now rewrite (mu _ _ (proj1 I0)). }
 destruct Q as [N [N8 HN]]. pose proof (fun i Hi => vers_t m t i M Hi) as V. pose proof (V 1%nat ltac:(lia)) as V1. pose proof (V 2%nat ltac:(lia)) as V2. pose proof (V 3%nat ltac:(lia)) as V3. pose proof (V 4%nat ltac:(lia)) as V4.
 assert (M6: mv (Y m) t 6%nat = m) by (rewrite (mu _ _ (Y_inv m M)); reflexivity).
 assert (Z3: is_lim_seq (fun n => (-mv (Xn m n) t 2%nat)^3) ((-mv (Y m) t 2%nat)^3)). { apply is_lim_seq_ext with (fun n => (-1*mv (Xn m n) t 2%nat)*((-1*mv (Xn m n) t 2%nat)*(-1*mv (Xn m n) t 2%nat))). intro n. ring. replace ((-mv (Y m) t 2%nat)^3) with ((-1*mv (Y m) t 2%nat)*((-1*mv (Y m) t 2%nat)*(-1*mv (Y m) t 2%nat))) by ring.
   assert (Z1: is_lim_seq (fun n => -1*mv (Xn m n) t 2%nat) (-1*mv (Y m) t 2%nat)) by (apply (is_lim_seq_mult' (fun _ => -1) _ (-1)); [apply is_lim_seq_const|exact V2]). apply is_lim_seq_mult'; auto. apply is_lim_seq_mult'; auto. }
 unfold Ap. rewrite M6. split; [|split; [|split; [|split]]].
 - apply (lim_sup _ _ _ N V2). intros n Hn. apply (HN n Hn). - apply (lim_inf _ _ _ N V3). intros n Hn. apply (HN n Hn).
 - apply (lim_sup (fun n => Rabs (mv (Xn m n) t 1%nat)*(-mv (Xn m n) t 2%nat)^3) _ _ N). apply is_lim_seq_mult'; auto. apply (is_lim_seq_abs _ _ V1). intros n Hn. destruct (HN n Hn) as [[_ [_ [H _]]] E]. now rewrite E in H.
 - apply (lim_inf _ _ _ N V4). intros n Hn. apply (HN n Hn).
 - apply (lim_sup (fun n => (mv (Xn m n) t 4%nat-1)*(-mv (Xn m n) t 2%nat)^3) _ _ N). apply is_lim_seq_mult'; auto. apply is_lim_seq_minus'; auto. apply is_lim_seq_const. intros n Hn. destruct (HN n Hn) as [[_ [_ [_ [_ H]]]] E]. now rewrite E in H. Qed.
(* continuite *)
Lemma plvl_c m1 : 0<m1<=2 -> forall h, 0<h -> exists d, 0<d /\ forall m, 0<m<=2 -> Rabs (m-m1)<d -> Rabs (pl m-pl m1)<h /\ Rabs (vl m-vl m1)<h.
Proof. intros M1 h h0. destruct limites as [N0 [N8 L]]. destruct (Er_lim (h/4) ltac:(lra)) as [N [_ HN]]. set (n := (N0+N)%nat). specialize (HN n ltac:(unfold n; lia)). destruct (pc_cont e He (INR n) m1 (I8 n ltac:(unfold n; lia)) M1 (h/4) ltac:(lra)) as [d [d0 Hd]]. exists d. split; auto. intros m Hm Hmm. destruct (Hd m Hm Hmm) as [D1 D2]. destruct (L m Hm n ltac:(unfold n; lia)) as [L1 L2]. destruct (L m1 M1 n ltac:(unfold n; lia)) as [K1 K2].
 apply Rabs_le_between in D1,D2,L1,L2,K1,K2. split; apply Rabs_def1; lra. Qed.
Theorem Y_cf m1 : 0<m1<=2 -> Cf Y m1.
Proof. intros M1 D D1. pose proof (proj1 (Y_v m1 M1)) as V. destruct (huit (fun i d => forall m, 0<m<=2 -> Rabs (m-m1)<d -> Rabs (Y m i-Y m1 i)<=D)) as [d [d0 Hd]].
 - intros i d d' Hdd H m Hm Hmm. apply H; auto. lra. - intros i Hi. destruct (St_c e (-8) (pl m1) (vl m1) m1 i ltac:(lra) ltac:(lra) Hi D D1) as [d [d0 Hd]]. destruct (plvl_c m1 M1 d d0) as [d' [d0' Hd']]. exists (Rmin d d'). split. now apply Rmin_pos. intros m Hm Hmm. pose proof (Rmin_l d d'). pose proof (Rmin_r d d'). destruct (Hd' m Hm ltac:(lra)) as [A B]. apply Rlt_le. apply Hd; auto. lra.
 - exists d. split; auto. Qed.
End E.
