(* Les suites de Taylor bornees donnent une vraie solution ; reste majore. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Gen1. Import ListNotations. Open Scope R_scope.
Definition bd (f:nat->R) := exists B, forall M, Nf f M<=B.
Lemma bd_plus f g : bd f -> bd g -> bd (sad f g). Proof. intros [A H] [B K]. exists (A+B). intro M. eapply Rle_trans; [apply Nf_plus|]. pose proof (H M). pose proof (K M). lra. Qed.
Lemma bd_moins f g : bd f -> bd g -> bd (ssu f g). Proof. intros [A H] [B K]. exists (A+B). intro M. eapply Rle_trans; [apply Nf_moins|]. pose proof (H M). pose proof (K M). lra. Qed.
Lemma bd_fa c f : bd f -> bd (sfa c f). Proof. intros [A H]. exists (Rabs (IZR c)*A). intro M. unfold sfa. rewrite Nf_scal. apply Rmult_le_compat_l. apply Rabs_pos. auto. Qed.
Lemma bd_prod f g : bd f -> bd g -> bd (PS_mult f g). Proof. intros [A H] [B K]. exists (A*B). intro M. eapply Rle_trans; [apply Nf_mult|]. apply Rmult_le_compat; auto; apply Nf_pos. Qed.
Lemma bd_ray f u : bd f -> Rabs u<1 -> Rbar_lt (Rabs u) (CV_radius f).
Proof. intros [B H] U. destruct (CV_radius_bounded f) as [K _]. apply Rbar_lt_le_trans with (Finite 1). exact U. apply K. exists B. intro n. rewrite pow1,Rmult_1_r. eapply Rle_trans; [apply Nf_terme|apply H]. Qed.
Lemma bd_cv f u : bd f -> Rabs u<1 -> ex_pseries f u. Proof. intros. apply CV_radius_inside. now apply bd_ray. Qed.
Lemma ps_plus f g u : bd f -> bd g -> Rabs u<1 -> PSeries (sad f g) u = PSeries f u+PSeries g u. Proof. intros. rewrite <- PSeries_plus by (now apply bd_cv). apply PSeries_ext. reflexivity. Qed.
Lemma ps_moins f g u : bd f -> bd g -> Rabs u<1 -> PSeries (ssu f g) u = PSeries f u-PSeries g u. Proof. intros. rewrite <- PSeries_minus by (now apply bd_cv). apply PSeries_ext. intro n. unfold ssu,PS_minus,PS_plus,PS_opp,plus,opp; simpl. ring. Qed.
Lemma ps_fa c f u : PSeries (sfa c f) u = IZR c*PSeries f u. Proof. rewrite <- PSeries_scal. apply PSeries_ext. reflexivity. Qed.
Lemma ps_prod f g u : bd f -> bd g -> Rabs u<1 -> PSeries (PS_mult f g) u = PSeries f u*PSeries g u. Proof. intros. apply PSeries_mult; now apply bd_ray. Qed.
(* validite des indices *)
Definition okop (n:nat) (o:op) := match o with Ad i j|Su i j|Mu i j|Mx i j|My i j => (i<n /\ j<n)%nat | Fa _ i => (i<n)%nat end.
Fixpoint okp (n:nat) (p:list op) := match p with [] => True | o::p => okop n o /\ okp (S n) p end.
Definition okopb (n:nat) (o:op) := match o with Ad i j|Su i j|Mu i j|Mx i j|My i j => Nat.ltb i n && Nat.ltb j n | Fa _ i => Nat.ltb i n end.
Fixpoint okpb (n:nat) (p:list op) := match p with [] => true | o::p => okopb n o && okpb (S n) p end.
Lemma okopb_ok n o : okopb n o = true -> okop n o. Proof. destruct o; simpl; rewrite ?andb_true_iff,?Nat.ltb_lt; auto. Qed.
Lemma okpb_ok p : forall n, okpb n p = true -> okp n p. Proof. induction p as [|o p IH]; simpl; auto. intros n H. apply andb_true_iff in H as [H K]. split. now apply okopb_ok. now apply IH. Qed.
Definition bde n (e:env (nat->R)) := forall i s, (i<n)%nat -> bd (e i s).
Lemma opS_bd n o e : okop n o -> bde n e -> forall s, bd (opS o e s).
Proof. intros O H s. destruct o; cbn in O |- *; try destruct O as [O1 O2]. apply bd_plus; auto. apply bd_moins; auto. apply bd_prod; auto. apply bd_prod; auto. apply bd_prod; auto. apply bd_fa; auto. Qed.
Lemma cs_bd n o e : okop n o -> bde n e -> bde (S n) (cs (opS o e) e). Proof. intros O H [|i] s Hi. now apply (opS_bd n). apply H. lia. Qed.
Lemma ev_bd p : forall n e, okp n p -> bde n e -> bde (length p+n) (evS p e).
Proof. induction p as [|o p IH]; intros n e O H. exact H. destruct O as [O1 O2]. simpl length. replace (S (length p)+n)%nat with (length p+S n)%nat by lia. unfold evS. cbn [ev]. apply IH; auto. now apply cs_bd. Qed.
Lemma evR_ext p : forall n e e', okp n p -> (forall i s, (i<n)%nat -> e i s = e' i s) -> forall i s, (i<length p+n)%nat -> evR p e i s = evR p e' i s.
Proof. induction p as [|o p IH]; intros n e e' O H i s Hi. - now apply H. - destruct O as [O1 O2]. simpl length in Hi. unfold evR. cbn [ev]. apply (IH (S n)); auto; [|lia]. intros [|j] t Hj; [|apply H; lia]. cbn [cs]. destruct o; cbn in O1 |- *; try destruct O1 as [O3 O4]; rewrite ?H; auto. Qed.
Lemma ev_ps u : Rabs u<1 -> forall p n e, okp n p -> bde n e -> forall i s, (i<length p+n)%nat -> PSeries (evS p e i s) u = evR p (fun i s => PSeries (e i s) u) i s.
Proof. intros U p. induction p as [|o p IH]; intros n e O H i s Hi. - reflexivity. - destruct O as [O1 O2]. simpl length in Hi. unfold evS,evR. cbn [ev]. etransitivity. apply (IH (S n)); auto. now apply cs_bd. lia.
 apply (evR_ext p (S n)); auto; [|lia]. intros [|j] t Hj; [|reflexivity]. cbn [cs]. destruct o; cbn in O1 |- *; try destruct O1 as [O3 O4]. apply ps_plus; auto. apply ps_moins; auto. apply ps_prod; auto. apply ps_prod; auto. apply ps_prod; auto. apply ps_fa. Qed.
(* reste d'ordre N *)
Lemma lim_borne (u:nat->R) (l c K:R) N : is_lim_seq u (Finite l) -> (forall m, (N<=m)%nat -> Rabs (u m-c)<=K) -> Rabs (l-c)<=K.
Proof. intros L H. apply Rnot_lt_le. intro A. apply is_lim_seq_spec in L. destruct (L (mkposreal (Rabs (l-c)-K) ltac:(lra))) as [m0 Hm]. simpl in Hm. specialize (Hm (Nat.max m0 N) (Nat.le_max_l _ _)). specialize (H (Nat.max m0 N) (Nat.le_max_r _ _)).
 set (k := Nat.max m0 N) in *. assert (T: Rabs (l-c)<=Rabs (u k-c)+Rabs (u k-l)). { replace (l-c) with ((u k-c)+-(u k-l)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. } lra. Qed.
Lemma reste f N w u : bd f -> (forall M, Nf (tl N f) M<=w) -> Rabs u<1 -> Rabs (PSeries f u-sum_f_R0 (fun k => f k*u^k) N)<=w.
Proof. intros B W U. assert (E: ex_series (fun k => f k*u^k)) by (apply ex_pseries_R; now apply bd_cv). apply Series_correct in E.
 apply (lim_borne (sum_f_R0 (fun k => f k*u^k)) (PSeries f u) _ _ N). - unfold PSeries. eapply is_lim_seq_ext; [|exact E]. intro n. apply sum_n_Reals.
 - intros m Hm. eapply Rle_trans; [|apply (W m)]. rewrite (prol _ N m Hm). rewrite <- minus_sum. eapply Rle_trans; [apply Rsum_abs|]. apply sum_Rle. intros k _. unfold tl. destruct (Nat.leb k N).
   + replace (f k*u^k-f k*u^k) with 0 by ring. lra. + rewrite Rminus_0_r,Rabs_mult. rewrite <- (Rmult_1_r (Rabs (f k))) at 2. apply Rmult_le_compat_l. apply Rabs_pos. rewrite <- RPow_abs. rewrite <- (pow1 k). apply pow_incr. split. apply Rabs_pos. lra. Qed.
Section Sol.
Variables (d:nat)(p:list op)(out:nat->nat).
Hypothesis Op : okp d p. Hypothesis Oo : forall i, (i<d)%nat -> (out i<length p+d)%nat.
Definition champ (z:env R) i s := evR p z (out i) s.
Definition sol (z:R->env R) (A B:R) := forall t, A<t<B -> forall i s, (i<d)%nat -> is_derive (fun t => z t i s) t (champ (z t) i s).
Variables (h:R)(x0:env R). Notation c := (coef d p out h x0).
Hypothesis Bc : bde d c.
Definition Y (u:R) : env R := fun i s => PSeries (c i s) u.
Lemma Y0 i s : Y 0 i s = x0 i s. Proof. unfold Y. rewrite PSeries_0. apply coef_0. Qed.
Theorem dY u i s : Rabs u<1 -> (i<d)%nat -> is_derive (fun u => Y u i s) u (h*champ (Y u) i s).
Proof. intros U Hi. unfold Y,champ. rewrite <- (ev_ps u U p d c Op Bc) by auto. rewrite <- PSeries_scal. replace (PSeries (PS_scal h (evS p c (out i) s)) u) with (PSeries (PS_derive (c i s)) u). apply is_derive_PSeries. apply bd_ray; auto.
 apply PSeries_ext. intro n. change (INR (S n)*c i s (S n) = h*evS p c (out i) s n). rewrite coef_S by auto. field. apply not_0_INR. lia. Qed.
Hypothesis h0 : 0<h.
Theorem sol_Y : sol (fun t => Y (t/h)) (-h) h.
Proof. intros t Ht i s Hi. assert (U: Rabs (t/h)<1). { apply Rabs_def1; apply Rmult_lt_reg_r with h; auto; unfold Rdiv; rewrite ?Rmult_assoc,?Rinv_l,?Rmult_1_r; lra. }
 evar_last. apply (is_derive_comp (fun u => Y u i s) (fun t => t/h)). now apply dY. auto_derive. exact I. reflexivity. match goal with |- scal ?a (h*?C) = ?D => change (a*(h*C) = C) end. field. lra. Qed.
End Sol.
