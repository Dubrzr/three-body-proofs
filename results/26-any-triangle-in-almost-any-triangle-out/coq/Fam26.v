(* Une famille de departs dont les mouvements restent bien separes : mouvement pour tous les temps, vitesses finales, continuite, energie. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot Topo1 Vis Prog26 Outil26 Kep Demi Flot26. Import ListNotations. Open Scope R_scope.
Definition Borne c K T0 (a1 a2 b1 b2 w1 w2 u1 u2:R->R) := forall t, 0<=t<T0 -> (c*(1+t)<=nr (a1 t) (a2 t) /\ c<=nr (b1 t) (b2 t) /\ c*(1+t)<=nr (a1 t-b1 t) (a2 t-b2 t) /\ (2<=t -> c*(1+t)<=nr (b1 t) (b2 t))) /\
 (Rabs (a1 t)<=K*(1+t) /\ Rabs (a2 t)<=K*(1+t) /\ Rabs (b1 t)<=K*(1+t) /\ Rabs (b2 t)<=K*(1+t)) /\ (Rabs (w1 t)<=K /\ Rabs (w2 t)<=K /\ Rabs (u1 t)<=K /\ Rabs (u2 t)<=K).
Definition Taux K T0 (w1 w2 u1 u2:R->R) := forall s t, 2<=s<=t -> t<T0 -> Rabs (w1 t-w1 s)<=K/s /\ Rabs (w2 t-w2 s)<=K/s /\ Rabs (u1 t-u1 s)<=K/s /\ Rabs (u2 t-u2 s)<=K/s.
(* limite d'une fonction dont on connait la vitesse de stabilisation *)
Definition li (g:R->R) := real (Lim_seq (fun n => g (INR n))).
Lemma li_ g K : 0<=K -> (forall s t, 2<=s<=t -> Rabs (g t-g s)<=K/s) -> forall s, 2<=s -> Rabs (li g-g s)<=K/s.
Proof. intros HK H. assert (Kn: forall e, 0<e -> exists N, (2<=N)%nat /\ K/INR N<=e). { intros e He. destruct (nfloor_ex (K/e)) as [n [_ Hn]]. apply Rmult_le_pos; [auto|apply Rlt_le,Rinv_0_lt_compat; auto]. exists (n+2)%nat. split. lia. rewrite plus_INR. simpl (INR 2). pose proof (pos_INR n). apply Rmult_le_reg_r with (INR n+(1+1)). lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. apply Rmult_lt_compat_r with (r:=e) in Hn; auto. unfold Rdiv in Hn. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in Hn by lra. nra. }
 assert (I2: forall N, (2<=N)%nat -> 2<=INR N) by (intros N HN; apply le_INR in HN; simpl in HN; lra).
 assert (X: ex_finite_lim_seq (fun n => g (INR n))). { apply ex_lim_seq_cauchy_corr. intros [e e0]. destruct (Kn (e/3) ltac:(lra)) as [N [N2 HN]]. exists N. intros n m Hn Hm. simpl. pose proof (H (INR N) (INR n) (conj (I2 N N2) (le_INR _ _ Hn))) as A. pose proof (H (INR N) (INR m) (conj (I2 N N2) (le_INR _ _ Hm))) as B. rewrite Rabs_minus_sym in B. replace (g (INR n)-g (INR m)) with ((g (INR n)-g (INR N))+(g (INR N)-g (INR m))) by ring. eapply Rle_lt_trans. apply Rabs_triang. lra. }
 apply Lim_seq_correct' in X. fold (li g) in X. intros s Hs. apply Rnot_lt_le. intro G. set (e := Rabs (li g-g s)-K/s) in *. assert (e0: 0<e) by (unfold e; lra). apply is_lim_seq_spec in X. destruct (X (mkposreal e e0)) as [N HN]. simpl in HN. destruct (nfloor_ex s) as [M [_ HM]]. lra. set (n := Nat.max N (S M)). specialize (HN n ltac:(unfold n; lia)).
 assert (An: s<=INR n). { assert (S M<=n)%nat by (unfold n; lia). apply le_INR in H0. rewrite S_INR in H0. lra. } pose proof (H s (INR n) (conj Hs An)) as Q. assert (T: Rabs (li g-g s)<=Rabs (g (INR n)-li g)+Rabs (g (INR n)-g s)). { replace (li g-g s) with (-(g (INR n)-li g)+(g (INR n)-g s)) by ring. eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp. lra. } unfold e in HN. lra. Qed.
(* une fonction dont la derivee tend vers l croit comme l t *)
Lemma moy (g g':R->R) l K : 0<=K -> (forall t, 2<=t -> is_derive g t (g' t)) -> (forall t, 2<=t -> Rabs (l-g' t)<=K/t) -> forall h, 0<h -> exists T, 2<=T /\ forall t, T<=t -> Rabs (g t/t-l)<=h.
Proof. intros HK D H h Hh. set (s := 2+2*K/h). assert (K1: 0<=2*K/h) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; auto]). assert (Hs: 2<=s) by (unfold s; lra). assert (Ks: K/s<=h/2). { apply Rmult_le_reg_r with s. lra. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. unfold s. replace (h/2*(2+2*K/h)) with (h+K) by (field; lra). lra. }
 set (r := Rabs (g s-l*s)). pose proof (Rabs_pos (g s-l*s)) as r0. fold r in r0. exists (s+2*r/h). assert (R1: 0<=2*r/h) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; auto]). split. lra. intros t Ht.
 assert (A: Rabs ((g t-l*t)-(g s-l*s))<=h/2*(t-s)). { apply (acca (fun t => g t-l*t) (fun t => g' t-l)). lra. intros a Ha. apply (is_derive_minus g (fun t => l*t)). apply D. lra. auto_derive; auto; ring. intros a Ha. rewrite Rabs_minus_sym. eapply Rle_trans. apply H. lra. eapply Rle_trans; [|exact Ks]. apply Rmult_le_compat_l; auto. apply Rinv_le_contravar; lra. }
 replace (g t/t-l) with ((g t-l*t)*/t) by (field; lra). assert (It: 0</t) by (apply Rinv_0_lt_compat; lra). rewrite Rabs_mult,(Rabs_right (/t)) by lra. apply Rmult_le_reg_r with t. lra. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. assert (B: Rabs (g t-l*t)<=h/2*(t-s)+r). { replace (g t-l*t) with (((g t-l*t)-(g s-l*s))+(g s-l*s)) by ring. eapply Rle_trans. apply Rabs_triang. fold r. lra. }
 assert (C: r<=h/2*t). { assert (2*r/h<=t) by lra. apply Rmult_le_compat_r with (r:=h) in H0; [|lra]. unfold Rdiv in H0. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in H0 by lra. lra. } assert (0<=h/2*s) by (apply Rmult_le_pos; lra). lra. Qed.
Section Fam.
Variables m1 m2 m3 eps c K : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3) (He : 0<eps) (Hc : 0<c) (HK : 0<=K).
Variable Fam : R->R->R->R->R->R->Prop.
Definition etat (P1 P2 W1 W2 be be':R) : vec := fun i => match i with
 | 0%nat => W1-eps*be'*W2 | 1%nat => W2+eps*be'*W1 | 2%nat => -P1-eps*be*P2 | 3%nat => -P2+eps*be*P1 | 4%nat => W1 | 5%nat => W2 | 6%nat => P1 | 7%nat => P2
 | 8%nat => /nr (W1-eps*be'*W2) (W2+eps*be'*W1) | 9%nat => /nr (-P1-eps*be*P2) (-P2+eps*be*P1) | 10%nat => /nr (W1-eps*be'*W2-(-P1-eps*be*P2)) (W2+eps*be'*W1-(-P2+eps*be*P1))
 | 11%nat => eps*m1 | 12%nat => eps*m2 | 13%nat => eps*m3 | _ => 0 end.
Hypothesis No : forall P1 P2 W1 W2 be be', Fam P1 P2 W1 W2 be be' -> 0<nr (W1-eps*be'*W2) (W2+eps*be'*W1) /\ 0<nr (-P1-eps*be*P2) (-P2+eps*be*P1) /\ 0<nr (W1-eps*be'*W2-(-P1-eps*be*P2)) (W2+eps*be'*W1-(-P2+eps*be*P1)).
Hypothesis Av : forall P1 P2 W1 W2 be be', Fam P1 P2 W1 W2 be be' -> forall T0 a1 a2 b1 b2 w1 w2 u1 u2, Sol m1 m2 m3 eps T0 a1 a2 b1 b2 w1 w2 u1 u2 -> Dep eps P1 P2 W1 W2 be be' a1 a2 b1 b2 w1 w2 u1 u2 -> Borne c K T0 a1 a2 b1 b2 w1 w2 u1 u2 /\ Taux K T0 w1 w2 u1 u2.
Hypothesis Pa : forall P1 P2 W1 W2 be be', Fam P1 P2 W1 W2 be be' -> forall T0 a1 a2 b1 b2 w1 w2 u1 u2, Sol m3 m2 m1 eps T0 a1 a2 b1 b2 w1 w2 u1 u2 -> Dep eps (-W1) (-W2) (-P1) (-P2) (-be') (-be) a1 a2 b1 b2 w1 w2 u1 u2 -> Borne c K T0 a1 a2 b1 b2 w1 w2 u1 u2 /\ Taux K T0 w1 w2 u1 u2.
Definition Inv (x:vec) := exists P1 P2 W1 W2 be be', Fam P1 P2 W1 W2 be be' /\ eqd 14 x (etat P1 P2 W1 W2 be be').
Lemma coh_e x : Inv x -> Coh x /\ (x 11%nat = eps*m1 /\ x 12%nat = eps*m2 /\ x 13%nat = eps*m3).
Proof. intros [P1 [P2 [W1 [W2 [be [be' [F E]]]]]]]. destruct (No _ _ _ _ _ _ F) as [N1 [N2 N3]]. split. unfold Coh. rewrite !E by lia. cbn [etat]. repeat split; now apply inverse'. rewrite !E by lia. auto. Qed.
Section Un.
Variables (x:vec) (f:R->vec) (A B:R). Hypotheses (Ix : Inv x) (Hf : svq f A B) (HAB : A<0<B) (E0 : eqd 14 (f 0) x).
Lemma inv0 : Coh (f 0) /\ (f 0 11%nat = eps*m1 /\ f 0 12%nat = eps*m2 /\ f 0 13%nat = eps*m3).
Proof. destruct (coh_e x Ix) as [C [h1 [h2 h3]]]. unfold Coh in *. rewrite !E0 by lia. auto. Qed.
Lemma av_ : Borne c K B (fun t => f t 0%nat) (fun t => f t 1%nat) (fun t => f t 2%nat) (fun t => f t 3%nat) (fun t => f t 4%nat) (fun t => f t 5%nat) (fun t => f t 6%nat) (fun t => f t 7%nat) /\ Taux K B (fun t => f t 4%nat) (fun t => f t 5%nat) (fun t => f t 6%nat) (fun t => f t 7%nat).
Proof. destruct inv0 as [C G]. destruct Ix as [P1 [P2 [W1 [W2 [be [be' [F E]]]]]]]. apply (Av P1 P2 W1 W2 be be' F). now apply (av m1 m2 m3 eps f A B). unfold Dep. rewrite !E0,!E by lia. cbn [etat]. auto 10. Qed.
Lemma ap_ : Borne c K (-A) (fun t => f (-t) 2%nat) (fun t => f (-t) 3%nat) (fun t => f (-t) 0%nat) (fun t => f (-t) 1%nat) (fun t => -f (-t) 6%nat) (fun t => -f (-t) 7%nat) (fun t => -f (-t) 4%nat) (fun t => -f (-t) 5%nat) /\ Taux K (-A) (fun t => -f (-t) 6%nat) (fun t => -f (-t) 7%nat) (fun t => -f (-t) 4%nat) (fun t => -f (-t) 5%nat).
Proof. destruct inv0 as [C G]. destruct Ix as [P1 [P2 [W1 [W2 [be [be' [F E]]]]]]]. apply (Pa P1 P2 W1 W2 be be' F). now apply (ap m1 m2 m3 eps f A B). unfold Dep. replace (-0) with 0 by ring. rewrite !E0,!E by lia. cbn [etat]. repeat split; ring. Qed.
(* toutes les distances, tous les temps *)
Lemma dist_ t : A<t<B -> c<=nr (f t 0%nat) (f t 1%nat) /\ c<=nr (f t 2%nat) (f t 3%nat) /\ c<=nr (f t 0%nat-f t 2%nat) (f t 1%nat-f t 3%nat) /\ (2<=Rabs t -> c*(1+Rabs t)<=nr (f t 0%nat) (f t 1%nat) /\ c*(1+Rabs t)<=nr (f t 2%nat) (f t 3%nat) /\ c*(1+Rabs t)<=nr (f t 0%nat-f t 2%nat) (f t 1%nat-f t 3%nat)) /\
 (forall i, (i<4)%nat -> Rabs (f t i)<=K*(1+Rabs t)) /\ (forall i, (4<=i<8)%nat -> Rabs (f t i)<=K).
Proof. intro Ht. destruct (Rle_or_lt 0 t) as [H|H].
 - rewrite (Rabs_right t) by lra. destruct (proj1 av_ t ltac:(lra)) as [[N1 [N2 [N3 N4]]] [[X1 [X2 [X3 X4]]] [X5 [X6 [X7 X8]]]]]. cbv beta in *. assert (c<=c*(1+t)) by nra. split; [lra|]. split; [lra|]. split; [lra|]. split. intro H2. repeat split; auto. split; intros i Hi; do 8 (destruct i as [|i]; [first [assumption|lia]|]); lia.
 - rewrite (Rabs_left t) by lra. destruct (proj1 ap_ (-t) ltac:(lra)) as [[N1 [N2 [N3 N4]]] [[X1 [X2 [X3 X4]]] [X5 [X6 [X7 X8]]]]]. cbv beta in *. rewrite Ropp_involutive in *. rewrite Rabs_Ropp in X5,X6,X7,X8. rewrite <- (nr_opp (f t 2%nat-f t 0%nat)) in N3. replace (-(f t 2%nat-f t 0%nat)) with (f t 0%nat-f t 2%nat) in N3 by ring. replace (-(f t 3%nat-f t 1%nat)) with (f t 1%nat-f t 3%nat) in N3 by ring.
   assert (c<=c*(1+-t)) by nra. split; [lra|]. split; [lra|]. split; [lra|]. split. intro H2. repeat split; auto. split; intros i Hi; do 8 (destruct i as [|i]; [first [assumption|lia]|]); lia. Qed.
End Un.
Lemma AP26 : forall R0 T, 0<=R0 -> 0<T -> exists M, 0<=M /\ forall x, Inv x -> (forall i, (i<14)%nat -> Rabs (x i)<=R0) -> forall f A B, -T<=A -> A<0<B -> B<=T -> svq f A B -> eqd 14 (f 0) x -> forall t, A<t<B -> forall i, (i<14)%nat -> Rabs (f t i)<=M.
Proof. intros R0 T H0 HT. assert (Ic: 0</c) by now apply Rinv_0_lt_compat. assert (KT: 0<=K*(1+T)) by (apply Rmult_le_pos; lra). exists (R0+K*(1+T)+K+/c). split. lra. intros x Ix Hx f A B HA HAB HB Hf E t Ht i Hi. destruct (dist_ x f A B Ix Hf HAB E t Ht) as [N1 [N2 [N3 [_ [P Q]]]]]. destruct (inv0 x f Ix E) as [C G].
 assert (Rt: Rabs t<=T) by (apply Rabs_le; lra). assert (Kt: K*(1+Rabs t)<=K*(1+T)) by (apply Rmult_le_compat_l; lra). destruct (nq f A B Hf HAB C t Ht) as [[Na Ka] [[Nb Kb] [Ns Ks]]].
 assert (Kn: forall n, 0<n -> c<=n -> Rabs (/n)<=/c). { intros n Hn Hn'. rewrite Rabs_right. apply Rinv_le_contravar; auto. apply Rle_ge,Rlt_le. now apply Rinv_0_lt_compat. }
 destruct (Nat.lt_ge_cases i 4) as [L|L]. specialize (P i L). lra. destruct (Nat.lt_ge_cases i 8) as [L1|L1]. specialize (Q i ltac:(lia)). lra. destruct (Nat.lt_ge_cases i 11) as [L2|L2].
 - assert (S: Rabs (f t i)<=/c). { assert (i=8\/i=9\/i=10)%nat as [->|[->| ->]] by lia; rewrite ?Ka,?Kb,?Ks; now apply Kn. } lra.
 - rewrite (mst f A B Hf HAB t i Ht) by lia. rewrite E by auto. specialize (Hx i Hi). lra. Qed.
Definition mo := fl 14 p_pl oq_.
Lemma mo_s x A B : Inv x -> svq (mo x) A B. Proof. intro I. exact (fl_sv 14 p_pl oq_ Oq_ Oqo Pq_ Inv AP26 x A B I). Qed.
Lemma mo_0 x : Inv x -> eqd 14 (mo x 0) x. Proof. intro I. exact (fl_0 14 p_pl oq_ Oq_ Oqo Pq_ Inv AP26 x I). Qed.
Theorem mo_cont R0 T : 0<=R0 -> 0<T -> exists L, 0<=L /\ forall x y D, Inv x -> Inv y -> (forall i, (i<14)%nat -> Rabs (x i)<=R0) -> (forall i, (i<14)%nat -> Rabs (y i)<=R0) -> 0<=D -> (forall i, (i<14)%nat -> Rabs (x i-y i)<=D) ->
 forall t, -T<=t<=T -> forall i, (i<14)%nat -> Rabs (mo x t i-mo y t i)<=L*D.
Proof. exact (fl_cont 14 p_pl oq_ Oq_ Oqo Pq_ Inv AP26 R0 T). Qed.
Lemma mo_d x t i : Inv x -> (i<14)%nat -> is_derive (fun t => mo x t i) t (dq (mo x t) i).
Proof. intros I Hi. apply (svq_1 (mo x) (t-1) (t+1) (mo_s x _ _ I)); auto. lra. Qed.
Lemma T_ t : -(Rabs t+1)<t<Rabs t+1 /\ -(Rabs t+1)<0<Rabs t+1. Proof. pose proof (Rle_abs t). pose proof (Rle_abs (-t)). rewrite Rabs_Ropp in *. pose proof (Rabs_pos t). lra. Qed.
Lemma mo_dist x t : Inv x -> c<=nr (mo x t 0%nat) (mo x t 1%nat) /\ c<=nr (mo x t 2%nat) (mo x t 3%nat) /\ c<=nr (mo x t 0%nat-mo x t 2%nat) (mo x t 1%nat-mo x t 3%nat) /\ (2<=Rabs t -> c*(1+Rabs t)<=nr (mo x t 0%nat) (mo x t 1%nat) /\ c*(1+Rabs t)<=nr (mo x t 2%nat) (mo x t 3%nat) /\ c*(1+Rabs t)<=nr (mo x t 0%nat-mo x t 2%nat) (mo x t 1%nat-mo x t 3%nat)) /\
 (forall i, (i<4)%nat -> Rabs (mo x t i)<=K*(1+Rabs t)) /\ (forall i, (4<=i<8)%nat -> Rabs (mo x t i)<=K).
Proof. intro I. destruct (T_ t) as [H1 H2]. exact (dist_ x (mo x) _ _ I (mo_s x _ _ I) H2 (mo_0 x I) t H1). Qed.
Lemma mo_k x t : Inv x -> mo x t 8%nat = /nr (mo x t 0%nat) (mo x t 1%nat) /\ mo x t 9%nat = /nr (mo x t 2%nat) (mo x t 3%nat) /\ mo x t 10%nat = /nr (mo x t 0%nat-mo x t 2%nat) (mo x t 1%nat-mo x t 3%nat) /\ mo x t 11%nat = eps*m1 /\ mo x t 12%nat = eps*m2 /\ mo x t 13%nat = eps*m3.
Proof. intro I. destruct (T_ t) as [H1 H2]. destruct (inv0 x (mo x) I (mo_0 x I)) as [C G]. destruct (nq (mo x) _ _ (mo_s x _ _ I) H2 C t H1) as [[_ Ka] [[_ Kb] [_ Ks]]]. pose proof (mo_s x (-(Rabs t+1)) (Rabs t+1) I) as Hs. pose proof (mst (mo x) _ _ Hs H2 t 11%nat H1 ltac:(lia)) as q1. pose proof (mst (mo x) _ _ Hs H2 t 12%nat H1 ltac:(lia)) as q2. pose proof (mst (mo x) _ _ Hs H2 t 13%nat H1 ltac:(lia)) as q3. rewrite q1,q2,q3. tauto. Qed.
(* les vitesses finales *)
Lemma taux_av x s t i : Inv x -> 2<=s<=t -> (4<=i<8)%nat -> Rabs (mo x t i-mo x s i)<=K/s.
Proof. intros I Hs Hi. destruct (proj2 (av_ x (mo x) (-1) (t+1) I (mo_s x _ _ I) ltac:(lra) (mo_0 x I)) s t Hs ltac:(lra)) as [X1 [X2 [X3 X4]]]. do 8 (destruct i as [|i]; [first [assumption|lia]|]); lia. Qed.
Lemma taux_ap x s t i : Inv x -> 2<=s<=t -> (4<=i<8)%nat -> Rabs (mo x (-t) i-mo x (-s) i)<=K/s.
Proof. intros I Hs Hi. destruct (proj2 (ap_ x (mo x) (-(t+1)) 1 I (mo_s x _ _ I) ltac:(lra) (mo_0 x I)) s t Hs ltac:(lra)) as [X1 [X2 [X3 X4]]]. cbv beta in *.
 assert (Z: forall a b, Rabs (-a--b)<=K/s -> Rabs (a-b)<=K/s) by (intros a b H; rewrite <- Rabs_Ropp; replace (-(a-b)) with (-a--b) by ring; auto). do 8 (destruct i as [|i]; [first [now apply Z|lia]|]); lia. Qed.
Definition vf x i := li (fun t => mo x t i). Definition vp x i := li (fun t => mo x (-t) i).
Lemma vf_ x s i : Inv x -> 2<=s -> (4<=i<8)%nat -> Rabs (vf x i-mo x s i)<=K/s.
Proof. intros I Hs Hi. apply (li_ (fun t => mo x t i) K HK); auto. intros a b Hab. now apply taux_av. Qed.
Lemma vp_ x s i : Inv x -> 2<=s -> (4<=i<8)%nat -> Rabs (vp x i-mo x (-s) i)<=K/s.
Proof. intros I Hs Hi. apply (li_ (fun t => mo x (-t) i) K HK); auto. intros a b Hab. now apply taux_ap. Qed.
Lemma vborne x i : Inv x -> (4<=i<8)%nat -> Rabs (vf x i)<=2*K /\ Rabs (vp x i)<=2*K.
Proof. intros I Hi. pose proof (vf_ x 2 i I ltac:(lra) Hi) as A. pose proof (vp_ x 2 i I ltac:(lra) Hi) as B. destruct (mo_dist x 2 I) as [_ [_ [_ [_ [_ C]]]]]. destruct (mo_dist x (Ropp 2) I) as [_ [_ [_ [_ [_ D]]]]]. specialize (C i Hi). specialize (D i Hi). split.
 replace (vf x i) with ((vf x i-mo x 2 i)+mo x 2 i) by ring. eapply Rle_trans. apply Rabs_triang. lra. replace (vp x i) with ((vp x i-mo x (Ropp 2) i)+mo x (Ropp 2) i) by ring. eapply Rle_trans. apply Rabs_triang. lra. Qed.
Theorem v_cont R0 h : 0<=R0 -> 0<h -> exists d, 0<d /\ forall x y, Inv x -> Inv y -> (forall i, (i<14)%nat -> Rabs (x i)<=R0) -> (forall i, (i<14)%nat -> Rabs (y i)<=R0) -> (forall i, (i<14)%nat -> Rabs (x i-y i)<=d) ->
 forall i, (4<=i<8)%nat -> Rabs (vf x i-vf y i)<=h /\ Rabs (vp x i-vp y i)<=h.
Proof. intros H0 Hh. set (s := 2+3*K/h). assert (K1: 0<=3*K/h) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; auto]). assert (Hs: 2<=s) by (unfold s; lra). assert (Ks: K/s<=h/3). { apply Rmult_le_reg_r with s. lra. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. unfold s. replace (h/3*(2+3*K/h)) with (2*h/3+K) by (field; lra). lra. }
 destruct (mo_cont R0 s H0 ltac:(lra)) as [L [L0 HL]]. assert (d0: 0<h/(3*(L+1))) by (apply Rdiv_lt_0_compat; lra). exists (h/(3*(L+1))). split; auto. intros x y Ix Iy Bx By D i Hi. assert (Ld: L*(h/(3*(L+1)))<=h/3). { replace (h/3) with ((L+1)*(h/(3*(L+1)))) by (field; lra). apply Rmult_le_compat_r; lra. }
 pose proof (HL x y _ Ix Iy Bx By (Rlt_le _ _ d0) D s ltac:(lra) i ltac:(lia)) as M1_. pose proof (HL x y _ Ix Iy Bx By (Rlt_le _ _ d0) D (-s) ltac:(lra) i ltac:(lia)) as M2_.
 pose proof (vf_ x s i Ix Hs Hi) as A1. pose proof (vf_ y s i Iy Hs Hi) as A2. pose proof (vp_ x s i Ix Hs Hi) as A3. pose proof (vp_ y s i Iy Hs Hi) as A4. rewrite Rabs_minus_sym in A2,A4. replace h with (h/3+h/3+h/3) by field. split.
 replace (vf x i-vf y i) with ((vf x i-mo x s i)+(mo x s i-mo y s i)+(mo y s i-vf y i)) by ring. apply ab2; [apply ab2|]; lra. replace (vp x i-vp y i) with ((vp x i-mo x (-s) i)+(mo x (-s) i-mo y (-s) i)+(mo y (-s) i-vp y i)) by ring. apply ab2; [apply ab2|]; lra. Qed.
(* les positions divisees par le temps *)
Lemma pos_f x i : Inv x -> (i<4)%nat -> forall h, 0<h -> exists T, 2<=T /\ forall t, T<=t -> Rabs (mo x t i/t-vf x (i+4)%nat)<=h.
Proof. intros I Hi. apply (moy (fun t => mo x t i) (fun t => mo x t (i+4)%nat) (vf x (i+4)%nat) K HK). - intros t Ht. pose proof (mo_d x t i I ltac:(lia)) as D. do 4 (destruct i as [|i]; [exact D|]). lia. - intros t Ht. apply vf_; auto. lia. Qed.
Lemma pos_p x i : Inv x -> (i<4)%nat -> forall h, 0<h -> exists T, 2<=T /\ forall t, T<=t -> Rabs (mo x (-t) i/(-t)-vp x (i+4)%nat)<=h.
Proof. intros I Hi h Hh. destruct (moy (fun t => -mo x (-t) i) (fun t => mo x (-t) (i+4)%nat) (vp x (i+4)%nat) K HK) with (h:=h) as [T [T2 H]]; auto. - intros t Ht. apply (dneg2 (fun t => mo x t i)). pose proof (mo_d x (-t) i I ltac:(lia)) as D. do 4 (destruct i as [|i]; [exact D|]). lia. - intros t Ht. apply vp_; auto. lia.
 - exists T. split; auto. intros t Ht. specialize (H t Ht). cbv beta in H. replace (mo x (-t) i/(-t)) with (-mo x (-t) i/t) by (field; lra). exact H. Qed.
(* l'energie *)
Notation MM := (m1+m2+m3).
Definition kin (w1 w2 u1 u2:R) := m1*((w1-(m1*w1+m3*u1)/MM)^2+(w2-(m1*w2+m3*u2)/MM)^2)+m2*(((m1*w1+m3*u1)/MM)^2+((m1*w2+m3*u2)/MM)^2)+m3*((u1-(m1*w1+m3*u1)/MM)^2+(u2-(m1*w2+m3*u2)/MM)^2).
Definition Hq (x:vec) := kin (x 4%nat) (x 5%nat) (x 6%nat) (x 7%nat)-2*eps*(m1*m2*x 8%nat+m2*m3*x 9%nat+m1*m3*x 10%nat).
Lemma Hq_c x t : Inv x -> Hq (mo x t) = Hq x.
Proof. intro I. assert (C: Hq (mo x t) = Hq (mo x 0)). { destruct (T_ t) as [H1 H2]. apply (cst0 (fun t => Hq (mo x t)) (-(Rabs t+1)) (Rabs t+1) H2); auto. intros s _. pose proof (fun i Hi => mo_d x s i I Hi) as D. destruct (mo_k x s I) as [_ [_ [_ [g1 [g2 g3]]]]]. pose proof (D 4%nat ltac:(lia)) as D4. pose proof (D 5%nat ltac:(lia)) as D5. pose proof (D 6%nat ltac:(lia)) as D6. pose proof (D 7%nat ltac:(lia)) as D7. pose proof (D 8%nat ltac:(lia)) as D8. pose proof (D 9%nat ltac:(lia)) as D9. pose proof (D 10%nat ltac:(lia)) as D10. clear D. cbn [dq] in *. rewrite g1,g2,g3 in *.
   pose proof (is_derive_unique (fun r:R => mo x r 4%nat) s _ D4) as U4. pose proof (is_derive_unique (fun r:R => mo x r 5%nat) s _ D5) as U5. pose proof (is_derive_unique (fun r:R => mo x r 6%nat) s _ D6) as U6. pose proof (is_derive_unique (fun r:R => mo x r 7%nat) s _ D7) as U7. pose proof (is_derive_unique (fun r:R => mo x r 8%nat) s _ D8) as U8. pose proof (is_derive_unique (fun r:R => mo x r 9%nat) s _ D9) as U9. pose proof (is_derive_unique (fun r:R => mo x r 10%nat) s _ D10) as U10.
   assert (Ge: forall k4 k5 k6 k7 k8 k9 k10:R->R, ex_derive k4 s -> ex_derive k5 s -> ex_derive k6 s -> ex_derive k7 s -> ex_derive k8 s -> ex_derive k9 s -> ex_derive k10 s -> is_derive (fun s => kin (k4 s) (k5 s) (k6 s) (k7 s)-2*eps*(m1*m2*k8 s+m2*m3*k9 s+m1*m3*k10 s)) s
     (2*(m1*((k4 s-(m1*k4 s+m3*k6 s)/MM)*(Derive k4 s-(m1*Derive k4 s+m3*Derive k6 s)/MM)+(k5 s-(m1*k5 s+m3*k7 s)/MM)*(Derive k5 s-(m1*Derive k5 s+m3*Derive k7 s)/MM))+m2*((m1*k4 s+m3*k6 s)/MM*((m1*Derive k4 s+m3*Derive k6 s)/MM)+(m1*k5 s+m3*k7 s)/MM*((m1*Derive k5 s+m3*Derive k7 s)/MM))+m3*((k6 s-(m1*k4 s+m3*k6 s)/MM)*(Derive k6 s-(m1*Derive k4 s+m3*Derive k6 s)/MM)+(k7 s-(m1*k5 s+m3*k7 s)/MM)*(Derive k7 s-(m1*Derive k5 s+m3*Derive k7 s)/MM)))-2*eps*(m1*m2*Derive k8 s+m2*m3*Derive k9 s+m1*m3*Derive k10 s))).
   { intros. unfold kin. evar_last. auto_derive. repeat split; auto. reflexivity. change (Derive (fun x0 => k4 x0) s) with (Derive k4 s). change (Derive (fun x0 => k5 x0) s) with (Derive k5 s). change (Derive (fun x0 => k6 x0) s) with (Derive k6 s). change (Derive (fun x0 => k7 x0) s) with (Derive k7 s). change (Derive (fun x0 => k8 x0) s) with (Derive k8 s). change (Derive (fun x0 => k9 x0) s) with (Derive k9 s). change (Derive (fun x0 => k10 x0) s) with (Derive k10 s). field. lra. }
   assert (Fi := Ge (fun s => mo x s 4%nat) (fun s => mo x s 5%nat) (fun s => mo x s 6%nat) (fun s => mo x s 7%nat) (fun s => mo x s 8%nat) (fun s => mo x s 9%nat) (fun s => mo x s 10%nat) ltac:(eexists; exact D4) ltac:(eexists; exact D5) ltac:(eexists; exact D6) ltac:(eexists; exact D7) ltac:(eexists; exact D8) ltac:(eexists; exact D9) ltac:(eexists; exact D10)). cbv beta in Fi. rewrite U4,U5,U6,U7,U8,U9,U10 in Fi.
   evar_last. exact Fi. field. lra. }
 rewrite C. pose proof (mo_0 x I) as E. unfold Hq. now rewrite !E by lia. Qed.
Lemma lim_kin (a b c0 d:nat->R) (la lb lc ld:R) : is_lim_seq a la -> is_lim_seq b lb -> is_lim_seq c0 lc -> is_lim_seq d ld -> is_lim_seq (fun n => kin (a n) (b n) (c0 n) (d n)) (kin la lb lc ld).
Proof. intros Ha Hb Hc' Hd. assert (Sq: forall (u:nat->R) (l:R), is_lim_seq u l -> is_lim_seq (fun n => u n^2) (l^2)). { intros u l H. apply (is_lim_seq_ext (fun n => u n*u n)). intro; ring. replace (l^2) with (l*l) by ring. now apply is_lim_seq_mult'. }
 assert (Cs: forall k (u:nat->R) (l:R), is_lim_seq u l -> is_lim_seq (fun n => k*u n) (k*l)) by (intros; apply is_lim_seq_mult'; [apply is_lim_seq_const|auto]). assert (Li: forall (u v:nat->R) (l l':R), is_lim_seq u l -> is_lim_seq v l' -> is_lim_seq (fun n => (m1*u n+m3*v n)/MM) ((m1*l+m3*l')/MM)) by (intros; unfold Rdiv; apply is_lim_seq_mult'; [apply is_lim_seq_plus'; now apply Cs|apply is_lim_seq_const]).
 pose proof (Li _ _ _ _ Ha Hc') as Q1. pose proof (Li _ _ _ _ Hb Hd) as Q2. unfold kin. apply is_lim_seq_plus'. apply is_lim_seq_plus'; apply Cs; apply is_lim_seq_plus'; apply Sq; auto; now apply is_lim_seq_minus'. apply Cs; apply is_lim_seq_plus'; apply Sq; now apply is_lim_seq_minus'. Qed.
Lemma lim_inv (g:nat->R) l C : 0<=C -> (forall n, (2<=n)%nat -> Rabs (g n-l)<=C/INR n) -> is_lim_seq g l.
Proof. intros HC H. apply is_lim_seq_spec. intros [e e0]. destruct (nfloor_ex (C/e)) as [n [_ Hn]]. apply Rmult_le_pos; [auto|apply Rlt_le,Rinv_0_lt_compat; auto]. exists (n+2)%nat. intros m Hm. simpl. eapply Rle_lt_trans. apply H. lia. assert (Q: INR n+2<=INR m). { apply le_INR in Hm. rewrite plus_INR in Hm. simpl (INR 2) in Hm. lra. } pose proof (pos_INR n). apply Rmult_lt_reg_r with (INR m). lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. apply Rmult_lt_compat_r with (r:=e) in Hn; auto. unfold Rdiv in Hn. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in Hn by lra. nra. Qed.
Lemma I2n n : (2<=n)%nat -> 2<=INR n. Proof. intro H. apply le_INR in H. simpl in H. lra. Qed.
Lemma k_lim x : Inv x -> forall t, 2<=Rabs t -> Rabs (kin (mo x t 4%nat) (mo x t 5%nat) (mo x t 6%nat) (mo x t 7%nat)-Hq x)<=2*eps*(m1*m2+m2*m3+m1*m3)*/c/Rabs t.
Proof. intros I t Ht. pose proof (Hq_c x t I) as E. unfold Hq at 1 in E. destruct (mo_dist x t I) as [_ [_ [_ [D _]]]]. destruct (D Ht) as [D1 [D2 D3]]. destruct (mo_k x t I) as [k8 [k9 [k10 _]]]. set (S := kin (mo x t 4%nat) (mo x t 5%nat) (mo x t 6%nat) (mo x t 7%nat)) in *. replace (S-Hq x) with (2*eps*(m1*m2*mo x t 8%nat+m2*m3*mo x t 9%nat+m1*m3*mo x t 10%nat)) by lra.
 assert (Kn: forall n, c*(1+Rabs t)<=n -> 0</n<=/c*/Rabs t). { intros n Hn. assert (0<c*(1+Rabs t)) by (apply Rmult_lt_0_compat; lra). split. apply Rinv_0_lt_compat. lra. rewrite <- Rinv_mult. apply Rinv_le_contravar. apply Rmult_lt_0_compat; lra. eapply Rle_trans; [|exact Hn]. apply Rmult_le_compat_l; lra. }
 pose proof (Kn _ D1) as K1. pose proof (Kn _ D2) as K2. pose proof (Kn _ D3) as K3. rewrite <- k8 in K1. rewrite <- k9 in K2. rewrite <- k10 in K3. assert (a12: 0<m1*m2) by now apply Rmult_lt_0_compat. assert (a23: 0<m2*m3) by now apply Rmult_lt_0_compat. assert (a13: 0<m1*m3) by now apply Rmult_lt_0_compat. set (Y := /c*/Rabs t) in *.
 assert (T1: 0<=m1*m2*mo x t 8%nat<=m1*m2*Y) by (split; [apply Rmult_le_pos|apply Rmult_le_compat_l]; lra). assert (T2: 0<=m2*m3*mo x t 9%nat<=m2*m3*Y) by (split; [apply Rmult_le_pos|apply Rmult_le_compat_l]; lra). assert (T3: 0<=m1*m3*mo x t 10%nat<=m1*m3*Y) by (split; [apply Rmult_le_pos|apply Rmult_le_compat_l]; lra).
 replace (2*eps*(m1*m2+m2*m3+m1*m3)*/c/Rabs t) with (2*eps*(m1*m2*Y+m2*m3*Y+m1*m3*Y)) by (unfold Y,Rdiv; ring). rewrite Rabs_right. apply Rmult_le_compat_l; lra. apply Rle_ge. apply Rmult_le_pos; lra. Qed.
Theorem energie x : Inv x -> kin (vf x 4%nat) (vf x 5%nat) (vf x 6%nat) (vf x 7%nat) = Hq x /\ kin (vp x 4%nat) (vp x 5%nat) (vp x 6%nat) (vp x 7%nat) = Hq x.
Proof. intro I. set (C := 2*eps*(m1*m2+m2*m3+m1*m3)*/c). assert (C0: 0<=C). { unfold C. apply Rmult_le_pos; [|apply Rlt_le,Rinv_0_lt_compat; auto]. apply Rmult_le_pos. lra. assert (0<m1*m2) by now apply Rmult_lt_0_compat. assert (0<m2*m3) by now apply Rmult_lt_0_compat. assert (0<m1*m3) by now apply Rmult_lt_0_compat. lra. }
 assert (U: forall g l1 l2, is_lim_seq g (Finite l1) -> is_lim_seq g (Finite l2) -> l1 = l2). { intros g l1 l2 H1 H2. apply is_lim_seq_unique in H1. apply is_lim_seq_unique in H2. rewrite H1 in H2. now inversion H2. } split.
 - apply (U (fun n => kin (mo x (INR n) 4%nat) (mo x (INR n) 5%nat) (mo x (INR n) 6%nat) (mo x (INR n) 7%nat))).
   + apply lim_kin; apply (lim_inv _ _ K HK); intros n Hn; rewrite Rabs_minus_sym; apply vf_; auto; try lia; now apply I2n.
   + apply (lim_inv _ _ C C0). intros n Hn. pose proof (I2n n Hn). pose proof (k_lim x I (INR n)) as H1. rewrite (Rabs_right (INR n)) in H1 by lra. apply H1. lra.
 - apply (U (fun n => kin (mo x (-INR n) 4%nat) (mo x (-INR n) 5%nat) (mo x (-INR n) 6%nat) (mo x (-INR n) 7%nat))).
   + apply lim_kin; apply (lim_inv _ _ K HK); intros n Hn; rewrite Rabs_minus_sym; apply vp_; auto; try lia; now apply I2n.
   + apply (lim_inv _ _ C C0). intros n Hn. pose proof (I2n n Hn). pose proof (k_lim x I (-INR n)) as H1. rewrite Rabs_Ropp,(Rabs_right (INR n)) in H1 by lra. apply H1. lra. Qed.
(* les vitesses finales sont proches de celles que l'on a predites *)
Section Pred.
Variable eta : R. Hypothesis Heta : 0<eta. Variables Prf Prp : R->R->R->R->R->R->R->R->R->R->Prop.
Definition Pres T0 (w1 w2 u1 u2:R->R) q1 q2 q3 q4 := forall t, 2<=t<T0 -> Rabs (w1 t-q1)<=eta /\ Rabs (w2 t-q2)<=eta /\ Rabs (u1 t-q3)<=eta /\ Rabs (u2 t-q4)<=eta.
Hypothesis Av2 : forall P1 P2 W1 W2 be be', Fam P1 P2 W1 W2 be be' -> forall T0 a1 a2 b1 b2 w1 w2 u1 u2, Sol m1 m2 m3 eps T0 a1 a2 b1 b2 w1 w2 u1 u2 -> Dep eps P1 P2 W1 W2 be be' a1 a2 b1 b2 w1 w2 u1 u2 -> exists q1 q2 q3 q4, Prf P1 P2 W1 W2 be be' q1 q2 q3 q4 /\ Pres T0 w1 w2 u1 u2 q1 q2 q3 q4.
Hypothesis Pa2 : forall P1 P2 W1 W2 be be', Fam P1 P2 W1 W2 be be' -> forall T0 a1 a2 b1 b2 w1 w2 u1 u2, Sol m3 m2 m1 eps T0 a1 a2 b1 b2 w1 w2 u1 u2 -> Dep eps (-W1) (-W2) (-P1) (-P2) (-be') (-be) a1 a2 b1 b2 w1 w2 u1 u2 -> exists q1 q2 q3 q4, Prp P1 P2 W1 W2 be be' q1 q2 q3 q4 /\ Pres T0 w1 w2 u1 u2 q1 q2 q3 q4.
Theorem predites P1 P2 W1 W2 be be' : Fam P1 P2 W1 W2 be be' -> let x := etat P1 P2 W1 W2 be be' in
 (exists q1 q2 q3 q4, Prf P1 P2 W1 W2 be be' q1 q2 q3 q4 /\ Rabs (vf x 4%nat-q1)<=2*eta /\ Rabs (vf x 5%nat-q2)<=2*eta /\ Rabs (vf x 6%nat-q3)<=2*eta /\ Rabs (vf x 7%nat-q4)<=2*eta) /\
 (exists q1 q2 q3 q4, Prp P1 P2 W1 W2 be be' q1 q2 q3 q4 /\ Rabs (-vp x 6%nat-q1)<=2*eta /\ Rabs (-vp x 7%nat-q2)<=2*eta /\ Rabs (-vp x 4%nat-q3)<=2*eta /\ Rabs (-vp x 5%nat-q4)<=2*eta).
Proof. intros F x. assert (I: Inv x) by (exists P1,P2,W1,W2,be,be'; split; auto; intros i _; reflexivity). set (s := 2+K/eta). assert (K1: 0<=K/eta) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; auto]). assert (Hs: 2<=s) by (unfold s; lra).
 assert (Ks: K/s<=eta). { apply Rmult_le_reg_r with s. lra. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. unfold s. replace (eta*(2+K/eta)) with (2*eta+K) by (field; lra). lra. }
 pose proof (mo_s x (-(s+1)) (s+1) I) as S0. assert (H0: -(s+1)<0<s+1) by lra. pose proof (mo_0 x I) as E0. destruct (inv0 x (mo x) I E0) as [C G].
 assert (Z: forall a b q, Rabs (a-b)<=K/s -> Rabs (b-q)<=eta -> Rabs (a-q)<=2*eta). { intros a b q H1 H2. replace (a-q) with ((a-b)+(b-q)) by ring. eapply Rle_trans. apply Rabs_triang. lra. } split.
 - destruct (Av2 P1 P2 W1 W2 be be' F _ _ _ _ _ _ _ _ _ (av m1 m2 m3 eps (mo x) _ _ S0 H0 C G)) as [q1 [q2 [q3 [q4 [Q1 Q2]]]]]. unfold Dep. rewrite !E0 by lia. unfold x. cbn [etat]. auto 10. destruct (Q2 s ltac:(lra)) as [X1 [X2 [X3 X4]]]. cbv beta in *. exists q1,q2,q3,q4. split; auto. repeat split; eapply Z; try eassumption; apply vf_; auto; lia.
 - destruct (Pa2 P1 P2 W1 W2 be be' F _ _ _ _ _ _ _ _ _ (ap m1 m2 m3 eps (mo x) _ _ S0 H0 C G)) as [q1 [q2 [q3 [q4 [Q1 Q2]]]]]. unfold Dep. replace (-0) with 0 by ring. rewrite !E0 by lia. unfold x. cbn [etat]. repeat split; ring. destruct (Q2 s ltac:(lra)) as [X1 [X2 [X3 X4]]]. cbv beta in *. exists q1,q2,q3,q4. split; auto.
   assert (N: forall i, (4<=i<8)%nat -> Rabs (-vp x i--mo x (-s) i)<=K/s). { intros i Hi. replace (-vp x i--mo x (-s) i) with (-(vp x i-mo x (-s) i)) by ring. rewrite Rabs_Ropp. now apply vp_. } repeat split; eapply Z; try eassumption; apply N; lia. Qed.
End Pred.
End Fam.
