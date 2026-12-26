(* Point fixe d'une contraction dans une boite de R^n. *)
From Coq Require Import Reals Lra Lia. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Definition pres (n:nat) (p p':nat->R) (m:R) := forall i, (i<n)%nat -> Rabs (p i-p' i)<=m.
Fixpoint ite (K:(nat->R)->(nat->R)) (p0:nat->R) (n:nat) := match n with O => p0 | S n => K (ite K p0 n) end.
Lemma pow2p j : 0<2^j. Proof. apply pow_lt. lra. Qed.
Section PF.
Variables (n:nat)(K:(nat->R)->(nat->R))(p0:nat->R)(r:R).
Hypothesis r0 : 0<=r.
Hypothesis Ctr : forall p p' m, 0<=m -> pres n p p0 r -> pres n p' p0 r -> pres n p p' m -> pres n (K p) (K p') (m/2).
Hypothesis Dep : pres n (K p0) p0 (r/2).
Notation u := (ite K p0).
Lemma pr0 p : pres n p p 0. Proof. intros i _. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. lra. Qed.
Lemma pr_mon p p' m m' : m<=m' -> pres n p p' m -> pres n p p' m'. Proof. intros H K0 i Hi. pose proof (K0 i Hi). lra. Qed.
Lemma dans_b k : pres n (u k) p0 r.
Proof. induction k as [|k IH]. eapply pr_mon; [exact r0|apply pr0]. intros i Hi. cbn [ite]. pose proof (Ctr (u k) p0 r r0 IH (pr_mon _ _ _ _ r0 (pr0 p0)) IH i Hi) as h1. pose proof (Dep i Hi) as h2. replace (K (u k) i-p0 i) with ((K (u k) i-K p0 i)+(K p0 i-p0 i)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma ecarts j : forall k, pres n (u (j+k)%nat) (u j) (r/2^j).
Proof. induction j as [|j IH]; intro k. cbn. rewrite Rdiv_1. apply dans_b. replace (r/2^(S j)) with ((r/2^j)/2) by (simpl; field; pose proof (pow2p j); lra). cbn [Nat.add ite]. apply Ctr; try apply dans_b; auto. apply Rle_mult_inv_pos; auto. apply pow2p. Qed.
Lemma petit e : 0<e -> exists j, r/2^j<e.
Proof. intro He. destruct (archimed (r/e)) as [H _]. assert (E: exists j, r/e<2^j). { destruct (Pow_x_infinity 2 ltac:(rewrite Rabs_right; lra) (r/e+1)) as [N HN]. exists N. pose proof (HN N ltac:(lia)) as Q. rewrite Rabs_right in Q by (apply Rle_ge,Rlt_le,pow2p). lra. }
 destruct E as [j Hj]. exists j. pose proof (pow2p j) as p. apply Rmult_lt_reg_r with (2^j); auto. replace (r/2^j*2^j) with r by (field; lra). apply Rmult_lt_reg_r with (/e). now apply Rinv_0_lt_compat. replace (e*2^j*/e) with (2^j) by (field; lra). exact Hj. Qed.
Definition lim (i:nat) := real (Lim_seq (fun k => u k i)).
Lemma lim_ok i : (i<n)%nat -> is_lim_seq (fun k => u k i) (lim i).
Proof. intro Hi. unfold lim. apply Lim_seq_correct'. apply ex_lim_seq_cauchy_corr. intro eps. destruct (petit (eps/2) ltac:(destruct eps; simpl; lra)) as [N HN]. exists N. intros a b Ha Hb. pose proof (ecarts N (a-N) i Hi) as h1. pose proof (ecarts N (b-N) i Hi) as h2. replace (N+(a-N))%nat with a in h1 by lia. replace (N+(b-N))%nat with b in h2 by lia.
 replace (u a i-u b i) with ((u a i-u N i)-(u b i-u N i)) by ring. eapply Rle_lt_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. Qed.
Lemma lim_pres j : pres n lim (u j) (r/2^j).
Proof. intros i Hi. apply Rnot_lt_le. intro H. set (e := Rabs (lim i-u j i)-r/2^j). assert (He: 0<e) by (unfold e; lra). pose proof (lim_ok i Hi) as L. apply is_lim_seq_spec in L. destruct (L (mkposreal e He)) as [N HN]. simpl in HN. pose proof (HN (j+N)%nat ltac:(lia)) as h1. pose proof (ecarts j N i Hi) as h2.
 assert (Rabs (lim i-u j i)<=Rabs (u (j+N)%nat i-lim i)+Rabs (u (j+N)%nat i-u j i)). { replace (lim i-u j i) with (-(u (j+N)%nat i-lim i)+(u (j+N)%nat i-u j i)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. } unfold e in h1. lra. Qed.
Theorem point_fixe : exists p, pres n p p0 r /\ forall i, (i<n)%nat -> K p i = p i.
Proof. exists lim. assert (L0: pres n lim p0 r) by (pose proof (lim_pres 0) as Q; cbn in Q; rewrite Rdiv_1 in Q; exact Q). split; auto. intros i Hi. apply Rminus_diag_uniq. apply Rabs_eq_0. apply Rle_antisym; [|apply Rabs_pos]. apply Rnot_lt_le. intro H. destruct (petit _ H) as [j Hj].
 assert (p1: 0<=r/2^j) by (apply Rle_mult_inv_pos; auto; apply pow2p). pose proof (Ctr lim (u j) _ p1 L0 (dans_b j) (lim_pres j) i Hi) as h1. pose proof (lim_pres (S j) i Hi) as h2. cbn [ite] in h2. replace (r/2^(S j)) with ((r/2^j)/2) in h2 by (simpl; field; pose proof (pow2p j); lra).
 assert (Rabs (K lim i-lim i)<=Rabs (K lim i-K (u j) i)+Rabs (lim i-K (u j) i)). { replace (K lim i-lim i) with ((K lim i-K (u j) i)+-(lim i-K (u j) i)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. } lra. Qed.
End PF.
