(* Point fixe dans une boite de R^3 : methode de Newton simplifiee, contraction de rapport 1/2. *)
From Coq Require Import Reals ZArith Lra Lia Psatz. From Coquelicot Require Import Coquelicot.
Require Import SuiteM FlotM.
Open Scope R_scope.
Inductive tr := I1|I2|I3.
Definition s3 (f:tr->R) := f I1+f I2+f I3.
Definition dl (i j:tr) := match i,j with I1,I1|I2,I2|I3,I3 => 1 | _,_ => 0 end.
Definition det3 (C:tr->tr->R) := C I1 I1*(C I2 I2*C I3 I3-C I2 I3*C I3 I2)-C I1 I2*(C I2 I1*C I3 I3-C I2 I3*C I3 I1)+C I1 I3*(C I2 I1*C I3 I2-C I2 I2*C I3 I1).
Lemma inj3 C f : det3 C<>0 -> (forall i, s3 (fun k => C i k*f k) = 0) -> forall k, f k = 0.
Proof. intros D H. pose proof (H I1) as h1. pose proof (H I2) as h2. pose proof (H I3) as h3. unfold s3 in *. unfold det3 in D.
 intros [| |]; apply Rmult_eq_reg_l with (det3 C); auto; rewrite Rmult_0_r; unfold det3.
 - transitivity ((C I2 I2*C I3 I3-C I2 I3*C I3 I2)*(C I1 I1*f I1+C I1 I2*f I2+C I1 I3*f I3)-(C I1 I2*C I3 I3-C I1 I3*C I3 I2)*(C I2 I1*f I1+C I2 I2*f I2+C I2 I3*f I3)+(C I1 I2*C I2 I3-C I1 I3*C I2 I2)*(C I3 I1*f I1+C I3 I2*f I2+C I3 I3*f I3)). ring. rewrite h1,h2,h3. ring.
 - transitivity (-(C I2 I1*C I3 I3-C I2 I3*C I3 I1)*(C I1 I1*f I1+C I1 I2*f I2+C I1 I3*f I3)+(C I1 I1*C I3 I3-C I1 I3*C I3 I1)*(C I2 I1*f I1+C I2 I2*f I2+C I2 I3*f I3)-(C I1 I1*C I2 I3-C I1 I3*C I2 I1)*(C I3 I1*f I1+C I3 I2*f I2+C I3 I3*f I3)). ring. rewrite h1,h2,h3. ring.
 - transitivity ((C I2 I1*C I3 I2-C I2 I2*C I3 I1)*(C I1 I1*f I1+C I1 I2*f I2+C I1 I3*f I3)-(C I1 I1*C I3 I2-C I1 I2*C I3 I1)*(C I2 I1*f I1+C I2 I2*f I2+C I2 I3*f I3)+(C I1 I1*C I2 I2-C I1 I2*C I2 I1)*(C I3 I1*f I1+C I3 I2*f I2+C I3 I3*f I3)). ring. rewrite h1,h2,h3. ring. Qed.
Section PF.
Variable Phi:(tr->R)->tr->R. Variable C:tr->tr->R. Variable e:tr->R.
Hypothesis E0 : forall i, 0<e i. Hypothesis D : det3 C<>0.
Definition boite (q:tr->R) := forall i, Rabs (q i)<=e i.
Hypothesis H0 : forall i, Rabs (s3 (fun k => C i k*Phi (fun _ => 0) k))<=e i/2.
Hypothesis HS : forall q q', boite q -> boite q' -> exists S:tr->tr->R, (forall k, Phi q k-Phi q' k = s3 (fun j => S k j*(q j-q' j))) /\ (forall i, s3 (fun j => Rabs (dl i j-s3 (fun k => C i k*S k j))*e j)<=e i/2).
Definition Nw (q:tr->R) : tr->R := fun i => q i-s3 (fun k => C i k*Phi q k).
Lemma contr q q' m : boite q -> boite q' -> 0<=m -> (forall j, Rabs (q j-q' j)<=m*e j) -> forall i, Rabs (Nw q i-Nw q' i)<=m*e i/2.
Proof. intros B B' M H i. destruct (HS q q' B B') as [S [E K]].
 assert (X: Nw q i-Nw q' i = s3 (fun j => (dl i j-s3 (fun k => C i k*S k j))*(q j-q' j))).
 { unfold Nw. transitivity (s3 (fun j => dl i j*(q j-q' j))-s3 (fun k => C i k*(Phi q k-Phi q' k))). unfold s3,dl; destruct i; ring. rewrite (E I1),(E I2),(E I3) || idtac. unfold s3 at 2. rewrite !E. unfold s3. ring. }
 rewrite X. specialize (K i). unfold s3 in K |- *. set (a1 := dl i I1-_) in *. set (a2 := dl i I2-_) in *. set (a3 := dl i I3-_) in *.
 eapply Rle_trans; [apply Rabs_triang|]. eapply Rle_trans; [apply Rplus_le_compat_r,Rabs_triang|]. rewrite !Rabs_mult.
 pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos a1) (H I1)). pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos a2) (H I2)). pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos a3) (H I3)).
 apply Rmult_le_compat_l with (r := m) in K; auto. lra. Qed.
Fixpoint u (n:nat) : tr->R := match n with O => fun _ => 0 | S n => Nw (u n) end.
Lemma pw n : 0</2^n. Proof. apply Rinv_0_lt_compat,pow_lt. lra. Qed.
Lemma suite n : (forall i, Rabs (u n i)<=e i*(1-/2^n)) /\ (forall i, Rabs (u (S n) i-u n i)<=e i*/2^(S n)).
Proof. induction n as [|n [IH1 IH2]].
 - split; intro i. simpl. rewrite Rabs_R0,Rinv_1. lra. simpl. unfold Nw. rewrite Rminus_0_l,Rminus_0_r,Rabs_Ropp. rewrite Rmult_1_r. specialize (H0 i). unfold Rdiv in H0. exact H0.
 - assert (B1: forall i, Rabs (u (S n) i)<=e i*(1-/2^S n)). { intro i. replace (u (S n) i) with (u n i+(u (S n) i-u n i)) by ring. eapply Rle_trans; [apply Rabs_triang|]. specialize (IH1 i). specialize (IH2 i). assert (/2^n = 2*/2^S n). { simpl. field. apply pow_nonzero; lra. } rewrite H in IH1. lra. }
   split; auto. intro i. change (Rabs (Nw (u (S n)) i-Nw (u n) i)<=e i*/2^S (S n)).
   assert (bb: forall m, (forall i, Rabs (u m i)<=e i*(1-/2^m)) -> boite (u m)). { intros m Hm j. eapply Rle_trans; [apply Hm|]. pose proof (pw m). pose proof (E0 j). rewrite <- (Rmult_1_r (e j)) at 2. apply Rmult_le_compat_l; lra. }
   eapply Rle_trans; [apply (contr (u (S n)) (u n) (/2^S n) (bb _ B1) (bb _ IH1) (Rlt_le _ _ (pw _)))|]. intro j. rewrite Rmult_comm. apply IH2. apply Req_le. change (2^S (S n)) with (2*2^S n). field. apply pow_nonzero; lra. Qed.
Lemma ub n : boite (u n). Proof. intro j. eapply Rle_trans; [apply suite|]. pose proof (pw n). pose proof (E0 j). rewrite <- (Rmult_1_r (e j)) at 2. apply Rmult_le_compat_l; lra. Qed.
Lemma ecartu n k i : Rabs (u (n+k)%nat i-u n i)<=e i*(/2^n-/2^(n+k)).
Proof. induction k as [|k IH]. rewrite Nat.add_0_r. unfold Rminus. rewrite !Rplus_opp_r,Rabs_R0. lra. rewrite Nat.add_succ_r. replace (u (S (n+k)) i-u n i) with ((u (S (n+k)) i-u (n+k)%nat i)+(u (n+k)%nat i-u n i)) by ring. eapply Rle_trans; [apply Rabs_triang|].
 pose proof (proj2 (suite (n+k)) i) as K. assert (/2^(n+k) = 2*/2^S (n+k)). { simpl. field. apply pow_nonzero; lra. } rewrite H in IH. lra. Qed.
Lemma ecartu' n m i : (n<=m)%nat -> Rabs (u m i-u n i)<=e i*/2^n.
Proof. intro H. replace m with (n+(m-n))%nat by lia. eapply Rle_trans; [apply ecartu|]. apply Rmult_le_compat_l. apply Rlt_le,E0. pose proof (pw (n+(m-n))). lra. Qed.
Lemma petit eps : 0<eps -> exists n, /2^n<eps.
Proof. intro H. destruct (pow_lt_1_zero (/2) ltac:(rewrite Rabs_right; lra) eps H) as [n Hn]. exists n. specialize (Hn n ltac:(lia)). rewrite pow_inv in Hn. rewrite Rabs_right in Hn; auto. apply Rle_ge,Rlt_le,pw. Qed.
Lemma lim i : exists l:R, is_lim_seq (fun n => u n i) l.
Proof. assert (X: ex_finite_lim_seq (fun n => u n i)). { apply ex_lim_seq_cauchy_corr. intro eps. pose proof (E0 i) as Ei. destruct (petit (eps/(2*e i))) as [n Hn]. apply Rmult_lt_0_compat. apply eps. apply Rinv_0_lt_compat; lra.
  exists n. intros a b Ha Hb. pose proof (ecartu' n a i Ha). pose proof (ecartu' n b i Hb). replace (u a i-u b i) with ((u a i-u n i)+-(u b i-u n i)) by ring. eapply Rle_lt_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp.
  apply Rmult_lt_compat_l with (r := e i) in Hn; auto. replace (e i*(eps/(2*e i))) with (eps/2) in Hn by (field; lra). lra. }
 destruct X as [l Hl]. now exists l. Qed.
Theorem point_fixe : exists q, boite q /\ forall k, Phi q k = 0.
Proof. destruct (lim I1) as [l1 L1]. destruct (lim I2) as [l2 L2]. destruct (lim I3) as [l3 L3]. set (q := fun i => match i with I1 => l1 | I2 => l2 | I3 => l3 end). assert (L: forall i, is_lim_seq (fun n => u n i) (Finite (q i))) by (intros [| |]; auto).
 assert (Bq: boite q). { intro i. replace (q i) with (q i-0) by ring. apply (lim_borne (fun n => u n i) (q i) 0 (e i) 0 (L i)). intros m _. rewrite Rminus_0_r. apply ub. }
 assert (Dq: forall n i, Rabs (q i-u n i)<=/2^n*e i). { intros n i. rewrite Rmult_comm. apply (lim_borne (fun m => u m i) (q i) (u n i) _ n (L i)). intros m Hm. now apply ecartu'. }
 exists q. split; auto. apply inj3 with C; auto. intro i.
 assert (Z: forall n, Rabs (Nw q i-q i)<=e i*/2^n). { intro n. pose proof (contr q (u n) (/2^n) Bq (ub n) (Rlt_le _ _ (pw n)) (Dq n) i) as K1. pose proof (Dq (S n) i) as K2. change (u (S n) i) with (Nw (u n) i) in K2.
   replace (Nw q i-q i) with ((Nw q i-Nw (u n) i)+-(q i-Nw (u n) i)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. assert (/2^n = 2*/2^S n). { simpl. field. apply pow_nonzero; lra. } rewrite H in *. lra. }
 assert (Z0: Rabs (Nw q i-q i)<=0). { apply Rnot_lt_le. intro A. pose proof (E0 i) as Ei. destruct (petit (Rabs (Nw q i-q i)/e i)) as [n Hn]. apply Rmult_lt_0_compat; auto. now apply Rinv_0_lt_compat.
   apply Rmult_lt_compat_l with (r := e i) in Hn; auto. replace (e i*(Rabs (Nw q i-q i)/e i)) with (Rabs (Nw q i-q i)) in Hn by (field; lra). pose proof (Z n). lra. }
 pose proof (Rabs_pos (Nw q i-q i)). assert (W: Rabs (Nw q i-q i) = 0) by lra. destruct (Req_dec (Nw q i-q i) 0) as [e0|n0]. unfold Nw in e0. lra. apply Rabs_no_R0 in n0. lra. Qed.
End PF.
