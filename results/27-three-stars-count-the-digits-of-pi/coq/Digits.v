(* Les decimales de pi. *)
From Coq Require Import Reals ZArith Lra Lia Psatz Machin Ratan. From Coquelicot Require Import Coquelicot. Require Import Bodies Meeting HalfTurn NeverMore Reached PiIrrational. Open Scope R_scope.
Lemma angle_k k : 0</10^k<=1. Proof. assert (P: 1<=10^k) by (apply pow_R1_Rle; lra). split. apply Rinv_0_lt_compat; lra. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. Qed.
Lemma cos_k k : 0<cos (/10^k)<1.
Proof. destruct (angle_k k) as [a b]. pose proof PI2_1 as p. split. apply cos_gt_0; lra. rewrite <- cos_0. apply cos_decreasing_1; lra. Qed.
Theorem light_pos k : 0<light k. Proof. destruct (cos_k k) as [a b]. unfold light. assert (1</cos (/10^k)) by (rewrite <- Rinv_1; apply Rinv_lt_contravar; lra). lra. Qed.
Theorem gap_k k : gap (masses k) = /10^k.
Proof. destruct (angle_k k) as [a b]. destruct (cos_k k) as [c d]. pose proof PI2_1 as p. unfold gap,masses,light. replace (1*1/((1+(/cos (/10^k)-1))*(/cos (/10^k)-1+1))) with (cos (/10^k)^2) by (field; lra). rewrite sqrt_pow2 by lra. apply acos_cos. lra. Qed.
Lemma digits_ex k : exists n, digits k n.
Proof. pose proof PI_RGT_0 as p. assert (P: 0<10^k) by (apply pow_lt; lra). destruct (nfloor_ex (10^k*PI)) as [n [H1 H2]]. apply Rlt_le. now apply Rmult_lt_0_compat. exists n. split; auto. destruct H1 as [H1|H1]; auto. exfalso. apply (pi_irrationnel n (10^k)).
 - clear. induction k as [|k IH]; simpl; lia. - rewrite pow_INR. replace (INR 10) with 10 by (simpl; ring). now symmetry. Qed.
Theorem digits_of_pi : digits_statement.
Proof. intro k. split. apply light_pos. destruct (digits_ex k) as [n Hn]. exists n. split; auto. assert (Hm: forall i, (i<3)%nat -> 0<masses k i) by (intros i _; unfold masses; destruct i as [|[|i]]; try lra; apply light_pos). assert (P: 0<10^k) by (apply pow_lt; lra). destruct Hn as [H1 H2]. split.
 - intros h eta Hh He. apply (reached (masses k) Hm n); auto. rewrite gap_k. apply Rmult_lt_reg_l with (10^k); auto. replace (10^k*(INR n*/10^k)) with (INR n) by (field; lra). exact H1.
 - apply (never_more (masses k) Hm (S n)). rewrite gap_k,S_INR. apply Rmult_lt_reg_l with (10^k); auto. replace (10^k*((INR n+1)*/10^k)) with (INR n+1) by (field; lra). exact H2. Qed.
(* un demi-tour, pas moins : la petite etoile legere fait presque un demi-tour en tout *)
Theorem sharp : sharp_statement.
Proof. intros e He. pose proof PI_RGT_0 as pi0.
 assert (Hk: exists k, /10^k<e/3). { destruct (nfloor_ex (3/e)) as [k [_ H]]. apply Rlt_le,Rdiv_lt_0_compat; lra. exists (S k). assert (P: INR (S k)<=10^(S k)). { clear. induction (S k) as [|n IH]. simpl. lra. rewrite S_INR. simpl pow. assert (1<=10^n) by (apply pow_R1_Rle; lra). lra. }
   rewrite S_INR in P. assert (P0: 0<3/e) by (apply Rdiv_lt_0_compat; lra). rewrite <- (Rinv_inv (e/3)). apply Rinv_lt_contravar. apply Rmult_lt_0_compat. apply Rinv_0_lt_compat; lra. apply pow_lt; lra. replace (/(e/3)) with (3/e) by (field; lra). lra. }
 destruct Hk as [k Hk]. assert (Hm: forall i, (i<3)%nat -> 0<masses k i) by (intros i _; unfold masses; destruct i as [|[|i]]; try lra; apply light_pos). destruct (digits_ex k) as [n [H1 H2]]. assert (P: 0<10^k) by (apply pow_lt; lra). destruct (angle_k k) as [a b].
 (* n traversees, chacune d'au moins ga *)
 set (ga := /10^k*(1-Rmin (1/2) (e/(3*PI)))). pose proof (Rmin_l (1/2) (e/(3*PI))) as r1. pose proof (Rmin_r (1/2) (e/(3*PI))) as r2. assert (r0: 0<Rmin (1/2) (e/(3*PI))) by (apply Rmin_glb_lt; [lra|apply Rdiv_lt_0_compat; lra]). set (r := Rmin (1/2) (e/(3*PI))) in *. assert (g0: 0<ga) by (unfold ga; apply Rmult_lt_0_compat; lra). assert (g1: ga</10^k) by (unfold ga; assert (0</10^k*r) by (now apply Rmult_lt_0_compat); lra). pose proof PI2_1 as p1.
 destruct (precis (masses k) ga Hm (Rlt_le _ _ g0) ltac:(rewrite gap_k; exact g1)) as [eta [e0 Ee]].
 assert (Hn: INR n*gap (masses k)<PI). { rewrite gap_k. apply Rmult_lt_reg_l with (10^k); auto. replace (10^k*(INR n*/10^k)) with (INR n) by (field; lra). exact H1. }
 destruct (reached (masses k) Hm n Hn 1 eta Rlt_0_1 e0) as [q [Q1 [Q2 [Q3 [Q4 [t [side [C1 [C2 C3]]]]]]]]]. exists (masses k),q,1,n,t. split; auto. split; auto. split; auto. split. lra. split; auto. split. intros j Hj. apply Rlt_le. auto. split. intros j Hj. now destruct (C2 j Hj).
 assert (A: forall j, (j<n)%nat -> ga<=angle 3 2 (masses k) q (t j) (t (S j))). { intros j Hj. destruct (C2 j ltac:(lia)) as [_ [S1 N1]]. destruct (C2 (S j) ltac:(lia)) as [_ [S2 N2]]. exact (cout 2 (masses k) q eta ga _ _ _ _ Hm Q2 Q3 (Rlt_le _ _ e0) ltac:(lra) Ee S1 S2 (C3 j Hj) N1 N2). }
 pose proof (sum_ge _ _ _ A) as Q. cbv beta in Q. eapply Rlt_le_trans; [|exact Q].
 (* n ga > (PI-/10^k)(1-r) *)
 assert (E1: PI-/10^k<INR n*/10^k). { apply Rmult_lt_reg_l with (10^k); auto. replace (10^k*(PI-/10^k)) with (10^k*PI-1) by (field; lra). replace (10^k*(INR n*/10^k)) with (INR n) by (field; lra). lra. }
 assert (E2: PI*r<=e/3). { apply Rle_trans with (PI*(e/(3*PI))). apply Rmult_le_compat_l; lra. right. field. lra. } replace (INR n*ga) with (INR n*/10^k-INR n*/10^k*r) by (unfold ga; ring). assert (E3: INR n*/10^k*r<=PI*r) by (apply Rmult_le_compat_r; [lra|rewrite <- gap_k; lra]). lra. Qed.
(* les premieres valeurs *)
Lemma pi_enc : 3.14159<PI<3.1416.
Proof. pose proof (PI_2_3_7_ineq 4) as H. unfold tg_alt,PI_2_3_7_tg,Ratan_seq in H. cbn [sum_f_R0 Nat.mul Nat.add] in H. simpl pow in H. simpl INR in H. lra. Qed.
Theorem first_digits : digits 0 3 /\ digits 1 31 /\ digits 2 314 /\ digits 3 3141 /\ digits 4 31415 /\ digits 5 314159.
Proof. pose proof pi_enc as P. assert (D: forall k n z, INR n = IZR z -> IZR z<10^k*PI<IZR z+1 -> digits k n) by (intros k n z E H; unfold digits; rewrite E; exact H).
 split; [|split; [|split; [|split; [|split]]]]; [apply (D 0%nat _ 3%Z)|apply (D 1%nat _ 31%Z)|apply (D 2%nat _ 314%Z)|apply (D 3%nat _ 3141%Z)|apply (D 4%nat _ 31415%Z)|apply (D 5%nat _ 314159%Z)]; try (rewrite INR_IZR_INZ; apply f_equal; vm_compute; reflexivity); simpl pow; lra. Qed.
