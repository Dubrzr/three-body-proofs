(* Les suites de Taylor donnent une vraie solution de l'equation du mouvement relatif, avec un reste majore. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Suite.
Open Scope R_scope.
Lemma UD (f:R->R) (x l:R) : is_derive f x l -> Derive (fun y => f y) x = l.
Proof. intro H. exact (is_derive_unique f x l H). Qed.
Definition borne (f:nat->R) B := forall n, Nf f n<=B.
Lemma rayon f B : borne f B -> forall s, Rabs s<8 -> Rbar_lt (Rabs s) (CV_radius f).
Proof. intros H s Hs. destruct (CV_radius_bounded f) as [U _]. apply Rbar_lt_le_trans with (Finite 8). exact Hs. apply U. exists B. intro n. rewrite Rabs_mult,(Rabs_right (8^n)) by (apply Rle_ge,Rlt_le,p8). eapply Rle_trans; [apply Nf_terme|apply H]. Qed.
Lemma b_prod a b A B : borne a A -> borne b B -> borne (PS_mult a b) (A*B). Proof. intros H K n. now apply Nf_prod. Qed.
Lemma b_plus a b A B : borne a A -> borne b B -> borne (fun k => a k+b k) (A+B). Proof. intros H K n. eapply Rle_trans. apply Nf_plus. apply Rplus_le_compat; auto. Qed.
Lemma b_scal c a A : borne a A -> borne (fun k => c*a k) (Rabs c*A). Proof. intros H n. rewrite Nf_scal. apply Rmult_le_compat_l. apply Rabs_pos. auto. Qed.
Lemma b_cub g G : borne g G -> borne (cub g) (G*(G*G)). Proof. intro H. unfold cub. apply b_prod; auto. now apply b_prod. Qed.
Lemma ps_m a b A B s : borne a A -> borne b B -> Rabs s<8 -> PSeries (PS_mult a b) s = PSeries a s*PSeries b s.
Proof. intros H K S. apply PSeries_mult; eapply rayon; eauto. Qed.
Lemma ps_p a b A B s : borne a A -> borne b B -> Rabs s<8 -> PSeries (fun k => a k+b k) s = PSeries a s+PSeries b s.
Proof. intros H K S. rewrite <- PSeries_plus by (apply CV_radius_inside; eapply rayon; eauto). apply PSeries_ext. reflexivity. Qed.
Lemma ps_s c a s : PSeries (fun k => c*a k) s = c*PSeries a s. Proof. rewrite <- PSeries_scal. apply PSeries_ext. reflexivity. Qed.
Lemma ps_c g G s : borne g G -> Rabs s<8 -> PSeries (cub g) s = PSeries g s^3.
Proof. intros H S. unfold cub. rewrite (ps_m _ _ G (G*G)); auto. rewrite (ps_m _ _ G G); auto. ring. now apply b_prod. Qed.
(* reste d'ordre N *)
Lemma lim_borne (u:nat->R) (l c K:R) N : is_lim_seq u (Finite l) -> (forall m, (N<=m)%nat -> Rabs (u m-c)<=K) -> Rabs (l-c)<=K.
Proof. intros L H. apply Rnot_lt_le. intro A. apply is_lim_seq_spec in L. destruct (L (mkposreal (Rabs (l-c)-K) ltac:(lra))) as [m0 Hm]. simpl in Hm. specialize (Hm (Nat.max m0 N) (Nat.le_max_l _ _)). specialize (H (Nat.max m0 N) (Nat.le_max_r _ _)).
 set (k := Nat.max m0 N) in *. assert (T: Rabs (l-c)<=Rabs (u k-c)+Rabs (u k-l)). { replace (l-c) with ((u k-c)+-(u k-l)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. } lra. Qed.
Lemma reste_fin f B s N : borne f B -> Rabs s<8 -> Rabs (PSeries f s-sum_f_R0 (fun k => f k*s^k) N)<=(Rabs s/8)^(S N)*(B-Nf f N).
Proof. intros H S. assert (r0: 0<=Rabs s/8<1) by (pose proof (Rabs_pos s); lra).
 assert (E: ex_series (fun k => f k*s^k)). { apply ex_pseries_R. apply CV_radius_inside. eapply rayon; eauto. } apply Series_correct in E.
 apply (lim_borne (sum_f_R0 (fun k => f k*s^k)) (PSeries f s) _ _ N).
 - unfold PSeries. eapply is_lim_seq_ext; [|exact E]. intro n. apply sum_n_Reals.
 - assert (T: forall m, Rabs (sum_f_R0 (fun k => f k*s^k) (N+m)-sum_f_R0 (fun k => f k*s^k) N)<=(Rabs s/8)^Datatypes.S N*(Nf f (N+m)-Nf f N)).
   { induction m as [|m IH]. rewrite Nat.add_0_r. unfold Rminus. rewrite !Rplus_opp_r,Rabs_R0. lra. rewrite Nat.add_succ_r. rewrite tech5. unfold Nf in *. rewrite tech5.
     set (u := sum_f_R0 (fun k => f k*s^k) (N+m)) in *. set (v := sum_f_R0 (fun k => Rabs (f k)*8^k) (N+m)) in *. set (w := sum_f_R0 (fun k => f k*s^k) N) in *. set (z := sum_f_R0 (fun k => Rabs (f k)*8^k) N) in *.
     assert (X: Rabs (f (Datatypes.S (N+m))*s^Datatypes.S (N+m))<=(Rabs s/8)^Datatypes.S N*(Rabs (f (Datatypes.S (N+m)))*8^Datatypes.S (N+m))).
     { rewrite Rabs_mult,<- RPow_abs. replace (Rabs s^Datatypes.S (N+m)) with ((Rabs s/8)^Datatypes.S (N+m)*8^Datatypes.S (N+m)) by (rewrite <- Rpow_mult_distr; f_equal; field).
       replace (Rabs (f (Datatypes.S (N+m)))*((Rabs s/8)^Datatypes.S (N+m)*8^Datatypes.S (N+m))) with ((Rabs s/8)^Datatypes.S (N+m)*(Rabs (f (Datatypes.S (N+m)))*8^Datatypes.S (N+m))) by ring.
       apply Rmult_le_compat_r. apply Rmult_le_pos; [apply Rabs_pos|apply Rlt_le,p8]. replace (Datatypes.S (N+m)) with (Datatypes.S N+m)%nat by lia. rewrite pow_add. rewrite <- (Rmult_1_r ((Rabs s/8)^Datatypes.S N)) at 2. apply Rmult_le_compat_l. apply pow_le; lra.
       rewrite <- (pow1 m). apply pow_incr. lra. }
     replace (u+f (Datatypes.S (N+m))*s^Datatypes.S (N+m)-w) with ((u-w)+f (Datatypes.S (N+m))*s^Datatypes.S (N+m)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rmult_minus_distr_l in *. rewrite Rmult_plus_distr_l. lra. }
   intros m Hm. replace m with (N+(m-N))%nat by lia. eapply Rle_trans; [apply T|]. apply Rmult_le_compat_l. apply pow_le; lra. pose proof (H (N+(m-N))%nat). lra. Qed.
Lemma reste f B s N : borne f B -> Rabs s<8 -> Rabs (PSeries f s-sum_f_R0 (fun k => f k*s^k) N)<=(Rabs s/8)^(S N)*B.
Proof. intros H S. eapply Rle_trans. now apply reste_fin with (B:=B). apply Rmult_le_compat_l. apply pow_le. pose proof (Rabs_pos s). lra. pose proof (Nf_pos f N). lra. Qed.
