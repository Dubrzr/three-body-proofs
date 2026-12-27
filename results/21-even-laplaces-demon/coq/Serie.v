(* Fonctions d'une variable v, |v| < 1, developpables en serie entiere dont les coefficients ont une somme bornee : An f B. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2. Open Scope R_scope.
Definition co (f:R->R) (m:nat) := Derive_n f m 0/INR (fact m).
Definition An (f:R->R) (B:R) := (forall M, Nf (co f) M<=B) /\ forall v, Rabs v<1 -> f v = PSeries (co f) v.
Lemma bd_of a B : (forall M, Nf a M<=B) -> bd a. Proof. intro H. now exists B. Qed.
Lemma an_i f a B : (forall M, Nf a M<=B) -> (forall v, Rabs v<1 -> f v = PSeries a v) -> An f B.
Proof. intros H E. assert (C: forall m, co f m = a m). { intro m. unfold co. rewrite (Derive_n_ext_loc f (PSeries a)). rewrite Derive_n_coef. field. apply INR_fact_neq_0. apply Rbar_lt_le_trans with (Finite 1). simpl. lra. destruct (CV_radius_bounded a) as [K _]. apply K. exists B. intro n. rewrite pow1,Rmult_1_r. eapply Rle_trans; [apply Nf_terme|apply H].
  exists (mkposreal 1 ltac:(lra)). intros y Hy. apply E. change (Rabs (y-0)<1) in Hy. now rewrite Rminus_0_r in Hy. }
 split. intro M. rewrite (Nf_ext _ a) by (intros; apply C). apply H. intros v Hv. rewrite E by auto. apply PSeries_ext. intro n. now rewrite C. Qed.
Lemma an_ext f g B : (forall v, Rabs v<1 -> g v = f v) -> An f B -> An g B. Proof. intros E [H F]. apply (an_i g (co f)); auto. intros v Hv. rewrite E by auto. now apply F. Qed.
Lemma an_le f B B' : B<=B' -> An f B -> An f B'. Proof. intros L [H F]. split; auto. intro M. specialize (H M). lra. Qed.
Lemma an_pos f B : An f B -> 0<=B. Proof. intros [H _]. specialize (H 0%nat). pose proof (Nf_pos (co f) 0). lra. Qed.
Lemma ps_b a B v : (forall M, Nf a M<=B) -> Rabs v<1 -> Rabs (PSeries a v)<=B.
Proof. intros H Hv. assert (E: ex_series (fun k => a k*v^k)) by (apply ex_pseries_R; apply bd_cv; auto; now exists B). apply Series_correct in E. rewrite <- (Rminus_0_r (PSeries a v)). apply (lim_borne (sum_f_R0 (fun k => a k*v^k)) (PSeries a v) 0 B 0).
 unfold PSeries. eapply is_lim_seq_ext; [|exact E]. intro n. apply sum_n_Reals. intros m _. rewrite Rminus_0_r. eapply Rle_trans; [apply Rsum_abs|]. eapply Rle_trans; [|apply (H m)]. apply sum_Rle. intros k _. rewrite Rabs_mult,<- RPow_abs. rewrite <- (Rmult_1_r (Rabs (a k))) at 2. apply Rmult_le_compat_l. apply Rabs_pos. rewrite <- (pow1 k). apply pow_incr. split. apply Rabs_pos. lra. Qed.
Lemma an_b f B v : An f B -> Rabs v<1 -> Rabs (f v)<=B. Proof. intros [H F] Hv. rewrite F by auto. now apply ps_b. Qed.
Definition a0_ (c:R) (k:nat) := match k with O => c | _ => 0 end.
Lemma Nf_a0 c M : Nf (a0_ c) M<=Rabs c. Proof. induction M as [|M IH]. unfold Nf. simpl. lra. unfold Nf in *. rewrite tech5. cbn [a0_]. rewrite Rabs_R0. lra. Qed.
Lemma an_c c : An (fun _ => c) (Rabs c).
Proof. apply (an_i _ (a0_ c)). apply Nf_a0. intros v Hv. rewrite PSeries_decr_1 by (apply bd_cv; auto; exists (Rabs c); apply Nf_a0). cbn [a0_]. rewrite (PSeries_ext (PS_decr_1 (a0_ c)) (fun _ => 0)) by reflexivity. rewrite PSeries_const_0. ring. Qed.
Definition a1_ (c:R) (k:nat) := match k with 1%nat => c | _ => 0 end.
Lemma Nf_a1 c M : Nf (a1_ c) M<=Rabs c. Proof. unfold Nf. induction M as [|[|M] IH]. simpl. rewrite Rabs_R0. apply Rabs_pos. simpl. rewrite Rabs_R0. lra. rewrite tech5. cbn [a1_]. rewrite Rabs_R0. lra. Qed.
Lemma an_v c : An (fun v => c*v) (Rabs c).
Proof. apply (an_i _ (a1_ c)). apply Nf_a1. intros v Hv. rewrite PSeries_decr_1 by (apply bd_cv; auto; exists (Rabs c); apply Nf_a1). cbn [a1_]. rewrite (PSeries_ext (PS_decr_1 (a1_ c)) (a0_ c)) by (intros [|n]; reflexivity). rewrite PSeries_decr_1 by (apply bd_cv; auto; exists (Rabs c); apply Nf_a0). cbn [a0_]. rewrite (PSeries_ext (PS_decr_1 (a0_ c)) (fun _ => 0)) by reflexivity. rewrite PSeries_const_0. ring. Qed.
Lemma an_p f g A B : An f A -> An g B -> An (fun v => f v+g v) (A+B).
Proof. intros [H F] [K G]. apply (an_i _ (sad (co f) (co g))). intro M. eapply Rle_trans; [apply Nf_plus|]. specialize (H M). specialize (K M). lra. intros v Hv. rewrite F,G by auto. symmetry. apply ps_plus; auto; eapply bd_of; eauto. Qed.
Lemma an_o f g A B : An f A -> An g B -> An (fun v => f v-g v) (A+B).
Proof. intros [H F] [K G]. apply (an_i _ (ssu (co f) (co g))). intro M. eapply Rle_trans; [apply Nf_moins|]. specialize (H M). specialize (K M). lra. intros v Hv. rewrite F,G by auto. symmetry. apply ps_moins; auto; eapply bd_of; eauto. Qed.
Lemma an_m f g A B : An f A -> An g B -> An (fun v => f v*g v) (A*B).
Proof. intros [H F] [K G]. apply (an_i _ (PS_mult (co f) (co g))). intro M. eapply Rle_trans; [apply Nf_mult|]. apply Rmult_le_compat; auto; apply Nf_pos. intros v Hv. rewrite F,G by auto. symmetry. apply ps_prod; auto; eapply bd_of; eauto. Qed.
Lemma an_s c f B : An f B -> An (fun v => c*f v) (Rabs c*B). Proof. intro H. apply (an_m (fun _ => c) f); auto. apply an_c. Qed.
Lemma an_pow f B n : An f B -> An (fun v => f v^n) (B^n).
Proof. intro H. induction n as [|n IH]; simpl. apply (an_le _ (Rabs 1)). rewrite Rabs_R1. lra. apply an_c. now apply an_m. Qed.
Lemma an_sum (f:nat->R->R) (B:nat->R) n : (forall k, (k<=n)%nat -> An (f k) (B k)) -> An (fun v => sum_f_R0 (fun k => f k v) n) (sum_f_R0 B n).
Proof. induction n as [|n IH]; intro H; simpl. apply H. lia. apply an_p. apply IH. intros; apply H; lia. apply H. lia. Qed.
(* une somme infinie de telles fonctions, dont les bornes ont une somme finie *)
Lemma ex_pos (B:nat->R) S : (forall k, 0<=B k) -> (forall K, sum_f_R0 B K<=S) -> ex_series B /\ Series B<=S.
Proof. intros Bp HS. assert (E: ex_series B). { destruct (ex_finite_lim_seq_incr (sum_n B) S) as [l Hl]. intro n. rewrite sum_Sn. unfold plus; simpl. pose proof (Bp (Datatypes.S n)). lra. intro n. rewrite sum_n_Reals. apply HS. exists l. exact Hl. } split; auto.
 apply Series_correct in E. assert (L: is_lim_seq (sum_n B) (Series B)) by exact E. assert (L2: is_lim_seq (fun _ => S) S) by apply is_lim_seq_const. apply (is_lim_seq_le (sum_n B) (fun _ => S) (Series B) S); auto. intro n. rewrite sum_n_Reals. apply HS. Qed.
Lemma ex_dom (u B:nat->R) : (forall k, Rabs (u k)<=B k) -> ex_series B -> ex_series (fun k => Rabs (u k)).
Proof. intros H E. apply (ex_series_le (fun k => Rabs (u k)) B); auto. intro n. change (Rabs (Rabs (u n))<=B n). rewrite Rabs_Rabsolu. apply H. Qed.
Lemma Series_sum (u:nat->nat->R) M : (forall m, (m<=M)%nat -> ex_series (u m)) -> ex_series (fun k => sum_f_R0 (fun m => u m k) M) /\ Series (fun k => sum_f_R0 (fun m => u m k) M) = sum_f_R0 (fun m => Series (u m)) M.
Proof. induction M as [|M IH]; intro H; simpl. split. apply (H 0%nat). lia. reflexivity. destruct IH as [E1 E2]. intros; apply H; lia. pose proof (H (S M) ltac:(lia)) as E3. split. apply (ex_series_plus (V:=R_NormedModule)); auto. rewrite Series_plus by auto. now rewrite E2. Qed.
Lemma Nd (w:nat->nat->R) (C:nat->R) : (forall k M, Nf (fun m => w m k) M<=C k) -> ex_series C -> forall M, Nf (fun m => Series (w m)) M<=Series C.
Proof. intros H E M. assert (W: forall m k, Rabs (w m k)<=C k) by (intros m k; eapply Rle_trans; [apply (Nf_terme (fun m => w m k) m)|apply H]). assert (Ea: forall m, ex_series (fun k => Rabs (w m k))) by (intro m; exact (ex_dom _ _ (W m) E)). destruct (Series_sum (fun m k => Rabs (w m k)) M (fun m _ => Ea m)) as [E1 E2].
 apply Rle_trans with (sum_f_R0 (fun m => Series (fun k => Rabs (w m k))) M). apply sum_Rle. intros m _. now apply Series_Rabs. rewrite <- E2. apply Series_le; auto. intro k. split. apply sum_pos. intros; apply Rabs_pos. apply H. Qed.
Lemma bd_sum (a:nat->nat->R) K : (forall k, bd (a k)) -> bd (fun m => sum_f_R0 (fun k => a k m) K).
Proof. intro H. induction K as [|K IH]; simpl. apply H. exact (bd_plus _ _ IH (H (S K))). Qed.
Lemma ps_sum (a:nat->nat->R) K v : (forall k, bd (a k)) -> Rabs v<1 -> PSeries (fun m => sum_f_R0 (fun k => a k m) K) v = sum_f_R0 (fun k => PSeries (a k) v) K.
Proof. intros H Hv. induction K as [|K IH]; simpl. reflexivity. rewrite <- IH. rewrite <- ps_plus; auto. now apply bd_sum. Qed.
Theorem an_ser (f:nat->R->R) (B:nat->R) S : (forall k, An (f k) (B k)) -> (forall K, sum_f_R0 B K<=S) -> An (fun v => Series (fun k => f k v)) S.
Proof. intros H HS. set (u := fun m k => co (f k) m). assert (Bp: forall k, 0<=B k) by (intro k; exact (an_pos _ _ (H k))). destruct (ex_pos B S Bp HS) as [EB SB]. assert (Ub: forall m k, Rabs (u m k)<=B k) by (intros m k; eapply Rle_trans; [apply (Nf_terme (co (f k)) m)|apply (H k)]). assert (Eu: forall m, ex_series (u m)) by (intro m; apply ex_series_Rabs; exact (ex_dom _ _ (Ub m) EB)).
 set (d := fun m => Series (u m)). assert (Nb: forall M, Nf d M<=S) by (intro M; eapply Rle_trans; [apply (Nd u B)|]; auto; intros k M'; apply (H k)). apply (an_i _ d); auto. intros v Hv. apply is_series_unique.
 assert (Bu: forall k, bd (fun m => u m k)) by (intro k; exists (B k); apply H).
 assert (T: forall K, Rabs (PSeries d v-sum_f_R0 (fun k => f k v) K)<=Series B-sum_f_R0 B K).
 { intro K. rewrite (sum_eq _ (fun k => PSeries (fun m => u m k) v)) by (intros k _; now apply (H k)). rewrite <- (ps_sum (fun k m => u m k)) by auto. rewrite <- ps_moins; auto; [|now exists S|apply (bd_sum (fun k m => u m k)); auto].
   assert (EB2: ex_series (fun k => B (Datatypes.S K+k)%nat)) by (now apply ex_series_incr_n). replace (Series B-sum_f_R0 B K) with (Series (fun k => B (Datatypes.S K+k)%nat)) by (rewrite (Series_incr_n B (Datatypes.S K)) by (auto; lia); simpl pred; ring).
   apply ps_b; auto. intro M. rewrite (Nf_ext _ (fun m => Series (fun k => u m (Datatypes.S K+k)%nat))). apply (Nd (fun m k => u m (Datatypes.S K+k)%nat) (fun k => B (Datatypes.S K+k)%nat)); auto. intros k M'. apply (H (Datatypes.S K+k)%nat).
   intros m _. pose proof (Series_incr_n (u m) (Datatypes.S K) ltac:(lia) (Eu m)) as Q. cbn [pred] in Q. unfold ssu,d. rewrite Q. change (sum_f_R0 (fun k => u m k) K) with (sum_f_R0 (u m) K). match goal with |- ?a = ?b => change (@eq R a b) end. ring. }
 change (is_lim_seq (sum_n (fun k => f k v)) (PSeries d v)). apply is_lim_seq_spec. intro e. apply Series_correct in EB. assert (L: is_lim_seq (sum_n B) (Series B)) by exact EB. apply is_lim_seq_spec in L. destruct (L e) as [N HN]. exists N. intros n Hn. specialize (HN n Hn). rewrite sum_n_Reals in *. specialize (T n). apply Rabs_lt_between in HN. rewrite <- Rabs_Ropp. replace (-(sum_f_R0 (fun k => f k v) n-PSeries d v)) with (PSeries d v-sum_f_R0 (fun k => f k v) n) by ring. lra. Qed.
(* changement d'echelle : une fonction proche de sa valeur en 0 *)
Lemma an_ech f B l : An f B -> 0<=l<=1 -> An (fun v => f (l*v)) (Rabs (f 0)+l*B).
Proof. intros [H F] Hl. set (a := co f). assert (E0: f 0 = a 0%nat) by (rewrite F by (rewrite Rabs_R0; lra); apply PSeries_0). apply (an_i _ (fun m => a m*l^m)).
 - intro M. rewrite E0. assert (Q: Nf (fun m => a m*l^m) M<=Rabs (a 0%nat)+l*(Nf a M-Rabs (a 0%nat))). { induction M as [|M IH]. unfold Nf. simpl. rewrite Rmult_1_r. lra. unfold Nf in *. rewrite !tech5. assert (Rabs (a (S M)*l^S M)<=l*Rabs (a (S M))); [|lra]. rewrite Rabs_mult,(Rabs_right (l^S M)) by (apply Rle_ge,pow_le; lra). simpl. assert (l^M<=1) by (rewrite <- (pow1 M); apply pow_incr; lra). assert (0<=l^M) by (apply pow_le; lra). pose proof (Rabs_pos (a (S M))). assert (l*l^M<=l) by nra. nra. }
   specialize (H M). pose proof (Rabs_pos (a 0%nat)). fold a in H. nra.
 - intros v Hv. rewrite F. unfold PSeries. apply Series_ext. intro n. rewrite Rpow_mult_distr. unfold a. ring. rewrite Rabs_mult,(Rabs_right l) by lra. pose proof (Rabs_pos v). nra. Qed.
