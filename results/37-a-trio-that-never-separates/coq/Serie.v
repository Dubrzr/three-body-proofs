(* Series doubles absolument sommables, rangees par diagonales ; derivee terme a terme. *)
From Coq Require Import Reals Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Definition ser (a:nat->R) (s:R) := is_series a s.
Lemma ser_eps a s : ser a s <-> forall e, 0<e -> exists N, forall n, (N<=n)%nat -> Rabs (sum_f_R0 a n-s)<e.
Proof. unfold ser. rewrite is_series_Reals. unfold infinite_sum, R_dist. split; intros H e He; destruct (H e He) as [N HN]; exists N; intros n Hn; apply HN; lia. Qed.
Lemma ser_ext a b s : (forall n, a n = b n) -> ser a s -> ser b s. Proof. intros E H. unfold ser in *. eapply is_series_ext; [|exact H]. exact E. Qed.
Lemma ser_uni a s t : ser a s -> ser a t -> s = t. Proof. unfold ser. intros H K. rewrite <- (is_series_unique _ _ H). now apply is_series_unique. Qed.
Lemma ser_plus a b s t : ser a s -> ser b t -> ser (fun n => a n+b n) (s+t). Proof. intros. now apply (is_series_plus (V:=R_NormedModule) a b). Qed.
Lemma ser_moins a b s t : ser a s -> ser b t -> ser (fun n => a n-b n) (s-t). Proof. intros. now apply (is_series_minus (V:=R_NormedModule) a b). Qed.
Lemma ser_scal c a s : ser a s -> ser (fun n => c*a n) (c*s). Proof. intros. now apply (is_series_scal_l (V:=R_NormedModule) c a). Qed.
Lemma ser_maj a s N : (forall n, 0<=a n) -> ser a s -> sum_f_R0 a N<=s.
Proof. intros P H. rewrite ser_eps in H. apply Rnot_lt_le. intro L. destruct (H (sum_f_R0 a N-s)) as [M HM]. lra. specialize (HM (max M N) ltac:(lia)). assert (sum_f_R0 a N<=sum_f_R0 a (max M N)). { clear -P. pose proof (Nat.le_max_r M N) as Q. induction Q. lra. cbn [sum_f_R0]. pose proof (P (S m)). lra. } apply Rabs_lt_between in HM. lra. Qed.
Lemma ser_pos a s : (forall n, 0<=a n) -> ser a s -> 0<=s. Proof. intros P H. apply Rle_trans with (sum_f_R0 a 0). apply P. now apply ser_maj. Qed.
Lemma ser_le a b s t : (forall n, a n<=b n) -> ser a s -> ser b t -> s<=t.
Proof. intros P H K. assert (Q: 0<=t-s); [|lra]. apply (ser_pos (fun n => b n-a n)). intro n. specialize (P n). lra. now apply ser_moins. Qed.
Lemma ser_ex a b t : (forall n, Rabs (a n)<=b n) -> ser b t -> exists s, ser a s /\ Rabs s<=t.
Proof. intros P H. assert (E: ex_series a). { apply (ex_series_le (K:=R_AbsRing) (V:=R_CompleteNormedModule) a b). exact P. now exists t. } destruct E as [s Hs]. exists s. split. exact Hs. apply Rabs_le. split. 
 assert (-t<=s); [|lra]. replace (-t) with ((-1)*t) by ring. apply (ser_le (fun n => (-1)*b n) a). intro n. specialize (P n). apply Rabs_le_between in P. lra. now apply ser_scal. exact Hs. apply (ser_le a b); auto. intro n. specialize (P n). apply Rabs_le_between in P. lra. Qed.
Lemma ser_dom a b s t : (forall n, Rabs (a n)<=b n) -> ser a s -> ser b t -> Rabs s<=t.
Proof. intros P H K. destruct (ser_ex a b t P K) as [s' [H1 H2]]. now rewrite (ser_uni a s s'). Qed.
Lemma ser_0 : ser (fun _ => 0) 0. Proof. rewrite ser_eps. intros e He. exists 0%nat. intros n _. rewrite sum_eq_R0 by auto. rewrite Rminus_0_r,Rabs_R0. exact He. Qed.
(* une suite nulle apres le premier terme *)
Lemma ser_un a : (forall n, a (S n) = 0) -> ser a (a 0%nat).
Proof. intro H. rewrite ser_eps. intros e He. exists 0%nat. intros n _. replace (sum_f_R0 a n) with (a 0%nat). rewrite Rminus_eq_0,Rabs_R0; auto. induction n as [|n IH]. reflexivity. cbn [sum_f_R0]. rewrite H,<- IH. ring. Qed.
Lemma ser_val a s t : ser a s -> s = t -> ser a t. Proof. now intros H <-. Qed.
(* diagonales *)
Definition diag (u:nat->nat->R) (n:nat) := sum_f_R0 (fun j => u j (n-j)%nat) n.
Lemma diag_som u n : sum_f_R0 (diag u) n = sum_f_R0 (fun j => sum_f_R0 (u j) (n-j)) n.
Proof. induction n as [|n IH]. reflexivity. cbn [sum_f_R0]. rewrite IH. unfold diag at 1. cbn [sum_f_R0]. rewrite Nat.sub_diag. cbn [sum_f_R0]. rewrite <- Rplus_assoc. f_equal. rewrite <- sum_plus. apply sum_eq. intros i Hi. replace (S n-i)%nat with (S (n-i)) by lia. reflexivity. Qed.
Lemma diag_min v V : (forall j i, 0<=v j i) -> (forall j, ser (v j) (V j)) -> forall J e, 0<e -> exists N, forall n, (N<=n)%nat -> sum_f_R0 V J-e<=sum_f_R0 (fun j => sum_f_R0 (v j) (n-j)) J.
Proof. intros P H. induction J as [|J IH]; intros e He.
 - pose proof (H 0%nat) as K. rewrite ser_eps in K. destruct (K e He) as [N HN]. exists N. intros n Hn. cbn [sum_f_R0]. rewrite Nat.sub_0_r. specialize (HN n Hn). apply Rabs_lt_between in HN. lra.
 - destruct (IH (e/2) ltac:(lra)) as [N1 H1]. pose proof (H (S J)) as K. rewrite ser_eps in K. destruct (K (e/2) ltac:(lra)) as [N2 H2]. exists (N1+N2+S J)%nat. intros n Hn. cbn [sum_f_R0]. specialize (H1 n ltac:(lia)). specialize (H2 (n-S J)%nat ltac:(lia)). apply Rabs_lt_between in H2. lra. Qed.
Lemma som_mono (a:nat->R) p q : (forall n, 0<=a n) -> (p<=q)%nat -> sum_f_R0 a p<=sum_f_R0 a q. Proof. intros P Q. induction Q. lra. cbn [sum_f_R0]. pose proof (P (S m)). lra. Qed.
Theorem diag_pos v V W : (forall j i, 0<=v j i) -> (forall j, ser (v j) (V j)) -> ser V W -> ser (diag v) W.
Proof. intros P H K. assert (Vp: forall j, 0<=V j) by (intro j; apply (ser_pos (v j)); auto). rewrite ser_eps. intros e He. pose proof K as K'. rewrite ser_eps in K'. destruct (K' (e/2) ltac:(lra)) as [J HJ]. specialize (HJ J (le_n _)). apply Rabs_lt_between in HJ. destruct (diag_min v V P H J (e/3) ltac:(lra)) as [N HN]. exists (N+J)%nat. intros n Hn. rewrite diag_som. specialize (HN n ltac:(lia)).
 assert (U: sum_f_R0 (fun j => sum_f_R0 (v j) (n-j)) n<=sum_f_R0 V n) by (apply sum_Rle; intros i _; now apply ser_maj). pose proof (ser_maj V W n Vp K).
 assert (L: sum_f_R0 (fun j => sum_f_R0 (v j) (n-j)) J<=sum_f_R0 (fun j => sum_f_R0 (v j) (n-j)) n) by (apply som_mono; [intro j; apply cond_pos_sum; auto|lia]). apply Rabs_lt_between. lra. Qed.
Theorem diag_abs u v U V W : (forall j i, Rabs (u j i)<=v j i) -> (forall j, ser (u j) (U j)) -> (forall j, ser (v j) (V j)) -> ser V W -> exists S, ser U S /\ ser (diag u) S.
Proof. intros P Hu Hv K. assert (Pb: forall j i, -v j i<=u j i<=v j i) by (intros j i; apply Rabs_le_between; auto).
 destruct (ser_ex U V W) as [S [HS _]]; auto. intro j. apply (ser_dom (u j) (v j)); auto. exists S. split; auto.
 assert (A: ser (diag v) W) by (apply (diag_pos v V); auto; intros j i; specialize (Pb j i); lra).
 assert (B: ser (diag (fun j i => v j i-u j i)) (W-S)). { apply (diag_pos _ (fun j => V j-U j)). intros j i; specialize (Pb j i); lra. intro j. now apply ser_moins. now apply ser_moins. }
 apply (ser_ext (fun n => diag v n-diag (fun j i => v j i-u j i) n)). intro n. unfold diag. rewrite <- minus_sum. apply sum_eq. intros. ring. replace S with (W-(W-S)) by ring. now apply ser_moins. Qed.
