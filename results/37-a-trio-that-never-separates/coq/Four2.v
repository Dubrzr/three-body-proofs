(* Les sommes d'ondes forment une algebre ; leurs derivees. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List ClassicalChoice. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four. Import ListNotations. Open Scope R_scope.
Section F.
Context {L:Type} {cb:(L->R)->R->Prop}. Hypothesis C : calg cb.
Notation term := (@term L). Notation bd := (@bd L cb). Notation okl := (@okl L cb). Notation okt := (@okt L cb).
Lemma bd_dbl r (S:nat->nat->list term) (U:L*(R*R)->nat->R) F (V:nat->R) W : 0<=r -> (forall j i, okl (S j i)) -> (forall p j, ser (fun i => evl (S j i) p) (U p j)) -> (forall j, ser (fun i => wl r (S j i)) (V j)) -> ser V W -> (forall p, ser (U p) (F p)) -> bd r F W.
Proof. intros r0 O H1 H2 H3 H4. exists (fun n => conc (fun j => S j (n-j)%nat) n). split. intro n. apply conc_ok. intro j. apply O. split.
 - intro p. destruct (diag_abs (fun j i => evl (S j i) p) (fun j i => wl r (S j i)) (U p) V W) as [s [s1 s2]]; auto. intros j i. now apply (evl_wl C). rewrite (ser_uni _ _ _ (H4 p) s1). apply (ser_ext (diag (fun j i => evl (S j i) p))); auto. intro n. now rewrite conc_ev.
 - exists W. split; [|lra]. apply (ser_ext (diag (fun j i => wl r (S j i)))). intro n. now rewrite conc_wl. apply (diag_pos _ V); auto. intros j i. now apply (wl0 C). Qed.
Lemma b_le_ r F M N : M<=N -> bd r F M -> bd r F N. Proof. intros E [s [O [H [W [HW E']]]]]. exists s. split; auto. split; auto. exists W. split; auto. lra. Qed.
Theorem bd_calg r : 0<=r -> calg (bd r).
Proof. intro r0. split.
 - intros F M p [s [O [H [W [HW E]]]]]. eapply Rle_trans; [|exact E]. apply (ser_dom (fun n => evl (s n) p) (fun n => wl r (s n))); auto. intro n. now apply (evl_wl C).
 - intros F M [s [O [H [W [HW E]]]]]. eapply Rle_trans; [|exact E]. apply (ser_pos (fun n => wl r (s n))); auto. intro n. now apply (wl0 C).
 - intros F G M N E L0 [s [O [H [W [HW E']]]]]. exists s. split; auto. split. intro p. rewrite <- E. apply H. exists W. split; auto. lra.
 - intro c. exists (fun n => match n with O => [Tm (0,0)%Z (fun _:L => c) (fun _ => 0) (Rabs c)] | _ => [] end). split; [|split].
   + intros [|n]; [|apply okl_n]. apply okl_c; [|apply okl_n]. exists (Rabs c),0. cbn [ta tb tm]. split. apply (ca_cst _ C). split. apply (b_0 C). lra.
   + intro p. match goal with |- ser ?f _ => apply (ser_val f (f 0%nat)); [apply (ser_un f); reflexivity|] end. unfold evl,ev,ph. cbn. rewrite !Rmult_0_l,!Rplus_0_r,cos_0. ring.
   + exists (Rabs c). split; [|lra]. match goal with |- ser ?f _ => apply (ser_val f (f 0%nat)); [apply (ser_un f); reflexivity|] end. unfold wl,nf. cbn. rewrite Rmult_0_r,exp_0. ring.
 - intros F G M N [s [O [H [W [HW E]]]]] [s' [O' [H' [W' [HW' E']]]]]. exists (fun n => s n++s' n). split. intro n. apply okl_app; auto. split. intro p. apply (ser_ext (fun n => evl (s n) p+evl (s' n) p)). intro n. now rewrite evl_app. now apply ser_plus. exists (W+W'). split; [|lra]. apply (ser_ext (fun n => wl r (s n)+wl r (s' n))). intro n. now rewrite wl_app. now apply ser_plus.
 - intros F G M N [s [O [H [W [HW E]]]]] [s' [O' [H' [W' [HW' E']]]]].
   assert (w0: forall n, 0<=wl r (s n)) by (intro; now apply (wl0 C)). assert (w0': forall n, 0<=wl r (s' n)) by (intro; now apply (wl0 C)). assert (W0: 0<=W) by (eapply ser_pos; [|exact HW]; auto). assert (W0': 0<=W') by (eapply ser_pos; [|exact HW']; auto).
   assert (X: forall j, exists v, ser (fun i => wl r (prl (s j) (s' i))) v /\ Rabs v<=wl r (s j)*W'). { intro j. apply (ser_ex _ (fun i => wl r (s j)*wl r (s' i))). intro i. rewrite Rabs_right. now apply (prl_wl C). apply Rle_ge,(wl0 C). now apply (prl_ok C). now apply ser_scal. }
   apply choice in X as [V HV]. destruct (ser_ex V (fun j => W'*wl r (s j)) (W'*W)) as [Z [HZ BZ]]. intro j. rewrite Rmult_comm. apply HV. now apply ser_scal.
   apply (b_le_ r _ Z). { apply Rle_trans with (W'*W). pose proof (Rle_abs Z). lra. rewrite Rmult_comm. apply Rmult_le_compat; auto. }
   apply (bd_dbl r (fun j i => prl (s j) (s' i)) (fun p j => G p*evl (s j) p) _ V Z); auto. intros j i. now apply (prl_ok C). intros p j. apply (ser_ext (fun i => evl (s j) p*evl (s' i) p)). intro i. now rewrite prl_ev. rewrite Rmult_comm. now apply ser_scal. intro j. apply HV. intro p. rewrite Rmult_comm. now apply ser_scal.
 - intros f m g M H S0 G. assert (X: forall j, exists s:nat->list term, (forall n, okl (s n)) /\ (forall p, ser (fun n => evl (s n) p) (f j p)) /\ exists W, ser (fun n => wl r (s n)) W /\ W<=m j) by (intro j; apply H). apply choice in X as [S HS].
   assert (Y: forall j, exists W, ser (fun n => wl r (S j n)) W /\ W<=m j) by (intro j; apply HS). apply choice in Y as [V HV]. assert (V0: forall j, 0<=V j). { intro j. apply (ser_pos (fun n => wl r (S j n))). intro n. apply (wl0 C),HS. apply HV. }
   destruct (ser_ex V m M) as [Z [HZ BZ]]; auto. intro j. rewrite Rabs_right by (apply Rle_ge,V0). apply HV. apply (b_le_ r _ Z). pose proof (Rle_abs Z). lra.
   apply (bd_dbl r S (fun p j => f j p) _ V Z); auto. intros j i. apply HS. intros p j. apply HS. intro j. apply HV. Qed.
End F.
