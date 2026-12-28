(* L'etat de depart est bon, avec une erreur proportionnelle a s. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat Echelle Init Init2 Init3. Import ListNotations. Open Scope R_scope.
Section G.
Variables (al:R*R)(b bi:nat->nat->R)(s:R)(D:R*R->Prop).
Hypotheses (Hs:0<s<=1)(HD:forall z, D z -> 1<=fst z<=2 /\ 1<=snd z<=2)(Hbi:forall c c', (c<2)%nat -> (c'<2)%nat -> b c 0%nat*bi 0%nat c'+b c 1%nat*bi 1%nat c' = dl c c').
Notation L := (Lam D). Notation cb := (cb D). Notation bd := (@bd L cb). Notation C := (CB D).
Variables (q g:nat->nat->list mot)(rho:R)(Wq V:nat->R)(Vm:R).
Hypotheses (r0:0<rho)(Hq:forall j, ser (fun n => wps rho (q j n)) (Wq j))(Hg:forall j, ser (fun n => wps rho (g j n)) (V j))(HV:forall j, V j<=Vm)(H5:forall j, ord5 (g j)).
Hypothesis NF : forall j X, (j<4)%nat -> bv X rho -> val (q j) X = RR al b j X+val (g j) X.
Notation A1 := (A1 b). Notation m1 := (m1 b).
Hypothesis small : s*(A1+1)<=rho/2.
Definition Bi := Rabs (bi 0%nat 0%nat)+Rabs (bi 0%nat 1%nat)+Rabs (bi 1%nat 0%nat)+Rabs (bi 1%nat 1%nat).
Definition Bz := A1+3*Bb b+2*Bi.
Definition Cx := (A1+1)*((A1+1)/rho)^5*Vm.
Notation rd := (rad D). Notation h1 := (h1 al b s D). Notation h0 := (h0 D).
Lemma Vm0 : 0<=Vm. Proof. eapply Rle_trans; [|apply (HV 0%nat)]. eapply ser_pos; [|apply Hg]. intro n. apply wps0. lra. Qed.
Lemma Bi0 : 0<=Bi. Proof. unfold Bi. pose proof (Rabs_pos (bi 0%nat 0%nat)). pose proof (Rabs_pos (bi 0%nat 1%nat)). pose proof (Rabs_pos (bi 1%nat 0%nat)). pose proof (Rabs_pos (bi 1%nat 1%nat)). lra. Qed.
Lemma cr c : cb (rd c) 3. Proof. now apply cb_rad. Qed. Lemma ci c : cb (fun l => /rd c l) 2. Proof. now apply cb_inv. Qed.
Lemma Cx0 : 0<=Cx. Proof. unfold Cx. pose proof (A3 b). pose proof Vm0. apply Rmult_le_pos; auto. apply Rmult_le_pos. lra. apply pow_le. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat; auto. Qed.
Theorem depart r : 0<=r<=1 -> good (cb:=cb) (Ps s q) (omL al b s D) s r Bz A1 (s*Cx) (S0 al b bi s D).
Proof. intro Hr. pose proof (A3 b) as a3. pose proof (Bb0 b) as bb. pose proof Bi0 as bi0. pose proof Vm0 as v0. pose proof Cx0 as c0. pose proof (m1p b) as mp. assert (AB: A1<=Bz) by (unfold Bz; lra). pose proof (bd_calg C r (proj1 Hr)) as CB.
 assert (U: forall M F, (forall r, 0<=r<=1 -> bd r F M) -> M<=Bz -> bd r F Bz) by (intros M F H E; apply (b_le_ _ _ M); auto).
 pose proof (cr) as Hrd. pose proof (ci) as Hid. assert (H0: forall c, cb (fun l => cos (h0 c l)) m1 /\ cb (fun l => sin (h0 c l)) m1) by (intro; now eapply hh0). assert (H1: forall c, cb (fun l => cos (h1 c l)) m1 /\ cb (fun l => sin (h1 c l)) m1) by (intro; now eapply hh1).
 constructor; cbn [K0 K1 U0 U1 N0 N1 Q T Ti S0].
 - intros i Hi. now apply (KKb C rd h0 m1 Hrd H0 mp).
 - intros i c Hi Hc. apply (U A1); auto. intros r' Hr'. now apply (UUb C rd h0 m1 Hrd H0 mp).
 - intros i c Hi Hc. apply (U A1); auto. intros r' Hr'. now apply (UUb C rd h1 m1 Hrd H1 mp).
 - intros i c Hi Hc. apply (U A1); auto. intros r' Hr'. now apply (NNb C h0 m1 H0 mp).
 - intros i c Hi Hc. apply (U A1); auto. intros r' Hr'. now apply (NNb C h1 m1 H1 mp).
 - intros i j Hi Hj. apply (U A1); auto. intros r' Hr'. now apply (QQb C rd h1 m1 Hid H1 mp).
 - intros c c' Hc Hc'. apply (b_le C _ (Rabs (s*s)*(Rabs (b c c')*3))). rewrite (Rabs_right (s*s)) by nra. rewrite (Rmult_comm Bz). apply Rmult_le_compat_l. nra. assert (Rabs (b c c')<=Bb b). { unfold Bb. pose proof (Rabs_pos (b 0%nat 0%nat)). pose proof (Rabs_pos (b 0%nat 1%nat)). pose proof (Rabs_pos (b 1%nat 0%nat)). pose proof (Rabs_pos (b 1%nat 1%nat)). destruct c as [|[|c]]; try lia; destruct c' as [|[|c']]; try lia; lra. } unfold Bz. lra. apply (b_scal C (s*s)). apply (b_scal C (b c c')). apply Hrd.
 - intros c c' Hc Hc'. apply (b_eq C (fun l => bi c c'*/rd c l)). intro l. unfold Init3.rd. field. split. pose proof (rad_b D HD c l). lra. lra. apply (b_le C _ (Rabs (bi c c')*2)). assert (Rabs (bi c c')<=Bi). { unfold Bi. pose proof (Rabs_pos (bi 0%nat 0%nat)). pose proof (Rabs_pos (bi 0%nat 1%nat)). pose proof (Rabs_pos (bi 1%nat 0%nat)). pose proof (Rabs_pos (bi 1%nat 1%nat)). destruct c as [|[|c]]; try lia; destruct c' as [|[|c']]; try lia; lra. } unfold Bz. lra. apply (b_scal C (bi c c')). apply Hid.
 - intros i c Hi Hc. now apply UUd.
 - intros i c Hi Hc. now apply UUd.
 - intros i l x Hi. rewrite <- KKp by auto. f_equal. f_equal. unfold neg,Init3.h0. f_equal; ring.
 - intros i l x Hi. rewrite <- KKp by auto. f_equal. f_equal. unfold ref,Init3.h1. cbn [co]. f_equal; field.
 - intros i c l x Hi Hc. rewrite <- NNp by auto. f_equal. f_equal. unfold neg,Init3.h0. f_equal; ring.
 - intros i c l x Hi Hc. rewrite <- NNp by auto. f_equal. f_equal. unfold ref,Init3.h1. cbn [co]. f_equal; field.
 - intros j Hj. apply (b_eq CB (fun p => val (fun n => sc s (g j n)) (at4 (KK rd h0) p))). intro p. symmetry. now eapply eK0; eauto.
   destruct (ser5 s ltac:(lra) (g j) rho (A1+1) (V j) r0 ltac:(lra) ltac:(lra) ltac:(lra) (H5 j) (Hg j)) as [V' [S1 S2]]. apply (b_le_ _ _ V'). { eapply Rle_trans; [exact S2|]. unfold Cx. assert (P: 0<=((A1+1)/rho)^5) by (apply pow_le; apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; auto]). assert (s4: 0<=s^4) by (apply pow_le; lra). replace (s*s*s*(s*((A1+1)*((A1+1)/rho)^5*Vm))) with (s^4*((A1+1)/rho)^5*((A1+1)*Vm)) by ring. apply Rmult_le_compat_l. now apply Rmult_le_pos. pose proof (HV j). assert (1*Vm<=(A1+1)*Vm) by (apply Rmult_le_compat_r; lra). lra. }
   apply (val_b CB (fun n => sc s (g j n)) (A1+1) V' S1 (fun i p => at4 (KK rd h0) p i) A1). apply (b4 CB). lra. intros i Hi. now apply (KKb C rd h0 m1 Hrd H0 mp). lra.
 - intros j c Hj Hc. apply (b_eq CB (fun p => der (fun n => sc s (g j n)) (at4 (KK rd h0) p) (at4 (fun i => NN h0 i c) p))). intro p. symmetry. now eapply eN0; eauto.
   destruct (ser5 s ltac:(lra) (g j) rho (A1+1) (V j) r0 ltac:(lra) ltac:(lra) ltac:(lra) (H5 j) (Hg j)) as [V' [S1 S2]]. apply (b_le_ _ _ (/1*A1*V')). { assert (P: 0<=((A1+1)/rho)^5) by (apply pow_le; apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; auto]). assert (s4: 0<=s^4) by (apply pow_le; lra). assert (S3: V'<=s^4*((A1+1)/rho)^5*Vm). { eapply Rle_trans; [exact S2|]. apply Rmult_le_compat_l; auto. now apply Rmult_le_pos. }
    set (T0 := ((A1+1)/rho)^5*Vm). assert (T1: 0<=T0) by (unfold T0; now apply Rmult_le_pos). replace (s^4*((A1+1)/rho)^5*Vm) with (s^4*T0) in S3 by (unfold T0; ring). unfold Cx. replace (s*s*(s*((A1+1)*((A1+1)/rho)^5*Vm))) with (s^3*((A1+1)*T0)) by (unfold T0; ring). assert (s3: 0<=s^3) by (apply pow_le; lra). assert (s43: s^4<=s^3). { replace (s^4) with (s^3*s) by ring. rewrite <- (Rmult_1_r (s^3)) at 2. apply Rmult_le_compat_l; lra. }
    rewrite Rinv_1,Rmult_1_l. apply Rle_trans with (A1*(s^4*T0)). apply Rmult_le_compat_l; lra. replace (A1*(s^4*T0)) with (s^4*(A1*T0)) by ring. apply Rmult_le_compat; auto. apply Rmult_le_pos; lra. apply Rmult_le_compat_r; lra. }
   apply (der_b CB (fun n => sc s (g j n)) (A1+1) V' S1 (fun i p => at4 (KK rd h0) p i) (fun i p => at4 (fun i => NN h0 i c) p i) A1 A1 1); try lra. apply (b4 CB). lra. intros i Hi. now apply (KKb C rd h0 m1 Hrd H0 mp). apply (b4 CB). lra. intros i Hi. now apply (NNb C h0 m1 H0 mp).
 - intros i j Hi Hj. apply (b_eq CB (fun _ => 0)). intro p. unfold eQ,s4,M1. cbn [U1 N1 Q S0]. unfold Init3.rd. rewrite (inv4 rd h1 i j p Hi Hj). ring. intros c l. pose proof (rad_b D HD c l). lra. apply (b_le_ _ _ 0). apply Rmult_le_pos; lra. apply (b_0 CB).
 - intros c c' Hc Hc'. apply (b_eq C (fun _ => 0)). intro l. unfold eT,s2. cbn [T Ti S0]. unfold Init3.rd. rewrite <- (Hbi c c' Hc Hc'). pose proof (rad_b D HD 0 l). pose proof (rad_b D HD 1 l). field. repeat split; lra. apply (b_le C _ 0). apply Rmult_le_pos; lra. apply (b_0 C). Qed.
End G.
