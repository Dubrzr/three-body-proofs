(* L'inverse de la racine carree d'une fonction analytique est analytique : on suit l'equation y' = c y^3. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Serie Alg Subst Subst2 An Germ FlotA FlotB. Import ListNotations. Open Scope R_scope.
Definition p_rac : list op := [Mu 0 0;Mu 0 1;Mu 3 0;Fa 0 4]. Definition o_rac (i:nat) : nat := match i with O => 1%nat | _ => 0%nat end.
Lemma op_rac : okp 2 p_rac. Proof. repeat constructor. Qed.
Lemma oo_rac i : (i<2)%nat -> (o_rac i<length p_rac+2)%nat. Proof. intro H. destruct i as [|[|i]]; cbn; lia. Qed.
Lemma ch_rac z i s : (i<2)%nat -> champ p_rac o_rac z i s = match i with O => z 1%nat s*(z 0%nat s*z 0%nat s*z 0%nat s) | _ => 0 end.
Proof. intro H. destruct i as [|[|i]]; try lia; unfold champ,evR; cbn [ev p_rac o_rac cs opA]; unfold facR; ring. Qed.
Lemma An_cont f e : An f -> 0<e -> exists r, 0<r /\ forall X, bv X r -> Rabs (f X-f z0)<=e.
Proof. intros [r [m [r0 B]]] He. pose proof (ca_pos _ (bp_calg r (Rlt_le _ _ r0)) _ _ B) as m0. exists (Rmin r (e*r/(m+1))). assert (P: 0<e*r/(m+1)) by (apply Rdiv_lt_0_compat; [now apply Rmult_lt_0_compat|lra]). split. now apply Rmin_glb_lt. intros X HX. pose proof (Rmin_l r (e*r/(m+1))). pose proof (Rmin_r r (e*r/(m+1))). assert (0<Rmin r (e*r/(m+1))) by now apply Rmin_glb_lt.
 eapply Rle_trans; [apply (bp_var0 r (Rmin r (e*r/(m+1))) f m X); auto|]. apply Rle_trans with (e*r/(m+1)/r*m). apply Rmult_le_compat_r; auto. apply Rmult_le_compat_r; auto. now apply Rlt_le,Rinv_0_lt_compat. replace (e*r/(m+1)/r*m) with (e*(m/(m+1))) by (field; lra). rewrite <- (Rmult_1_r e) at 2. apply Rmult_le_compat_l. lra. apply Rmult_le_reg_r with (m+1). lra. replace (m/(m+1)*(m+1)) with m by (field; lra). lra. Qed.
Theorem An_isq f : An f -> 0<f z0 -> An (fun X => /sqrt (f X)).
Proof. intros Hf r0. set (a := f z0) in *. set (Zr := fun (t:R) (i:nat) (s:bool) => match i with O => /sqrt a | _ => 0 end). set (x0 := fun (X:vec) (i:nat) (s:bool) => match i with O => /sqrt a | _ => -(f X-a)/2 end).
 destruct (flot_an 2 p_rac o_rac op_rac oo_rac Zr 1 1 x0 1) as [r [z [y [eta [r1 [e1 [Hy [_ H]]]]]]]]; try lra.
 - intros t Ht i s Hi. rewrite ch_rac by auto. unfold Zr. destruct i as [|[|i]]; try lia. replace (0*(/sqrt a*/sqrt a*/sqrt a)) with 0 by ring. apply (is_derive_const (V:=R_NormedModule)). apply (is_derive_const (V:=R_NormedModule)).
 - intros i s Hi. unfold x0. destruct i as [|i]. apply An_cst. unfold Rdiv. apply An_mult; [|apply An_cst]. apply An_opp,An_minus; [exact Hf|apply An_cst].
 - intros i s Hi. unfold x0,Zr. destruct i as [|i]; auto. fold a. field.
 - set (d0 := a/(2*(1+eta))). assert (dp: 0<d0) by (apply Rdiv_lt_0_compat; lra). destruct (An_cont f d0 Hf dp) as [r2 [r2p Hc]]. apply (An_ext (fun X => y X 0%nat false) _ (Rmin r r2)). now apply Rmin_glb_lt. 2: { apply Hy. lia. }
   intros X B. assert (B1: bv X r) by (apply (bv_le X (Rmin r r2)); auto; apply Rmin_l). assert (B2: bv X r2) by (apply (bv_le X (Rmin r r2)); auto; apply Rmin_r). destruct (H X B1) as [S [S0 [S1 _]]]. rewrite <- (S1 0%nat false) by lia.
   set (dl := f X-a). assert (D: Rabs dl<=d0) by exact (Hc X B2). assert (Pos: forall t, -eta<t<1+eta -> 0<a+dl*t). { intros t Ht. assert (Rabs (dl*t)<=a/2). { rewrite Rabs_mult. apply Rle_trans with (d0*(1+eta)). apply Rmult_le_compat; try apply Rabs_pos; auto. apply Rabs_le. lra. right. unfold d0. field. lra. } apply Rabs_le_between in H0. lra. }
   set (e := fun (t:R) (i:nat) (s:bool) => match i with O => /sqrt (a+dl*t) | _ => -dl/2 end). assert (Se: sol 2 p_rac o_rac e (-eta) (1+eta)).
   { intros t Ht i s Hi. rewrite ch_rac by auto. unfold e. destruct i as [|i]. 2: { apply (is_derive_const (V:=R_NormedModule)). } pose proof (Pos t Ht) as Pt. pose proof (sqrt_lt_R0 _ Pt) as sp. pose proof (sqrt_sqrt _ (Rlt_le _ _ Pt)) as ss. auto_derive. repeat split; auto; lra. field. lra. }
   assert (Q: eqn 2 (z X 1) (e 1)). { apply (unicite 2 p_rac o_rac op_rac oo_rac (z X) e (-eta) (1+eta) 0); auto; try lra. intros i s Hi. rewrite S0 by auto. unfold x0,e. destruct i as [|i]. now rewrite Rmult_0_r,Rplus_0_r. fold dl. reflexivity. }
   rewrite (Q 0%nat false) by lia. unfold e. do 2 f_equal. unfold dl. ring. Qed.
Lemma An_inv f : An f -> f z0<>0 -> An (fun X => /f X).
Proof. intros H N. apply (An_ext' (fun X => f X*(/sqrt (f X*f X)*/sqrt (f X*f X)))). 2: { apply An_mult; auto. apply An_mult; apply (An_isq (fun X => f X*f X)); try (now apply An_mult); nra. }
 intro X. destruct (Req_dec (f X) 0) as [E|E]. rewrite E,Rmult_0_l,Rinv_0. ring. assert (P: 0<f X*f X) by nra. pose proof (sqrt_lt_R0 _ P). rewrite <- Rinv_mult,sqrt_sqrt by lra. field. auto. Qed.
