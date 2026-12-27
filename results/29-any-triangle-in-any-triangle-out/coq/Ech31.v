(* Changement d'echelle : positions multipliees par c, temps par c^(3/2), cout par c^(1/2). *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Relie31 Coupe31 RotS31 Seg31 Tour31 Iso31 Hopf31. Open Scope R_scope.
Lemma echS_l e c z : (e<3)%nat -> l1 e (echS c z) = sqrt c*l1 e z /\ l2 e (echS c z) = sqrt c*l2 e z. Proof. intro He. destruct (l_ext e _ _ He (echS_10 c z)) as [-> ->]. now apply ech_l. Qed.
Lemma echS_dt e c x y : (e<3)%nat -> 0<c -> dt e (echS c x) (echS c y) = c*dt e x y.
Proof. intros He Hc. unfold dt. destruct (echS_l e c x He) as [-> ->]. destruct (echS_l e c y He) as [-> ->]. assert (S: sqrt c*sqrt c = c) by (apply sqrt_sqrt; lra). rewrite <- S at 5. ring. Qed.
Lemma echS_xi c x y : xi (echS c x) (echS c y) = sqrt c*xi x y.
Proof. unfold xi. destruct (echS_w c x) as [-> [-> [-> ->]]]. destruct (echS_w c y) as [-> [-> [-> ->]]]. pose proof (rr2 c) as q. set (r := sqrt (sqrt c)) in *. rewrite <- q. ring. Qed.
Lemma echS_n e c z : 0<c -> (e<3)%nat -> ns e (echS c z) = c*ns e z. Proof. intros Hc He. destruct (s_ext e _ _ (ext10_4 _ _ (echS_10 c z))) as [_ [_ ->]]. apply ech_n. lra. Qed.
Lemma echS_W dl c z : 0<c -> relS z -> W 1 1 1 (c*dl) (echS c z) = /c*W 1 1 1 dl z.
Proof. intros Hc [Rz _]. rewrite !W1_e. unfold t3. rewrite !echS_n by (auto; lia). destruct (Rz 0%nat ltac:(lia)) as [_ [_ n0]]. destruct (Rz 1%nat ltac:(lia)) as [_ [_ n1]]. destruct (Rz 2%nat ltac:(lia)) as [_ [_ n2]]. field. repeat split; lra. Qed.
Lemma echS_Kd c x y : K1 (dfr (echS c x) (echS c y)) = c^2*K1 (dfr x y). Proof. rewrite !K1_e. cbv beta iota delta [dfr echS]. field. Qed.
Theorem aS_ech c dl h X Y C : 0<c -> relS X -> relS Y -> atteintS 1 1 1 dl h X Y C -> atteintS 1 1 1 (c*dl) (h/c) (echS c X) (echS c Y) (sqrt c*C).
Proof. intros Hc RX RY [T0 [t0 K]]. assert (s0: 0<sqrt c) by now apply sqrt_lt_R0. assert (Sq: sqrt c*sqrt c = c) by (apply sqrt_sqrt; lra). set (k := c*sqrt c). assert (k0: 0<k) by (apply Rmult_lt_0_compat; auto).
 exists (k*T0). split. now apply Rmult_lt_0_compat. intros eta e0. destruct (K (eta/sqrt c)) as [z [z0 Kz]]. now apply Rdiv_lt_0_compat. exists (k*z). split. now apply Rmult_lt_0_compat. intros tau n [A1 A2] B.
 destruct (Kz (tau/k) n) as [Z [[[C1 C2] [C3 C4]] [E1 [E2 E3]]]].
 { split. now apply Rdiv_lt_0_compat. apply (Rmult_le_reg_r k); auto. replace (tau/k*k) with tau by (field; lra). lra. }
 { replace (INR n*(tau/k)-T0) with ((INR n*tau-k*T0)/k) by (field; lra). unfold Rdiv. rewrite Rabs_mult,(Rabs_pos_eq (/k)) by (left; now apply Rinv_0_lt_compat). apply (Rmult_le_reg_r k); auto. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 assert (RZ: forall j, (j<=n)%nat -> relS (Z j)) by (intros j Hj; split; auto). exists (fun j => echS c (Z j)). split; [split; split|split; [now apply echS_ext|split; [now apply echS_ext|]]].
 - intros j Hj. exact (proj1 (echS_relS c (Z j) Hc (RZ j Hj))).
 - intros j e Hj He. change (0<=dt e (echS c (Z j)) (echS c (Z (S j)))). rewrite echS_dt by auto. apply Rmult_le_pos. lra. now apply C2.
 - intros j Hj. exact (proj2 (echS_relS c (Z j) Hc (RZ j Hj))).
 - intros j Hj. rewrite echS_xi. apply Rmult_le_pos. lra. now apply C4.
 - apply (Rmult_le_compat_l (sqrt c)) in E3; [|lra]. replace (sqrt c*(C+eta/sqrt c)) with (sqrt c*C+eta) in E3 by (field; lra). eapply Rle_trans; [|exact E3]. right. unfold Chaine30.Cst. rewrite <- som_scal. apply som_ext. intros j Hj. rewrite echS_Kd,echS_W by (auto; apply RZ; lia). unfold k. replace (c^2) with (c*(sqrt c*sqrt c)) by (rewrite Sq; ring). set (r := sqrt c) in *. rewrite <- Sq. field. lra. Qed.
