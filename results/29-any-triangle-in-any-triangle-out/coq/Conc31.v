(* « atteintS X Y c » : comme « atteint », dans une classe de relevements avec spineur.  Mise bout a bout, retour, comparaison. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Exis30 Spin31 Exis31. Open Scope R_scope.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Cst := (Cst m1 m2 m3).
Definition atteintS dl h (X Y:nat->R) c := exists T0, 0<T0 /\ forall eta, 0<eta -> exists zeta, 0<zeta /\ forall tau n, 0<tau<=zeta -> Rabs (INR n*tau-T0)<=zeta -> exists Z, (chn n Z /\ chS n Z) /\ exS (Z 0%nat) X /\ exS (Z n) Y /\ Cst dl h tau n Z<=c+eta.
Lemma aS_a dl h X Y c : atteintS dl h X Y c -> atteint m1 m2 m3 dl h X Y c.
Proof. intros [T0 [t0 K]]. exists T0. split; auto. intros eta e0. destruct (K eta e0) as [z [z0 Kz]]. exists z. split; auto. intros tau n A B. destruct (Kz tau n A B) as [Z [[H1 _] [H2 [H3 H4]]]]. exists Z. split; auto. split. apply H2. split; auto. apply H3. Qed.
Lemma aS_le dl h X Y c c' : c<=c' -> atteintS dl h X Y c -> atteintS dl h X Y c'.
Proof. intros H [T0 [t0 K]]. exists T0. split; auto. intros eta e0. destruct (K eta e0) as [z [z0 Kz]]. exists z. split; auto. intros tau n A B. destruct (Kz tau n A B) as [Z [H1 [H2 [H3 H4]]]]. exists Z. split; [exact H1|split; [exact H2|split; [exact H3|lra]]]. Qed.
Lemma aS_ext dl h X Y X' Y' c : exS X X' -> exS Y Y' -> atteintS dl h X Y c -> atteintS dl h X' Y' c.
Proof. intros EX EY [T0 [t0 K]]. exists T0. split; auto. intros eta e0. destruct (K eta e0) as [z [z0 Kz]]. exists z. split; auto. intros tau n A B. destruct (Kz tau n A B) as [Z [H1 [H2 [H3 H4]]]]. exists Z. split; auto. split. eapply exS_t; eauto. split; auto. eapply exS_t; eauto. Qed.
Lemma aS_dl dl dl' h X Y c : dl<=dl' -> atteintS dl' h X Y c -> atteintS dl h X Y c.
Proof. intros H [T0 [t0 K]]. exists T0. split; auto. intros eta e0. destruct (K eta e0) as [z [z0 Kz]]. exists z. split; auto. intros tau n A B. destruct (Kz tau n A B) as [Z [H1 [H2 [H3 H4]]]]. exists Z. split; [exact H1|split; [exact H2|split; [exact H3|]]]. eapply Rle_trans; [|exact H4].
 apply som_le. intros j Hj. apply Rplus_le_compat_l. apply Rmult_le_compat_l. lra. apply Rplus_le_compat_r. apply W_mono; auto. apply rel_n. apply H1. lia. Qed.
Lemma chS_bout n1 n2 Z1 Z2 : chn n1 Z1 /\ chS n1 Z1 -> chn n2 Z2 /\ chS n2 Z2 -> exS (Z1 n1) (Z2 0%nat) -> exists Z, (chn (n1+n2) Z /\ chS (n1+n2) Z) /\ (forall j, (j<=n1)%nat -> Z j = Z1 j) /\ (forall j, exS (Z (n1+j)%nat) (Z2 j)).
Proof. intros [[A1 B1] [A3 B3]] [[A2 B2] [A4 B4]] E. set (Z := fun j => if Nat.leb j n1 then Z1 j else Z2 (j-n1)%nat). exists Z. assert (P1: forall j, (j<=n1)%nat -> Z j = Z1 j) by (intros j Hj; unfold Z; now rewrite (proj2 (Nat.leb_le _ _) Hj)).
 assert (P2: forall j, exS (Z (n1+j)%nat) (Z2 j)). { intros [|j]. rewrite Nat.add_0_r,P1; auto. unfold Z. destruct (Nat.leb_spec (n1+S j) n1). lia. replace (n1+S j-n1)%nat with (S j) by lia. apply exS_r. }
 split; [|split; auto]. split; split.
 - intros j Hj. destruct (Nat.le_gt_cases j n1) as [L|L]. rewrite P1; auto. replace j with (n1+(j-n1))%nat by lia. apply (rel_ext _ _ (ext10_s _ _ (proj1 (P2 _)))). apply A2. lia.
 - intros j e Hj He. destruct (Nat.lt_ge_cases j n1) as [L|L]. rewrite !P1 by lia. now apply B1. replace j with (n1+(j-n1))%nat by lia. rewrite <- Nat.add_succ_r. destruct (l_ext e _ _ He (proj1 (P2 (j-n1)%nat))) as [-> ->]. destruct (l_ext e _ _ He (proj1 (P2 (S (j-n1))))) as [-> ->]. apply B2; auto. lia.
 - intros j Hj. destruct (Nat.le_gt_cases j n1) as [L|L]. rewrite P1; auto. replace j with (n1+(j-n1))%nat by lia. apply (spr_ext _ _ (exS_s _ _ (P2 _))). apply A4. lia.
 - intros j Hj. destruct (Nat.lt_ge_cases j n1) as [L|L]. rewrite !P1 by lia. now apply B3. replace j with (n1+(j-n1))%nat by lia. rewrite <- Nat.add_succ_r. rewrite (exS_xi _ _ _ _ (P2 _) (P2 _)). apply B4. lia. Qed.
Theorem aS_tr dl h X Y Z_ c c' : atteintS dl h X Y c -> atteintS dl h Y Z_ c' -> atteintS dl h X Z_ (c+c').
Proof. intros [T1 [t1 K1]] [T2 [t2 K2]]. exists (T1+T2). split. lra. intros eta e0. destruct (K1 (eta/2) ltac:(lra)) as [z1 [p1 Kz1]]. destruct (K2 (eta/2) ltac:(lra)) as [z2 [p2 Kz2]].
 set (z := Rmin (Rmin z1 (z2/2)) T2). assert (z0: 0<z) by (apply Rmin_glb_lt; auto; apply Rmin_glb_lt; lra). assert (zA: z<=z1) by (eapply Rle_trans; [apply Rmin_l|apply Rmin_l]). assert (zB: z<=z2/2) by (eapply Rle_trans; [apply Rmin_l|apply Rmin_r]). assert (zC: z<=T2) by apply Rmin_r.
 exists z. split; auto. intros tau n [s0 s1] B. apply Rabs_le_between in B. destruct (nfloor_ex (T1/tau)) as [n1 [F1 F2]]. apply Rlt_le,Rdiv_lt_0_compat; auto.
 assert (G1: INR n1*tau<=T1). { apply (Rmult_le_compat_r tau) in F1; [|lra]. replace (T1/tau*tau) with T1 in F1 by (field; lra). lra. } assert (G2: T1<INR n1*tau+tau). { apply (Rmult_lt_compat_r tau) in F2; [|lra]. replace (T1/tau*tau) with T1 in F2 by (field; lra). lra. }
 assert (L: (n1<=n)%nat). { apply INR_le. apply (Rmult_le_reg_r tau); auto. lra. } set (n2 := (n-n1)%nat). assert (En: n = (n1+n2)%nat) by (unfold n2; lia). assert (Q: INR n2*tau = INR n*tau-INR n1*tau) by (rewrite En,plus_INR; ring).
 destruct (Kz1 tau n1) as [Y1 [C1 [A1 [B1 D1]]]]. lra. apply Rabs_le. lra. destruct (Kz2 tau n2) as [Y2 [C2 [A2 [B2 D2]]]]. lra. apply Rabs_le. lra.
 destruct (chS_bout n1 n2 Y1 Y2 C1 C2 (exS_t _ _ _ B1 (exS_s _ _ A2))) as [Zz [Ch [P1 P2]]]. exists Zz. rewrite En. split; auto. split. rewrite P1 by lia. auto. split. eapply exS_t; [apply P2|auto].
 unfold Chaine30.Cst. rewrite som_add. replace (c+c'+eta) with (c+eta/2+(c'+eta/2)) by field. apply Rplus_le_compat; (eapply Rle_trans; [|eassumption]); right; apply som_ext; intros j Hj.
 rewrite !P1 by lia. reflexivity. rewrite <- Nat.add_succ_r. rewrite (Kq_ext _ _ _ _ (dfr (Y2 j) (Y2 (S j)))) by (apply dfr_ext; apply ext10_4,P2). now rewrite (W_ext _ _ _ _ _ _ (ext10_4 _ _ (proj1 (P2 j)))). Qed.
Theorem aS_rev dl h X Y c : 0<=dl -> rel Y -> atteintS dl h X Y c -> atteintS dl h Y X c.
Proof. intros d0 RY [T0 [t0 K]]. exists T0. split; auto. intros eta e0. destruct (K (eta/2) ltac:(lra)) as [z [z0 Kz]]. assert (w0: 0<=W dl Y). { destruct (W0 m1 m2 m3 M1 M2 M3 dl Y d0 (rel_n _ RY) 0%nat ltac:(lia)) as [A [B _]]. lra. }
 set (z' := Rmin z (eta/2/(W dl Y+1))). assert (z'0: 0<z') by (apply Rmin_glb_lt; auto; apply Rdiv_lt_0_compat; lra). exists z'. split; auto. pose proof (Rmin_l z (eta/2/(W dl Y+1))) as zl. pose proof (Rmin_r z (eta/2/(W dl Y+1))) as zr. fold z' in zl,zr.
 intros tau n [A1 A2] B. destruct (Kz tau n) as [Z [[[C1 C2] [C3 C4]] [H1 [H2 H3]]]]. lra. eapply Rle_trans; eauto. exists (fun j => Z (n-j)%nat). split; [split; split|split; [|split]].
 - intros j Hj. apply C1. lia.
 - intros j e Hj He. specialize (C2 (n-S j)%nat e ltac:(lia) He). replace (S (n-S j)) with (n-j)%nat in C2 by lia. lra.
 - intros j Hj. apply C3. lia.
 - intros j Hj. specialize (C4 (n-S j)%nat ltac:(lia)). replace (S (n-S j)) with (n-j)%nat in C4 by lia. now rewrite xi_sy.
 - now rewrite Nat.sub_0_r.
 - now rewrite Nat.sub_diag.
 - unfold Chaine30.Cst in *. rewrite <- (som_rev n). rewrite (som_ext n _ (fun j => (Kq (dfr (Z j) (Z (S j)))/tau+tau*(W dl (Z j)+h))+(tau*W dl (Z (S j))-tau*W dl (Z j)))).
   2:{ intros j Hj. replace (n-(n-S j))%nat with (S j) by lia. replace (n-S (n-S j))%nat with j by lia. replace (Kq (dfr (Z (S j)) (Z j))) with (Kq (dfr (Z j) (Z (S j)))). ring. unfold Base30.Kq,tr. cbn [s1 s2]. unfold dfr. field. pose proof (Ms0 m1 m2 m3 M1 M2 M3). lra. }
   assert (P: forall f g k, som k (fun j => f j+g j) = som k f+som k g) by (intros f g k; induction k as [|k IH]; cbn [som]; [ring|rewrite IH; ring]). rewrite P. rewrite (som_tel n (fun j => tau*W dl (Z j))). rewrite (W_ext _ _ _ _ _ _ (ext10_4 _ _ (proj1 H2))).
   destruct (W0 m1 m2 m3 M1 M2 M3 dl (Z 0%nat) d0 (rel_n _ (C1 0%nat ltac:(lia))) 0%nat ltac:(lia)) as [q1 [q2 _]]. assert (0<=tau*W dl (Z 0%nat)) by (apply Rmult_le_pos; lra).
   assert (tau*W dl Y<=eta/2). { apply Rle_trans with (z'*(W dl Y+1)). apply Rmult_le_compat; lra. apply (Rmult_le_compat_r (W dl Y+1)) in zr; [|lra]. replace (eta/2/(W dl Y+1)*(W dl Y+1)) with (eta/2) in zr by (field; lra). exact zr. } lra. Qed.
(* une transformation qui respecte les relevements, l'energie cinetique et le potentiel transporte les chemins *)
Theorem aS_iso (F:vec->vec) dl h X Y c : (forall x, rel x -> spr x -> rel (F x) /\ spr (F x)) -> (forall x y e, (e<3)%nat -> rel x -> spr x -> rel y -> spr y -> dt e (F x) (F y) = dt e x y) -> (forall x y, rel x -> spr x -> rel y -> spr y -> xi (F x) (F y) = xi x y) -> (forall x y, exS x y -> exS (F x) (F y)) -> (forall x y, Kq (dfr (F x) (F y)) = Kq (dfr x y)) -> (forall x, W dl (F x) = W dl x) -> atteintS dl h X Y c -> atteintS dl h (F X) (F Y) c.
Proof. intros H1 H2 H3 H4 H5 H6 [T0 [t0 K]]. exists T0. split; auto. intros eta e0. destruct (K eta e0) as [z [z0 Kz]]. exists z. split; auto. intros tau n A B. destruct (Kz tau n A B) as [Z [[[C1 C2] [C3 C4]] [E1 [E2 E3]]]]. exists (fun j => F (Z j)). split; [split; split|split; [now apply H4|split; [now apply H4|]]].
 - intros j Hj. exact (proj1 (H1 (Z j) (C1 j Hj) (C3 j Hj))). - intros j e Hj He. change (0<=dt e (F (Z j)) (F (Z (S j)))). rewrite (H2 (Z j) (Z (S j)) e He (C1 j ltac:(lia)) (C3 j ltac:(lia)) (C1 (S j) ltac:(lia)) (C3 (S j) ltac:(lia))). now apply C2.
 - intros j Hj. exact (proj2 (H1 (Z j) (C1 j Hj) (C3 j Hj))).
 - intros j Hj. rewrite (H3 (Z j) (Z (S j)) (C1 j ltac:(lia)) (C3 j ltac:(lia)) (C1 (S j) ltac:(lia)) (C3 (S j) ltac:(lia))). now apply C4.
 - eapply Rle_trans; [|exact E3]. right. unfold Chaine30.Cst. apply som_ext. intros j Hj. now rewrite H5,H6. Qed.
End C.
