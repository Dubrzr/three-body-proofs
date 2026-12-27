(* « atteint X Y c » : on peut aller du point releve X au point releve Y pour un cout c (a une erreur aussi petite que l'on veut), par des chaines a pas egaux.  Mise bout a bout, retour, chemins derivables. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30. Open Scope R_scope.
Lemma som_add n m f : som (n+m) f = som n f+som m (fun j => f (n+j)%nat). Proof. induction m as [|m IH]; cbn [som]. rewrite Nat.add_0_r. ring. rewrite Nat.add_succ_r. cbn [som]. rewrite IH. ring. Qed.
Lemma som_ext n f g : (forall i, (i<n)%nat -> f i = g i) -> som n f = som n g. Proof. induction n as [|n IH]; intro H; cbn [som]; auto. rewrite IH,H; auto. Qed.
Lemma som_scal n c f : som n (fun i => c*f i) = c*som n f. Proof. induction n as [|n IH]; cbn [som]. ring. rewrite IH. ring. Qed.
Lemma som_tel n f : som n (fun i => f (S i)-f i) = f n-f 0%nat. Proof. induction n as [|n IH]; cbn [som]. ring. rewrite IH. ring. Qed.
Lemma som_rev n f : som n (fun i => f (n-S i)%nat) = som n f.
Proof. revert f. induction n as [|n IH]; intro f. reflexivity. replace (S n) with (1+n)%nat at 1 by lia. rewrite som_add. cbn [som]. rewrite (som_ext n _ (fun i => f (n-S i)%nat)) by (intros i Hi; f_equal; lia). rewrite IH. replace (S n-1)%nat with n by lia. ring. Qed.
Lemma choix (P:nat->R->Prop) n : (forall j, (j<=n)%nat -> exists u, P j u) -> exists U:nat->R, forall j, (j<=n)%nat -> P j (U j).
Proof. induction n as [|n IH]; intro H. destruct (H 0%nat ltac:(lia)) as [u Hu]. exists (fun _ => u). intros j Hj. now replace j with 0%nat by lia. destruct IH as [U HU]. intros; apply H; lia. destruct (H (S n) ltac:(lia)) as [u Hu]. exists (fun j => if Nat.eqb j (S n) then u else U j). intros j Hj. destruct (Nat.eqb_spec j (S n)) as [->|N]; auto. apply HU. lia. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Cst := (Cst m1 m2 m3).
Definition atteint dl h (X Y:nat->R) c := exists T0, 0<T0 /\ forall eta, 0<eta -> exists zeta, 0<zeta /\ forall tau n, 0<tau<=zeta -> Rabs (INR n*tau-T0)<=zeta -> exists Z, chn n Z /\ ext10 (Z 0%nat) X /\ ext10 (Z n) Y /\ Cst dl h tau n Z<=c+eta.
Lemma atteint_le dl h X Y c c' : c<=c' -> atteint dl h X Y c -> atteint dl h X Y c'.
Proof. intros H [T0 [t0 K]]. exists T0. split; auto. intros eta e0. destruct (K eta e0) as [z [z0 Kz]]. exists z. split; auto. intros tau n A B. destruct (Kz tau n A B) as [Z [H1 [H2 [H3 H4]]]]. exists Z. split; [exact H1|split; [exact H2|split; [exact H3|lra]]]. Qed.
Lemma ext10_t x y z : ext10 x y -> ext10 y z -> ext10 x z. Proof. intros A B i Hi. rewrite A; auto. Qed.
Lemma ext10_s x y : ext10 x y -> ext10 y x. Proof. intros A i Hi. now rewrite A. Qed.
Lemma atteint_ext dl h X Y X' Y' c : ext10 X X' -> ext10 Y Y' -> atteint dl h X Y c -> atteint dl h X' Y' c.
Proof. intros EX EY [T0 [t0 K]]. exists T0. split; auto. intros eta e0. destruct (K eta e0) as [z [z0 Kz]]. exists z. split; auto. intros tau n A B. destruct (Kz tau n A B) as [Z [H1 [H2 [H3 H4]]]]. exists Z. split; auto. split. eapply ext10_t; eauto. split; auto. eapply ext10_t; eauto. Qed.
Lemma W_mono dl dl' x : dl<=dl' -> (forall e, (e<3)%nat -> 0<ns e x) -> W dl x<=W dl' x.
Proof. intros H P. apply tr_le. intros e He. apply Rmult_le_compat_l. now apply Rlt_le,mu0. apply Rplus_le_compat_l. apply Rmult_le_compat_r; auto. apply Rlt_le,Rinv_0_lt_compat. pose proof (P e He). nra. Qed.
Lemma rel_n z : rel z -> forall e, (e<3)%nat -> 0<ns e z. Proof. intros R e He. now apply R. Qed.
Lemma atteint_dl dl dl' h X Y c : dl<=dl' -> atteint dl' h X Y c -> atteint dl h X Y c.
Proof. intros H [T0 [t0 K]]. exists T0. split; auto. intros eta e0. destruct (K eta e0) as [z [z0 Kz]]. exists z. split; auto. intros tau n A B. destruct (Kz tau n A B) as [Z [H1 [H2 [H3 H4]]]]. exists Z. split; [exact H1|split; [exact H2|split; [exact H3|]]]. eapply Rle_trans; [|exact H4].
 apply som_le. intros j Hj. apply Rplus_le_compat_l. apply Rmult_le_compat_l. lra. apply Rplus_le_compat_r. apply W_mono; auto. apply rel_n. apply H1. lia. Qed.
Lemma dfr_ext x y x' y' : ext4 x x' -> ext4 y y' -> ext4 (dfr x y) (dfr x' y'). Proof. intros A B i Hi. unfold dfr. now rewrite A,B. Qed.
Lemma chn_bout n1 n2 Z1 Z2 : chn n1 Z1 -> chn n2 Z2 -> ext10 (Z1 n1) (Z2 0%nat) -> exists Z, chn (n1+n2) Z /\ (forall j, (j<=n1)%nat -> Z j = Z1 j) /\ (forall j, ext10 (Z (n1+j)%nat) (Z2 j)).
Proof. intros [A1 B1] [A2 B2] E. set (Z := fun j => if Nat.leb j n1 then Z1 j else Z2 (j-n1)%nat). exists Z. assert (P1: forall j, (j<=n1)%nat -> Z j = Z1 j) by (intros j Hj; unfold Z; now rewrite (proj2 (Nat.leb_le _ _) Hj)).
 assert (P2: forall j, ext10 (Z (n1+j)%nat) (Z2 j)). { intros [|j]. rewrite Nat.add_0_r,P1; auto. unfold Z. destruct (Nat.leb_spec (n1+S j) n1). lia. replace (n1+S j-n1)%nat with (S j) by lia. intros i _. reflexivity. }
 split; [|split; auto]. split.
 - intros j Hj. destruct (Nat.le_gt_cases j n1) as [L|L]. rewrite P1; auto. replace j with (n1+(j-n1))%nat by lia. apply (rel_ext _ _ (ext10_s _ _ (P2 _))). apply A2. lia.
 - intros j e Hj He. destruct (Nat.lt_ge_cases j n1) as [L|L]. rewrite !P1 by lia. now apply B1. replace j with (n1+(j-n1))%nat by lia. rewrite <- Nat.add_succ_r. destruct (l_ext e _ _ He (P2 (j-n1)%nat)) as [-> ->]. destruct (l_ext e _ _ He (P2 (S (j-n1)))) as [-> ->]. apply B2; auto. lia. Qed.
Theorem atteint_tr dl h X Y Z_ c c' : atteint dl h X Y c -> atteint dl h Y Z_ c' -> atteint dl h X Z_ (c+c').
Proof. intros [T1 [t1 K1]] [T2 [t2 K2]]. exists (T1+T2). split. lra. intros eta e0. destruct (K1 (eta/2) ltac:(lra)) as [z1 [p1 Kz1]]. destruct (K2 (eta/2) ltac:(lra)) as [z2 [p2 Kz2]].
 set (z := Rmin (Rmin z1 (z2/2)) T2). assert (z0: 0<z) by (apply Rmin_glb_lt; auto; apply Rmin_glb_lt; lra). assert (zA: z<=z1) by (eapply Rle_trans; [apply Rmin_l|apply Rmin_l]). assert (zB: z<=z2/2) by (eapply Rle_trans; [apply Rmin_l|apply Rmin_r]). assert (zC: z<=T2) by apply Rmin_r.
 exists z. split; auto. intros tau n [s0 s1] B. apply Rabs_le_between in B. destruct (nfloor_ex (T1/tau)) as [n1 [F1 F2]]. apply Rlt_le,Rdiv_lt_0_compat; auto.
 assert (G1: INR n1*tau<=T1). { apply (Rmult_le_compat_r tau) in F1; [|lra]. replace (T1/tau*tau) with T1 in F1 by (field; lra). lra. } assert (G2: T1<INR n1*tau+tau). { apply (Rmult_lt_compat_r tau) in F2; [|lra]. replace (T1/tau*tau) with T1 in F2 by (field; lra). lra. }
 assert (L: (n1<=n)%nat). { apply INR_le. apply (Rmult_le_reg_r tau); auto. lra. } set (n2 := (n-n1)%nat). assert (En: n = (n1+n2)%nat) by (unfold n2; lia). assert (Q: INR n2*tau = INR n*tau-INR n1*tau) by (rewrite En,plus_INR; ring).
 destruct (Kz1 tau n1) as [Y1 [C1 [A1 [B1 D1]]]]. lra. apply Rabs_le. lra. destruct (Kz2 tau n2) as [Y2 [C2 [A2 [B2 D2]]]]. lra. apply Rabs_le. lra.
 destruct (chn_bout n1 n2 Y1 Y2 C1 C2 (ext10_t _ _ _ B1 (ext10_s _ _ A2))) as [Zz [Ch [P1 P2]]]. exists Zz. rewrite En. split; auto. split. rewrite P1 by lia. auto. split. eapply ext10_t; [apply P2|auto].
 unfold Chaine30.Cst. rewrite som_add. replace (c+c'+eta) with (c+eta/2+(c'+eta/2)) by field. apply Rplus_le_compat; (eapply Rle_trans; [|eassumption]); right; apply som_ext; intros j Hj.
 rewrite !P1 by lia. reflexivity. rewrite <- Nat.add_succ_r. rewrite (Kq_ext _ _ _ _ (dfr (Y2 j) (Y2 (S j)))) by (apply dfr_ext; apply ext10_4,P2). now rewrite (W_ext _ _ _ _ _ _ (ext10_4 _ _ (P2 j))). Qed.
Theorem atteint_rev dl h X Y c : 0<=dl -> rel Y -> atteint dl h X Y c -> atteint dl h Y X c.
Proof. intros d0 RY [T0 [t0 K]]. exists T0. split; auto. intros eta e0. destruct (K (eta/2) ltac:(lra)) as [z [z0 Kz]]. assert (w0: 0<=W dl Y). { destruct (W0 m1 m2 m3 M1 M2 M3 dl Y d0 (rel_n _ RY) 0%nat ltac:(lia)) as [A [B _]]. lra. }
 set (z' := Rmin z (eta/2/(W dl Y+1))). assert (z'0: 0<z') by (apply Rmin_glb_lt; auto; apply Rdiv_lt_0_compat; lra). exists z'. split; auto. pose proof (Rmin_l z (eta/2/(W dl Y+1))) as zl. pose proof (Rmin_r z (eta/2/(W dl Y+1))) as zr. fold z' in zl,zr.
 intros tau n [A1 A2] B. destruct (Kz tau n) as [Z [[C1 C2] [H1 [H2 H3]]]]. lra. eapply Rle_trans; eauto. exists (fun j => Z (n-j)%nat). split; [split|split; [|split]].
 - intros j Hj. apply C1. lia.
 - intros j e Hj He. specialize (C2 (n-S j)%nat e ltac:(lia) He). replace (S (n-S j)) with (n-j)%nat in C2 by lia. lra.
 - now rewrite Nat.sub_0_r.
 - now rewrite Nat.sub_diag.
 - unfold Chaine30.Cst in *. rewrite <- (som_rev n). rewrite (som_ext n _ (fun j => (Kq (dfr (Z j) (Z (S j)))/tau+tau*(W dl (Z j)+h))+(tau*W dl (Z (S j))-tau*W dl (Z j)))).
   2:{ intros j Hj. replace (n-(n-S j))%nat with (S j) by lia. replace (n-S (n-S j))%nat with j by lia. replace (Kq (dfr (Z (S j)) (Z j))) with (Kq (dfr (Z j) (Z (S j)))). ring. unfold Base30.Kq,tr. cbn [s1 s2]. unfold dfr. field. pose proof (Ms0 m1 m2 m3 M1 M2 M3). lra. }
   assert (P: forall f g k, som k (fun j => f j+g j) = som k f+som k g) by (intros f g k; induction k as [|k IH]; cbn [som]; [ring|rewrite IH; ring]). rewrite P. rewrite (som_tel n (fun j => tau*W dl (Z j))). rewrite (W_ext _ _ _ _ _ _ (ext10_4 _ _ H2)).
   destruct (W0 m1 m2 m3 M1 M2 M3 dl (Z 0%nat) d0 (rel_n _ (C1 0%nat ltac:(lia))) 0%nat ltac:(lia)) as [q1 [q2 _]]. assert (0<=tau*W dl (Z 0%nat)) by (apply Rmult_le_pos; lra).
   assert (tau*W dl Y<=eta/2). { apply Rle_trans with (z'*(W dl Y+1)). apply Rmult_le_compat; lra. apply (Rmult_le_compat_r (W dl Y+1)) in zr; [|lra]. replace (eta/2/(W dl Y+1)*(W dl Y+1)) with (eta/2) in zr by (field; lra). exact zr. } lra. Qed.
End C.
