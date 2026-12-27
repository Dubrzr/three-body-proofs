(* Les deux echanges A (1 et 3) et B (2 et 3) verifient tout ce qu'il faut. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot FlotH Topo1 Vis Prog26 Outil26 Flot26 Base30 Chaine30 Conc30 Exis30 Euler30 Prog30 Flot30 Conv30 Etat30 Limite30 Rot30 Taille30 Triple30 Lcb30 Paire30 Corde30 Bornes30 Spin31 Exis31 Conc31 Rel31 Cordes31 Bornes31 Creux31 Vol30 Passage31 Permut31. Open Scope R_scope.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Ltac derl D := first [apply D; lia|apply (is_derive_opp (V:=R_NormedModule)); apply D; lia|apply (is_derive_minus (V:=R_NormedModule)); apply D; lia].
Lemma permA : perm m1 m2 m3 m3 m2 m1 pA' pA eA.
Proof. assert (sp: 0<Ms m1 m2 m3) by now apply Ms0. unfold Ms in sp. split.
 - intros x y H i Hi. revert i Hi. apply i10_; cbn [pA']; rewrite ?H by lia; auto.
 - intros x H. pose proof (H 0%nat ltac:(lia)) as h0. pose proof (H 1%nat ltac:(lia)) as h1. pose proof (H 2%nat ltac:(lia)) as h2. unfold l1,l2 in h0,h1,h2. simpl Nat.add in h0,h1,h2. simpl Nat.mul in h0,h1,h2. cbn [s1 s2] in h0,h1,h2. intros e He. rewrite nsA' by auto. revert e He. apply t3; unfold l1,l2; cbn [s1 s2 pA' eA Nat.add Nat.mul]; [exact h1|exact h0|]. destruct h2 as [a [b c]]. split; [|split; auto]. lra. lra.
 - intros x H. pose proof (H 0%nat ltac:(lia)) as h0. pose proof (H 1%nat ltac:(lia)) as h1. pose proof (H 2%nat ltac:(lia)) as h2. unfold l1,l2 in h0,h1,h2. simpl Nat.add in h0,h1,h2. simpl Nat.mul in h0,h1,h2. cbn [s1 s2] in h0,h1,h2. intros e He. rewrite nsA by auto. revert e He. apply t3; unfold l1,l2; cbn [s1 s2 pA eA Nat.add Nat.mul]; [exact h1|exact h0|]. destruct h2 as [a [b c]]. split; [|split; auto]. lra. lra.
 - intros e He. exists (eA e). split. now apply eAl. intros x y. revert e He. apply t3; unfold l1,l2; cbn [pA' eA Nat.add Nat.mul]; ring.
 - intro u. unfold Kq,tr,Ms. cbn [s1 s2 pA' mu]. field. lra.
 - intro u. unfold Kq,tr,Ms. cbn [s1 s2 pA mu]. field. lra.
 - intros dl x. unfold W,tr. rewrite !nsA' by lia. cbn [eA mu]. ring.
 - intros dl x. unfold W,tr. rewrite !nsA by lia. cbn [eA mu]. ring.
 - intros x y i Hi. revert i Hi. apply q4; unfold dfr; cbn [pA']; ring.
 - intros x i Hi. revert i Hi. apply i10_; cbn [pA' pA]; ring.
 - intros e x He. destruct (eAl e He). rewrite nsA,nsA' by auto. auto.
 - intros x i Hi. revert i Hi. apply q4; unfold vt; cbn [pA Nat.add]; reflexivity.
 - intros x y H. split; intros i Hi; revert i Hi; apply q4; cbn [pA pA']; rewrite ?H by lia; auto.
 - intros x i Hi. revert i Hi. apply c21; cbn [dq30 pA]; unfold F3; ring.
 - intros f l t D i Hi. revert i Hi. apply c21; cbn [pA]; derl D.
 - intros x [H K]. split. { pose proof (H 0%nat ltac:(lia)) as h0. pose proof (H 1%nat ltac:(lia)) as h1. pose proof (H 2%nat ltac:(lia)) as h2. unfold l1,l2 in h0,h1,h2. simpl Nat.add in h0,h1,h2. simpl Nat.mul in h0,h1,h2. cbn [s1 s2] in h0,h1,h2. intros e He. rewrite nsA by auto. revert e He. apply t3; unfold l1,l2; cbn [s1 s2 pA eA Nat.add Nat.mul]; [exact h1|exact h0|]. destruct h2 as [a [b c]]. split; [|split; auto]. lra. lra. }
   intros e He. rewrite nsA by auto. revert e He. apply t3; cbn [pA eA Nat.add]; [exact (K 1%nat ltac:(lia))|exact (K 0%nat ltac:(lia))|exact (K 2%nat ltac:(lia))].
 - intros x [a [b c]]. cbn [pA]. auto.
 - intros x i Hi. unfold acc. rewrite !nsA' by lia. revert i Hi. apply q4; cbn [pA' eA]; ring.
 - intros f l t D i Hi. revert i Hi. apply q4; cbn [pA']; derl D.
 - intros x y e H i Hi. pose proof (Rabs_pos (x 0%nat-y 0%nat)). pose proof (H 0%nat ltac:(lia)). pose proof (H 1%nat ltac:(lia)). pose proof (H 2%nat ltac:(lia)). pose proof (H 3%nat ltac:(lia)). revert i Hi. apply q4; cbn [pA pA']; split; lra.
 - intros x y [h1 [h2 [h3 h4]]]. unfold exw,wa,wb,wc,wd in *. cbn [pA']. rewrite ?h1,?h2,?h3,?h4. auto.
 - intros x y. unfold xi,wa,wb,wc,wd. cbn [pA']. field.
 - intros x [h1 [h2 [h3 [h4 [h5 h6]]]]]. unfold spr,l1,l2,wa,wb,wc,wd in *. simpl Nat.add in *. simpl Nat.mul in *. cbn [pA pA']. repeat split; lra.
 - intro x. unfold exw,wa,wb,wc,wd. cbn [pA pA']. repeat split; field.
 - intros g t [c1 [c2 [c3 c4]]]. unfold cw4,wa,wb,wc,wd in *. cbn [pA]. unfold Rdiv. repeat split; auto; repeat first [assumption|apply continuous_const|apply ctm|apply ctp|apply ctn|apply (continuous_opp (V:=R_NormedModule))]. Qed.
Lemma permB : perm m1 m2 m3 m1 m3 m2 pB' pB eB.
Proof. assert (sp: 0<Ms m1 m2 m3) by now apply Ms0. unfold Ms in sp. split.
 - intros x y H i Hi. revert i Hi. apply i10_; cbn [pB']; rewrite ?H by lia; auto.
 - intros x H. pose proof (H 0%nat ltac:(lia)) as h0. pose proof (H 1%nat ltac:(lia)) as h1. pose proof (H 2%nat ltac:(lia)) as h2. unfold l1,l2 in h0,h1,h2. simpl Nat.add in h0,h1,h2. simpl Nat.mul in h0,h1,h2. cbn [s1 s2] in h0,h1,h2. intros e He. rewrite nsB' by auto. destruct h0 as [a0 [b0 c0]]. destruct h1 as [a1 [b1 c1]]. destruct h2 as [a2 [b2 c2]]. revert e He. apply t3; unfold l1,l2; cbn [s1 s2 pB' eB Nat.add Nat.mul]; (split; [lra|split; [lra|auto]]).
 - intros x H. pose proof (H 0%nat ltac:(lia)) as h0. pose proof (H 1%nat ltac:(lia)) as h1. pose proof (H 2%nat ltac:(lia)) as h2. unfold l1,l2 in h0,h1,h2. simpl Nat.add in h0,h1,h2. simpl Nat.mul in h0,h1,h2. cbn [s1 s2] in h0,h1,h2. intros e He. rewrite nsB by auto. destruct h0 as [a0 [b0 c0]]. destruct h1 as [a1 [b1 c1]]. destruct h2 as [a2 [b2 c2]]. revert e He. apply t3; unfold l1,l2; cbn [s1 s2 pB eB Nat.add Nat.mul]; (split; [lra|split; [lra|auto]]).
 - intros e He. exists (eB e). split. now apply eBl. intros x y. revert e He. apply t3; unfold l1,l2; cbn [pB' eB Nat.add Nat.mul]; ring.
 - intro u. unfold Kq,tr,Ms. cbn [s1 s2 pB' mu]. field. lra.
 - intro u. unfold Kq,tr,Ms. cbn [s1 s2 pB mu]. field. lra.
 - intros dl x. unfold W,tr. rewrite !nsB' by lia. cbn [eB mu]. ring.
 - intros dl x. unfold W,tr. rewrite !nsB by lia. cbn [eB mu]. ring.
 - intros x y i Hi. revert i Hi. apply q4; unfold dfr; cbn [pB']; ring.
 - intros x i Hi. revert i Hi. apply i10_; cbn [pB' pB]; ring.
 - intros e x He. destruct (eBl e He). rewrite nsB,nsB' by auto. auto.
 - intros x i Hi. revert i Hi. apply q4; unfold vt; cbn [pB Nat.add]; reflexivity.
 - intros x y H. split; intros i Hi; revert i Hi; apply q4; cbn [pB pB']; rewrite ?H by lia; auto.
 - intros x i Hi. revert i Hi. apply c21; cbn [dq30 pB]; unfold F3; ring.
 - intros f l t D i Hi. revert i Hi. apply c21; cbn [pB]; derl D.
 - intros x [H K]. split. { pose proof (H 0%nat ltac:(lia)) as h0. pose proof (H 1%nat ltac:(lia)) as h1. pose proof (H 2%nat ltac:(lia)) as h2. unfold l1,l2 in h0,h1,h2. simpl Nat.add in h0,h1,h2. simpl Nat.mul in h0,h1,h2. cbn [s1 s2] in h0,h1,h2. intros e He. rewrite nsB by auto. destruct h0 as [a0 [b0 c0]]. destruct h1 as [a1 [b1 c1]]. destruct h2 as [a2 [b2 c2]]. revert e He. apply t3; unfold l1,l2; cbn [s1 s2 pB eB Nat.add Nat.mul]; (split; [lra|split; [lra|auto]]). }
   intros e He. rewrite nsB by auto. revert e He. apply t3; cbn [pB eB Nat.add]; [exact (K 2%nat ltac:(lia))|exact (K 1%nat ltac:(lia))|exact (K 0%nat ltac:(lia))].
 - intros x [a [b c]]. cbn [pB]. auto.
 - intros x i Hi. unfold acc. rewrite !nsB' by lia. revert i Hi. apply q4; cbn [pB' eB]; ring.
 - intros f l t D i Hi. revert i Hi. apply q4; cbn [pB']; derl D.
 - intros x y e H i Hi. assert (e0: 0<=e) by (eapply Rle_trans; [apply Rabs_pos|apply (H 0%nat); lia]). pose proof (H 0%nat ltac:(lia)) as a0. pose proof (H 1%nat ltac:(lia)) as a1. pose proof (H 2%nat ltac:(lia)) as a2. pose proof (H 3%nat ltac:(lia)) as a3. apply Rabs_le_between in a0. apply Rabs_le_between in a1. apply Rabs_le_between in a2. apply Rabs_le_between in a3. revert i Hi. apply q4; cbn [pB pB']; split; apply Rabs_le; lra.
 - intros x y [h1 [h2 [h3 h4]]]. unfold exw,wa,wb,wc,wd in *. cbn [pB']. rewrite ?h1,?h2,?h3,?h4. auto.
 - intros x y. unfold xi,wa,wb,wc,wd. cbn [pB']. field.
 - intros x [h1 [h2 [h3 [h4 [h5 h6]]]]]. unfold spr,l1,l2,wa,wb,wc,wd in *. simpl Nat.add in *. simpl Nat.mul in *. cbn [pB pB']. repeat split; lra.
 - intro x. unfold exw,wa,wb,wc,wd. cbn [pB pB']. repeat split; field.
 - intros g t [c1 [c2 [c3 c4]]]. unfold cw4,wa,wb,wc,wd in *. cbn [pB]. unfold Rdiv. repeat split; auto; repeat first [assumption|apply continuous_const|apply ctm|apply ctp|apply ctn|apply (continuous_opp (V:=R_NormedModule))]. Qed.
End C.
(* le passage, pour n'importe laquelle des trois paires *)
Definition creu e (f:R->vec) T ta tb ro := 0<=ta<tb /\ tb<=T /\ ns e (f ta) = ro /\ ns e (f tb) = ro /\ forall t, ta<=t<=tb -> ns e (f t)<=ro.
Definition passe m1 m2 m3 h sg Tm Bm e Y := forall eps, 0<eps -> exists e' d', 0<e' /\ 0<d' /\ forall dl f A B T S ta tb, 0<dl<=1 -> dl<=d' -> Dn m1 m2 m3 h sg Tm Bm dl f A B T S -> creu e f T ta tb (Y^2) ->
 forall y w, pr e' y w (f ta) (vt (f ta)) -> forall e2, 0<e2 -> exists y' w' x2 v2, pr e2 y' w' y w /\ vol m1 m2 m3 y' w' x2 v2 /\ pr eps x2 v2 (f tb) (vt (f tb)).
Lemma passe_0 m1 m2 m3 h sg Tm Bm : 0<m1 -> 0<m2 -> 0<m3 -> 0<h -> 0<sg -> 0<=Tm -> 0<=Bm -> exists Y0, 0<Y0<=1 /\ Y0<=sg/4 /\ forall Y, 0<Y<=Y0 -> passe m1 m2 m3 h sg Tm Bm 0 Y.
Proof. intros M1 M2 M3 h0 s0 T0 B0. destruct (bornes m1 m2 m3 M1 M2 M3 h sg Tm Bm h0 s0 T0 B0) as [K0 [K01 BB]]. destruct (passage m1 m2 m3 M1 M2 M3 h sg Tm Bm K0 h0 s0 B0 K01 BB) as [Y0 [Yp HP]]. destruct (y0_ m1 m2 M1 M2 sg K0 s0 K01) as [a [b [c _]]]. exists Y0. split; [lra|]. split; [lra|]. intros Y HY eps e0. exact (HP Y HY eps e0). Qed.
Lemma passe_p m1 m2 m3 n1 n2 n3 ta_ si pe h sg Tm Bm Y : perm m1 m2 m3 n1 n2 n3 ta_ si pe -> (forall x, ext4 (si (ta_ x)) x) -> passe n1 n2 n3 h sg Tm Bm 0 Y -> passe m1 m2 m3 h sg Tm Bm (pe 0%nat) Y.
Proof. intros P Inv HP eps e0. destruct (HP (eps/2) ltac:(lra)) as [e' [d' [e'0 [d'0 HQ]]]]. exists (e'/2),d'. split. lra. split; auto. intros dl f A B T S ta tb Hd Hl H Hc y w Hp e2 e20.
 assert (Nn: forall x, ns 0 (si x) = ns (pe 0%nat) x) by (intro x; apply (p_n _ _ _ _ _ _ _ _ _ P); lia). assert (Hc': creux (fun t => si (f t)) T ta tb (Y^2)). { destruct Hc as [a [b [c [d e]]]]. split; auto. split; auto. rewrite !Nn. split; auto. split; auto. intros t Ht. rewrite Nn. now apply e. }
 assert (Pv: forall x, ext4 (vt (si x)) (si (vt x))) by apply (p_v _ _ _ _ _ _ _ _ _ P). pose proof (p_inv _ _ _ _ _ _ _ _ _ P) as Pi.
 destruct (HQ dl (fun t => si (f t)) A B T S ta tb Hd Hl (Dn_p m1 m2 m3 n1 n2 n3 ta_ si pe P h sg Tm Bm dl f A B T S H) Hc' (si y) (si w)) with (e2 := e2/2) as [y' [w' [x2 [v2 [Q1 [Q2 Q3]]]]]]; [|lra|].
 { intros i Hi. rewrite (Pv (f ta) i Hi). replace e' with (2*(e'/2)) by field. split; apply (p_pr _ _ _ _ _ _ _ _ _ P); auto; intros j Hj; apply (Hp j Hj). }
 exists (ta_ y'),(ta_ w'),(ta_ x2),(ta_ v2). assert (Pi4: forall x i, (i<4)%nat -> ta_ (si x) i = x i) by (intros x i Hi; apply Pi; lia). split; [|split].
 - intros i Hi. rewrite <- (Pi4 y i Hi),<- (Pi4 w i Hi). replace e2 with (2*(e2/2)) by field. split; apply (p_pr _ _ _ _ _ _ _ _ _ P); auto; intros j Hj; apply (Q1 j Hj).
 - now apply (vol_p m1 m2 m3 n1 n2 n3 ta_ si pe P).
 - intros i Hi. assert (E: ta_ (vt (si (f tb))) i = vt (f tb) i). { rewrite <- (Pi4 (vt (f tb)) i Hi). apply (p_e4 _ _ _ _ _ _ _ _ _ P _ _ (Pv (f tb))); auto. } rewrite <- (Pi4 (f tb) i Hi),<- E. replace eps with (2*(eps/2)) by field. split; apply (p_pr _ _ _ _ _ _ _ _ _ P); auto; intros j Hj; apply (Q3 j Hj). Qed.
Theorem passe_ m1 m2 m3 h sg Tm Bm : 0<m1 -> 0<m2 -> 0<m3 -> 0<h -> 0<sg -> 0<=Tm -> 0<=Bm -> exists Y, 0<Y<=1 /\ Y<=sg/4 /\ forall e, (e<3)%nat -> passe m1 m2 m3 h sg Tm Bm e Y.
Proof. intros M1 M2 M3 h0 s0 T0 B0. destruct (passe_0 m1 m2 m3 h sg Tm Bm M1 M2 M3 h0 s0 T0 B0) as [Y0 [a0 [b0 H0]]]. destruct (passe_0 m3 m2 m1 h sg Tm Bm M3 M2 M1 h0 s0 T0 B0) as [Y1 [a1 [b1 H1]]]. destruct (passe_0 m1 m3 m2 h sg Tm Bm M1 M3 M2 h0 s0 T0 B0) as [Y2 [a2 [b2 H2]]].
 set (Y := Rmin Y0 (Rmin Y1 Y2)). pose proof (Rmin_l Y0 (Rmin Y1 Y2)) as c0. pose proof (Rmin_r Y0 (Rmin Y1 Y2)) as c1. pose proof (Rmin_l Y1 Y2). pose proof (Rmin_r Y1 Y2). fold Y in c0,c1. assert (Yp: 0<Y) by (repeat apply Rmin_glb_lt; lra). exists Y. split; [lra|]. split; [lra|]. apply t3.
 - apply H0. lra.
 - apply (passe_p m1 m2 m3 m3 m2 m1 pA' pA eA h sg Tm Bm Y (permA m1 m2 m3 M1 M2 M3)). intros x i Hi. revert i Hi. apply q4; reflexivity. apply H1. lra.
 - apply (passe_p m1 m2 m3 m1 m3 m2 pB' pB eB h sg Tm Bm Y (permB m1 m2 m3 M1 M2 M3)). intros x i Hi. revert i Hi. apply q4; cbn [pB pB']; ring. apply H2. lra. Qed.
