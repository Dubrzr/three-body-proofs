(* L'etape de la recurrence : si l'on sait viser une forme depuis l'etat qui suit un rebond ideal, on sait la viser depuis l'etat d'avant. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot Prog26 Outil26 Kep Cote2 Demi Passage27 Flot26 Fam26 Leg27 Vol27 Lip27 Reg27 Noeud27 Fut27 Outil27 Rebond27. Import ListNotations. Open Scope R_scope.
Lemma kin_sw m1 m2 m3 w1 w2 u1 u2 : 0<m1 -> 0<m2 -> 0<m3 -> kin m3 m2 m1 u1 u2 w1 w2 = kin m1 m2 m3 w1 w2 u1 u2. Proof. intros. unfold kin. field. lra. Qed.
Lemma c8 (P:nat->Prop) : P 0%nat -> P 1%nat -> P 2%nat -> P 3%nat -> P 4%nat -> P 5%nat -> P 6%nat -> P 7%nat -> forall i, (i<8)%nat -> P i. Proof. intros. do 8 (destruct i as [|i]; [assumption|]). lia. Qed.
Lemma c4 (P:nat->Prop) : P 0%nat -> P 1%nat -> P 2%nat -> P 3%nat -> forall i, (i<4)%nat -> P i. Proof. intros. do 4 (destruct i as [|i]; [assumption|]). lia. Qed.
Lemma c47 (P:nat->Prop) : P 4%nat -> P 5%nat -> P 6%nat -> P 7%nat -> forall i, (4<=i<8)%nat -> P i. Proof. intros. do 4 (destruct i as [|i]; [lia|]). do 4 (destruct i as [|i]; [assumption|]). lia. Qed.
(* un etat voisin de l'ideal est bien separe *)
Lemma sepx Y1 Y2 Q1 Q2 d0 : 0<d0 -> d0<=nr Y1 Y2 -> d0<=nr Q1 Q2 -> d0<=nr (Y1+Q1) (Y2+Q2) -> exists r N, 0<r /\ 0<=N /\ forall x, pres r x (ide Y1 Y2 Q1 Q2) ->
 d0/2<=nr (x 0%nat) (x 1%nat) /\ d0/2<=nr (x 2%nat) (x 3%nat) /\ d0/2<=nr (x 0%nat-x 2%nat) (x 1%nat-x 3%nat) /\ forall i, (i<8)%nat -> Rabs (x i)<=N.
Proof. intros H0 H1 H2 H3. exists (Rmin 1 (d0/8)),(Nb Y1 Y2 Q1 Q2 0+1). split. apply Rmin_glb_lt; lra. split. pose proof (Nb1 Y1 Y2 Q1 Q2 0 ltac:(lra)). lra. intros x Px. pose proof (Rmin_l 1 (d0/8)) as q1. pose proof (Rmin_r 1 (d0/8)) as q2. set (r := Rmin 1 (d0/8)) in *.
 pose proof (Px 0%nat ltac:(lia)) as x0. pose proof (Px 1%nat ltac:(lia)) as x1. pose proof (Px 2%nat ltac:(lia)) as x2. pose proof (Px 3%nat ltac:(lia)) as x3. cbn [ide] in *.
 assert (G: forall a b a' b' s, Rabs (a-a')<=s -> Rabs (b-b')<=s -> d0<=nr a' b' -> s<=d0/4 -> d0/2<=nr a b). { intros a b a' b' s Ha Hb Hn Hs. pose proof (nr_ec a b a' b') as E. pose proof (nr_s (a-a') (b-b')) as F. apply ab_ in E. lra. }
 split; [|split; [|split]]. apply (G _ _ Y1 Y2 r); auto; lra. apply (G _ _ (-Q1) (-Q2) r); auto; [now rewrite nr_opp|lra]. apply (G _ _ (Y1+Q1) (Y2+Q2) (2*r)); auto; [| |lra].
 replace (x 0%nat-x 2%nat-(Y1+Q1)) with ((x 0%nat-Y1)+-(x 2%nat--Q1)) by ring. replace (2*r) with (r+r) by ring. apply ab2; auto. now rewrite Rabs_Ropp. replace (x 1%nat-x 3%nat-(Y2+Q2)) with ((x 1%nat-Y2)+-(x 3%nat--Q2)) by ring. replace (2*r) with (r+r) by ring. apply ab2; auto. now rewrite Rabs_Ropp.
 intros i Hi. specialize (Px i Hi). pose proof (ide_b Y1 Y2 Q1 Q2 0 i) as I. replace (x i) with (ide Y1 Y2 Q1 Q2 i+(x i-ide Y1 Y2 Q1 Q2 i)) by ring. eapply Rle_trans. apply Rabs_triang. lra. Qed.
Section Pas.
Variables m1 m2 m3 Y1 Y2 Q1 Q2 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation rr := (rr_ m2 m3 Y1 Y2 Q1 Q2). Notation lc := (lcc m2 m3 Y1 Y2 Q1 Q2). Notation Tt := (Tr m2 m3 Y1 Y2 Q1 Q2). Notation Hv := (Hh' m2 m3 Y1 Y2 Q1 Q2). Notation HH := (Hh m2 m3 Y1 Y2 Q1 Q2).
Hypotheses (Hg : 0<gg Y1 Y2 Q1 Q2) (Hc : cr Y1 Y2 Q1 Q2<>0) (Hr : 0<rr).
Notation ide_ := (ide Y1 Y2 Q1 Q2).
Definition Yp1 := qr1 Y1 Y2 Q1 Q2/rr. Definition Yp2 := qr2 Y1 Y2 Q1 Q2/rr.
Notation idp := (ide Yp1 Yp2 (-Y1) (-Y2)).
(* l'etat suivant, quand la deviation est exactement la bonne *)
Definition fam (i:nat) (x:vec) : R := if Nat.ltb i 4 then sop m2 m3 x (lcx m2 m3 x) Tt i else so m2 m3 x (lcx m2 m3 x) i.
Definition sg (x:vec) : vec := suiv rr (fun i => fam i x).
Lemma fam_id : forall i, (i<8)%nat -> fam i ide_ = match i with 0%nat => Y1 | 1%nat => Y2 | 2%nat => Yp1 | 3%nat => Yp2 | 4%nat => -(rr*Y1) | 5%nat => -(rr*Y2) | 6%nat => qr1 Y1 Y2 Q1 Q2 | _ => qr2 Y1 Y2 Q1 Q2 end.
Proof. destruct (so_id m2 m3 Y1 Y2 Q1 Q2 M2 M3 Hg) as [s4 [s5 [s6 s7]]]. pose proof (tens_id Y1 Y2 Q1 Q2 Hg) as te. destruct (Tr1 m2 m3 Y1 Y2 Q1 Q2 Hr) as [_ [_ [_ Tm]]]. unfold lcc in *. assert (Ti: Tt-1 = /rr) by (apply Rmult_eq_reg_l with rr; [rewrite Tm; field; lra|lra]).
 apply c8; unfold fam; cbn [Nat.ltb Nat.leb]; auto; unfold sop; rewrite te; rewrite ?s4,?s5,?s6,?s7,Ti; cbn [ide]; unfold Yp1,Yp2; field; lra. Qed.
Lemma sg_id : forall i, (i<8)%nat -> sg ide_ i = idp i.
Proof. intros i Hi. unfold sg. revert i Hi. apply c8; cbn [suiv ide]; rewrite fam_id by lia; auto; unfold Yp1,Yp2; field; lra. Qed.
Section Ray.
Variables L r : R. Hypotheses (HL : Rabs lc+1<=L) (r1 : 0<r<=1) (B : bonr Y1 Y2 Q1 Q2 L r).
Notation Rg_ := (Rg Y1 Y2 Q1 Q2 L).
Lemma HL0 : 0<=L. Proof. pose proof (Rabs_pos lc). lra. Qed.
Lemma lcx_mk x l : lcx m2 m3 (mk x l) = lcx m2 m3 x. Proof. reflexivity. Qed.
Lemma ray1 h : 0<h -> exists r2, 0<r2<=r /\ forall x, pres r2 x ide_ -> Rabs (lcx m2 m3 x-lc)<=h /\ Rabs (lcx m2 m3 x)<=L.
Proof. intro Hh_. pose proof HL0 as l0. destruct (LB_petit 9 (Rg_ r) (lcx m2 m3) (LB_lcx m2 m3 Y1 Y2 Q1 Q2 L l0 Hg r ltac:(lra) B) (Rmin 1 h) ltac:(apply Rmin_glb_lt; lra)) as [d [d0 H]]. pose proof (Rmin_l 1 h). pose proof (Rmin_r 1 h). exists (Rmin r d). pose proof (Rmin_l r d) as a. pose proof (Rmin_r r d) as b. split. split; auto. apply Rmin_glb_lt; lra. intros x Px.
 assert (P: Rabs (lcx m2 m3 x-lc)<=Rmin 1 h). { rewrite <- (lcx_mk x 0). unfold lcc. rewrite <- (lcx_mk ide_ 0). apply H. apply mk_Rg. intros i Hi. specialize (Px i Hi). lra. now rewrite Rabs_R0. apply ide_Rg; [lra|now rewrite Rabs_R0]. intros i Hi. destruct (Nat.eq_dec i 8) as [->|N]. cbn [mk]. rewrite Rminus_diag_eq,Rabs_R0; auto; lra. rewrite !mk_x by lia. specialize (Px i ltac:(lia)). lra. }
 split. lra. replace (lcx m2 m3 x) with (lc+(lcx m2 m3 x-lc)) by ring. eapply Rle_trans. apply Rabs_triang. lra. Qed.
Lemma LB_f r2 : 0<r2<=r -> (forall x, pres r2 x ide_ -> Rabs (lcx m2 m3 x)<=L) -> forall i, (i<8)%nat -> LB 9 (Rg_ r2) (fam i).
Proof. intros H2 Hl. pose proof HL0 as l0. assert (o: r2<=1) by lra. assert (Rm: forall z, Rg_ r2 z -> Rg_ r z) by (intros z Hz; eapply Rg_m; [|exact Hz]; lra). pose proof (LB_sub 9 _ _ _ Rm (LB_lcx m2 m3 Y1 Y2 Q1 Q2 L l0 Hg r ltac:(lra) B)) as Lc.
 assert (F: forall i, (4<=i<8)%nat -> LB 9 (Rg_ r2) (fun x => so m2 m3 x (lcx m2 m3 x) i)). { intros i Hi. apply (LB_ext 9 (Rg_ r2) (fun z => so m2 m3 (mk z (lcx m2 m3 z)) (mk z (lcx m2 m3 z) 8%nat) i)). intros z _. revert i Hi. apply c47; reflexivity.
   apply (LB_subst Y1 Y2 Q1 Q2 L r2 (fun z => so m2 m3 z (z 8%nat) i) (lcx m2 m3)); auto. now apply LB_so. intros z [Pz _]. now apply Hl. }
 assert (Te: LB 9 (Rg_ r2) tens). { apply LB_tens; auto. apply (qq0 Y1 Y2 Q1 Q2 Hg). intros z Hz. apply (B z). auto. } assert (P: forall k, (k<9)%nat -> LB 9 (Rg_ r2) (fun z => z k)) by (intros; now apply LBp).
 assert (Td: LB 9 (Rg_ r2) (fun x => Tt-tens x)) by (apply (LB_minus 9 (Rg_ r2) (fun _ => Tt) tens); auto; apply LB_c). assert (Mu: forall f g, LB 9 (Rg_ r2) f -> LB 9 (Rg_ r2) g -> LB 9 (Rg_ r2) (fun x => f x*g x)) by (intros; now apply LB_mult). assert (Pl: forall f g, LB 9 (Rg_ r2) f -> LB 9 (Rg_ r2) g -> LB 9 (Rg_ r2) (fun x => f x+g x)) by (intros; now apply LB_plus).
 apply c8; unfold fam; cbn [Nat.ltb Nat.leb]; try (apply F; lia); unfold sop.
 - apply (Pl (fun x => x 0%nat+tens x*x 4%nat) (fun x => so m2 m3 x (lcx m2 m3 x) 4*(Tt-tens x))). apply (Pl (fun x => x 0%nat) (fun x => tens x*x 4%nat)); [apply P; lia|apply (Mu tens (fun x => x 4%nat)); auto; apply P; lia]. apply (Mu (fun x => so m2 m3 x (lcx m2 m3 x) 4)); auto; apply F; lia.
 - apply (Pl (fun x => x 1%nat+tens x*x 5%nat) (fun x => so m2 m3 x (lcx m2 m3 x) 5*(Tt-tens x))). apply (Pl (fun x => x 1%nat) (fun x => tens x*x 5%nat)); [apply P; lia|apply (Mu tens (fun x => x 5%nat)); auto; apply P; lia]. apply (Mu (fun x => so m2 m3 x (lcx m2 m3 x) 5)); auto; apply F; lia.
 - apply (Mu (fun x => so m2 m3 x (lcx m2 m3 x) 6)); auto; apply F; lia. - apply (Mu (fun x => so m2 m3 x (lcx m2 m3 x) 7)); auto; apply F; lia. Qed.
Lemma suiv_p h x y : 0<h -> (forall i, (i<4)%nat -> Rabs (x i-y i)<=h) -> (forall i, (4<=i<8)%nat -> Rabs (x i-y i)<=rr*h) -> forall i, (i<8)%nat -> Rabs (suiv rr x i-suiv rr y i)<=h.
Proof. intros Hh_ H4 H8. assert (V: forall a b, Rabs (a-b)<=rr*h -> Rabs (a/rr-b/rr)<=h). { intros a b H. replace (a/rr-b/rr) with ((a-b)*/rr) by (field; lra). replace h with (rr*h*/rr) by (field; lra). apply abm; auto. rewrite Rabs_right. lra. apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto. } apply c8; cbn [suiv]; try (apply H4; lia); apply V; apply H8; lia. Qed.
Theorem rayon h rp : 0<h -> 0<rp -> exists r2, 0<r2<=r /\ (forall x, pres r2 x ide_ -> Rabs (lcx m2 m3 x-lc)<=h /\ Rabs (lcx m2 m3 x)<=L /\ pres rp (sg x) idp) /\
 forall e, 0<e -> exists d, 0<d /\ forall x y, pres r2 x ide_ -> pres r2 y ide_ -> (forall i, (4<=i<8)%nat -> Rabs (x i-y i)<=d) -> forall i, (4<=i<8)%nat -> Rabs (sg x i-sg y i)<=e.
Proof. intros Hh_ Hrp. destruct (ray1 h Hh_) as [r3 [R3 H3]]. pose proof (LB_f r3 R3 (fun x Px => proj2 (H3 x Px))) as F. set (h2 := Rmin rp (rr*rp)). assert (h20: 0<h2) by (apply Rmin_glb_lt; auto; now apply Rmult_lt_0_compat). destruct (LB_fam 9 (Rg_ r3) fam 8 F h2 h20) as [d [d0 Hd]].
 exists (Rmin r3 d). pose proof (Rmin_l r3 d) as a. pose proof (Rmin_r r3 d) as b. assert (rm0: 0<Rmin r3 d) by (apply Rmin_glb_lt; lra). set (rm := Rmin r3 d) in *. assert (Pm: forall x, pres rm x ide_ -> pres r3 x ide_) by (intros x Px i Hi; specialize (Px i Hi); lra). pose proof HL0 as l0. split. lra. split.
 - intros x Px. destruct (H3 x (Pm x Px)) as [A1 A2]. split; auto. split; auto. intros i Hi. rewrite <- sg_id by auto. unfold sg.
   assert (Fx: forall j, (j<8)%nat -> Rabs (fam j x-fam j ide_)<=h2). { intros j Hj. change (fam j x) with (fam j (mk x 0)). change (fam j ide_) with (fam j (mk ide_ 0)). revert j Hj. apply Hd. apply mk_Rg; auto. now rewrite Rabs_R0. apply ide_Rg; [lra|now rewrite Rabs_R0]. intros j Hj. destruct (Nat.eq_dec j 8) as [->|N]. cbn [mk]. rewrite Rminus_diag_eq,Rabs_R0; auto; lra. rewrite !mk_x by lia. specialize (Px j ltac:(lia)). lra. }
   pose proof (Rmin_l rp (rr*rp)) as q1. pose proof (Rmin_r rp (rr*rp)) as q2. fold h2 in q1,q2. apply suiv_p; auto. intros j Hj. specialize (Fx j ltac:(lia)). lra. intros j Hj. specialize (Fx j ltac:(lia)). lra.
 - intros e He. destruct (LB_fam 9 (Rg_ r3) fam 8 F (rr*e) ltac:(now apply Rmult_lt_0_compat)) as [d2 [d20 Hd2]]. exists d2. split; auto. intros x y Px Py Hxy.
   set (nm := fun (x:vec) i => if Nat.ltb i 4 then ide_ i else x i). assert (Nm: forall x, pres rm x ide_ -> Rg_ r3 (mk (nm x) 0)). { intros z Pz. apply mk_Rg; [|now rewrite Rabs_R0]. intros i Hi. unfold nm. destruct (Nat.ltb i 4). rewrite Rminus_diag_eq,Rabs_R0; auto; lra. specialize (Pz i Hi). lra. }
   assert (Fx: forall j, (4<=j<8)%nat -> Rabs (fam j x-fam j y)<=rr*e). { intros j Hj. replace (fam j x) with (fam j (mk (nm x) 0)) by (revert j Hj; apply c47; reflexivity). replace (fam j y) with (fam j (mk (nm y) 0)) by (revert j Hj; apply c47; reflexivity). assert (Hj': (j<8)%nat) by lia. revert Hj'. generalize j. clear j Hj. apply (Hd2 (mk (nm x) 0) (mk (nm y) 0) (Nm x Px) (Nm y Py)).
     intros j Hj. destruct (Nat.eq_dec j 8) as [->|N]. cbn [mk]. rewrite Rminus_diag_eq,Rabs_R0; auto; lra. rewrite !mk_x by lia. unfold nm. destruct (Nat.ltb j 4) eqn:E. rewrite Rminus_diag_eq,Rabs_R0; auto; lra. apply Nat.ltb_ge in E. apply Hxy. lia. }
   assert (V: forall a b, Rabs (a-b)<=rr*e -> Rabs (a/rr-b/rr)<=e). { intros u v H. replace (u/rr-v/rr) with ((u-v)*/rr) by (field; lra). replace e with (rr*e*/rr) by (field; lra). apply abm; auto. rewrite Rabs_right. lra. apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto. }
   unfold sg. apply c47; cbn [suiv]; apply V; apply Fx; lia. Qed.
End Ray.
End Pas.
