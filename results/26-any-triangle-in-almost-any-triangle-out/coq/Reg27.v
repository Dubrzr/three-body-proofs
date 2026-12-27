(* Les fonctions qui decrivent la sortie d'une rencontre sont bornees et lipschitziennes pres de l'etat ideal. Et le calcul qui dit quand la rencontre suivante aura lieu. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep Cote2 Leg27 Lip27. Open Scope R_scope.
Definition mk (x:vec) (l:R) : vec := fun i => match i with 8%nat => l | _ => x i end.
Lemma mk_x x l i : (i<8)%nat -> mk x l i = x i. Proof. intro H. do 8 (destruct i as [|i]; [reflexivity|]). lia. Qed.
(* l'angle de deviation qui prepare la rencontre suivante : W x (sortie) = 0 *)
Definition lcx (m2 m3:R) (x:vec) := (m2+m3)*(x 4%nat*x 7%nat-x 5%nat*x 6%nat)/((x 4%nat*x 6%nat+x 5%nat*x 7%nat)*p (x 6%nat) (x 7%nat)).
Section R.
Variables m2 m3 Y1 Y2 Q1 Q2 L : R. Hypotheses (M2 : 0<m2) (M3 : 0<m3) (HL : 0<=L) (HQ : 0<Q1^2+Q2^2).
Notation Mb := (m2+m3). Notation nu := (m3/(m2+m3)). Notation ide_ := (ide Y1 Y2 Q1 Q2).
Definition Rg r (z:vec) := pres r z ide_ /\ Rabs (z 8%nat)<=L.
Definition Nb := Rabs Y1+Rabs Y2+Rabs Q1+Rabs Q2+L+1.
Lemma Nb1 : 1<=Nb. Proof. unfold Nb. pose proof (Rabs_pos Y1). pose proof (Rabs_pos Y2). pose proof (Rabs_pos Q1). pose proof (Rabs_pos Q2). lra. Qed.
Lemma ide_b i : Rabs (ide_ i)<=Nb-1-L. Proof. unfold Nb. pose proof (Rabs_pos Y1). pose proof (Rabs_pos Y2). pose proof (Rabs_pos Q1). pose proof (Rabs_pos Q2). do 7 (destruct i as [|i]; [cbn [ide]; rewrite ?Rabs_Ropp; lra|]). cbn [ide]. lra. Qed.
Lemma Rg_b r z i : r<=1 -> Rg r z -> (i<9)%nat -> Rabs (z i)<=Nb.
Proof. intros Hr [P K] Hi. pose proof (ide_b i) as I. destruct (Nat.eq_dec i 8) as [->|N]. pose proof (Rabs_pos Y1). pose proof (Rabs_pos Y2). pose proof (Rabs_pos Q1). pose proof (Rabs_pos Q2). unfold Nb. lra. specialize (P i ltac:(lia)). replace (z i) with (ide_ i+(z i-ide_ i)) by ring. eapply Rle_trans. apply Rabs_triang. lra. Qed.
Lemma n9 : (0<9)%nat. Proof. lia. Qed.
Lemma LBp r i : r<=1 -> (i<9)%nat -> LB 9 (Rg r) (fun z => z i). Proof. intros Hr Hi. apply (LB_p 9 (Rg r) i Nb); auto. pose proof Nb1. lra. intros z Hz. now apply (Rg_b r). Qed.
Ltac lbp := first [apply LB_c; lia|apply LBp; [assumption|lia]].
Ltac lb := repeat first [lbp|apply LB_plus|apply LB_minus|apply LB_opp|apply LB_mult|apply LB_sq|apply LB_nr]; try exact n9.
Lemma Rg_m r r' z : r'<=r -> Rg r' z -> Rg r z. Proof. intros H [A B]. split; auto. intros i Hi. specialize (A i Hi). lra. Qed.
Lemma mk_Rg r x l : pres r x ide_ -> Rabs l<=L -> Rg r (mk x l). Proof. intros P H. split; auto. intros i Hi. rewrite mk_x by auto. now apply P. Qed.
Lemma ide_Rg r l : 0<=r -> Rabs l<=L -> Rg r (mk ide_ l). Proof. intros Hr H. apply mk_Rg; auto. intros i Hi. rewrite Rminus_diag_eq,Rabs_R0; auto. Qed.
(* une fonction positive au centre reste minoree tout pres ; elle ne depend pas de l *)
Lemma minore f v r : 0<r<=1 -> 0<v -> LB 9 (Rg r) f -> (forall l, f (mk ide_ l) = v) -> exists r', 0<r'<=r /\ forall z, Rg r' z -> v/2<=f z.
Proof. intros Hr Hv F E. destruct (LB_petit 9 (Rg r) f F (v/2) ltac:(lra)) as [d [d0 H]]. exists (Rmin r d). pose proof (Rmin_l r d) as a. pose proof (Rmin_r r d) as b. split. split; auto. now apply Rmin_glb_lt. intros z Hz. assert (Hz': Rg r z) by (now apply (Rg_m r (Rmin r d))). destruct Hz as [P K]. assert (C: Rg r (mk ide_ (z 8%nat))) by (apply ide_Rg; auto; lra).
 specialize (H z (mk ide_ (z 8%nat)) Hz' C). rewrite E in H. assert (Q: Rabs (f z-v)<=v/2); [|apply ab_ in Q; lra]. apply H. intros i Hi. destruct (Nat.eq_dec i 8) as [->|N]. cbn [mk]. rewrite Rminus_diag_eq,Rabs_R0; auto. lra. rewrite mk_x by lia. specialize (P i ltac:(lia)). lra. Qed.
Lemma u2_ : exists r, 0<r<=1 /\ forall z, Rg r z -> (Q1^2+Q2^2)/2<=z 6%nat^2+z 7%nat^2.
Proof. assert (o: 1<=1) by lra. apply (minore (fun z => z 6%nat^2+z 7%nat^2) (Q1^2+Q2^2) 1); auto. lra. lb. Qed.
(* la sortie, comme fonction de (x,l) *)
Definition tl (z:vec) := z 8%nat*p (z 6%nat) (z 7%nat)/Mb.
Lemma LB_tl r : r<=1 -> LB 9 (Rg r) tl. Proof. intro Hr. unfold tl,p,Rdiv. lb. Qed.
Lemma so_t (z:vec) i : (4<=i<8)%nat -> so m2 m3 z (z 8%nat) i = match i with 4%nat => z 4%nat-nu*z 6%nat+nu*(z1c (tl z)*z 6%nat-z2c (tl z)*z 7%nat) | 5%nat => z 5%nat-nu*z 7%nat+nu*(z1c (tl z)*z 7%nat+z2c (tl z)*z 6%nat) | 6%nat => z1c (tl z)*z 6%nat-z2c (tl z)*z 7%nat | _ => z1c (tl z)*z 7%nat+z2c (tl z)*z 6%nat end.
Proof. intro Hi. assert (H: 0<Mb) by lra. destruct (Zz Mb (z 6%nat) (z 7%nat) (z 8%nat) H) as [E1 E2]. unfold so,tl. cbv zeta. rewrite E1,E2. do 8 (destruct i as [|i]; [first [lia|reflexivity]|]). lia. Qed.
Lemma LB_z12 r : r<=1 -> LB 9 (Rg r) (fun z => z1c (tl z)) /\ LB 9 (Rg r) (fun z => z2c (tl z)).
Proof. intro Hr. pose proof (LB_tl r Hr) as T. assert (D: forall z, Rg r z -> 1<=Rabs (1+tl z^2)) by (intros z _; pose proof (pow2_ge_0 (tl z)); rewrite Rabs_right; lra). assert (N1: LB 9 (Rg r) (fun z => 1+tl z^2)). { apply LB_plus. apply LB_c. apply (LB_sq 9 (Rg r) tl); auto. }
 unfold z1c,z2c. split. apply (LB_div 9 (Rg r) (fun z => tl z^2-1) (fun z => 1+tl z^2) 1); auto. lra. apply (LB_minus 9 (Rg r) (fun z => tl z^2)). apply (LB_sq 9 (Rg r) tl); auto. apply LB_c. apply (LB_div 9 (Rg r) (fun z => 2*tl z) (fun z => 1+tl z^2) 1); auto. lra. apply (LB_mult 9 (Rg r) (fun _ => 2) tl); auto. apply LB_c. Qed.
Theorem LB_so r i : r<=1 -> (4<=i<8)%nat -> LB 9 (Rg r) (fun z => so m2 m3 z (z 8%nat) i).
Proof. intros Hr Hi. destruct (LB_z12 r Hr) as [Z1_ Z2_]. assert (P: forall k, (k<9)%nat -> LB 9 (Rg r) (fun z => z k)) by (intros; now apply LBp).
 assert (A: LB 9 (Rg r) (fun z => z1c (tl z)*z 6%nat-z2c (tl z)*z 7%nat)). { apply (LB_minus 9 (Rg r) (fun z => z1c (tl z)*z 6%nat) (fun z => z2c (tl z)*z 7%nat)); [apply (LB_mult 9 (Rg r) (fun z => z1c (tl z)) (fun z => z 6%nat))|apply (LB_mult 9 (Rg r) (fun z => z2c (tl z)) (fun z => z 7%nat))]; auto; apply P; lia. }
 assert (B: LB 9 (Rg r) (fun z => z1c (tl z)*z 7%nat+z2c (tl z)*z 6%nat)). { apply (LB_plus 9 (Rg r) (fun z => z1c (tl z)*z 7%nat) (fun z => z2c (tl z)*z 6%nat)); [apply (LB_mult 9 (Rg r) (fun z => z1c (tl z)) (fun z => z 7%nat))|apply (LB_mult 9 (Rg r) (fun z => z2c (tl z)) (fun z => z 6%nat))]; auto; apply P; lia. }
 apply (LB_ext 9 (Rg r) (fun z => match i with 4%nat => z 4%nat-nu*z 6%nat+nu*(z1c (tl z)*z 6%nat-z2c (tl z)*z 7%nat) | 5%nat => z 5%nat-nu*z 7%nat+nu*(z1c (tl z)*z 7%nat+z2c (tl z)*z 6%nat) | 6%nat => z1c (tl z)*z 6%nat-z2c (tl z)*z 7%nat | _ => z1c (tl z)*z 7%nat+z2c (tl z)*z 6%nat end)). intros z _. symmetry. now apply so_t.
 do 4 (destruct i as [|i]; [lia|]). destruct i as [|[|[|[|i]]]]; [| | | |lia]; auto.
 - apply (LB_plus 9 (Rg r) (fun z => z 4%nat-nu*z 6%nat) (fun z => nu*(z1c (tl z)*z 6%nat-z2c (tl z)*z 7%nat))). lb. apply (LB_mult 9 (Rg r) (fun _ => nu)); auto. apply LB_c.
 - apply (LB_plus 9 (Rg r) (fun z => z 5%nat-nu*z 7%nat) (fun z => nu*(z1c (tl z)*z 7%nat+z2c (tl z)*z 6%nat))). lb. apply (LB_mult 9 (Rg r) (fun _ => nu)); auto. apply LB_c. Qed.
Theorem LB_tens r : r<=1 -> (forall z, Rg r z -> (Q1^2+Q2^2)/2<=z 6%nat^2+z 7%nat^2) -> LB 9 (Rg r) tens.
Proof. intros Hr H. unfold tens. apply (LB_div 9 (Rg r) (fun z => -(z 2%nat*z 6%nat+z 3%nat*z 7%nat)) (fun z => z 6%nat^2+z 7%nat^2) ((Q1^2+Q2^2)/2)). lra. intros z Hz. specialize (H z Hz). rewrite Rabs_right; lra. lb. lb. Qed.
End R.
