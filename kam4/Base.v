(* Passage aux lettres complexes : la partie lineaire est une rotation, les termes d'ordre 2 et 3 sont donnes par h0 et d0. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Subst Subst2 Norm Mots Grando Etape Etape2 Lineaire. Import ListNotations. Open Scope C_scope.
Definition lr (X:vec) (i:nat) : C := RtoC (X i).
Notation cR f v := (f R Rplus Rminus Rmult Rinv sqrt IZR v).
Lemma cr_c x : cr IZR x = RtoC x. Proof. reflexivity. Qed.
Section B.
Variable v : nat->nat->nat->R.
Notation U := (UU v). Notation V := (VV v). Notation Upp := (Up v). Notation Vpp := (Vp v).
Definition cq2 i w : C := RtoC (q2 Rminus IZR v i w). Definition cq3 i w : C := RtoC (q3 Rplus Rminus Rmult Rinv IZR v i w). Definition cq1 i w : C := RtoC (q1 R IZR v i w).
Definition uR := u_ R Rplus Rminus Rmult Rinv sqrt IZR v. Definition h0R := h0 R Rplus Rminus Rmult Rinv sqrt IZR v. Definition d0R := d0 R Rplus Rminus Rmult Rinv sqrt IZR v.
Definition MR := M_ R Rplus Rminus Rmult Rinv sqrt IZR v. Definition OR := O_ R Rplus Rminus Rmult Rinv sqrt IZR v.
Definition S0 (Y:vec) : vec := fun i => match i with 0%nat => (U 0%nat 0%nat*Y 0%nat+U 0%nat 1%nat*Y 1%nat)%R | 1%nat => (U 1%nat 0%nat*Y 0%nat+U 1%nat 1%nat*Y 1%nat)%R | 2%nat => (V 0%nat 0%nat*Y 2%nat+V 0%nat 1%nat*Y 3%nat)%R | 3%nat => (V 1%nat 0%nat*Y 2%nat+V 1%nat 1%nat*Y 3%nat)%R | _ => 0%R end.
Definition S1 (W:vec) : vec := fun i => match i with 0%nat => (Upp 0%nat 0%nat*W 0%nat+Upp 0%nat 1%nat*W 1%nat)%R | 1%nat => (Upp 1%nat 0%nat*W 0%nat+Upp 1%nat 1%nat*W 1%nat)%R | 2%nat => (Vpp 0%nat 0%nat*W 2%nat+Vpp 0%nat 1%nat*W 3%nat)%R | 3%nat => (Vpp 1%nat 0%nat*W 2%nat+Vpp 1%nat 1%nat*W 3%nat)%R | _ => 0%R end.
Lemma S0_l Y i : (i<4)%nat -> lr (S0 Y) i = S4c (fun j => MR i j*zz Y j).
Proof. intro H. rewrite S4_c. destruct i as [|[|[|[|i]]]]; try lia; unfold lr,S0,MR,M_,hf,cr,ci,ng,zz; cbn [Nat.ltb Nat.leb Nat.modulo Nat.divmod fst snd Nat.sub]; apply injective_projections; cbn [fst snd Cmult Cplus RtoC];
 change (UU_ R Rplus Rminus Rmult Rinv sqrt IZR v) with U; change (VV_ R Rplus Rminus Rmult Rinv sqrt IZR v) with V; field. Qed.
Lemma S1_l W j : (j<2)%nat -> zz (S1 W) j = S4c (fun i => OR j i*lr W i).
Proof. intro H. rewrite S4_c. destruct j as [|[|j]]; try lia; unfold lr,S1,OR,O_,cr,ci,zz; apply injective_projections; cbn [fst snd Cmult Cplus RtoC]; change (UP R Rplus Rminus Rmult Rinv sqrt IZR v) with Upp; change (VP R Rplus Rminus Rmult Rinv sqrt IZR v) with Vpp; ring. Qed.
Hypotheses (dA:detr (lA v)<>0%R)(dD:detr (lD v)<>0%R)(dAU:detr (mmr (lA v) U)<>0%R)(dCU:detr (mmr (lC v) U)<>0%R)(p1:(0<L1 v)%R)(p2:(0<L2 v)%R)(ps:(0<=dsc Rplus Rminus Rmult IZR (gr v))%R).
Definition lp (X:vec) : vec := fun i => (v 1%nat i 0%nat*X 0%nat+v 1%nat i 1%nat*X 1%nat+v 1%nat i 2%nat*X 2%nat+v 1%nat i 3%nat*X 3%nat)%R.
Lemma lin_u Y j : (j<2)%nat -> zz (S1 (lp (S0 Y))) j = uR j*zz Y j.
Proof. intro Hj. pose proof (lin_A v dAU) as HA. pose proof (lin_B v dA dAU p1 p2 ps) as HB. pose proof (lin_C v dCU) as HC. pose proof (lin_D v dD dCU p1 p2) as HD. unfold mm,lA,lB,lC,lD,bA,bB,bC,bD in HA,HB,HC,HD. cbn [Nat.add] in HA,HB,HC,HD.
 pose proof (HA j 0%nat Hj ltac:(lia)) as a0. pose proof (HA j 1%nat Hj ltac:(lia)) as a1. pose proof (HB j 0%nat Hj ltac:(lia)) as b0. pose proof (HB j 1%nat Hj ltac:(lia)) as b1. pose proof (HC j 0%nat Hj ltac:(lia)) as e0. pose proof (HC j 1%nat Hj ltac:(lia)) as e1. pose proof (HD j 0%nat Hj ltac:(lia)) as f0. pose proof (HD j 1%nat Hj ltac:(lia)) as f1. clear HA HB HC HD.
 assert (E1: forall j, (j<2)%nat -> S1 (lp (S0 Y)) j = ((( Upp j 0%nat*v 1%nat 0%nat 0%nat+Upp j 1%nat*v 1%nat 1%nat 0%nat)*U 0%nat 0%nat+(Upp j 0%nat*v 1%nat 0%nat 1%nat+Upp j 1%nat*v 1%nat 1%nat 1%nat)*U 1%nat 0%nat)*Y 0%nat+((Upp j 0%nat*v 1%nat 0%nat 0%nat+Upp j 1%nat*v 1%nat 1%nat 0%nat)*U 0%nat 1%nat+(Upp j 0%nat*v 1%nat 0%nat 1%nat+Upp j 1%nat*v 1%nat 1%nat 1%nat)*U 1%nat 1%nat)*Y 1%nat+((Upp j 0%nat*v 1%nat 0%nat 2%nat+Upp j 1%nat*v 1%nat 1%nat 2%nat)*V 0%nat 0%nat+(Upp j 0%nat*v 1%nat 0%nat 3%nat+Upp j 1%nat*v 1%nat 1%nat 3%nat)*V 1%nat 0%nat)*Y 2%nat+((Upp j 0%nat*v 1%nat 0%nat 2%nat+Upp j 1%nat*v 1%nat 1%nat 2%nat)*V 0%nat 1%nat+(Upp j 0%nat*v 1%nat 0%nat 3%nat+Upp j 1%nat*v 1%nat 1%nat 3%nat)*V 1%nat 1%nat)*Y 3%nat)%R) by (intros k Hk; destruct k as [|[|k]]; try lia; unfold S1,lp,S0; ring).
 assert (E3: forall j, (j<2)%nat -> S1 (lp (S0 Y)) (2+j)%nat = (((Vpp j 0%nat*v 1%nat 2%nat 0%nat+Vpp j 1%nat*v 1%nat 3%nat 0%nat)*U 0%nat 0%nat+(Vpp j 0%nat*v 1%nat 2%nat 1%nat+Vpp j 1%nat*v 1%nat 3%nat 1%nat)*U 1%nat 0%nat)*Y 0%nat+((Vpp j 0%nat*v 1%nat 2%nat 0%nat+Vpp j 1%nat*v 1%nat 3%nat 0%nat)*U 0%nat 1%nat+(Vpp j 0%nat*v 1%nat 2%nat 1%nat+Vpp j 1%nat*v 1%nat 3%nat 1%nat)*U 1%nat 1%nat)*Y 1%nat+((Vpp j 0%nat*v 1%nat 2%nat 2%nat+Vpp j 1%nat*v 1%nat 3%nat 2%nat)*V 0%nat 0%nat+(Vpp j 0%nat*v 1%nat 2%nat 3%nat+Vpp j 1%nat*v 1%nat 3%nat 3%nat)*V 1%nat 0%nat)*Y 2%nat+((Vpp j 0%nat*v 1%nat 2%nat 2%nat+Vpp j 1%nat*v 1%nat 3%nat 2%nat)*V 0%nat 1%nat+(Vpp j 0%nat*v 1%nat 2%nat 3%nat+Vpp j 1%nat*v 1%nat 3%nat 3%nat)*V 1%nat 1%nat)*Y 3%nat)%R) by (intros k Hk; destruct k as [|[|k]]; try lia; unfold S1,lp,S0; cbn [Nat.add]; ring).
 pose proof (E1 j Hj) as X1. pose proof (E3 j Hj) as X2. rewrite a0,a1,b0,b1 in X1. rewrite e0,e1,f0,f1 in X2. destruct j as [|[|j]]; try lia; unfold zz; cbn [Nat.add] in X2; rewrite X1,X2; unfold dg; unfold uR,u_; change (c1 R Rplus Rminus Rmult Rinv sqrt IZR v) with (C1 v); change (c2 R Rplus Rminus Rmult Rinv sqrt IZR v) with (C2 v); change (s1 R Rplus Rminus Rmult Rinv sqrt IZR v) with (Lineaire.S1 v); change (s2 R Rplus Rminus Rmult Rinv sqrt IZR v) with (Lineaire.S2 v);
 apply injective_projections; cbn [fst snd Cmult]; ring. Qed.
Lemma pw_cj1 k c X : pw k (fun w => Cconj (c (map sw w))) (zz X) = Cconj (pw k c (zz X)).
Proof. rewrite (pw_conj k c (zz X) (fun j => zz X (sw j))) by (intros; now apply zz_sw). now rewrite pw_sw. Qed.
Lemma EQ_conj k f g : EQ k f g -> EQ k (fun X => Cconj (f X)) (fun X => Cconj (g X)).
Proof. intros [M [r [m0 [r0 H]]]]. exists M,r. split; auto. split; auto. intros t X Ht B. replace (Cconj (f X)-Cconj (g X)) with (Cconj (f X-g X)) by (apply injective_projections; cbn; ring). rewrite Cmod_conj. now apply H. Qed.
Lemma EQ_S4 k (a:nat->C) (f g:nat->vec->C) : (forall i, (i<4)%nat -> EQ k (f i) (g i)) -> EQ k (fun X => S4c (fun i => a i*f i X)) (fun X => S4c (fun i => a i*g i X)).
Proof. intro H. apply (EQ_ext k (fun X => a 0%nat*f 0%nat X+a 1%nat*f 1%nat X+a 2%nat*f 2%nat X+a 3%nat*f 3%nat X) (fun X => a 0%nat*g 0%nat X+a 1%nat*g 1%nat X+a 2%nat*g 2%nat X+a 3%nat*g 3%nat X)); [intro; now rewrite S4_c|intro; now rewrite S4_c|]. repeat apply EQ_plus; apply EQ_scal; apply H; lia. Qed.
Lemma OO_lr i : OO 1 (fun X => lr X i). Proof. exists 1%R,1%R. split. lra. split. lra. intros t X Ht B. unfold lr. rewrite Cmod_R. cbn. specialize (B i). lra. Qed.
Lemma doux_lin (f:vec->vec) (a:nat->nat->R) : (forall X i, (i<4)%nat -> f X i = (a i 0%nat*X 0%nat+a i 1%nat*X 1%nat+a i 2%nat*X 2%nat+a i 3%nat*X 3%nat)%R) -> (forall X i, (4<=i)%nat -> f X i = 0%R) -> doux f.
Proof. intros H H'. set (M := fun i => (Rabs (a i 0%nat)+Rabs (a i 1%nat)+Rabs (a i 2%nat)+Rabs (a i 3%nat))%R). assert (M0: forall i, (0<=M i)%R) by (intro i; unfold M; pose proof (Rabs_pos (a i 0%nat)); pose proof (Rabs_pos (a i 1%nat)); pose proof (Rabs_pos (a i 2%nat)); pose proof (Rabs_pos (a i 3%nat)); lra).
 exists (M 0%nat+M 1%nat+M 2%nat+M 3%nat)%R,1%R. split. pose proof (M0 0%nat). pose proof (M0 1%nat). pose proof (M0 2%nat). pose proof (M0 3%nat). lra. split. lra. intros t X Ht B i.
 assert (Q: forall i, (i<4)%nat -> (Rabs (f X i)<=M i*t)%R). { intros j Hj. rewrite H by auto. unfold M. assert (T: forall x k, (Rabs (x*X k)<=Rabs x*t)%R) by (intros; rewrite Rabs_mult; apply Rmult_le_compat_l; [apply Rabs_pos|apply B]). pose proof (T (a j 0%nat) 0%nat). pose proof (T (a j 1%nat) 1%nat). pose proof (T (a j 2%nat) 2%nat). pose proof (T (a j 3%nat) 3%nat).
   eapply Rle_trans; [apply Rabs_triang|]. pose proof (Rabs_triang (a j 0%nat*X 0%nat+a j 1%nat*X 1%nat)%R (a j 2%nat*X 2%nat)%R). pose proof (Rabs_triang (a j 0%nat*X 0%nat)%R (a j 1%nat*X 1%nat)%R). lra. }
 pose proof (Rmult_le_pos _ _ (M0 0%nat) (proj1 Ht)). pose proof (Rmult_le_pos _ _ (M0 1%nat) (proj1 Ht)). pose proof (Rmult_le_pos _ _ (M0 2%nat) (proj1 Ht)). pose proof (Rmult_le_pos _ _ (M0 3%nat) (proj1 Ht)).
 destruct (Nat.lt_ge_cases i 4) as [h|h]. pose proof (Q i h). destruct i as [|[|[|[|i]]]]; try lia; lra. rewrite H',Rabs_R0 by auto. lra. Qed.
Lemma doux_S0 : doux S0.
Proof. apply (doux_lin S0 (fun i j => match i,j with 0,0 => U 0 0 | 0,1 => U 0 1 | 1,0 => U 1 0 | 1,1 => U 1 1 | 2,2 => V 0 0 | 2,3 => V 0 1 | 3,2 => V 1 0 | 3,3 => V 1 1 | _,_ => 0%R end%nat)). intros X i Hi. destruct i as [|[|[|[|i]]]]; try lia; unfold S0; ring. intros X i Hi. destruct i as [|[|[|[|i]]]]; try lia; reflexivity. Qed.
Variable P : vec->vec.
Hypothesis HPr : forall i, (i<4)%nat -> EQ 4 (fun X => lr (P X) i) (fun X => lr (lp X) i+pw 2 (cq2 i) (lr X)+pw 3 (cq3 i) (lr X)).
Definition hR := h_ R Rplus Rminus Rmult Rinv sqrt IZR v.
Definition dR (i:nat) (w:list nat) : C := match i with 0%nat | 1%nat => d0R i w | S (S i) => Cconj (d0R i (map sw w)) end.
Lemma cj_c a : cj Rminus IZR a = Cconj a. Proof. unfold cj,ng,Cconj. f_equal. ring. Qed.
Lemma hR_cj i w : (i<2)%nat -> hR (2+i)%nat w = Cconj (h0R i (map sw w)). Proof. intro H. unfold hR,h_. cbn [Nat.add]. rewrite cj_c. reflexivity. Qed.
Lemma uR_cj i : (i<2)%nat -> uR (2+i)%nat = Cconj (uR i). Proof. intro H. destruct i as [|[|i]]; try lia; unfold uR,u_,Cconj,ng; cbn [Nat.add fst snd]; f_equal; ring. Qed.
Theorem base j : (j<4)%nat -> EQ 4 (fun Y => zz (S1 (P (S0 Y))) j) (fun Y => uR j*zz Y j+pw 2 (hR j) (zz Y)+pw 3 (dR j) (zz Y)).
Proof. assert (A: forall j, (j<2)%nat -> EQ 4 (fun Y => zz (S1 (P (S0 Y))) j) (fun Y => uR j*zz Y j+pw 2 (h0R j) (zz Y)+pw 3 (d0R j) (zz Y))).
 { intros k Hk. apply (EQ_ext 4 (fun Y => S4c (fun i => OR k i*lr (P (S0 Y)) i)) (fun Y => S4c (fun i => OR k i*(lr (lp (S0 Y)) i+pw 2 (cq2 i) (lr (S0 Y))+pw 3 (cq3 i) (lr (S0 Y)))))).
   - intro Y. now rewrite S1_l.
   - intro Y. rewrite <- lin_u by auto. rewrite S1_l by auto. assert (E: forall m (c:nat->list nat->C) i, pw m (c i) (lr (S0 Y)) = pw m (fun w => gsubc MR (c i) w) (zz Y)). { intros m c i. change (fun w => gsubc MR (c i) w) with (gsubc MR (c i)). rewrite <- pw_sub. apply pw_ext; auto. intros l Hl. now apply S0_l. }
     change (h0R k) with (fun w => S4c (fun i => OR k i*gsubc MR (cq2 i) w)). change (d0R k) with (fun w => S4c (fun i => OR k i*gsubc MR (cq3 i) w)). rewrite !pw_S4,!S4_c,!(E 2%nat cq2),!(E 3%nat cq3). ring.
   - apply EQ_S4. intros i Hi. exact (EQ_comp 4 _ _ S0 (HPr i Hi) doux_S0). }
 intro Hj. destruct (Nat.lt_ge_cases j 2) as [h|h]. { destruct j as [|[|j]]; try lia; apply (A _ h). }
 replace j with (2+(j-2))%nat by lia. set (k := (j-2)%nat). assert (Hk: (k<2)%nat) by (unfold k; lia). apply (EQ_ext 4 (fun Y => Cconj (zz (S1 (P (S0 Y))) k)) (fun Y => Cconj (uR k*zz Y k+pw 2 (h0R k) (zz Y)+pw 3 (d0R k) (zz Y)))).
 - intro Y. now rewrite zz_conj. - intro Y. rewrite !Cc_plus,Cc_mult,uR_cj,zz_conj by auto. rewrite <- !pw_cj1. f_equal. f_equal. apply pw_ext'. intro w. now rewrite hR_cj.
 - apply EQ_conj. now apply A. Qed.
End B.
