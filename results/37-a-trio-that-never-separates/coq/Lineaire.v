(* La partie lineaire devient une rotation : formules exactes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. Require Import Norm. Import ListNotations. Open Scope R_scope.
Notation mmr := (mm Rplus Rmult). Notation invR := (inv Rminus Rmult Rinv IZR). Notation dgr := (dg IZR). Notation detr := (det Rminus Rmult).
Definition E2 (a b:nat->nat->R) := forall i j, (i<2)%nat -> (j<2)%nat -> a i j = b i j.
Ltac c2 := let i := fresh in let j := fresh in intros i j; destruct i as [|[|i]]; destruct j as [|[|j]]; intros; try lia.
Lemma E2_tr a b c : E2 a b -> E2 b c -> E2 a c. Proof. intros H K i j Hi Hj. rewrite H by auto. now apply K. Qed.
Lemma E2_sy a b : E2 a b -> E2 b a. Proof. intros H i j Hi Hj. symmetry. now apply H. Qed.
Lemma E2_re a : E2 a a. Proof. intros i j Hi Hj. reflexivity. Qed.
Lemma E2_mm a a' b b' : E2 a a' -> E2 b b' -> E2 (mmr a b) (mmr a' b'). Proof. intros H K i j Hi Hj. unfold mm. now rewrite !H,!K by lia. Qed.
Lemma E2_as a b c : E2 (mmr (mmr a b) c) (mmr a (mmr b c)). Proof. intros i j Hi Hj. unfold mm. ring. Qed.
Definition I2 := dgr 1 1.
Lemma E2_1l a : E2 (mmr I2 a) a. Proof. c2; unfold mm,I2,dg; ring. Qed. Lemma E2_1r a : E2 (mmr a I2) a. Proof. c2; unfold mm,I2,dg; ring. Qed.
Lemma inv_l a : detr a<>0 -> E2 (mmr (invR a) a) I2. Proof. unfold det. intro H. c2; unfold mm,inv,I2,dg,ng,det; field; exact H. Qed.
Lemma inv_r a : detr a<>0 -> E2 (mmr a (invR a)) I2. Proof. unfold det. intro H. c2; unfold mm,inv,I2,dg,ng,det; field; exact H. Qed.
Lemma dg_mm x y x' y' : E2 (mmr (dgr x y) (dgr x' y')) (dgr (x*x') (y*y')). Proof. c2; unfold mm,dg; ring. Qed.
Section L.
Variable v : nat->nat->nat->R.
Notation op := (fun f => f R Rplus Rminus Rmult Rinv sqrt IZR v).
Definition L1 := l1 R Rplus Rminus Rmult Rinv sqrt IZR v. Definition L2 := l2 R Rplus Rminus Rmult Rinv sqrt IZR v.
Definition C1 := c1 R Rplus Rminus Rmult Rinv sqrt IZR v. Definition C2 := c2 R Rplus Rminus Rmult Rinv sqrt IZR v.
Definition S1 := s1 R Rplus Rminus Rmult Rinv sqrt IZR v. Definition S2 := s2 R Rplus Rminus Rmult Rinv sqrt IZR v.
Definition UU := UU_ R Rplus Rminus Rmult Rinv sqrt IZR v. Definition VV := VV_ R Rplus Rminus Rmult Rinv sqrt IZR v.
Definition Up := UP R Rplus Rminus Rmult Rinv sqrt IZR v. Definition Vp := VP R Rplus Rminus Rmult Rinv sqrt IZR v.
Definition lA := bA (v 1%nat). Definition lB := bB (v 1%nat). Definition lC := bC (v 1%nat). Definition lD := bD (v 1%nat).
Definition gr := g_ R Rplus Rminus Rmult Rinv IZR v.
Hypotheses (dA:detr lA<>0)(dD:detr lD<>0)(dAU:detr (mmr lA UU)<>0)(dCU:detr (mmr lC UU)<>0)(p1:0<L1)(p2:0<L2)(ps:0<=dsc Rplus Rminus Rmult IZR gr).
Lemma GU : E2 (mmr gr UU) (mmr UU (dgr L1 L2)).
Proof. pose proof (sqrt_sqrt _ ps) as Q. unfold dsc in Q at 3. assert (E1: L1 = (gr 0%nat 0%nat+gr 1%nat 1%nat+sqrt (dsc Rplus Rminus Rmult IZR gr))/2) by reflexivity. assert (E3: L2 = (gr 0%nat 0%nat+gr 1%nat 1%nat-sqrt (dsc Rplus Rminus Rmult IZR gr))/2) by reflexivity.
 assert (U0: forall i j, UU i j = U_ Rplus Rminus Rmult Rinv sqrt IZR gr i j) by reflexivity. assert (e1: mu1 Rplus Rminus Rmult Rinv sqrt IZR gr = L1) by reflexivity. assert (e2: mu2 Rplus Rminus Rmult Rinv sqrt IZR gr = L2) by reflexivity.
 set (r := sqrt (dsc Rplus Rminus Rmult IZR gr)) in *. c2; unfold mm; rewrite ?(U0 0%nat 0%nat),?(U0 0%nat 1%nat),?(U0 1%nat 0%nat),?(U0 1%nat 1%nat); unfold U_,dg; rewrite ?e1,?e2,?E1,?E3; nra. Qed.
Lemma AG : E2 (mmr lA gr) (fun i j => -mmr (mmr lB (invR lD)) lC i j).
Proof. assert (H: E2 (mmr lA (mmr (mmr (invR lA) lB) (mmr (invR lD) lC))) (mmr (mmr lB (invR lD)) lC)). { eapply E2_tr; [apply E2_sy,E2_as|]. eapply E2_tr; [apply E2_mm; [apply E2_sy,E2_as|apply E2_re]|]. eapply E2_tr; [apply E2_mm; [apply E2_mm; [now apply inv_r|apply E2_re]|apply E2_re]|]. eapply E2_tr; [apply E2_mm; [apply E2_1l|apply E2_re]|]. apply E2_sy,E2_as. }
 intros i j Hi Hj. rewrite <- H by auto. assert (G0: forall i j, gr i j = 0-mmr (mmr (invR lA) lB) (mmr (invR lD) lC) i j) by reflexivity. generalize dependent (mmr (mmr (invR lA) lB) (mmr (invR lD) lC)). intros X _ G0. unfold mm. rewrite (G0 0%nat j),(G0 1%nat j). ring. Qed.
Lemma cs1 : C1*C1+S1*S1 = 1 /\ C2*C2+S2*S2 = 1 /\ 0<C1 /\ 0<C2.
Proof. assert (Q: forall l, 0<l -> /sqrt (1+l)*/sqrt (1+l)+sqrt l*/sqrt (1+l)*(sqrt l*/sqrt (1+l)) = 1 /\ 0</sqrt (1+l)). { intros l Hl. pose proof (sqrt_lt_R0 (1+l) ltac:(lra)) as h. pose proof (sqrt_sqrt (1+l) ltac:(lra)) as h2. pose proof (sqrt_sqrt l ltac:(lra)) as h3. split; [|now apply Rinv_0_lt_compat].
  replace (/sqrt (1+l)*/sqrt (1+l)+sqrt l*/sqrt (1+l)*(sqrt l*/sqrt (1+l))) with ((1+sqrt l*sqrt l)*/(sqrt (1+l)*sqrt (1+l))) by (field; lra). rewrite h2,h3. field. lra. }
 destruct (Q L1 p1) as [a1 b1]. destruct (Q L2 p2) as [a2 b2]. repeat split; assumption. Qed.
Lemma lin_A : E2 (mmr (mmr Up lA) UU) (dgr C1 C2).
Proof. change Up with (mmr (dgr C1 C2) (invR (mmr lA UU))). eapply E2_tr; [apply E2_as|]. eapply E2_tr; [apply E2_as|]. eapply E2_tr; [apply E2_mm; [apply E2_re|now apply inv_l]|]. apply E2_1r. Qed.
Lemma lin_C : E2 (mmr (mmr Vp lC) UU) (dgr S1 S2).
Proof. change Vp with (mmr (dgr S1 S2) (invR (mmr lC UU))). eapply E2_tr; [apply E2_as|]. eapply E2_tr; [apply E2_as|]. eapply E2_tr; [apply E2_mm; [apply E2_re|now apply inv_l]|]. apply E2_1r. Qed.
Definition Ti := dgr (/sqrt L1) (/sqrt L2).
Lemma VVe : VV = mmr (mmr (invR lD) (mmr lC UU)) Ti. Proof. reflexivity. Qed.
Lemma tq l : 0<l -> 0<sqrt l /\ sqrt l*sqrt l = l. Proof. intro H. split. now apply sqrt_lt_R0. apply sqrt_sqrt. lra. Qed.
Lemma lin_D : E2 (mmr (mmr Vp lD) VV) (dgr C1 C2).
Proof. rewrite VVe. change Vp with (mmr (dgr S1 S2) (invR (mmr lC UU))). set (CU := mmr lC UU) in *.
 assert (H: E2 (mmr lD (mmr (mmr (invR lD) CU) Ti)) (mmr CU Ti)). { eapply E2_tr; [apply E2_sy,E2_as|]. apply E2_mm; [|apply E2_re]. eapply E2_tr; [apply E2_sy,E2_as|]. eapply E2_tr; [apply E2_mm; [now apply inv_r|apply E2_re]|]. apply E2_1l. }
 eapply E2_tr; [apply E2_as|]. eapply E2_tr; [apply E2_mm; [apply E2_re|exact H]|]. eapply E2_tr; [apply E2_as|]. eapply E2_tr; [apply E2_mm; [apply E2_re|apply E2_sy,E2_as]|]. eapply E2_tr; [apply E2_mm; [apply E2_re|apply E2_mm; [now apply inv_l|apply E2_re]]|]. eapply E2_tr; [apply E2_mm; [apply E2_re|apply E2_1l]|].
 eapply E2_tr; [apply dg_mm|]. destruct (tq L1 p1) as [h1 _]. destruct (tq L2 p2) as [h2 _]. assert (e1: S1*/sqrt L1 = C1). { change S1 with (sqrt L1*C1). field. lra. } assert (e2: S2*/sqrt L2 = C2). { change S2 with (sqrt L2*C2). field. lra. } rewrite e1,e2. apply E2_re. Qed.
Lemma lin_B : E2 (mmr (mmr Up lB) VV) (dgr (-S1) (-S2)).
Proof. rewrite VVe. change Up with (mmr (dgr C1 C2) (invR (mmr lA UU))). set (AU := mmr lA UU) in *.
 assert (H: E2 (mmr (mmr (mmr lB (invR lD)) lC) UU) (fun i j => -mmr AU (dgr L1 L2) i j)).
 { apply E2_tr with (fun i j => -mmr (mmr lA gr) UU i j). { intros i j Hi Hj. unfold mm at 1 4. rewrite !AG by lia. ring. } intros i j Hi Hj. rewrite E2_as by auto. unfold mm at 1. rewrite !GU by lia. change (-(mmr lA (mmr UU (dgr L1 L2)) i j) = -mmr AU (dgr L1 L2) i j). unfold AU. now rewrite <- E2_as by auto. }
 assert (H2: E2 (mmr lB (mmr (invR lD) (mmr lC UU))) (fun i j => -mmr AU (dgr L1 L2) i j)). { eapply E2_tr; [|exact H]. eapply E2_tr; [apply E2_sy,E2_as|]. apply E2_sy,E2_as. }
 eapply E2_tr; [apply E2_as|]. eapply E2_tr; [apply E2_mm; [apply E2_re|apply E2_sy,E2_as]|]. eapply E2_tr; [apply E2_mm; [apply E2_re|apply E2_mm; [exact H2|apply E2_re]]|].
 eapply E2_tr; [apply E2_as|]. eapply E2_tr; [apply E2_mm; [apply E2_re|apply E2_sy,E2_as]|].
 assert (H3: E2 (mmr (invR AU) (fun i j => -mmr AU (dgr L1 L2) i j)) (dgr (-L1) (-L2))). { apply E2_tr with (fun i j => -mmr (mmr (invR AU) AU) (dgr L1 L2) i j). { intros i j Hi Hj. unfold mm. ring. } intros i j Hi Hj. rewrite (E2_mm _ _ _ _ (inv_l AU dAU) (E2_re (dgr L1 L2)) i j Hi Hj). rewrite E2_1l by auto. revert i j Hi Hj. c2; unfold dg; ring. }
 eapply E2_tr; [apply E2_mm; [apply E2_re|apply E2_mm; [exact H3|apply E2_re]]|]. eapply E2_tr; [apply E2_mm; [apply E2_re|apply dg_mm]|]. eapply E2_tr; [apply dg_mm|].
 destruct (tq L1 p1) as [h1 q1]. destruct (tq L2 p2) as [h2 q2]. assert (e1: C1*(-L1*/sqrt L1) = -S1). { change S1 with (sqrt L1*C1). rewrite <- q1 at 1. field. lra. } assert (e2: C2*(-L2*/sqrt L2) = -S2). { change S2 with (sqrt L2*C2). rewrite <- q2 at 1. field. lra. } rewrite e1,e2. apply E2_re. Qed.
End L.
