(* Two motions with the same list of hits are the same motion, up to the origin of time. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Run Rev Open Curve Exist Limit Uniq Alg Grow Phys Flight Atom. Open Scope R_scope.

Section Lists.
Variable c : Z -> bool.
Definition fut (n : nat) : bool := Bool.eqb (c (Z.of_nat n)) (c (Z.of_nat n + 1)%Z).
Definition pas (n : nat) : bool := Bool.eqb (c (- Z.of_nat n - 1)%Z) (c (- Z.of_nat n - 1 + 1)%Z).
Hypothesis Bo : both c.
Lemma fut_often : often fut.
Proof.
intros n. destruct (classic (exists k, (n <= k)%nat /\ fut k = false)) as [H|H]; [exact H|exfalso]. assert (K : forall m, c (Z.of_nat (n+m)) = c (Z.of_nat n)).
{ induction m as [|m IH]; [f_equal; lia|]. rewrite <- IH. destruct (fut (n+m)) eqn:E; [|exfalso; apply H; exists (n+m)%nat; split; [lia|exact E]]. unfold fut in E. apply Bool.eqb_prop in E. rewrite E. f_equal. lia. }
destruct (Bo (Z.of_nat n) (negb (c (Z.of_nat n)))) as ((k & Lk & Ck) & _). replace k with (Z.of_nat (n + (Z.to_nat k - n))) in Ck by lia. rewrite K in Ck. destruct (c (Z.of_nat n)); discriminate.
Qed.
Lemma pas_often : often pas.
Proof.
intros n. destruct (classic (exists k, (n <= k)%nat /\ pas k = false)) as [H|H]; [exact H|exfalso]. assert (K : forall m, c (- Z.of_nat (n+m))%Z = c (- Z.of_nat n)%Z).
{ induction m as [|m IH]; [f_equal; lia|]. rewrite <- IH. destruct (pas (n+m)) eqn:E; [|exfalso; apply H; exists (n+m)%nat; split; [lia|exact E]]. unfold pas in E. apply Bool.eqb_prop in E. replace (- Z.of_nat (n + S m))%Z with (- Z.of_nat (n+m) - 1)%Z by lia. rewrite E. f_equal. lia. }
destruct (Bo (- Z.of_nat n)%Z (negb (c (- Z.of_nat n)%Z))) as (_ & (k & Lk & Ck)). replace k with (- Z.of_nat (n + (Z.to_nat (-k) - n)))%Z in Ck by lia. rewrite K in Ck. destruct (c (- Z.of_nat n)%Z); discriminate.
Qed.
End Lists.

Section One.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation mot := (motion 1 e (-1)).
Notation D := (D e). Notation arc := (arc e). Notation fl := (fl e). Notation path := (path e).
Variable c : Z -> bool.
Hypothesis Bo : both c.

Lemma orbit_bi R1 R2 T : mot R1 R2 -> hits c R1 R2 T -> bi e (fut c) (pas c) (XX c R1 R2 T 0%Z).
Proof.
intros Mo Hi. set (X := XX c R1 R2 T). assert (Hk := hopk e He c R1 R2 T Mo Hi Bo). fold X in Hk. split; [apply Hk|]. intros n.
assert (F : forall n, path (pre (fut c) n) (X 0%Z) (X (Z.of_nat n))).
{ clear n. induction n as [|n IH]; [reflexivity|]. rewrite pre_S. apply (path_app e He). exists (X (Z.of_nat n)). split; [exact IH|]. exists (X (Z.of_nat n + 1)%Z). split; [|cbn [Exist.path]; f_equal; lia]. destruct (Hk (Z.of_nat n)) as (_ & _ & _ & _ & _ & _ & _ & Q). exact Q. }
assert (G : forall n, path (pre (pas c) n) (Rv (X 0%Z)) (Rv (X (- Z.of_nat n)%Z))).
{ clear n. induction n as [|n IH]; [reflexivity|]. rewrite pre_S. apply (path_app e He). exists (Rv (X (- Z.of_nat n)%Z)). split; [exact IH|]. exists (Rv (X (- Z.of_nat n - 1)%Z)). split; [|cbn [Exist.path]; f_equal; f_equal; lia]. destruct (Hk (- Z.of_nat n - 1)%Z) as (Dx & _ & _ & _ & _ & _ & _ & Q).
  apply (fl_rev e _ _ _ Dx) in Q. replace (X (- Z.of_nat n)%Z) with (X (- Z.of_nat n - 1 + 1)%Z) by (f_equal; lia). exact Q. }
split; [exists (X (Z.of_nat n)); apply F|exists (Rv (X (- Z.of_nat n)%Z)); apply G].
Qed.
Lemma end_time x z U z' U' : arc x z U -> arc x z' U' -> ~ ok (z U) -> ~ ok (z' U') -> U = U'.
Proof.
intros A1 A2 B1 B2. assert (K : forall z U z2 U2, arc x z U -> arc x z2 U2 -> ~ ok (z U) -> U < U2 -> False).
{ clear. intros z U z2 U2 A1 A2 B1 L. assert (U0 : 0 < U) by apply A1. apply B1. apply (ok_ext (z2 U)); [intros i Hi; symmetry; apply (agree e x z U z2 U2 A1 A2 ltac:(lra) U ltac:(lra) i Hi)|apply A2; lra]. }
destruct (Rtotal_order U U') as [L|[E|L]]; [exfalso; eauto|exact E|exfalso; eauto].
Qed.
(* the clock of an arc takes all the values *)
Lemma clock x z U s : D x -> arc x z U -> 0 <= s <= z U 7%nat -> exists u, 0 <= u <= U /\ z u 7%nat = s.
Proof.
intros Dx A Hs. assert (U0 : 0 < U) by apply A. destruct (arc_reg e x z U Dx A) as (k & kp & S & _). assert (Z0 : z 0 7%nat = 0) by (destruct A as (_ & _ & Z & _); rewrite Z by lia; reflexivity).
destruct (Req_dec s 0) as [->|N0]; [exists 0; split; [lra|exact Z0]|]. destruct (Req_dec s (z U 7%nat)) as [->|N1]; [exists U; split; [lra|reflexivity]|].
destruct (IVT_interv (fun u => z u 7%nat - s) 0 U) as (u & Hu & E); [intros u Hu; apply continuity_pt_filterlim; apply (continuous_minus (fun u => z u 7%nat) (fun _ => s)); [apply (sol_cont 8 (V e) z (-k) (U+k) 7 u S); [lra|lia]|apply continuous_const]|exact U0|cbv beta; lra|cbv beta; lra|]. exists u. cbv beta in E. split; [exact Hu|lra].
Qed.

Section Two.
Variables (R1 R2 : R -> R) (T : Z -> R) (S1 S2 : R -> R) (T' : Z -> R).
Hypothesis Mo : mot R1 R2. Hypothesis Hi : hits c R1 R2 T. Hypothesis Mo' : mot S1 S2. Hypothesis Hi' : hits c S1 S2 T'.
Notation X := (XX c R1 R2 T). Notation Y := (XX c S1 S2 T').
Lemma same_state k : X k = Y k.
Proof.
assert (X0 : X 0%Z = Y 0%Z) by (apply (bi_unique e He (fut c) (pas c)); [now apply fut_often|now apply pas_often|now apply orbit_bi|now apply orbit_bi]).
assert (HX := hopk e He c R1 R2 T Mo Hi Bo). assert (HY := hopk e He c S1 S2 T' Mo' Hi' Bo).
assert (Up : forall k, X k = Y k -> X (k+1)%Z = Y (k+1)%Z). { intros j E. destruct (HX j) as (_ & _ & _ & _ & _ & _ & _ & Q). destruct (HY j) as (_ & _ & _ & _ & _ & _ & _ & Q'). rewrite E in Q. exact (fl_fl e _ _ _ _ Q Q'). }
assert (Dn : forall k, X (k+1)%Z = Y (k+1)%Z -> X k = Y k). { intros j E. destruct (HX j) as (Dx & _ & _ & _ & _ & _ & _ & Q). destruct (HY j) as (Dy & _ & _ & _ & _ & _ & _ & Q'). apply (fl_rev e _ _ _ Dx) in Q. apply (fl_rev e _ _ _ Dy) in Q'. rewrite E in Q. rewrite <- (Rv_Rv (X j)), <- (Rv_Rv (Y j)). f_equal. exact (fl_fl e _ _ _ _ Q Q'). }
destruct (Z_le_gt_dec 0 k) as [L|L].
- replace k with (Z.of_nat (Z.to_nat k)) by lia. induction (Z.to_nat k) as [|n IH]; [exact X0|]. replace (Z.of_nat (Datatypes.S n)) with (Z.of_nat n + 1)%Z by lia. now apply Up.
- replace k with (- Z.of_nat (Z.to_nat (-k)))%Z by lia. induction (Z.to_nat (-k)) as [|n IH]; [exact X0|]. apply Dn. replace (- Z.of_nat (Datatypes.S n) + 1)%Z with (- Z.of_nat n)%Z by lia. exact IH.
Qed.
Lemma same_flight k : T (k+1)%Z - T k = T' (k+1)%Z - T' k /\ forall t, T k <= t <= T (k+1)%Z -> R1 t = S1 (T' k + (t - T k)) /\ R2 t = S2 (T' k + (t - T k)).
Proof.
destruct (hopk e He c R1 R2 T Mo Hi Bo k) as (Dx & z & U & A & Tu & No & Sm & _). destruct (hopk e He c S1 S2 T' Mo' Hi' Bo k) as (Dy & z' & U' & A' & Tu' & No' & Sm' & _). rewrite <- (same_state k) in A'.
assert (EU := end_time _ _ _ _ _ A A' No No'). subst U'. assert (U0 : 0 < U) by apply A. assert (Ag := agree e _ z U z' U A A' ltac:(lra)). split; [rewrite <- Tu, <- Tu'; apply Ag; [lra|lia]|].
intros t Ht. destruct (clock _ z U (t - T k) Dx A ltac:(lra)) as (u & Hu & Eu). destruct (Sm u Hu) as (a1 & a2). destruct (Sm' u Hu) as (b1 & b2). rewrite <- (Ag u Hu 7%nat ltac:(lia)) in b1, b2. rewrite Eu in a1, a2, b1, b2. replace (T k + (t - T k)) with t in a1, a2 by ring.
assert (q1 : rr1 z u = rr1 z' u) by (unfold rr1; now rewrite (Ag u Hu 6%nat ltac:(lia)), (Ag u Hu 0%nat ltac:(lia))). assert (q2 : rr2 z u = rr2 z' u) by (unfold rr2; now rewrite (Ag u Hu 6%nat ltac:(lia)), (Ag u Hu 1%nat ltac:(lia))).
destruct (c k); split; congruence.
Qed.
Theorem one_motion : exists tau, (forall t, S1 (t+tau) = R1 t /\ S2 (t+tau) = R2 t) /\ forall k, T' k = T k + tau.
Proof.
exists (T' 0%Z - T 0%Z). assert (K : forall k, T' k = T k + (T' 0%Z - T 0%Z)).
{ intros k. assert (Up : forall j, T (j+1)%Z - T j = T' (j+1)%Z - T' j) by (intros j; apply (same_flight j)). destruct (Z_le_gt_dec 0 k) as [L|L].
  - replace k with (Z.of_nat (Z.to_nat k)) by lia. induction (Z.to_nat k) as [|n IH]; [cbn; lra|]. replace (Z.of_nat (Datatypes.S n)) with (Z.of_nat n + 1)%Z by lia. specialize (Up (Z.of_nat n)). lra.
  - replace k with (- Z.of_nat (Z.to_nat (-k)))%Z by lia. induction (Z.to_nat (-k)) as [|n IH]; [cbn; lra|]. specialize (Up (- Z.of_nat (Datatypes.S n))%Z). replace (- Z.of_nat (Datatypes.S n) + 1)%Z with (- Z.of_nat n)%Z in Up by lia. lra. }
split; [|exact K]. intros t. destruct (T_in _ _ _ c R1 R2 T Mo Hi t) as (k & Hk). destruct (same_flight k) as (_ & Q). destruct (Q t ltac:(lra)) as (a & b). replace (T' k + (t - T k)) with (t + (T' 0%Z - T 0%Z)) in a, b by (rewrite (K k); ring). now split.
Qed.
End Two.
End One.
