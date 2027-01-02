(* Reversal of time ; the state after a flight ; a flight which ends near a triple collision. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Ineq2 Bar Bar2. Open Scope R_scope.

Lemma all8 (P : nat -> Prop) : P 0%nat -> P 1%nat -> P 2%nat -> P 3%nat -> P 4%nat -> P 5%nat -> P 6%nat -> P 7%nat -> forall i, (i < 8)%nat -> P i.
Proof. intros. do 8 (destruct i as [|i]; [assumption|]). lia. Qed.

Section Rev.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Notation D := (D e). Notation arc := (arc e). Notation st := (st e). Notation fS := (fS e). Notation fX := (fX e). Notation Oe := (Oe e). Notation Ie := (Ie e). Notation Tr := (Tr e). Notation e1 := (e1 e). Notation N0 := (N0 e). Notation M0 := (M0 e).

Definition Rv (x : state) : state := (fst x, - snd x).
Lemma Rv_Rv x : Rv (Rv x) = x. Proof. destruct x as [a b]. unfold Rv. cbn. now rewrite Ropp_involutive. Qed.
Lemma Rv_e2 x : e2 (Rv x) = e2 x. Proof. unfold e2, Rv. cbn [fst snd]. field. Qed.
Lemma Rv_e1 x : e1 (Rv x) = e1 x. Proof. unfold Alt.e1. rewrite Rv_e2. reflexivity. Qed.
Lemma Rv_D x : D x -> D (Rv x). Proof. intros (D1 & D2 & D3). unfold Alt.D. rewrite Rv_e1, Rv_e2. auto. Qed.
(* the state at the end of an arc *)
Lemma end_S x z U : D x -> arc x z U -> z U 0%nat = 0 -> z U 4%nat = e1 (z U 6%nat, z U 3%nat) /\ z U 5%nat = e2 (z U 6%nat, z U 3%nat) /\ 0 < z U 6%nat.
Proof.
intros Dx Az H. destruct (hit1 e x z U Dx Az H) as (X2 & W1 & E2). destruct (arc_reg e x z U Dx Az) as (k & kp & S & I & P). assert (U0 : 0 < U) by apply Az. destruct (I U ltac:(lra)) as (_ & _ & _ & I4).
unfold Alt.e1, e2. cbn [fst snd]. split; [lra|]. split; [exact E2|apply P; lra].
Qed.
Lemma end_X x z U : D x -> arc x z U -> z U 1%nat = 0 -> z U 5%nat = e1 (z U 6%nat, z U 2%nat) /\ z U 4%nat = e2 (z U 6%nat, z U 2%nat) /\ 0 < z U 6%nat.
Proof.
intros Dx Az H. destruct (hit2 e x z U Dx Az H) as (X1 & W2 & E1). destruct (arc_reg e x z U Dx Az) as (k & kp & S & I & P). assert (U0 : 0 < U) by apply Az. destruct (I U ltac:(lra)) as (_ & _ & _ & I4).
unfold Alt.e1, e2. cbn [fst snd]. split; [lra|]. split; [exact E1|apply P; lra].
Qed.
Lemma fS_D x x' : D x -> fS x x' -> D x'.
Proof. intros Dx (z & U & Az & H0 & H4 & H5 & ->). destruct (end_S x z U Dx Az H0) as (E4 & E5 & P). unfold Alt.D. rewrite <- E4, <- E5. auto. Qed.
Lemma fX_D x x' : D x -> fX x x' -> D x'.
Proof. intros Dx (z & U & Az & H0 & H4 & H5 & ->). destruct (end_X x z U Dx Az H0) as (E5 & E4 & P). unfold Alt.D. rewrite <- E4, <- E5. auto. Qed.
Lemma ok_back z c : ok z -> ok (back z c). Proof. intros H; exact H. Qed.
Lemma rev_S x x' : D x -> fS x x' -> fS (Rv x') (Rv x).
Proof.
intros Dx (z & U & Az & H0 & H4 & H5 & ->). destruct (end_S x z U Dx Az H0) as (E4 & E5 & P). destruct (hit1 e x z U Dx Az H0) as (X2 & W1 & _). destruct Az as (U0 & (k & kp & S) & Z & O).
exists (fun u => back (z (U-u)) (z U 7%nat)), U. rewrite Rminus_eq_0 by reflexivity. unfold back at 2 3 4 5 6. rewrite !Z by lia. split; [|cbn [Alt.st Rv fst snd]; destruct Dx as (D1 & D2 & D3); auto].
split; [exact U0|]. split; [exists k; split; [exact kp|]; assert (Q := back_sol e z _ _ U (z U 7%nat) S); eapply sol_inc; [| |exact Q]; lra|]. split.
- rewrite Rminus_0_r. apply all8; cbn [back Alt.st Rv fst snd]; try lra.
  + rewrite E4. change (z U 6%nat, - z U 3%nat) with (Rv (z U 6%nat, z U 3%nat)). now rewrite Rv_e1.
  + rewrite E5. change (z U 6%nat, - z U 3%nat) with (Rv (z U 6%nat, z U 3%nat)). now rewrite Rv_e2.
- intros u Hu. apply ok_back. apply O. lra.
Qed.
Lemma rev_X x x' : D x -> fX x x' -> fX (Rv x') (Rv x).
Proof.
intros Dx (z & U & Az & H0 & H4 & H5 & ->). destruct (end_X x z U Dx Az H0) as (E5 & E4 & P). destruct (hit2 e x z U Dx Az H0) as (X1 & W2 & _). destruct Az as (U0 & (k & kp & S) & Z & O).
exists (fun u => exch (back (z (U-u)) (z U 7%nat))), U. rewrite Rminus_eq_0 by reflexivity. unfold back at 2 3 4 5 6. cbn [exch]. rewrite !Z by lia. split; [|cbn [Alt.st Rv fst snd]; destruct Dx as (D1 & D2 & D3); auto].
split; [exact U0|]. split; [exists k; split; [exact kp|]; assert (Q := exch_sol e _ _ _ (back_sol e z _ _ U (z U 7%nat) S)); eapply sol_inc; [| |exact Q]; lra|]. split.
- rewrite Rminus_0_r. apply all8; cbn [exch back Alt.st Rv fst snd]; try lra.
  + rewrite E5. change (z U 6%nat, - z U 2%nat) with (Rv (z U 6%nat, z U 2%nat)). now rewrite Rv_e1.
  + rewrite E4. change (z U 6%nat, - z U 2%nat) with (Rv (z U 6%nat, z U 2%nat)). now rewrite Rv_e2.
- intros u Hu. apply ok_exch, ok_back. apply O. lra.
Qed.
Lemma N0_noX x x' : D x -> N0 x -> fX x x' -> False.
Proof.
intros Dx Nx (z & U & Az & H1 & _). destruct (bar1 e He x z U Dx Nx Az) as (B1 & _). assert (U0 : 0 < U) by apply Az. destruct (B1 U ltac:(lra)) as (L & _). destruct (arc_end e x z U Az) as (c1 & _). lra.
Qed.
(* a flight which ends very close to the nucleus, with the outer electron falling : then the electron at the nucleus leaves *)
Lemma small x x' : D x -> fS x x' \/ fX x x' -> snd x' < 0 -> 34*fst x'^2 <= fst x^2 -> fst x'^2 <= e/100 -> M0 x'.
Proof.
intros Dx F W S1 S2. assert (Dx' : D x') by (destruct F as [F|F]; [now apply (fS_D x)|now apply (fX_D x)]). split; [lra|].
assert (E2 : e2 x' < -(32/100)*e); [|unfold Alt.e1; nra]. destruct (Rlt_dec (e2 x') (-(32/100)*e)) as [L|L]; [exact L|exfalso].
assert (Nx : N0 (Rv x')) by (split; [cbn [Rv snd]; lra|rewrite Rv_e2; lra]). destruct F as [F|F]; [|exact (N0_noX _ _ (Rv_D _ Dx') Nx (rev_X x x' Dx F))].
destruct (bar1_hit e He _ _ (Rv_D _ Dx') Nx (rev_S x x' Dx F)) as (_ & B). rewrite !Rv_e2 in B. cbn [Rv fst] in B. destruct Dx as (D1 & D2 & D3). destruct Dx' as (D1' & _).
assert (Q1 : 0 < fst x^2) by (now apply pow_lt). assert (Q2 : 0 < fst x'^2) by (now apply pow_lt). assert (B1 : (1/100*e)*fst x^2 <= (e2 x' + 33/100*e)*fst x^2) by (apply Rmult_le_compat_r; lra). assert (B2 : (e2 x + 33/100*e)*fst x'^2 <= (33/100*e)*fst x'^2) by (apply Rmult_le_compat_r; lra). nra.
Qed.
End Rev.
