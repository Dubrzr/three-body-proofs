(* The second barrier : the electron at the nucleus leaves when the other one falls and the first one has enough energy. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Ineq2 Bar. Open Scope R_scope.

Section Bar2.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Notation D := (D e). Notation arc := (arc e). Notation st := (st e). Notation fS := (fS e). Notation fX := (fX e). Notation Oe := (Oe e). Notation Ie := (Ie e). Notation Tr := (Tr e). Notation e1 := (e1 e).

Definition M0 (x : state) := snd x <= 0 /\ -(701/1000)*e + 7/10*e*fst x^2 <= e1 x.
Definition M2 (z : R -> nat -> R) u := z u 4%nat + e*(chi (z u 0%nat) (z u 1%nat) - 7/10*z u 6%nat^2*z u 1%nat^2).
Lemma d_chi (a b : R -> R) u a' b' : is_derive a u a' -> is_derive b u b' -> is_derive (fun u => chi (a u) (b u)) u (3*b u^2*b'*PP (a u) + b u^3*(2*a u*dPP (a u)*a')).
Proof.
intros Da Db. assert (D1 := is_derive_pow b 3 u _ Db). assert (D2 : is_derive PP (a u) (2*a u*dPP (a u))) by (unfold PP, dPP; auto_derive; [exact Logic.I|field]).
assert (D3 := is_derive_comp PP a u _ _ D2 Da). evar_last; [exact (is_derive_mult (fun u => b u^3) (fun u => PP (a u)) u _ _ D1 D3 Rmult_comm)|]. unfold plus, mult, scal; simpl. unfold mult; simpl. ring.
Qed.
Lemma dM2 z A B u : Sol z A B -> A < u < B -> z u 0%nat^2 + z u 1%nat^2 = 1 -> z u 1%nat <> 0 ->
  is_derive (M2 z) u (2*z u 0%nat*z u 1%nat*(z u 2%nat*z u 1%nat+z u 3%nat*z u 0%nat)*M2 z u
    + e*(z u 0%nat*z u 1%nat^2)*(z u 2%nat*AA (z u 0%nat) (z u 1%nat) + (- z u 3%nat)*BB (z u 0%nat) (z u 1%nat) + 14/10*z u 6%nat^2*(z u 1%nat^2*z u 2%nat + z u 0%nat^3*(- z u 3%nat)/z u 1%nat))).
Proof.
intros S Hu J N. assert (D1 := dE1 e z A B u S Hu). assert (D2 := drh e z A B u S Hu). assert (Da := dX1 e z A B u S Hu). assert (Db := dX2 e z A B u S Hu).
assert (D3 := d_chi _ _ u _ _ Da Db). assert (D4 := is_derive_pow (fun u => z u 6%nat) 2 u _ D2). assert (D5 := is_derive_pow (fun u => z u 1%nat) 2 u _ Db).
assert (D6 := is_derive_mult (fun u => 7/10*z u 6%nat^2) (fun u => z u 1%nat^2) u _ _ (is_derive_scal (fun u => z u 6%nat^2) u (7/10) _ D4) D5 Rmult_comm).
assert (D7 := is_derive_minus _ _ u _ _ D3 D6). assert (D8 := is_derive_scal _ u e _ D7). assert (D9 := is_derive_plus _ _ u _ _ D1 D8).
unfold M2 at 1. evar_last; [exact D9|]. unfold minus, plus, opp, mult, scal; simpl. unfold M2, chi, AA, BB. generalize (PP (z u 0%nat)) (dPP (z u 0%nat)). intros q dq.
set (a := z u 0%nat) in *. set (b := z u 1%nat) in *. set (r := z u 6%nat). set (w1 := z u 2%nat). set (w2 := z u 3%nat). set (E := z u 4%nat).
field. exact N.
Qed.
Lemma bar2 x z U : D x -> M0 x -> arc x z U -> (forall u, 0 <= u <= U -> 0 < z u 1%nat -> z u 3%nat <= 0) /\ 0 <= M2 z U /\ 0 <= z U 2%nat.
Proof.
intros Dx (Wx & Ex) Az. destruct (arc_reg e x z U Dx Az) as (k & kp & S & I & P). assert (U0 : 0 < U) by apply Az. assert (Z : forall i, (i < 8)%nat -> z 0 i = st x i) by apply Az. assert (O : forall u, 0 < u < U -> ok (z u)) by apply Az.
assert (C : forall i, (i < 8)%nat -> forall u, 0 <= u <= U -> continuous (fun u => z u i) u) by (intros i Hi; apply (arc_cont e x z U i Az Hi)).
assert (X2p : forall u, 0 <= u < U -> 0 < z u 1%nat). { intros u Hu. destruct (Req_dec u 0) as [->|N]; [rewrite Z by lia; cbn [Alt.st]; lra|destruct (O u ltac:(lra)) as (_ & ? & _); assumption]. }
assert (CM : forall u, 0 <= u <= U -> continuous (M2 z) u).
{ intros u Hu. assert (Da := dX1 e z (-k) (U+k) u S ltac:(lra)). assert (Db := dX2 e z (-k) (U+k) u S ltac:(lra)). assert (D2 := drh e z (-k) (U+k) u S ltac:(lra)).
  apply (continuous_plus (fun u => z u 4%nat) (fun u => e*(chi (z u 0%nat) (z u 1%nat) - 7/10*z u 6%nat^2*z u 1%nat^2))); [apply C; [lia|exact Hu]|]. apply (continuous_scal_r e (fun u => chi (z u 0%nat) (z u 1%nat) - 7/10*z u 6%nat^2*z u 1%nat^2)).
  apply (continuous_minus (fun u => chi (z u 0%nat) (z u 1%nat)) (fun u => 7/10*z u 6%nat^2*z u 1%nat^2)); [exact (der_cont _ _ _ (d_chi _ _ u _ _ Da Db))|]. apply (continuous_mult (fun u => 7/10*z u 6%nat^2) (fun u => z u 1%nat^2)).
  - apply (continuous_scal_r (7/10) (fun u => z u 6%nat^2)). exact (der_cont _ _ _ (is_derive_pow (fun u => z u 6%nat) 2 u _ D2)).
  - exact (der_cont _ _ _ (is_derive_pow (fun u => z u 1%nat) 2 u _ Db)). }
assert (W2 : forall u, 0 <= u <= U -> 0 < z u 1%nat -> z u 3%nat <= 0).
{ intros u Hu Xu. apply (w2_stays e He z (-k) (U+k) S I P 0 u); try lra; [|rewrite Z by lia; exact Wx]. intros v Hv. destruct (Req_dec v u) as [->|N]; [exact Xu|apply X2p; lra]. }
set (Q := fun u => 0 < M2 z u /\ 0 < z u 2%nat).
assert (M20 : 0 < M2 z 0). { unfold M2. rewrite !Z by lia. cbn [Alt.st]. unfold chi, PP. assert (Q2 := pow2_ge_0 (fst x)). replace (Alt.e1 e x + e*(1^3*(702/1000+763/1000*0^2-374/1000*0^4-910/1000*0^6+457/1000*0^8) - 7/10*fst x^2*1^2)) with (Alt.e1 e x + e*(702/1000) - 7/10*e*fst x^2) by field. lra. }
assert (OpQ : forall u, 0 <= u <= U -> Q u -> exists d, 0 < d /\ forall v, u <= v < u+d -> Q v).
{ intros u Hu (q1 & q2). destruct (open_r (M2 z) u (CM u Hu) q1) as (d1 & p1 & H1). destruct (open_r (fun u => z u 2%nat) u (C 2%nat ltac:(lia) u Hu) q2) as (d2 & p2 & H2).
  assert (m1 := Rmin_l d1 d2). assert (m2 := Rmin_r d1 d2). exists (Rmin d1 d2). split; [apply Rmin_pos; lra|]. intros v Hv. split; [apply H1; lra|apply H2; lra]. }
(* energy and speed of the electron 1 while M2 >= 0 *)
assert (E4 : forall u, 0 <= u <= U -> 0 <= M2 z u -> 2 - 2*e*(71/100) <= z u 2%nat^2).
{ intros u Hu Mu. destruct (I u ltac:(lra)) as (I1 & I2 & _). assert (X1 : 0 <= z u 0%nat /\ 0 <= z u 1%nat). { destruct (Req_dec u 0) as [->|N]; [rewrite !Z by lia; cbn [Alt.st]; lra|]. destruct (arc_end e x z u (arc_cut e x z U u Az ltac:(lra))) as (c1 & c2 & _). lra. }
  destruct (bnd (z u 0%nat) (z u 1%nat) ltac:(lra) ltac:(lra) I1) as (_ & _ & B). unfold M2 in Mu. assert (A1 := pow2_ge_0 (z u 0%nat)). assert (A2 := pow2_ge_0 (z u 1%nat)). assert (A3 : 0 <= z u 6%nat^2*z u 1%nat^2) by (apply Rmult_le_pos; apply pow2_ge_0).
  assert (E : -(71/100)*e <= z u 4%nat) by nra. rewrite I2. assert (z u 0%nat^2 <= 1) by nra. destruct (Rle_dec 0 (z u 4%nat)) as [L|L]; [assert (0 <= z u 4%nat*z u 0%nat^2) by (apply Rmult_le_pos; lra); nra|nra]. }
assert (All : forall u, 0 < u < U -> Q u).
{ apply (cind Q U U0).
  - assert (Q0 : Q 0). { split; [exact M20|]. rewrite Z by lia. cbn [Alt.st]. apply s2p. } destruct (OpQ 0 ltac:(lra) Q0) as (d & dp & Hd). exists d. split; [exact dp|]. intros u Hu. apply Hd. lra.
  - intros u Hu q. apply OpQ; [lra|exact q].
  - intros u Hu Hq. destruct (O u Hu) as (o1 & o2 & _). destruct (I u ltac:(lra)) as (I1 & I2 & I3 & I4).
    assert (Mu : 0 <= M2 z u) by (apply (cont_ge (M2 z) 0 u ltac:(lra) (CM u ltac:(lra))); intros v Hv; destruct (Hq v Hv); lra).
    assert (Wu : 0 <= z u 2%nat) by (apply (cont_ge (fun u => z u 2%nat) 0 u ltac:(lra) (C 2%nat ltac:(lia) u ltac:(lra))); intros v Hv; destruct (Hq v Hv); lra).
    assert (W1 : 0 < z u 2%nat). { destruct (Req_dec (z u 2%nat) 0) as [E|E]; [exfalso|lra]. assert (Q2 := E4 u ltac:(lra) Mu). rewrite E in Q2. nra. }
    split; [|exact W1]. destruct (Req_dec (M2 z u) 0) as [E|E]; [exfalso|lra].
    assert (Dm := dM2 z (-k) (U+k) u S ltac:(lra) I1 ltac:(lra)). assert (L := der_le (M2 z) 0 u _ ltac:(lra) Dm ltac:(intros v Hv; destruct (Hq v Hv); assumption) E). rewrite E, Rmult_0_r, Rplus_0_l in L.
    assert (Ws := W2 u ltac:(lra) o2). set (a := z u 0%nat) in *. set (b := z u 1%nat) in *. set (r2 := z u 6%nat^2) in *. assert (r2p : 0 <= r2) by apply pow2_ge_0.
    assert (E1 : z u 4%nat = - e*(chi a b - 7/10*r2*b^2)) by (unfold M2 in E; fold a b r2 in E; lra). assert (E2 : z u 5%nat = - e - r2 + e*(chi a b - 7/10*r2*b^2)) by lra.
    assert (Co := core2 e a b r2 (z u 2%nat) (- z u 3%nat) He ltac:(lra) o2 I1 r2p W1 ltac:(lra) ltac:(rewrite I2, E1; ring) ltac:(replace ((- z u 3%nat)^2) with (z u 3%nat^2) by ring; rewrite I3, E2; ring)).
    assert (T : 0 <= 14/10*r2*(a^3*(- z u 3%nat)/b)). { apply Rmult_le_pos; [lra|]. apply Rmult_le_pos; [|apply Rlt_le; now apply Rinv_0_lt_compat]. apply Rmult_le_pos; [apply pow_le; lra|lra]. }
    assert (F : 0 < e*(a*b^2)) by (apply Rmult_lt_0_compat; [lra|apply Rmult_lt_0_compat; [exact o1|now apply pow_lt]]).
    assert (G : 0 < z u 2%nat*AA a b + - z u 3%nat*BB a b + 14/10*r2*(b^2*z u 2%nat + a^3*- z u 3%nat/b)) by lra. assert (0 < e*(a*b^2)*(z u 2%nat*AA a b + - z u 3%nat*BB a b + 14/10*r2*(b^2*z u 2%nat + a^3*- z u 3%nat/b))) by (now apply Rmult_lt_0_compat). lra. }
split; [exact W2|]. split; [apply (cont_ge (M2 z) 0 U U0 (CM U ltac:(lra))); intros v Hv; destruct (All v Hv); lra|apply (cont_ge (fun u => z u 2%nat) 0 U U0 (C 2%nat ltac:(lia) U ltac:(lra))); intros v Hv; destruct (All v Hv); lra].
Qed.
Lemma M0_Ie x : D x -> M0 x -> Ie x.
Proof.
intros Dx Mx. assert (S2 := s2p). destruct (five e He x Dx) as [(x' & z & U & Az & H0 & _)|[(x' & z & U & Az & H1 & H4 & H5 & _)|[(z & U & Az & H1 & H5 & W)|[H|H]]]]; [exfalso|exfalso|exfalso|exact H|exfalso].
- destruct (bar2 x z U Dx Mx Az) as (_ & _ & B). destruct (hit1 e x z U Dx Az H0) as (_ & W & _). lra.
- destruct (bar2 x z U Dx Mx Az) as (_ & B & _). unfold M2, chi in B. rewrite H1 in B. replace (z U 4%nat + e*(0^3*PP (z U 0%nat) - 7/10*z U 6%nat^2*0^2)) with (z U 4%nat) in B by ring. lra.
- destruct (bar2 x z U Dx Mx Az) as (B & _). assert (U0 : 0 < U) by apply Az. specialize (B U ltac:(lra) H1). lra.
- destruct (H 1 ltac:(lra)) as (z & U & Az & OU & _ & W & _). destruct (bar2 x z U Dx Mx Az) as (_ & _ & B). lra.
Qed.
End Bar2.
