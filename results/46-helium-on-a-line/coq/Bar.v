(* The first barrier : an electron which goes away with enough energy never comes back. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Ineq2. Open Scope R_scope.

Section Bar.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Notation D := (D e). Notation arc := (arc e). Notation st := (st e). Notation fS := (fS e). Notation fX := (fX e). Notation Oe := (Oe e). Notation Ie := (Ie e). Notation Tr := (Tr e). Notation e1 := (e1 e).

Lemma arc_cont x z U i : arc x z U -> (i < 8)%nat -> forall u, 0 <= u <= U -> continuous (fun u => z u i) u.
Proof. intros (U0 & (k & kp & S) & _) Hi u Hu. apply (sol_cont 8 (V e) z (-k) (U+k)); [exact S|lra|exact Hi]. Qed.
(* openness of a strict inequality, to the right *)
Lemma open_r (f : R -> R) u : continuous f u -> 0 < f u -> exists d, 0 < d /\ forall v, u <= v < u+d -> 0 < f v.
Proof. intros C P. destruct (cont_pos f u C P) as (d & dp & H). exists d. split; [exact dp|]. intros v Hv. apply H. apply Rabs_lt_between'. lra. Qed.

(* ---------- first barrier ---------- *)
Definition N0 (x : state) := 0 < snd x /\ -(33/100)*e <= e2 x.
Definition N1 (z : R -> nat -> R) u := z u 5%nat + e*(33/100*(1+z u 0%nat^2)).
Lemma dN1 z A B u : Sol z A B -> (forall u, A < u < B -> inv (z u)) -> (forall u, A < u < B -> 0 < z u 6%nat) -> A < u < B ->
  is_derive (fun u => N1 z u/z u 6%nat^2) u (e*z u 0%nat^2*z u 1%nat*(z u 3%nat*(134/100-132/100*z u 0%nat^2) - 132/100*z u 0%nat*z u 1%nat*z u 2%nat)/z u 6%nat^2).
Proof.
intros S I P Hu. assert (D1 := dE2 e z A B u S Hu). assert (D2 := drh e z A B u S Hu). assert (D3 := dX1 e z A B u S Hu). assert (Pu := P u Hu). destruct (I u Hu) as (J & _).
assert (D4 := is_derive_pow (fun u => z u 0%nat) 2 u _ D3). assert (D5 := is_derive_pow (fun u => z u 6%nat) 2 u _ D2). assert (N : z u 6%nat^2 <> 0) by (apply pow_nonzero; lra).
assert (D6 : is_derive (N1 z) u (2*z u 0%nat*z u 1%nat*(z u 5%nat*(z u 2%nat*z u 1%nat+z u 3%nat*z u 0%nat)+e*z u 0%nat*z u 3%nat) + e*(33/100*(2*z u 0%nat*(z u 1%nat*(z u 1%nat^3*z u 2%nat-z u 0%nat^3*z u 3%nat)))))).
{ unfold N1. apply (is_derive_plus (fun u => z u 5%nat) (fun u => e*(33/100*(1+z u 0%nat^2)))); [exact D1|]. apply (is_derive_scal (fun u => 33/100*(1+z u 0%nat^2))). apply (is_derive_scal (fun u => 1+z u 0%nat^2)).
  evar_last; [apply (is_derive_plus (fun _ => 1) (fun u => z u 0%nat^2)); [apply @is_derive_const|exact D4]|]. unfold plus, zero; simpl. ring. }
evar_last; [exact (is_derive_div (N1 z) (fun u => z u 6%nat^2) u _ _ D6 D5 N)|]. unfold minus, plus, opp, mult, scal; simpl. unfold N1.
set (a := z u 0%nat) in *. set (b := z u 1%nat) in *. set (r := z u 6%nat) in *. set (w1 := z u 2%nat). set (w2 := z u 3%nat). set (E := z u 5%nat).
transitivity (e*a^2*b*(w2*(134/100-132/100*a^2) - 132/100*a*b*w1)/r^2 + e*(66/100)*a*b^2*w1*(a^2+b^2-1)/r^2); [field; lra|rewrite J; field; lra].
Qed.
Lemma bar1 x z U : D x -> N0 x -> arc x z U -> (forall u, 0 < u <= U -> z u 0%nat < z u 1%nat /\ 0 < z u 3%nat) /\ N1 z 0/z 0 6%nat^2 <= N1 z U/z U 6%nat^2.
Proof.
intros Dx (Wx & Ex) Az. destruct (arc_reg e x z U Dx Az) as (k & kp & S & I & P). assert (U0 : 0 < U) by apply Az. assert (Z : forall i, (i < 8)%nat -> z 0 i = st x i) by apply Az. assert (O : forall u, 0 < u < U -> ok (z u)) by apply Az.
set (Q := fun u => z u 0%nat < z u 1%nat /\ 0 < z u 3%nat /\ -e/100 < N1 z u).
assert (C : forall i, (i < 8)%nat -> forall u, 0 <= u <= U -> continuous (fun u => z u i) u) by (intros i Hi; apply (arc_cont x z U i Az Hi)).
assert (CN : forall u, 0 <= u <= U -> continuous (N1 z) u).
{ intros u Hu. unfold N1. apply (continuous_plus (fun u => z u 5%nat) (fun u => e*(33/100*(1+z u 0%nat^2)))); [apply C; [lia|exact Hu]|]. assert (Dx1 := dX1 e z (-k) (U+k) u S ltac:(lra)). assert (D2 := is_derive_pow (fun u => z u 0%nat) 2 u _ Dx1).
  apply (continuous_scal_r e (fun u => 33/100*(1+z u 0%nat^2))). apply (continuous_scal_r (33/100) (fun u => 1+z u 0%nat^2)). apply (continuous_plus (fun _ => 1) (fun u => z u 0%nat^2)); [apply continuous_const|exact (der_cont _ _ _ D2)]. }
assert (N10 : 0 <= N1 z 0). { unfold N1. rewrite !Z by lia. cbn [Alt.st]. replace (0^2) with 0 by ring. lra. }
assert (OpQ : forall u, 0 <= u <= U -> Q u -> exists d, 0 < d /\ forall v, u <= v < u+d -> Q v).
{ intros u Hu (q1 & q2 & q3). destruct (open_r (fun u => z u 1%nat - z u 0%nat) u) as (d1 & p1 & H1); [apply (continuous_minus (fun u => z u 1%nat) (fun u => z u 0%nat)); apply C; auto; lia|lra|].
  destruct (open_r (fun u => z u 3%nat) u (C 3%nat ltac:(lia) u Hu) q2) as (d2 & p2 & H2). destruct (open_r (fun u => N1 z u - (-e/100)) u) as (d3 & p3 & H3); [apply (continuous_minus (N1 z) (fun _ => -e/100)); [now apply CN|apply continuous_const]|lra|].
  set (m := Rmin d1 (Rmin d2 d3)). assert (m1 := Rmin_l d1 (Rmin d2 d3)). assert (m2 := Rmin_r d1 (Rmin d2 d3)). assert (m3 := Rmin_l d2 d3). assert (m4 := Rmin_r d2 d3). exists m. split; [unfold m; repeat apply Rmin_pos; lra|]. fold m in m1, m2.
  intros v Hv. specialize (H1 v ltac:(lra)). specialize (H2 v ltac:(lra)). specialize (H3 v ltac:(lra)). unfold Q. repeat split; lra. }
assert (Step : forall u, 0 < u <= U -> (forall v, 0 < v < u -> Q v) -> Q u /\ N1 z 0/z 0 6%nat^2 <= N1 z u/z u 6%nat^2).
{ intros u Hu Hq. assert (M : N1 z 0/z 0 6%nat^2 <= N1 z u/z u 6%nat^2).
  { apply (incr (fun u => N1 z u/z u 6%nat^2) (fun u => e*z u 0%nat^2*z u 1%nat*(z u 3%nat*(134/100-132/100*z u 0%nat^2) - 132/100*z u 0%nat*z u 1%nat*z u 2%nat)/z u 6%nat^2) 0 u ltac:(lra)).
    - intros v Hv. apply (dN1 z (-k) (U+k) v S I P). lra.
    - intros v Hv. eapply der_cont. apply (dN1 z (-k) (U+k) v S I P). lra.
    - intros v Hv. destruct (Hq v Hv) as (q1 & q2 & q3). destruct (O v ltac:(lra)) as (o1 & o2 & _). assert (Pv := P v ltac:(lra)). destruct (I v ltac:(lra)) as (I1 & I2 & I3 & I4).
      assert (Co := core1 e (z v 0%nat) (z v 1%nat) (z v 6%nat^2) (z v 2%nat) (z v 3%nat) (z v 4%nat) (z v 5%nat) He ltac:(lra) I1 (pow2_ge_0 _) q2 I2 I3 I4 ltac:(unfold N1 in q3; lra)).
      apply Rmult_le_pos; [|apply Rlt_le, Rinv_0_lt_compat, pow_lt, Pv]. assert (0 <= z v 0%nat^2) by apply pow2_ge_0. repeat apply Rmult_le_pos; try lra; apply Rlt_le; exact Co. }
  split; [|exact M]. destruct (arc_end e x z u (arc_cut e x z U u Az Hu)) as (c1 & c2 & c3 & c4). destruct (I u ltac:(lra)) as (I1 & I2 & I3 & I4). assert (Pu := P u ltac:(lra)). assert (P0 := P 0 ltac:(lra)).
  assert (Nu : 0 <= N1 z u). { assert (0 <= N1 z 0/z 0 6%nat^2) by (apply Rmult_le_pos; [exact N10|apply Rlt_le, Rinv_0_lt_compat, pow_lt, P0]). assert (P2 : 0 < z u 6%nat^2) by (apply pow_lt; exact Pu). assert (E : N1 z u = N1 z u/z u 6%nat^2*z u 6%nat^2) by (field; lra). rewrite E. apply Rmult_le_pos; lra. }
  assert (Le : z u 0%nat <= z u 1%nat). { assert (0 <= (fun u => z u 1%nat - z u 0%nat) u); [|cbv beta in *; lra]. apply (cont_ge (fun u => z u 1%nat - z u 0%nat) 0 u); [lra|apply (continuous_minus (fun u => z u 1%nat) (fun u => z u 0%nat)); apply C; try lia; lra|]. intros v Hv. destruct (Hq v Hv). lra. }
  assert (W3 : 0 <= z u 3%nat). { apply (cont_ge (fun u => z u 3%nat) 0 u); [lra|apply C; [lia|lra]|]. intros v Hv. destruct (Hq v Hv) as (_ & ? & _). lra. }
  unfold N1 in Nu. assert (X1 : z u 0%nat^2 <= 1/2) by nra. assert (X1' : 0 <= z u 0%nat^2) by apply pow2_ge_0. assert (X2 : z u 1%nat^2 <= 1) by nra. assert (X2' : 0 <= z u 1%nat^2) by apply pow2_ge_0.
  assert (E5 : - (1/4) <= z u 5%nat) by nra. assert (W3' : 0 < z u 3%nat) by (destruct (Req_dec (z u 3%nat) 0) as [E|E]; [rewrite E in I3; nra|lra]).
  split; [|split; [exact W3'|unfold N1; lra]].
  destruct (Req_dec (z u 0%nat) (z u 1%nat)) as [E|E]; [exfalso|lra].
  (* at X1 = X2 the angle decreases *)
  assert (D1 := dX1 e z (-k) (U+k) u S ltac:(lra)). assert (D2 := dX2 e z (-k) (U+k) u S ltac:(lra)). assert (Dd := is_derive_minus _ _ u _ _ D2 D1).
  assert (L := der_le (fun u => z u 1%nat - z u 0%nat) 0 u _ ltac:(lra) Dd ltac:(intros v Hv; destruct (Hq v Hv); lra) ltac:(lra)). unfold minus, plus, opp in L; simpl in L.
  rewrite <- E in L, I1, I3. set (a := z u 0%nat) in *. assert (a2 : a^2 = 1/2) by lra. rewrite a2 in *. assert (ap : 0 < a) by nra. assert (Lt : z u 2%nat^2 < z u 3%nat^2) by (assert (0 < z u 6%nat^2) by (apply pow_lt; exact Pu); nra).
  assert (w12 : z u 2%nat < z u 3%nat) by nra. assert (a*a*a*a*(z u 3%nat - z u 2%nat) > 0) by (apply Rmult_gt_0_compat; [repeat apply Rmult_lt_0_compat; exact ap|lra]). nra. }
assert (All : forall u, 0 < u < U -> Q u).
{ apply (cind Q U U0).
  - assert (Q0 : Q 0). { unfold Q. rewrite !Z by lia. cbn [Alt.st]. repeat split; lra. } destruct (OpQ 0 ltac:(lra) Q0) as (d & dp & Hd). exists d. split; [exact dp|]. intros u Hu. apply Hd. lra.
  - intros u Hu q. apply OpQ; [lra|exact q].
  - intros u Hu Hq. apply Step; [lra|exact Hq]. }
split; [|apply Step; [lra|exact All]]. intros u Hu. destruct (Step u Hu ltac:(intros; apply All; lra)) as ((q1 & q2 & _) & _). auto.
Qed.
(* from such a state : a hit of the same electron, towards such a state again, or the outer electron leaves *)
Lemma bar1_hit x x' : D x -> N0 x -> fS x x' -> N0 x' /\ (e2 x + 33/100*e)*fst x'^2 <= (e2 x' + 33/100*e)*fst x^2.
Proof.
intros Dx Nx (z & U & Az & H0 & H4 & H5 & ->). destruct (bar1 x z U Dx Nx Az) as (B1 & B2). destruct (hit1 e x z U Dx Az H0) as (X2 & W1 & E2). destruct (arc_reg e x z U Dx Az) as (k & kp & S & I & P).
assert (U0 : 0 < U) by apply Az. assert (Z : forall i, (i < 8)%nat -> z 0 i = st x i) by apply Az. destruct (B1 U ltac:(lra)) as (_ & W2). assert (PU := P U ltac:(lra)). assert (P0 := P 0 ltac:(lra)).
unfold N1 in B2. rewrite H0 in B2. rewrite !Z in B2 by lia. rewrite Z in P0 by lia. cbn [Alt.st] in B2, P0. unfold N0. unfold e2 at 1 3. cbn [fst snd]. rewrite <- E2.
assert (Q1 : 0 < fst x^2) by (apply pow_lt; exact P0). assert (Q2 : 0 < z U 6%nat^2) by (apply pow_lt; exact PU).
assert (F : (e2 x + 33/100*e)*z U 6%nat^2 <= (z U 5%nat + 33/100*e)*fst x^2).
{ apply (Rmult_le_compat_r (fst x^2*z U 6%nat^2)) in B2; [|apply Rlt_le; now apply Rmult_lt_0_compat]. replace (0^2) with 0 in B2 by ring.
  replace ((e2 x + e*(33/100*(1+0)))/fst x^2*(fst x^2*z U 6%nat^2)) with ((e2 x + 33/100*e)*z U 6%nat^2) in B2 by (field; lra). replace ((z U 5%nat + e*(33/100*(1+0)))/z U 6%nat^2*(fst x^2*z U 6%nat^2)) with ((z U 5%nat + 33/100*e)*fst x^2) in B2 by (field; lra). exact B2. }
split; [|exact F]. split; [exact W2|]. destruct Nx as (_ & Nx). assert (0 <= (e2 x + 33/100*e)*z U 6%nat^2) by (apply Rmult_le_pos; lra). destruct (Rle_dec (-(33/100)*e) (z U 5%nat)) as [L|L]; [exact L|exfalso]. nra.
Qed.
Lemma N0_next x : D x -> N0 x -> (exists x', fS x x' /\ N0 x') \/ Oe x.
Proof.
intros Dx Nx. destruct (five e He x Dx) as [(x' & H)|[(x' & z & U & Az & H1 & H4 & H5 & _)|[H|[(z & U & Az & H0 & H4 & W1)|H]]]]; [left; exists x'; split; [exact H|now apply (bar1_hit x x')]|exfalso|now right|exfalso|exfalso].
- destruct (bar1 x z U Dx Nx Az) as (B1 & _). assert (U0 : 0 < U) by apply Az. destruct (B1 U ltac:(lra)) as (L & _). destruct (arc_end e x z U Az) as (c1 & _). lra.
- destruct (bar1 x z U Dx Nx Az) as (B1 & B2). assert (U0 : 0 < U) by apply Az. destruct (B1 U ltac:(lra)) as (L & _). destruct (arc_reg e x z U Dx Az) as (k & kp & S & I & P). destruct (I U ltac:(lra)) as (I1 & _ & _ & I4). assert (PU := P U ltac:(lra)). assert (P0 := P 0 ltac:(lra)).
  assert (N10 : 0 <= N1 z 0/z 0 6%nat^2). { apply Rmult_le_pos; [|apply Rlt_le, Rinv_0_lt_compat, pow_lt, P0]. destruct Az as (_ & _ & Z & _). unfold N1. rewrite !Z by lia. cbn [Alt.st]. replace (0^2) with 0 by ring. destruct Nx. lra. }
  assert (Q2 : 0 < z U 6%nat^2) by (apply pow_lt; exact PU). assert (NU : 0 <= N1 z U). { assert (E : N1 z U = N1 z U/z U 6%nat^2*z U 6%nat^2) by (field; lra). rewrite E. apply Rmult_le_pos; lra. }
  unfold N1 in NU. assert (z U 0%nat^2 <= 1/2) by nra. nra.
- assert (F0 : 0 < fst x) by apply Dx. destruct (H 1 ltac:(lra)) as (z & U & Az & OU & _ & _ & W). destruct (bar1 x z U Dx Nx Az) as (B1 & _). assert (U0 : 0 < U) by apply Az. destruct (B1 U ltac:(lra)) as (_ & W2). lra.
Qed.
End Bar.
