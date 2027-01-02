(* States at the time of a hit ; arcs of solutions which start from them ; how an arc can end. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc. Open Scope R_scope.

Section Alt.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).

Lemma rh_pos z A B s t : Sol z A B -> A < s < B -> A < t < B -> 0 < z s 6%nat -> 0 < z t 6%nat.
Proof.
intros S Hs Ht P. apply (pos_any (fun u => z u 6%nat) (fun u => z u 0%nat*z u 1%nat*(z u 2%nat*z u 1%nat + z u 3%nat*z u 0%nat)) A B) with s; auto.
- intros u Hu. evar_last; [apply (drh e z A B u S Hu)|ring].
- intros v Hv. assert (Cz : forall i, (i < 8)%nat -> continuous (fun u => z u i) v) by (intros i Hi; now apply (sol_cont 8 (V e) z A B)).
  apply (continuous_mult (fun u => z u 0%nat*z u 1%nat) (fun u => z u 2%nat*z u 1%nat + z u 3%nat*z u 0%nat)).
  + apply (continuous_mult (fun u => z u 0%nat) (fun u => z u 1%nat)); apply Cz; lia.
  + apply (continuous_plus (fun u => z u 2%nat*z u 1%nat) (fun u => z u 3%nat*z u 0%nat)); [apply (continuous_mult (fun u => z u 2%nat) (fun u => z u 1%nat))|apply (continuous_mult (fun u => z u 3%nat) (fun u => z u 0%nat))]; apply Cz; lia.
Qed.

(* both electrons cannot go away for a long time *)
Lemma out1 b1 P1 : 0 < b1 -> 0 < P1 -> exists C, 0 < C /\ forall z A B T0 T, Sol z A B -> (forall u, A < u < B -> inv (z u)) -> (forall u, A < u < B -> 0 < z u 6%nat) ->
  A < T0 -> T0 <= T -> T < B -> (forall u, T0 <= u <= T -> ok (z u) /\ 0 <= z u 2%nat /\ 0 <= z u 3%nat) -> b1 <= z T0 6%nat*z T0 1%nat -> p1 z T0 <= P1 -> z T 4%nat/z T 6%nat^2 <= -1/2 -> T - T0 <= C.
Proof.
intros Hb Hp. set (m := b1^2/(2+b1^2)). assert (b2 : 0 < b1^2) by (apply pow_lt; exact Hb). assert (mp : 0 < m) by (apply Rdiv_lt_0_compat; lra).
exists (2*P1/m). split; [apply Rdiv_lt_0_compat; lra|]. intros z A B T0 T S I P H1 H2 H3 O Gb Gp Ge.
assert (Sx := exch_sol e z A B S). assert (Ix := fun u Hu => exch_inv e _ (I u Hu)).
assert (En : forall u, T0 <= u <= T -> z u 4%nat/z u 6%nat^2 <= -1/2).
{ intros u Hu. apply Rle_trans with (z T 4%nat/z T 6%nat^2); [|exact Ge]. apply (incr (fun u => z u 4%nat/z u 6%nat^2) (fun u => 2*e*z u 1%nat^2*z u 0%nat*z u 2%nat/z u 6%nat^2) u T ltac:(lra)).
  - intros v Hv. apply (de2 e (fun u => exch (z u)) A B Sx P v). lra.
  - intros v Hv. eapply der_cont. apply (de2 e (fun u => exch (z u)) A B Sx P v). lra.
  - intros v Hv. destruct (O v ltac:(lra)) as ((O1 & O2 & _) & O5 & _). assert (Pv := P v ltac:(lra)). apply Rmult_le_pos; [|apply Rlt_le, Rinv_0_lt_compat, pow_lt, Pv].
    assert (0 <= z v 1%nat^2) by apply pow2_ge_0. posm. }
assert (Bb : forall u, T0 <= u <= T -> b1 <= z u 6%nat*z u 1%nat).
{ intros u Hu. apply Rle_trans with (1 := Gb). apply (incr (fun u => z u 6%nat*z u 1%nat) (fun u => z u 6%nat*z u 0%nat^2*z u 3%nat) T0 u ltac:(lra)).
  - intros v Hv. apply (db e z A B S I). lra. - intros v Hv. eapply der_cont. apply (db e z A B S I). lra.
  - intros v Hv. destruct (O v ltac:(lra)) as (_ & _ & O6). assert (Pv := P v ltac:(lra)). assert (0 <= z v 0%nat^2) by apply pow2_ge_0. posm. }
assert (M : (fun u => - p1 z u - m/2*u) T0 <= (fun u => - p1 z u - m/2*u) T).
{ assert (D : forall u, T0 <= u <= T -> is_derive (fun u => - p1 z u - m/2*u) u (2*z u 1%nat^2*(1-e*z u 0%nat^4)/(z u 6%nat*z u 0%nat^2) - m/2)).
  { intros u Hu. destruct (O u Hu) as ((O1 & _) & _). apply (is_derive_minus (fun u => - p1 z u) (fun u => m/2*u)); [|auto_derive; [exact Logic.I|ring]].
    evar_last; [apply (is_derive_opp (p1 z)); apply (dp2 e (fun u => exch (z u)) A B Sx Ix P u); [lra|cbn [exch]; lra]|unfold opp; simpl; ring]. }
  refine (incr (fun u => - p1 z u - m/2*u) (fun u => 2*z u 1%nat^2*(1-e*z u 0%nat^4)/(z u 6%nat*z u 0%nat^2) - m/2) T0 T H2 _ _ _); [intros; apply D; lra|intros u Hu; eapply der_cont; apply D; lra|].
  intros u Hu. destruct (O u ltac:(lra)) as ((O1 & O2 & O3 & O4) & O5 & O6). destruct (I u ltac:(lra)) as (I1 & I2 & I3 & I4). assert (Pu := P u ltac:(lra)). specialize (En u ltac:(lra)). specialize (Bb u ltac:(lra)).
  set (r := z u 6%nat) in *. set (a := z u 0%nat) in *. set (b := z u 1%nat) in *. assert (r2 : 0 < r^2) by (apply pow_lt; exact Pu). assert (a2 : 0 < a^2) by (apply pow_lt; exact O1).
  assert (E1 : z u 4%nat <= -1/2*r^2). { apply (Rmult_le_compat_r (r^2)) in En; [|lra]. replace (z u 4%nat/r^2*r^2) with (z u 4%nat) in En by (field; lra). exact En. }
  assert (A2 : r^2*a^2 <= 2). { assert (0 <= z u 2%nat^2) by apply pow2_ge_0. nra. }
  assert (Mx : m <= b^2). { unfold m. apply Rle_div_l; [lra|]. assert (Q1 : b1^2 <= (r*b)^2) by (apply pow_incr; lra). replace ((r*b)^2) with (r^2*b^2) in Q1 by ring.
    (* r^2 = r^2 a^2 + r^2 b^2 <= 2 + r^2 b^2 *) assert (Q2 : r^2 <= 2 + r^2*b^2) by nra. nra. }
  assert (X4 : 0 <= a^4 <= 1). { replace (a^4) with (a^2*a^2) by ring. nra. }
  assert (N1 : 1/2 <= 1-e*a^4) by nra. assert (Ra : 0 < r*a^2) by (now apply Rmult_lt_0_compat). assert (Ra2 : r*a^2 <= 2). { assert (a <= 1) by nra. assert (r*a <= 2) by nra. nra. }
  assert (m/2 <= 2*b^2*(1-e*a^4)/(r*a^2)); [|lra]. apply (proj1 (Rle_div_r _ _ _ Ra)). apply Rle_trans with (m/2*2); [apply Rmult_le_compat_l; lra|]. assert (b^2*1 <= 2*b^2*(1-e*a^4)) by nra. lra. }
cbv beta in M. destruct (O T ltac:(lra)) as ((O1 & _) & O5 & _). assert (PT := P T ltac:(lra)). assert (0 <= p1 z T) by (apply Rmult_le_pos; [exact O5|apply Rlt_le, Rinv_0_lt_compat; now apply Rmult_lt_0_compat]).
apply Rle_div_r; [exact mp|]. lra.
Qed.

(* ---------- states ---------- *)
Definition state := (R*R)%type.
Definition e2 (x : state) := snd x^2/2 - 1.
Definition e1 (x : state) := - e - fst x^2 - e2 x.
Definition D (x : state) := 0 < fst x /\ e1 x < 0 /\ e2 x < 0.
Definition st (x : state) (i : nat) : R := match i with 1%nat => 1 | 2%nat => sqrt 2 | 3%nat => snd x | 4%nat => e1 x | 5%nat => e2 x | 6%nat => fst x | _ => 0 end.
Definition arc (x : state) (z : R -> nat -> R) (U : R) := 0 < U /\ (exists k, 0 < k /\ Sol z (-k) (U+k)) /\ (forall i, (i < 8)%nat -> z 0 i = st x i) /\ (forall u, 0 < u < U -> ok (z u)).
Definition fS x x' := exists z U, arc x z U /\ z U 0%nat = 0 /\ z U 4%nat < 0 /\ z U 5%nat < 0 /\ x' = (z U 6%nat, z U 3%nat).
Definition fX x x' := exists z U, arc x z U /\ z U 1%nat = 0 /\ z U 4%nat < 0 /\ z U 5%nat < 0 /\ x' = (z U 6%nat, z U 2%nat).
Definition Oe x := exists z U, arc x z U /\ 0 < z U 1%nat /\ z U 5%nat = 0 /\ 0 < z U 3%nat.
Definition Ie x := exists z U, arc x z U /\ 0 < z U 0%nat /\ z U 4%nat = 0 /\ 0 < z U 2%nat.
Definition Tr x := forall eta, 0 < eta -> exists z U, arc x z U /\ ok (z U) /\ z U 6%nat < eta /\ z U 2%nat < 0 /\ z U 3%nat < 0.

Lemma s2 : sqrt 2^2 = 2. Proof. simpl. rewrite Rmult_1_r. apply sqrt_sqrt. lra. Qed.
Lemma s2p : 0 < sqrt 2. Proof. apply sqrt_lt_R0. lra. Qed.
Lemma inv_ext z z' : (forall i, (i < 8)%nat -> z i = z' i) -> inv z -> inv z'.
Proof. intros E (I1 & I2 & I3 & I4). unfold Field.inv. rewrite <- !E by lia. auto. Qed.
Lemma st_inv x : inv (st x). Proof. unfold Field.inv, st, e1, e2. rewrite s2. repeat split; field. Qed.
Lemma arc_reg x z U : D x -> arc x z U -> exists k, 0 < k /\ Sol z (-k) (U+k) /\ (forall u, -k < u < U+k -> inv (z u)) /\ (forall u, -k < u < U+k -> 0 < z u 6%nat).
Proof.
intros (Dx & _) (U0 & (k & kp & S) & Z & O). exists k. split; [exact kp|]. split; [exact S|]. split; intros u Hu.
- apply (inv_keep e z (-k) (U+k) 0 u S ltac:(lra) Hu). apply (inv_ext (st x)); [intros; symmetry; now apply Z|apply st_inv].
- apply (rh_pos z (-k) (U+k) 0 u S ltac:(lra) Hu). rewrite Z by lia. exact Dx.
Qed.
Lemma arc_end x z U : arc x z U -> 0 <= z U 0%nat /\ 0 <= z U 1%nat /\ z U 4%nat <= 0 /\ z U 5%nat <= 0.
Proof.
intros (U0 & (k & kp & S) & Z & O). assert (C : forall i, (i < 8)%nat -> continuous (fun u => z u i) U) by (intros i Hi; apply (sol_cont 8 (V e) z (-k) (U+k)); [exact S|lra|exact Hi]).
split; [|split; [|split]].
- apply (cont_ge (fun u => z u 0%nat) 0 U U0 (C 0%nat ltac:(lia))). intros u Hu. destruct (O u Hu); lra.
- apply (cont_ge (fun u => z u 1%nat) 0 U U0 (C 1%nat ltac:(lia))). intros u Hu. destruct (O u Hu) as (_ & ? & _); lra.
- assert (0 <= (fun u => - z u 4%nat) U); [|cbv beta in *; lra]. apply (cont_ge (fun u => - z u 4%nat) 0 U U0 (continuous_opp _ _ (C 4%nat ltac:(lia)))). intros u Hu. destruct (O u Hu) as (_ & _ & ? & _); lra.
- assert (0 <= (fun u => - z u 5%nat) U); [|cbv beta in *; lra]. apply (cont_ge (fun u => - z u 5%nat) 0 U U0 (continuous_opp _ _ (C 5%nat ltac:(lia)))). intros u Hu. destruct (O u Hu) as (_ & _ & _ & ?); lra.
Qed.
Lemma arc_cut x z U U' : arc x z U -> 0 < U' <= U -> arc x z U'.
Proof. intros (U0 & (k & kp & S) & Z & O) H. split; [lra|]. split; [exists k; split; [exact kp|eapply sol_inc; [| |exact S]; lra]|]. split; [exact Z|intros; apply O; lra]. Qed.
Lemma agree x z U z' U' : arc x z U -> arc x z' U' -> U <= U' -> forall u, 0 <= u <= U -> forall i, (i < 8)%nat -> z u i = z' u i.
Proof.
intros (U0 & (k & kp & S) & Z & O) (U0' & (k' & kp' & S') & Z' & O') L. set (m := Rmin k k'). assert (m1 := Rmin_l k k'). assert (m2 := Rmin_r k k'). assert (mp : 0 < m) by (apply Rmin_pos; lra). fold m in m1, m2.
apply (unique 8 (V e) (OV e) z z' U m); try lra; [eapply sol_inc; [| |exact S]; lra|eapply sol_inc; [| |exact S']; lra|]. intros i Hi. rewrite Z, Z' by exact Hi. reflexivity.
Qed.
Lemma ok_ext z z' : (forall i, (i < 8)%nat -> z i = z' i) -> ok z -> ok z'. Proof. intros E. unfold ok. now rewrite <- !E by lia. Qed.
(* at the end of an arc *)
Lemma hit1 x z U : D x -> arc x z U -> z U 0%nat = 0 -> z U 1%nat = 1 /\ z U 2%nat = - sqrt 2 /\ z U 5%nat = z U 3%nat^2/2 - 1.
Proof.
intros Dx Az H0. destruct (arc_end x z U Az) as (E1 & E2 & _). destruct (arc_reg x z U Dx Az) as (k & kp & S & I & _). destruct Az as (U0 & _ & Z & O).
destruct (I U ltac:(lra)) as (I1 & I2 & I3 & I4). rewrite H0 in I1, I2. assert (X2 : z U 1%nat = 1) by nra. split; [exact X2|]. rewrite X2 in I3. split; [|lra].
assert (Dd := dX1 e z _ _ U S ltac:(lra)). rewrite H0, X2 in Dd. assert (L := der_le (fun u => z u 0%nat) 0 U _ U0 Dd ltac:(intros u Hu; destruct (O u Hu); assumption) H0).
assert (Q := s2). assert (Q' := s2p). assert (F : (z U 2%nat - sqrt 2)*(z U 2%nat + sqrt 2) = 0) by (ring_simplify; lra). apply Rmult_integral in F. destruct F; lra.
Qed.
Lemma hit2 x z U : D x -> arc x z U -> z U 1%nat = 0 -> z U 0%nat = 1 /\ z U 3%nat = - sqrt 2 /\ z U 4%nat = z U 2%nat^2/2 - 1.
Proof.
intros Dx Az H0. destruct (arc_end x z U Az) as (E1 & E2 & _). destruct (arc_reg x z U Dx Az) as (k & kp & S & I & _). destruct Az as (U0 & _ & Z & O).
destruct (I U ltac:(lra)) as (I1 & I2 & I3 & I4). rewrite H0 in I1, I3. assert (X2 : z U 0%nat = 1) by nra. split; [exact X2|]. rewrite X2 in I2. split; [|lra].
assert (Dd := dX2 e z _ _ U S ltac:(lra)). rewrite H0, X2 in Dd. assert (L := der_le (fun u => z u 1%nat) 0 U _ U0 Dd ltac:(intros u Hu; destruct (O u Hu) as (_ & ? & _); assumption) H0).
assert (Q := s2). assert (Q' := s2p). assert (F : (z U 3%nat - sqrt 2)*(z U 3%nat + sqrt 2) = 0) by (ring_simplify; lra). apply Rmult_integral in F. destruct F; lra.
Qed.
(* an energy which reaches 0 : the electron goes away *)
Lemma away2 x z U : D x -> arc x z U -> z U 5%nat = 0 -> 0 < z U 3%nat.
Proof.
intros Dx Az H0. destruct (arc_reg x z U Dx Az) as (k & kp & S & I & P). destruct (arc_end x z U Az) as (X1 & X2 & _). destruct Az as (U0 & _ & Z & O).
destruct (I U ltac:(lra)) as (I1 & I2 & I3 & I4). rewrite H0 in I3. destruct (Rlt_dec 0 (z U 3%nat)) as [L|L]; [exact L|exfalso]. assert (N : z U 3%nat < 0) by nra.
(* near U the speed is negative, so the energy decreases *)
assert (C3 : continuous (fun u => - z u 3%nat) U) by (apply (continuous_opp (fun u => z u 3%nat)); apply (sol_cont 8 (V e) z (-k) (U+k)); [exact S|lra|lia]).
destruct (cont_pos _ _ C3 ltac:(lra)) as (d & dp & Hd). set (v := Rmax (U/2) (U-d/2)). assert (v1 := Rmax_l (U/2) (U-d/2)). assert (v2 := Rmax_r (U/2) (U-d/2)). assert (v3 : v < U) by (apply Rmax_lub_lt; lra). fold v in v1, v2.
assert (L2 : (fun u => - (z u 5%nat/z u 6%nat^2)) v <= (fun u => - (z u 5%nat/z u 6%nat^2)) U).
{ apply (incr (fun u => - (z u 5%nat/z u 6%nat^2)) (fun u => - (2*e*z u 0%nat^2*z u 1%nat*z u 3%nat/z u 6%nat^2)) v U ltac:(lra)).
  - intros w Hw. apply (is_derive_opp (fun u => z u 5%nat/z u 6%nat^2)). apply (de2 e z (-k) (U+k) S P). lra.
  - intros w Hw. apply (continuous_opp (fun u => z u 5%nat/z u 6%nat^2)). eapply der_cont. apply (de2 e z (-k) (U+k) S P). lra.
  - intros w Hw. specialize (Hd w ltac:(apply Rabs_lt_between'; lra)). destruct (O w ltac:(lra)) as (O1 & O2 & _). assert (Pw := P w ltac:(lra)). assert (Q := Rinv_0_lt_compat _ (pow_lt _ 2 Pw)).
    replace (- (2*e*z w 0%nat^2*z w 1%nat*z w 3%nat/z w 6%nat^2)) with (2*e*z w 0%nat^2*z w 1%nat*(- z w 3%nat)*/z w 6%nat^2) by (field; lra). assert (0 <= z w 0%nat^2) by apply pow2_ge_0. posm. }
cbv beta in L2. rewrite H0 in L2. destruct (O v ltac:(lra)) as (_ & _ & _ & O4). assert (Pv := P v ltac:(lra)). assert (0 < (- z v 5%nat)*/z v 6%nat^2) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat, pow_lt, Pv]). unfold Rdiv in L2. lra.
Qed.
Lemma away1 x z U : D x -> arc x z U -> z U 4%nat = 0 -> 0 < z U 2%nat.
Proof.
intros Dx Az H0. destruct (arc_reg x z U Dx Az) as (k & kp & S & I & P). destruct (arc_end x z U Az) as (X1 & X2 & _). destruct Az as (U0 & _ & Z & O).
destruct (I U ltac:(lra)) as (I1 & I2 & I3 & I4). rewrite H0 in I2. destruct (Rlt_dec 0 (z U 2%nat)) as [L|L]; [exact L|exfalso]. assert (N : z U 2%nat < 0) by nra.
assert (C3 : continuous (fun u => - z u 2%nat) U) by (apply (continuous_opp (fun u => z u 2%nat)); apply (sol_cont 8 (V e) z (-k) (U+k)); [exact S|lra|lia]).
destruct (cont_pos _ _ C3 ltac:(lra)) as (d & dp & Hd). set (v := Rmax (U/2) (U-d/2)). assert (v1 := Rmax_l (U/2) (U-d/2)). assert (v2 := Rmax_r (U/2) (U-d/2)). assert (v3 : v < U) by (apply Rmax_lub_lt; lra). fold v in v1, v2.
assert (Sx := exch_sol e z (-k) (U+k) S).
assert (L2 : (fun u => - (z u 4%nat/z u 6%nat^2)) v <= (fun u => - (z u 4%nat/z u 6%nat^2)) U).
{ apply (incr (fun u => - (z u 4%nat/z u 6%nat^2)) (fun u => - (2*e*z u 1%nat^2*z u 0%nat*z u 2%nat/z u 6%nat^2)) v U ltac:(lra)).
  - intros w Hw. apply (is_derive_opp (fun u => z u 4%nat/z u 6%nat^2)). apply (de2 e (fun u => exch (z u)) (-k) (U+k) Sx P). lra.
  - intros w Hw. apply (continuous_opp (fun u => z u 4%nat/z u 6%nat^2)). eapply der_cont. apply (de2 e (fun u => exch (z u)) (-k) (U+k) Sx P). lra.
  - intros w Hw. specialize (Hd w ltac:(apply Rabs_lt_between'; lra)). destruct (O w ltac:(lra)) as (O1 & O2 & _). assert (Pw := P w ltac:(lra)). assert (Q := Rinv_0_lt_compat _ (pow_lt _ 2 Pw)).
    replace (- (2*e*z w 1%nat^2*z w 0%nat*z w 2%nat/z w 6%nat^2)) with (2*e*z w 1%nat^2*z w 0%nat*(- z w 2%nat)*/z w 6%nat^2) by (field; lra). assert (0 <= z w 1%nat^2) by apply pow2_ge_0. posm. }
cbv beta in L2. rewrite H0 in L2. destruct (O v ltac:(lra)) as (_ & _ & O3 & _). assert (Pv := P v ltac:(lra)). assert (0 < (- z v 4%nat)*/z v 6%nat^2) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat, pow_lt, Pv]). unfold Rdiv in L2. lra.
Qed.
End Alt.
