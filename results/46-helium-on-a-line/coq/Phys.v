(* From Newton's equations to the regular variables. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Run Rev Open Alg Grow. Require Motion. Open Scope R_scope.

Lemma amgm x p : Rabs (x*p) <= (x^2+p^2)/2.
Proof. assert (A := pow2_ge_0 (x-p)). assert (B := pow2_ge_0 (x+p)). apply Rabs_le. split; lra. Qed.

Lemma lim_eq (F G : R -> R) a b : a < b -> continuous F b -> continuous G b -> (forall u, a < u < b -> F u = G u) -> F b = G b.
Proof.
intros ab CF CG E. assert (A : 0 <= F b - G b) by (apply (cont_ge (fun u => F u - G u) a b ab (continuous_minus F G b CF CG)); intros u Hu; rewrite (E u Hu); lra). assert (B : 0 <= G b - F b) by (apply (cont_ge (fun u => G u - F u) a b ab (continuous_minus G F b CG CF)); intros u Hu; rewrite (E u Hu); lra). lra.
Qed.

Section Phys.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Notation Fo := (Motion.Fo e).
Notation run := (run e). Notation adm := (adm e).

Lemma Fo_lip m : 0 < m -> exists L, 0 <= L /\ forall a b c d, m <= a -> m <= b -> m <= c -> m <= d -> Rabs (Fo a b - Fo c d) <= L*(Rabs (a-c) + Rabs (b-d)).
Proof.
intros Hm. assert (m3 : 0 < m^3) by (now apply pow_lt). assert (K : forall x y, m <= x -> m <= y -> Rabs (/x^2 - /y^2) <= 2/m^3*Rabs (x-y)).
{ intros x y Hx Hy. replace (/x^2 - /y^2) with (-(x-y)*(/(x*y^2) + /(x^2*y))) by (field; lra). rewrite Rabs_mult, Rabs_Ropp, Rmult_comm. apply Rmult_le_compat_r; [apply Rabs_pos|].
  assert (A1 : m^3 <= x*y^2) by (replace (m^3) with (m*m^2) by ring; apply Rmult_le_compat; try lra; [apply pow2_ge_0|apply pow_incr; lra]). assert (A2 : m^3 <= x^2*y) by (replace (m^3) with (m^2*m) by ring; apply Rmult_le_compat; try lra; [apply pow2_ge_0|apply pow_incr; lra]).
  apply Rinv_le_contravar in A1; [|exact m3]. apply Rinv_le_contravar in A2; [|exact m3]. assert (0 < /(x*y^2)) by (apply Rinv_0_lt_compat; apply Rmult_lt_0_compat; [lra|apply pow_lt; lra]). assert (0 < /(x^2*y)) by (apply Rinv_0_lt_compat; apply Rmult_lt_0_compat; [apply pow_lt; lra|lra]). rewrite Rabs_right by lra. lra. }
assert (M : 0 < 2/m^3) by (apply Rdiv_lt_0_compat; lra). exists (2*(2/m^3)). split; [lra|]. intros a b c d Ha Hb Hc Hd. assert (K1 := K a c Ha Hc). assert (K2 := K (a+b) (c+d) ltac:(lra) ltac:(lra)).
unfold Motion.Fo. replace (-/a^2 + e/(a+b)^2 - (-/c^2 + e/(c+d)^2)) with (-(/a^2 - /c^2) + e*(/(a+b)^2 - /(c+d)^2)) by (field; lra). eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp, Rabs_mult, (Rabs_right e) by lra.
replace (a+b-(c+d)) with ((a-c)+(b-d)) in K2 by ring. assert (T := Rabs_triang (a-c) (b-d)). assert (P1 := Rabs_pos (a-c)). assert (P2 := Rabs_pos (b-d)). assert (Q := Rabs_pos (/(a+b)^2 - /(c+d)^2)). set (M0 := 2/m^3) in *.
assert (e*Rabs (/(a+b)^2 - /(c+d)^2) <= Rabs (/(a+b)^2 - /(c+d)^2)) by nra. assert (M0*Rabs (a-c+(b-d)) <= M0*(Rabs (a-c)+Rabs (b-d))) by (apply Rmult_le_compat_l; lra). nra.
Qed.
(* two solutions of the same equation, with the same start, in a region where the forces are regular *)
Lemma gron (a1 b1 a2 b2 c1 d1 c2 d2 k : R -> R) v m K : 0 <= v -> 0 < m -> (forall u, 0 <= u <= v -> Rabs (k u) <= K) ->
  (forall u, 0 <= u <= v -> is_derive a1 u (b1 u*k u) /\ is_derive b1 u (Fo (a1 u) (a2 u)*k u) /\ is_derive a2 u (b2 u*k u) /\ is_derive b2 u (Fo (a2 u) (a1 u)*k u)) ->
  (forall u, 0 <= u <= v -> is_derive c1 u (d1 u*k u) /\ is_derive d1 u (Fo (c1 u) (c2 u)*k u) /\ is_derive c2 u (d2 u*k u) /\ is_derive d2 u (Fo (c2 u) (c1 u)*k u)) ->
  (forall u, 0 <= u <= v -> m <= a1 u /\ m <= a2 u /\ m <= c1 u /\ m <= c2 u) -> a1 0 = c1 0 -> b1 0 = d1 0 -> a2 0 = c2 0 -> b2 0 = d2 0 -> a1 v = c1 v /\ b1 v = d1 v /\ a2 v = c2 v /\ b2 v = d2 v.
Proof.
intros Hv Hm Hk DA DC HM E1 E2 E3 E4. destruct (Fo_lip m Hm) as (L & L0 & HL). assert (K0 : 0 <= K) by (eapply Rle_trans; [apply Rabs_pos|apply (Hk 0); lra]).
set (N := fun u => (a1 u - c1 u)^2 + (b1 u - d1 u)^2 + (a2 u - c2 u)^2 + (b2 u - d2 u)^2).
set (dN := fun u => 2*k u*((a1 u-c1 u)*(b1 u-d1 u) + (b1 u-d1 u)*(Fo (a1 u) (a2 u) - Fo (c1 u) (c2 u)) + (a2 u-c2 u)*(b2 u-d2 u) + (b2 u-d2 u)*(Fo (a2 u) (a1 u) - Fo (c2 u) (c1 u)))).
assert (DN : forall u, 0 <= u <= v -> is_derive N u (dN u)).
{ intros u Hu. destruct (DA u Hu) as (A1 & A2 & A3 & A4). destruct (DC u Hu) as (C1 & C2 & C3 & C4).
  assert (S1 := is_derive_pow _ 2 u _ (is_derive_minus _ _ u _ _ A1 C1)). assert (S2 := is_derive_pow _ 2 u _ (is_derive_minus _ _ u _ _ A2 C2)). assert (S3 := is_derive_pow _ 2 u _ (is_derive_minus _ _ u _ _ A3 C3)). assert (S4 := is_derive_pow _ 2 u _ (is_derive_minus _ _ u _ _ A4 C4)).
  evar_last; [exact (is_derive_plus _ _ u _ _ (is_derive_plus _ _ u _ _ (is_derive_plus _ _ u _ _ S1 S2) S3) S4)|]. unfold minus, plus, opp; simpl. unfold dN. ring. }
assert (Bd : forall u, 0 <= u <= v -> dN u <= 2*K*(1+2*L)*N u).
{ intros u Hu. destruct (HM u Hu) as (M1 & M2 & M3 & M4). assert (F1 := HL _ _ _ _ M1 M2 M3 M4). assert (F2 := HL _ _ _ _ M2 M1 M4 M3). specialize (Hk u Hu).
  set (x := a1 u - c1 u) in *. set (p := b1 u - d1 u) in *. set (y := a2 u - c2 u) in *. set (q := b2 u - d2 u) in *. set (f1 := Fo (a1 u) (a2 u) - Fo (c1 u) (c2 u)) in *. set (f2 := Fo (a2 u) (a1 u) - Fo (c2 u) (c1 u)) in *.
  assert (En : N u = x^2+p^2+y^2+q^2) by reflexivity. rewrite En. unfold dN. fold x p y q f1 f2.
  assert (Ab : Rabs (x*p + p*f1 + y*q + q*f2) <= (1+2*L)*(x^2+p^2+y^2+q^2)).
  { assert (T1 := amgm x p). assert (T2 := amgm y q).
    assert (T3 : Rabs (p*f1) <= L*((x^2+p^2)/2+(y^2+p^2)/2)). { rewrite Rabs_mult. apply Rle_trans with (Rabs p*(L*(Rabs x+Rabs y))); [apply Rmult_le_compat_l; [apply Rabs_pos|exact F1]|]. replace (Rabs p*(L*(Rabs x+Rabs y))) with (L*(Rabs p*Rabs x+Rabs p*Rabs y)) by ring. apply Rmult_le_compat_l; [exact L0|]. rewrite <- (pow2_abs x), <- (pow2_abs p), <- (pow2_abs y). assert (0 <= (Rabs p-Rabs x)^2) by apply pow2_ge_0. assert (0 <= (Rabs p-Rabs y)^2) by apply pow2_ge_0. nra. }
    assert (T4 : Rabs (q*f2) <= L*((y^2+q^2)/2+(x^2+q^2)/2)). { rewrite Rabs_mult. apply Rle_trans with (Rabs q*(L*(Rabs y+Rabs x))); [apply Rmult_le_compat_l; [apply Rabs_pos|exact F2]|]. replace (Rabs q*(L*(Rabs y+Rabs x))) with (L*(Rabs q*Rabs y+Rabs q*Rabs x)) by ring. apply Rmult_le_compat_l; [exact L0|]. rewrite <- (pow2_abs x), <- (pow2_abs q), <- (pow2_abs y). assert (0 <= (Rabs q-Rabs x)^2) by apply pow2_ge_0. assert (0 <= (Rabs q-Rabs y)^2) by apply pow2_ge_0. nra. }
    assert (U1 := Rabs_triang (x*p + p*f1 + y*q) (q*f2)). assert (U2 := Rabs_triang (x*p + p*f1) (y*q)). assert (U3 := Rabs_triang (x*p) (p*f1)). assert (s1 := pow2_ge_0 x). assert (s2 := pow2_ge_0 p). assert (s3 := pow2_ge_0 y). assert (s4 := pow2_ge_0 q).
    assert (0 <= L*(x^2+p^2+y^2+q^2)) by (apply Rmult_le_pos; lra). lra. }
  set (w := x*p + p*f1 + y*q + q*f2) in *. set (G := x^2+p^2+y^2+q^2) in *. apply Rle_trans with (Rabs (2*k u*w)); [apply Rle_abs|]. rewrite !Rabs_mult, (Rabs_right 2) by lra. replace (2*K*(1+2*L)*G) with (2*K*((1+2*L)*G)) by ring. apply Rmult_le_compat; [|apply Rabs_pos| |exact Ab]; [apply Rmult_le_pos; [lra|apply Rabs_pos]|lra]. }
assert (Gr := growth_exp N dN (2*K*(1+2*L)) 0 v Hv DN Bd). assert (N0 : N 0 = 0) by (unfold N; rewrite E1, E2, E3, E4; ring). rewrite N0, Rmult_0_l in Gr. unfold N in Gr.
assert (s1 := pow2_ge_0 (a1 v - c1 v)). assert (s2 := pow2_ge_0 (b1 v - d1 v)). assert (s3 := pow2_ge_0 (a2 v - c2 v)). assert (s4 := pow2_ge_0 (b2 v - d2 v)).
assert (Z : forall x : R, x^2 <= 0 -> x = 0) by (intros x Hx; assert (0 <= x^2) by apply pow2_ge_0; nra). repeat split; apply Rminus_diag_uniq, Z; lra.
Qed.

(* ---------- a piece of motion without hit ; f, g : distances ; f1, g1 : velocities ---------- *)
Definition newt (f f1 g g1 : R -> R) t := 0 < f t /\ 0 < g t /\ is_derive f t (f1 t) /\ is_derive f1 t (Fo (f t) (g t)) /\ is_derive g t (g1 t) /\ is_derive g1 t (Fo (g t) (f t)) /\
  f1 t^2/2 - /f t < 0 /\ g1 t^2/2 - /g t < 0 /\ f1 t^2/2 - /f t + (g1 t^2/2 - /g t) + e/(f t + g t) = -1.
Definition rg (f f1 g g1 : R -> R) t (i : nat) : R := match i with
 | 0%nat => sqrt (f t/(f t+g t)) | 1%nat => sqrt (g t/(f t+g t)) | 2%nat => sqrt (f t)*f1 t | 3%nat => sqrt (g t)*g1 t
 | 4%nat => (f t+g t)*(f1 t^2/2 - /f t) | 5%nat => (f t+g t)*(g1 t^2/2 - /g t) | 6%nat => sqrt (f t+g t) | _ => 0 end.
Lemma sq x : 0 <= x -> sqrt x^2 = x. Proof. intros H. transitivity (sqrt x*sqrt x); [ring|now apply sqrt_sqrt]. Qed.
Lemma rg_adm f f1 g g1 t : newt f f1 g g1 t -> adm (rg f f1 g g1 t).
Proof.
intros (F & G & _ & _ & _ & _ & E1 & E2 & En). assert (S : 0 < f t + g t) by lra. assert (Q1 : 0 < f t/(f t+g t)) by (now apply Rdiv_lt_0_compat). assert (Q2 : 0 < g t/(f t+g t)) by (now apply Rdiv_lt_0_compat).
split; [|split; [now apply sqrt_lt_R0|split; [|reflexivity]]].
- unfold Field.inv; cbn [rg]. rewrite (sq _ (Rlt_le _ _ Q1)), (sq _ (Rlt_le _ _ Q2)), (sq _ (Rlt_le _ _ S)). replace ((sqrt (f t)*f1 t)^2) with (sqrt (f t)^2*f1 t^2) by ring. replace ((sqrt (g t)*g1 t)^2) with (sqrt (g t)^2*g1 t^2) by ring. rewrite (sq _ (Rlt_le _ _ F)), (sq _ (Rlt_le _ _ G)).
  split; [field; lra|]. split; [field; lra|]. split; [field; lra|]. 
  replace ((f t+g t)*(f1 t^2/2-/f t) + (f t+g t)*(g1 t^2/2-/g t) + e) with ((f t+g t)*(f1 t^2/2-/f t+(g1 t^2/2-/g t)+e/(f t+g t))) by (field; lra). rewrite En. ring.
- unfold ok; cbn [rg]. split; [now apply sqrt_lt_R0|]. split; [now apply sqrt_lt_R0|]. split; nra.
Qed.
Lemma rg_val f f1 g g1 t : 0 < f t -> 0 < g t -> let z := fun u : R => rg f f1 g g1 t in rr1 z 0 = f t /\ rr2 z 0 = g t /\ pp1 z 0 = f1 t /\ pp2 z 0 = g1 t.
Proof.
intros F G. assert (S : 0 < f t + g t) by lra. assert (Q1 : 0 < f t/(f t+g t)) by (now apply Rdiv_lt_0_compat). assert (Q2 : 0 < g t/(f t+g t)) by (now apply Rdiv_lt_0_compat).
assert (A1 : sqrt (f t+g t)*sqrt (f t/(f t+g t)) = sqrt (f t)) by (rewrite <- sqrt_mult by lra; f_equal; field; lra). assert (A2 : sqrt (f t+g t)*sqrt (g t/(f t+g t)) = sqrt (g t)) by (rewrite <- sqrt_mult by lra; f_equal; field; lra).
assert (S1 := sqrt_lt_R0 _ F). assert (S2 := sqrt_lt_R0 _ G). cbv zeta. unfold rr1, rr2, pp1, pp2; cbn [rg]. rewrite A1, A2. split; [apply sq; lra|]. split; [apply sq; lra|]. split; field; lra.
Qed.

Section Follow.
Variables (f f1 g g1 : R -> R) (t0 b : R).
Hypothesis tb : t0 < b. Hypothesis Nw : forall t, t0 <= t < b -> newt f f1 g g1 t.
Hypothesis Cf : continuous f b. Hypothesis Cg : continuous g b. Hypothesis Hb : 0 <= f b /\ 0 <= g b /\ 0 < f b + g b /\ (f b = 0 \/ g b = 0).
Notation x0 := (rg f f1 g g1 t0).
Lemma x0_adm : adm x0. Proof. apply rg_adm, Nw. lra. Qed.
Definition same (z : R -> nat -> R) u := rr1 z u = f (t0 + z u 7%nat) /\ rr2 z u = g (t0 + z u 7%nat) /\ pp1 z u = f1 (t0 + z u 7%nat) /\ pp2 z u = g1 (t0 + z u 7%nat).
Section OneRun.
Variables (z : R -> nat -> R) (U : R). Hypothesis Az : run x0 z U.
Lemma okr u : 0 <= u < U -> ok (z u).
Proof. intros Hu. destruct (Req_dec u 0) as [->|N]; [apply (ok_ext x0); [intros; symmetry; now apply Az|apply x0_adm]|apply Az; lra]. Qed.
Lemma tau_inc u v : 0 <= u -> u < v -> v <= U -> z u 7%nat < z v 7%nat.
Proof.
intros Hu Huv Hv. destruct (run_reg e x0 z U x0_adm Az) as (k & kp & S & I & P). destruct (MVT_gen (fun u => z u 7%nat) u v (fun u => 2*z u 6%nat^3*(z u 0%nat*z u 1%nat)^2)) as (c & Hc & E).
- intros w Hw. rewrite Rmin_left, Rmax_right in Hw by lra. apply (dt e z (-k) (U+k) w S). lra.
- intros w Hw. rewrite Rmin_left, Rmax_right in Hw by lra. apply continuity_pt_filterlim. eapply der_cont. apply (dt e z (-k) (U+k) w S). lra.
- rewrite Rmin_left, Rmax_right in Hc by lra. cbv beta in E.
  (* the mean value may be at an end ; use an inner point *)
  destruct (MVT_gen (fun u => z u 7%nat) u ((u+v)/2) (fun u => 2*z u 6%nat^3*(z u 0%nat*z u 1%nat)^2)) as (c1 & Hc1 & E1).
  + intros w Hw. rewrite Rmin_left, Rmax_right in Hw by lra. apply (dt e z (-k) (U+k) w S). lra.
  + intros w Hw. rewrite Rmin_left, Rmax_right in Hw by lra. apply continuity_pt_filterlim. eapply der_cont. apply (dt e z (-k) (U+k) w S). lra.
  + rewrite Rmin_left, Rmax_right in Hc1 by lra. destruct (okr c1 ltac:(lra)) as (o1 & o2 & _). assert (Pc := P c1 ltac:(lra)). assert (K : 0 < 2*z c1 6%nat^3*(z c1 0%nat*z c1 1%nat)^2) by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [lra|now apply pow_lt]|apply pow_lt; now apply Rmult_lt_0_compat]).
    assert (0 <= 2*z c 6%nat^3*(z c 0%nat*z c 1%nat)^2) by (assert (Pc' := P c ltac:(lra)); apply Rmult_le_pos; [apply Rmult_le_pos; [lra|apply pow_le; lra]|apply pow2_ge_0]).
    assert (M2 : z ((u+v)/2) 7%nat <= z v 7%nat).
    { apply (incr (fun u => z u 7%nat) (fun u => 2*z u 6%nat^3*(z u 0%nat*z u 1%nat)^2) ((u+v)/2) v ltac:(lra)); [intros w Hw; apply (dt e z (-k) (U+k) w S); lra|intros w Hw; eapply der_cont; apply (dt e z (-k) (U+k) w S); lra|].
      intros w Hw. assert (Pw := P w ltac:(lra)). apply Rmult_le_pos; [apply Rmult_le_pos; [lra|apply pow_le; lra]|apply pow2_ge_0]. }
    nra.
Qed.
Lemma tau_le u v : 0 <= u -> u <= v -> v <= U -> z u 7%nat <= z v 7%nat.
Proof. intros Hu Huv Hv. destruct (Req_dec u v) as [E|N]; [rewrite E; lra|assert (T := tau_inc u v Hu ltac:(lra) Hv); lra]. Qed.
Lemma z70 : z 0 7%nat = 0. Proof. destruct Az as (_ & _ & Z & _). rewrite Z by lia. reflexivity. Qed.
(* before the end of the piece, the two descriptions agree *)
Lemma agree_to v : 0 <= v < U -> t0 + z v 7%nat < b -> same z v.
Proof.
intros Hv Tv. destruct (run_reg e x0 z U x0_adm Az) as (k & kp & S & I & P). set (tau := fun u => t0 + z u 7%nat).
assert (Ht : forall u, 0 <= u <= v -> t0 <= tau u < b). { intros u Hu. unfold tau. assert (z0 := z70). assert (T1 := tau_le 0 u ltac:(lra) ltac:(lra) ltac:(lra)). assert (T2 := tau_le u v ltac:(lra) ltac:(lra) ltac:(lra)). lra. }
assert (Dt : forall u, 0 <= u <= v -> is_derive tau u (kk (z u))). { intros u Hu. evar_last; [apply (is_derive_plus (fun _ => t0) (fun u => z u 7%nat)); [apply @is_derive_const|apply (dt e z (-k) (U+k) u S); lra]|]. unfold plus, zero; simpl. unfold kk. ring. }
assert (Cp : forall h h' : R -> R, (forall u, 0 <= u <= v -> is_derive h (tau u) (h' u)) -> forall u, 0 <= u <= v -> is_derive (fun u => h (tau u)) u (h' u*kk (z u))). { intros h h' Dh u Hu. evar_last; [apply (is_derive_comp h tau u _ _ (Dh u Hu) (Dt u Hu))|]. unfold scal; simpl; unfold mult; simpl. ring. }
assert (DA : forall u, 0 <= u <= v -> is_derive (fun u => f (tau u)) u (f1 (tau u)*kk (z u)) /\ is_derive (fun u => f1 (tau u)) u (Fo (f (tau u)) (g (tau u))*kk (z u)) /\ is_derive (fun u => g (tau u)) u (g1 (tau u)*kk (z u)) /\ is_derive (fun u => g1 (tau u)) u (Fo (g (tau u)) (f (tau u))*kk (z u))).
{ intros u Hu. assert (K := fun u Hu => Nw (tau u) (Ht u Hu)). split; [|split; [|split]].
  - apply (Cp f (fun u => f1 (tau u))); [intros w Hw; apply (K w Hw)|exact Hu]. - apply (Cp f1 (fun u => Fo (f (tau u)) (g (tau u)))); [intros w Hw; apply (K w Hw)|exact Hu].
  - apply (Cp g (fun u => g1 (tau u))); [intros w Hw; apply (K w Hw)|exact Hu]. - apply (Cp g1 (fun u => Fo (g (tau u)) (f (tau u)))); [intros w Hw; apply (K w Hw)|exact Hu]. }
assert (DC : forall u, 0 <= u <= v -> is_derive (rr1 z) u (pp1 z u*kk (z u)) /\ is_derive (pp1 z) u (Fo (rr1 z u) (rr2 z u)*kk (z u)) /\ is_derive (rr2 z) u (pp2 z u*kk (z u)) /\ is_derive (pp2 z) u (Fo (rr2 z u) (rr1 z u)*kk (z u))).
{ intros u Hu. destruct (okr u ltac:(lra)) as (o1 & o2 & _). split; [apply (drr1 e z (-k) (U+k) S I P u ltac:(lra) o1)|split; [apply (dpp1 e z (-k) (U+k) S I P u ltac:(lra) o1)|split; [apply (drr2 e z (-k) (U+k) S I P u ltac:(lra) o2)|apply (dpp2 e z (-k) (U+k) S I P u ltac:(lra) o2)]]]. }
assert (cc1 : forall u, 0 <= u <= v -> continuous (fun u => f (tau u)) u) by (intros u Hu; destruct (DA u Hu) as (d1 & d2 & d3 & d4); exact (der_cont _ _ _ d1)).
assert (cc2 : forall u, 0 <= u <= v -> continuous (fun u => g (tau u)) u) by (intros u Hu; destruct (DA u Hu) as (d1 & d2 & d3 & d4); exact (der_cont _ _ _ d3)).
assert (cc3 : forall u, 0 <= u <= v -> continuous (rr1 z) u) by (intros u Hu; destruct (DC u Hu) as (d1 & d2 & d3 & d4); exact (der_cont _ _ _ d1)).
assert (cc4 : forall u, 0 <= u <= v -> continuous (rr2 z) u) by (intros u Hu; destruct (DC u Hu) as (d1 & d2 & d3 & d4); exact (der_cont _ _ _ d3)).
assert (qq1 : forall u, 0 <= u <= v -> 0 < f (tau u)) by (intros u Hu; destruct (Nw (tau u) (Ht u Hu)) as (q1 & q2 & _); exact q1).
assert (qq2 : forall u, 0 <= u <= v -> 0 < g (tau u)) by (intros u Hu; destruct (Nw (tau u) (Ht u Hu)) as (q1 & q2 & _); exact q2).
assert (qq3 : forall u, 0 <= u <= v -> 0 < rr1 z u) by (intros u Hu; destruct (okr u ltac:(lra)) as (o1 & o2 & _); unfold rr1; apply pow_lt; apply Rmult_lt_0_compat; [apply P; lra|exact o1]).
assert (qq4 : forall u, 0 <= u <= v -> 0 < rr2 z u) by (intros u Hu; destruct (okr u ltac:(lra)) as (o1 & o2 & _); unfold rr2; apply pow_lt; apply Rmult_lt_0_compat; [apply P; lra|exact o2]).
destruct (posmin _ 0 v ltac:(lra) cc1 qq1) as (m1 & p1' & M1).
destruct (posmin _ 0 v ltac:(lra) cc2 qq2) as (m2 & p2' & M2).
destruct (posmin _ 0 v ltac:(lra) cc3 qq3) as (m3 & p3' & M3).
destruct (posmin _ 0 v ltac:(lra) cc4 qq4) as (m4 & p4' & M4).
destruct (maj1 (fun u => kk (z u)) 0 v ltac:(lra)) as (K & _ & HK).
{ intros u Hu. assert (Cz : forall i, (i < 8)%nat -> is_derive (fun u => z u i) u (pR (V e i) (z u))) by (intros i Hi; apply S; [lra|exact Hi]). unfold kk.
  apply (continuous_mult (fun u => 2*z u 6%nat^3) (fun u => (z u 0%nat*z u 1%nat)^2)); [apply (continuous_scal_r 2 (fun u => z u 6%nat^3)); exact (der_cont _ _ _ (is_derive_pow _ 3 u _ (Cz 6%nat ltac:(lia))))|].
  exact (der_cont _ _ _ (is_derive_pow _ 2 u _ (is_derive_mult _ _ u _ _ (Cz 0%nat ltac:(lia)) (Cz 1%nat ltac:(lia)) Rmult_comm))). }
set (m := Rmin (Rmin m1 m2) (Rmin m3 m4)). assert (a1 := Rmin_l (Rmin m1 m2) (Rmin m3 m4)). assert (a2 := Rmin_r (Rmin m1 m2) (Rmin m3 m4)). assert (a3 := Rmin_l m1 m2). assert (a4 := Rmin_r m1 m2). assert (a5 := Rmin_l m3 m4). assert (a6 := Rmin_r m3 m4).
assert (mp : 0 < m) by (unfold m; repeat apply Rmin_pos; lra). fold m in a1, a2.
destruct (Nw t0 ltac:(lra)) as (F0 & G0 & _). destruct (rg_val f f1 g g1 t0 F0 G0) as (V1 & V2 & V3 & V4). cbv zeta in V1, V2, V3, V4.
assert (T0 : tau 0 = t0) by (unfold tau; rewrite z70; ring). assert (Z : forall i, (i < 8)%nat -> z 0 i = x0 i) by apply Az.
destruct (gron (fun u => f (tau u)) (fun u => f1 (tau u)) (fun u => g (tau u)) (fun u => g1 (tau u)) (rr1 z) (pp1 z) (rr2 z) (pp2 z) (fun u => kk (z u)) v m K ltac:(lra) mp HK DA DC) as (R1 & R2 & R3 & R4).
- intros u Hu. specialize (M1 u Hu). specialize (M2 u Hu). specialize (M3 u Hu). specialize (M4 u Hu). cbv beta in *. lra.
- rewrite T0. unfold rr1 in *. rewrite !Z by lia. now symmetry.
- rewrite T0. unfold pp1 in *. rewrite !Z by lia. now symmetry.
- rewrite T0. unfold rr2 in *. rewrite !Z by lia. now symmetry.
- rewrite T0. unfold pp2 in *. rewrite !Z by lia. now symmetry.
- unfold same. fold (tau v). auto.
Qed.
Lemma run_cont i u : 0 <= u <= U -> (i < 8)%nat -> continuous (fun u => z u i) u.
Proof. intros Hu Hi. destruct (run_reg e x0 z U x0_adm Az) as (k & kp & S & I & P). apply (sol_cont 8 (V e) z (-k) (U+k) i u S); [lra|exact Hi]. Qed.
Lemma run_rh u : 0 <= u <= U -> 0 < z u 6%nat.
Proof. intros Hu. destruct (run_reg e x0 z U x0_adm Az) as (k & kp & S & I & P). apply P. lra. Qed.
Lemma run_inv u : 0 <= u <= U -> inv (z u).
Proof. intros Hu. destruct (run_reg e x0 z U x0_adm Az) as (k & kp & S & I & P). apply I. lra. Qed.
Lemma rr1_cont u : 0 <= u <= U -> continuous (rr1 z) u.
Proof. intros Hu. apply (continuous_comp (fun u => z u 6%nat*z u 0%nat) (fun x => x^2)); [apply (continuous_mult (fun u => z u 6%nat) (fun u => z u 0%nat)); apply run_cont; (lia || exact Hu)|]. apply (ex_derive_continuous (fun x => x^2)). auto_derive. exact I. Qed.
Lemma rr2_cont u : 0 <= u <= U -> continuous (rr2 z) u.
Proof. intros Hu. apply (continuous_comp (fun u => z u 6%nat*z u 1%nat) (fun x => x^2)); [apply (continuous_mult (fun u => z u 6%nat) (fun u => z u 1%nat)); apply run_cont; (lia || exact Hu)|]. apply (ex_derive_continuous (fun x => x^2)). auto_derive. exact I. Qed.
Lemma quo_cont (a c : R -> R) u : continuous a u -> continuous c u -> c u <> 0 -> continuous (fun u => a u/c u) u.
Proof. intros A C N. apply (continuous_mult a (fun u => /c u)); [exact A|]. apply (continuous_comp c Rinv); [exact C|]. apply (ex_derive_continuous Rinv). apply ex_derive_Reals_1, derivable_pt_inv; [exact N|apply derivable_pt_id]. Qed.
Lemma pp1_cont u : 0 <= u <= U -> z u 0%nat <> 0 -> continuous (pp1 z) u.
Proof. intros Hu N. assert (P := run_rh u Hu). apply (quo_cont (fun u => z u 2%nat) (fun u => z u 6%nat*z u 0%nat)); [apply run_cont; [exact Hu|lia]|apply (continuous_mult (fun u => z u 6%nat) (fun u => z u 0%nat)); apply run_cont; (lia || exact Hu)|]. apply Rmult_integral_contrapositive_currified; [lra|exact N]. Qed.
Lemma pp2_cont u : 0 <= u <= U -> z u 1%nat <> 0 -> continuous (pp2 z) u.
Proof. intros Hu N. assert (P := run_rh u Hu). apply (quo_cont (fun u => z u 3%nat) (fun u => z u 6%nat*z u 1%nat)); [apply run_cont; [exact Hu|lia]|apply (continuous_mult (fun u => z u 6%nat) (fun u => z u 1%nat)); apply run_cont; (lia || exact Hu)|]. apply Rmult_integral_contrapositive_currified; [lra|exact N]. Qed.
Lemma tau_cont u : 0 <= u <= U -> continuous (fun u => t0 + z u 7%nat) u.
Proof. intros Hu. apply (continuous_plus (fun _ => t0) (fun u => z u 7%nat)); [apply continuous_const|apply run_cont; [exact Hu|lia]]. Qed.
(* while both are off the nucleus, the clock has not reached b *)
Lemma before_b v : 0 <= v <= U -> (forall u, 0 < u <= v -> ok (z u)) -> t0 + z v 7%nat < b.
Proof.
intros Hv O. destruct (Rlt_le_dec (t0 + z v 7%nat) b) as [L|L]; [exact L|exfalso]. assert (z0 := z70). assert (v0 : 0 < v) by (destruct (Req_dec v 0) as [E|N]; [rewrite E in L; lra|lra]).
assert (X : exists w, 0 < w <= v /\ t0 + z w 7%nat = b).
{ destruct L as [L|L]; [|exists v; split; [lra|now symmetry]]. destruct (IVT_interv (fun u => t0 + z u 7%nat - b) 0 v) as (w & Hw & Ew); [intros u Hu; apply continuity_pt_filterlim; apply (continuous_minus (fun u => t0 + z u 7%nat) (fun _ => b)); [apply tau_cont; lra|apply continuous_const]|exact v0|cbv beta; lra|cbv beta; lra|]. cbv beta in Ew. exists w. split; [|lra].
  destruct (Req_dec w 0) as [->|]; lra. }
destruct X as (w & Hw & Ew). assert (Sm : forall u, 0 < u < w -> same z u) by (intros u Hu; apply agree_to; [lra|]; rewrite <- Ew; apply Rplus_lt_compat_l; apply tau_inc; lra).
assert (A1 : rr1 z w = f b). { rewrite <- Ew. apply (lim_eq (rr1 z) (fun u => f (t0 + z u 7%nat)) 0 w); [lra|apply rr1_cont; lra| |intros u Hu; apply (Sm u Hu)]. apply (continuous_comp (fun u => t0 + z u 7%nat) f); [apply tau_cont; lra|rewrite Ew; exact Cf]. }
assert (A2 : rr2 z w = g b). { rewrite <- Ew. apply (lim_eq (rr2 z) (fun u => g (t0 + z u 7%nat)) 0 w); [lra|apply rr2_cont; lra| |intros u Hu; apply (Sm u Hu)]. apply (continuous_comp (fun u => t0 + z u 7%nat) g); [apply tau_cont; lra|rewrite Ew; exact Cg]. }
destruct (O w ltac:(lra)) as (o1 & o2 & _). assert (P := run_rh w ltac:(lra)). assert (B1 : 0 < rr1 z w) by (unfold rr1; apply pow_lt; now apply Rmult_lt_0_compat). assert (B2 : 0 < rr2 z w) by (unfold rr2; apply pow_lt; now apply Rmult_lt_0_compat). destruct Hb as (_ & _ & _ & [h|h]); lra.
Qed.

End OneRun.
Lemma run_ext z U : run x0 z U -> ok (z U) -> exists U', U < U' /\ run x0 z U'.
Proof.
intros Az O. destruct Az as (U0 & (k & kp & S) & Z & P). destruct (ok_open e z (-k) (U+k) U S ltac:(lra) O) as (d & dp & Hd). set (h := Rmin (d/2) (k/2)). assert (h1 := Rmin_l (d/2) (k/2)). assert (h2 := Rmin_r (d/2) (k/2)). assert (hp : 0 < h) by (apply Rmin_pos; lra). fold h in h1, h2.
exists (U+h). split; [lra|]. split; [lra|]. split; [exists (k/2); split; [lra|apply (sol_inc 8 (V e) z (-k) (U+k)); [lra|lra|exact S]]|]. split; [exact Z|]. intros u Hu. destruct (Rlt_le_dec u U) as [L|L]; [apply P; lra|]. apply Hd. rewrite Rabs_right; lra.
Qed.
Lemma fg_cont t : t0 <= t <= b -> continuous f t /\ continuous g t.
Proof. intros Ht. destruct (Req_dec t b) as [->|N]; [now split|]. destruct (Nw t ltac:(lra)) as (_ & _ & D1 & _ & D2 & _). split; [exact (der_cont _ _ _ D1)|exact (der_cont _ _ _ D2)]. Qed.
Lemma rr_sum (z : R -> nat -> R) u : inv (z u) -> rr1 z u + rr2 z u = z u 6%nat^2.
Proof. intros (I1 & _). unfold rr1, rr2. transitivity (z u 6%nat^2*(z u 0%nat^2+z u 1%nat^2)); [ring|rewrite I1; ring]. Qed.
Theorem reach_b : (0 < f b -> continuous f1 b) -> (0 < g b -> continuous g1 b) -> exists z U, run x0 z U /\ ~ ok (z U) /\ t0 + z U 7%nat = b /\ (forall u, 0 <= u < U -> same z u) /\ rr1 z U = f b /\ rr2 z U = g b /\ (0 < f b -> pp1 z U = f1 b) /\ (0 < g b -> pp2 z U = g1 b).
Proof.
intros Cf1 Cg1. destruct (posmin (fun t => f t + g t) t0 b ltac:(lra)) as (m & mp & Hm).
{ intros t Ht. destruct (fg_cont t Ht) as [A B]. exact (continuous_plus f g t A B). }
{ intros t Ht. destruct (Req_dec t b) as [->|N]; [apply Hb|]. destruct (Nw t ltac:(lra)) as (A & B & _). lra. }
destruct (run_ends e He x0 (sqrt m) x0_adm (sqrt_lt_R0 _ mp)) as (z & U & Az & NO).
{ intros z U Az O. destruct (run_ext z U Az O) as (U' & L & Az'). assert (Up : 0 < U) by apply Az. assert (Pz := run_rh z U Az U ltac:(lra)). assert (T : t0 + z U 7%nat < b) by (apply (before_b z U' Az' U ltac:(lra)); intros u Hu; apply (okr z U' Az'); lra).
  destruct (agree_to z U' Az' U ltac:(lra) T) as (R1 & R2 & _). assert (T0 := tau_le z U Az 0 U ltac:(lra) ltac:(lra) ltac:(lra)). rewrite (z70 z U Az) in T0. assert (Q := Hm (t0 + z U 7%nat) ltac:(lra)). cbv beta in Q. rewrite <- R1, <- R2, (rr_sum z U (run_inv z U Az U ltac:(lra))) in Q.
  rewrite <- (sqrt_pow2 (z U 6%nat)) by lra. now apply sqrt_le_1_alt. }
assert (Up : 0 < U) by apply Az. assert (Lt : forall u, 0 <= u < U -> t0 + z u 7%nat < b) by (intros u Hu; apply (before_b z U Az u ltac:(lra)); intros v Hv; apply (okr z U Az); lra).
assert (Sm : forall u, 0 <= u < U -> same z u) by (intros u Hu; apply (agree_to z U Az u Hu); now apply Lt).
assert (Le : t0 + z U 7%nat <= b). { assert (Q := cont_ge (fun u => b - (t0 + z u 7%nat)) 0 U Up (continuous_minus (fun _ => b) (fun u => t0 + z u 7%nat) U (continuous_const b U) (tau_cont z U Az U ltac:(lra))) (fun u Hu => ltac:(assert (Y := Lt u ltac:(lra)); cbv beta; lra))). cbv beta in Q. lra. }
assert (Z0 := z70 z U Az). assert (T0 := tau_inc z U Az 0 U ltac:(lra) Up ltac:(lra)). rewrite Z0 in T0. destruct (fg_cont (t0 + z U 7%nat) ltac:(lra)) as [Kf Kg]. assert (Pz := run_rh z U Az U ltac:(lra)).
assert (A1 : rr1 z U = f (t0 + z U 7%nat)). { apply (lim_eq (rr1 z) (fun u => f (t0 + z u 7%nat)) 0 U Up); [apply (rr1_cont z U Az); lra|apply (continuous_comp (fun u => t0 + z u 7%nat) f); [apply (tau_cont z U Az); lra|exact Kf]|intros u Hu; apply (Sm u); lra]. }
assert (A2 : rr2 z U = g (t0 + z U 7%nat)). { apply (lim_eq (rr2 z) (fun u => g (t0 + z u 7%nat)) 0 U Up); [apply (rr2_cont z U Az); lra|apply (continuous_comp (fun u => t0 + z u 7%nat) g); [apply (tau_cont z U Az); lra|exact Kg]|intros u Hu; apply (Sm u); lra]. }
assert (N1 : 0 < f (t0 + z U 7%nat) -> 0 < z U 0%nat). { intros H. rewrite <- A1 in H. destruct (run_end e x0 z U Az) as (X1 & _). destruct X1 as [X1|X1]; [exact X1|]. unfold rr1 in H. rewrite <- X1 in H. replace ((z U 6%nat*0)^2) with 0 in H by ring. lra. }
assert (N2 : 0 < g (t0 + z U 7%nat) -> 0 < z U 1%nat). { intros H. rewrite <- A2 in H. destruct (run_end e x0 z U Az) as (_ & X2 & _). destruct X2 as [X2|X2]; [exact X2|]. unfold rr2 in H. rewrite <- X2 in H. replace ((z U 6%nat*0)^2) with 0 in H by ring. lra. }
assert (B1 : 0 < f (t0 + z U 7%nat) -> continuous f1 (t0 + z U 7%nat) -> pp1 z U = f1 (t0 + z U 7%nat)). { intros H C. specialize (N1 H). apply (lim_eq (pp1 z) (fun u => f1 (t0 + z u 7%nat)) 0 U Up); [apply (pp1_cont z U Az); lra|apply (continuous_comp (fun u => t0 + z u 7%nat) f1); [apply (tau_cont z U Az); lra|exact C]|intros u Hu; apply (Sm u); lra]. }
assert (B2 : 0 < g (t0 + z U 7%nat) -> continuous g1 (t0 + z U 7%nat) -> pp2 z U = g1 (t0 + z U 7%nat)). { intros H C. specialize (N2 H). apply (lim_eq (pp2 z) (fun u => g1 (t0 + z u 7%nat)) 0 U Up); [apply (pp2_cont z U Az); lra|apply (continuous_comp (fun u => t0 + z u 7%nat) g1); [apply (tau_cont z U Az); lra|exact C]|intros u Hu; apply (Sm u); lra]. }
assert (Eb : t0 + z U 7%nat = b).
{ destruct Le as [L|L]; [exfalso|exact L]. apply NO. destruct (Nw (t0 + z U 7%nat) ltac:(lra)) as (F & G & D1 & D2 & D3 & D4 & E1 & E2 & _). specialize (B1 F (der_cont _ _ _ D2)). specialize (B2 G (der_cont _ _ _ D4)). specialize (N1 F). specialize (N2 G). rewrite <- A1, <- B1 in E1. rewrite <- A2, <- B2 in E2. 
  destruct (run_inv z U Az U ltac:(lra)) as (I1 & I2 & I3 & _). split; [exact N1|]. split; [exact N2|].
  assert (q1 : z U 4%nat = z U 6%nat^2*(pp1 z U^2/2 - /rr1 z U)) by (unfold pp1, rr1; field_simplify_eq; [|split; lra]; rewrite I2; ring).
  assert (q2 : z U 5%nat = z U 6%nat^2*(pp2 z U^2/2 - /rr2 z U)) by (unfold pp2, rr2; field_simplify_eq; [|split; lra]; rewrite I3; ring).
  assert (0 < z U 6%nat^2) by (now apply pow_lt). rewrite q1, q2. split; nra. }
rewrite Eb in *. exists z, U. repeat (split; [assumption|]). split; [intros H; apply B1; auto|intros H; apply B2; auto].
Qed.
End Follow.
End Phys.
