(* The computations of the note "Every free homotopy class, for all masses, in the planar three-body problem" (Coq 8.18, Coquelicot).
   chain : the words of Section 6 ; beta_bound : Lemma 2 ; jensen, potential, P_below, P_end, tail : the inequalities of Lemma 6 with 9/4 in place of kappa ;
   level, other_pairs : Lemma 7 ; half_turn, crossing : the period of g in Fact 1, the equation for phi in Proposition 5.  The dynamical part of the proof (Facts 1 and 2) is quoted from the literature and is not checked here. *)
Require Import Reals Ranalysis5 List Arith Lia Lra Psatz.
From Coquelicot Require Import Coquelicot.
Import ListNotations.
Open Scope R_scope.

(* ---------- 1. Words. The letters are involutions; act x r = the reduced word of x.r ---------- *)
Inductive letter := one | two | three.
Definition eqb x y := match x, y with one, one | two, two | three, three => true | _, _ => false end.
Lemma eqb_eq x y : eqb x y = true <-> x = y. Proof. destruct x, y; simpl; split; congruence. Qed.
Definition word := list letter.
Definition act (x : letter) (r : word) : word := match r with [] => [x] | y :: r' => if eqb x y then r' else x :: r end.
Definition red (w : word) : word := fold_right act [] w.
Fixpoint reduced (w : word) : Prop := match w with [] => True | x :: r => match r with [] => True | y :: _ => x <> y end /\ reduced r end.
Lemma act_reduced x r : reduced r -> reduced (act x r).
Proof.
  destruct r as [|y r]; simpl; [tauto|]. intros [H1 H2]. destruct (eqb x y) eqn:E; [exact H2|]. simpl. repeat split; auto.
  intro H; subst; assert (eqb y y = true) by (apply eqb_eq; reflexivity); congruence.
Qed.
Lemma act_act x r : reduced r -> act x (act x r) = r.
Proof.
  destruct r as [|y r]; simpl.
  - intros _; destruct x; reflexivity.
  - intros [H1 H2]. destruct (eqb x y) eqn:E.
    + apply eqb_eq in E; subst. destruct r as [|z r]; simpl; [reflexivity|]. destruct (eqb y z) eqn:F; [apply eqb_eq in F; contradiction|reflexivity].
    + simpl. assert (eqb x x = true) by (apply eqb_eq; reflexivity). now rewrite H.
Qed.
Lemma fold_reduced w r : reduced r -> reduced (fold_right act r w).
Proof. induction w; simpl; auto. intro; apply act_reduced; auto. Qed.
Lemma red_app u v : red (u ++ v) = fold_right act (red v) u. Proof. apply fold_right_app. Qed.
Lemma cancel u r : reduced r -> fold_right act (fold_right act r (rev u)) u = r.
Proof.
  revert r; induction u; intros r H; simpl; auto. rewrite fold_right_app; simpl.
  rewrite IHu by (apply act_reduced; auto). now apply act_act.
Qed.
Lemma cancel' u r : reduced r -> fold_right act (fold_right act r u) (rev u) = r.
Proof. intro H. rewrite <- (rev_involutive u) at 1. now apply cancel. Qed.
Lemma twos n r : reduced r -> Nat.even n = true -> fold_right act r (repeat two n) = r.
Proof.
  intros H E. apply Nat.even_spec in E. destruct E as [k ->]. induction k; [reflexivity|].
  replace (2 * S k)%nat with (S (S (2 * k))) by lia. cbn [repeat fold_right]. rewrite IHk. now apply act_act.
Qed.
(* One block: u 2^n x 2^n u^-1, n even.  A chain of blocks reads, after reduction, like the word x1 x2 ... xk conjugated by u. *)
Definition block (u : word) (n : nat) (x : letter) : word := u ++ repeat two n ++ [x] ++ repeat two n ++ rev u.
Theorem chain u n xs : Nat.even n = true -> red (concat (map (block u n) xs)) = red (u ++ xs ++ rev u).
Proof.
  intro E.
  assert (A : forall xs, reduced (red (concat (map (block u n) xs)))) by (intro; apply fold_reduced; simpl; auto).
  assert (B : forall xs, fold_right act (red (concat (map (block u n) xs))) (rev u) = fold_right act (red (rev u)) xs).
  { clear xs; induction xs as [|x xs IH]; [reflexivity|]. cbn [map concat]. rewrite red_app.
    change (block u n x) with (u ++ repeat two n ++ [x] ++ repeat two n ++ rev u). rewrite !fold_right_app. cbn [fold_right].
    assert (R1 : reduced (fold_right act (red (concat (map (block u n) xs))) (rev u))) by (apply fold_reduced, A).
    rewrite (twos n (fold_right act (red (concat (map (block u n) xs))) (rev u)) R1 E). rewrite IH in *.
    rewrite (twos n (act x (fold_right act (red (rev u)) xs)) (act_reduced x _ R1) E). apply cancel'. now apply act_reduced. }
  rewrite red_app, red_app, <- B. symmetry. now apply cancel.
Qed.

(* ---------- 2. The body in the middle is not the heaviest: beta >= 7/18 ---------- *)
Definition A (r : R) := / r + / r ^ 2 + / r ^ 3.
Lemma A_decr r s : 0 < r -> r < s -> A s < A r.
Proof.
  intros. unfold A. assert (/ s < / r) by (apply Rinv_lt_contravar; nra). assert (0 < / s) by (apply Rinv_0_lt_compat; lra).
  replace (/ r ^ 2) with ((/ r) ^ 2) by (field; lra). replace (/ r ^ 3) with ((/ r) ^ 3) by (field; lra). replace (/ s ^ 2) with ((/ s) ^ 2) by (field; lra). replace (/ s ^ 3) with ((/ s) ^ 3) by (field; lra).
  set (a := / r) in *. set (b := / s) in *.
  assert (b * b < a * a) by nra. assert (b * (b * b) < a * (a * a)) by nra. simpl. nra.
Qed.
(* Euler's equation for the bodies m1, m2, m3 in this order, at distances r and s, r + s = 1 *)
Definition euler m1 m2 m3 r s := m1 * A r + m2 * / r ^ 3 = m3 * A s + m2 * / s ^ 3.
Definition lam m1 m2 m3 r s := (m1 + m2) * / r ^ 3 + m3 * / r - m3 * / (r * s ^ 2).
Definition beta m1 m2 m3 r s := (m1 * r * A r + m3 * s * A s) / lam m1 m2 m3 r s.
Lemma half m1 m2 m3 r s : 0 < m1 -> 0 < m2 -> 0 < m3 -> m3 <= m1 -> 0 < r -> 0 < s -> r + s = 1 -> euler m1 m2 m3 r s -> / 2 <= r.
Proof.
  intros. destruct (Rle_or_lt (/ 2) r); auto. exfalso. assert (r < s) by lra. assert (HA := A_decr r s H3 H8).
  assert (/ s ^ 3 < / r ^ 3). { apply Rinv_lt_contravar. - apply Rmult_lt_0_compat; apply pow_lt; lra. - assert (r * r < s * s) by nra. simpl. nra. }
  assert (0 < A s). { unfold A. assert (0 < / s) by (apply Rinv_0_lt_compat; lra). assert (0 < / s ^ 2) by (apply Rinv_0_lt_compat, pow_lt; lra). assert (0 < / s ^ 3) by (apply Rinv_0_lt_compat, pow_lt; lra). lra. }
  unfold euler in H6. set (x := / s ^ 3) in *. set (y := / r ^ 3) in *. set (p := A r) in *. set (q := A s) in *.
  assert (m2 * x < m2 * y) by (apply Rmult_lt_compat_l; lra). assert (m3 * q <= m1 * q) by (apply Rmult_le_compat_r; lra). assert (m1 * q < m1 * p) by (apply Rmult_lt_compat_l; lra). lra.
Qed.
Theorem beta_bound m1 m2 m3 r s : 0 < m1 -> 0 < m2 -> 0 < m3 -> m2 <= m1 -> m3 <= m1 -> 0 < r -> 0 < s -> r + s = 1 -> euler m1 m2 m3 r s ->
  0 < lam m1 m2 m3 r s -> 7 / 18 <= beta m1 m2 m3 r s.
Proof.
  intros. assert (Hr : / 2 <= r) by (apply (half m1 m2 m3 r s); auto). unfold beta.
  apply Rmult_le_reg_r with (lam m1 m2 m3 r s); auto. unfold Rdiv at 2. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
  assert (0 < / s) by (apply Rinv_0_lt_compat; lra). assert (0 < / s ^ 2) by (apply Rinv_0_lt_compat, pow_lt; lra). assert (0 < / s ^ 3) by (apply Rinv_0_lt_compat, pow_lt; lra).
  assert (0 <= m3 * s * A s) by (unfold A; apply Rmult_le_pos; [apply Rmult_le_pos; lra|lra]).
  assert (0 <= m3 * / (r * s ^ 2)) by (apply Rmult_le_pos; [lra|]; left; apply Rinv_0_lt_compat, Rmult_lt_0_compat; [lra|apply pow_lt; lra]).
  assert (0 < / r ^ 3) by (apply Rinv_0_lt_compat, pow_lt; lra).
  assert (K : 7 / 18 * (2 * m1 * / r ^ 3 + m1 * / r) <= m1 * r * A r).
  { unfold A. replace (m1 * r * (/ r + / r ^ 2 + / r ^ 3)) with (m1 * / r ^ 3 * (r ^ 3 + r ^ 2 + r)) by (field; lra).
    replace (7 / 18 * (2 * m1 * / r ^ 3 + m1 * / r)) with (m1 * / r ^ 3 * (7 / 18 * (2 + r ^ 2))) by (field; lra).
    apply Rmult_le_compat_l; [apply Rmult_le_pos; lra|]. nra. }
  assert (lam m1 m2 m3 r s <= 2 * m1 * / r ^ 3 + m1 * / r).
  { unfold lam. assert (0 < / r) by (apply Rinv_0_lt_compat; lra). assert (m2 * / r ^ 3 <= m1 * / r ^ 3) by (apply Rmult_le_compat_r; lra). assert (m3 * / r <= m1 * / r) by (apply Rmult_le_compat_r; lra). lra. }
  lra.
Qed.

(* ---------- 3. The barrier ---------- *)
(* the potential along the way: a = sqrt(1-alpha), b = sqrt(1-alpha X^2) *)
Lemma potential a b : 0 < a -> 0 < b -> (3 * a ^ 2 - b ^ 2) / 2 <= a ^ 3 / b.
Proof.
  intros. apply Rmult_le_reg_r with (2 * b); [lra|]. replace (a ^ 3 / b * (2 * b)) with (2 * a ^ 3) by (field; lra).
  replace ((3 * a ^ 2 - b ^ 2) / 2 * (2 * b)) with (3 * a ^ 2 * b - b ^ 3) by field. assert (0 <= (a - b) ^ 2 * (2 * a + b)) by (apply Rmult_le_pos; [apply pow2_ge_0|lra]). nra.
Qed.
(* an explicit function below the solution of  - zeta' = sqrt (1/xi - zeta),  in the variable t = sqrt xi *)
Definition P t := 9 / 4 - 487 / 250 * t - 173 / 1000 * t ^ 2 + 977 / 1000 * t ^ 3 - 89 / 200 * t ^ 4.
Definition P' t := - (487 / 250) - 173 / 500 * t + 2931 / 1000 * t ^ 2 - 89 / 50 * t ^ 3.

Lemma P_deriv t : is_derive P t (P' t). Proof. unfold P, P'. auto_derive; auto. field. Qed.
Lemma P_0 : P 0 = 9 / 4. Proof. unfold P. field. Qed.
Lemma piece0 t : (0 / 1) <= t <= (13 / 30) -> 0 <= 4 * (1 - t ^ 2 * P t) - P' t ^ 2.
Proof.
  intro H. set (u := (t - (0 / 1)) * (30 / 13)). set (w := 1 - u). assert (0 <= u) by (unfold u; lra). assert (0 <= w) by (unfold w, u; lra).
  replace (4 * (1 - t ^ 2 * P t) - P' t ^ 2) with ((12831 / 62500) * (u ^ 0 * w ^ 6) + (1214317 / 1875000) * (u ^ 1 * w ^ 5) + (26573677 / 45000000) * (u ^ 2 * w ^ 4) + (1528544771 / 6750000000) * (u ^ 3 * w ^ 3) + (57015077093 / 270000000000) * (u ^ 4 * w ^ 2) + (241058982671 / 1215000000000) * (u ^ 5 * w ^ 1) + (136826911013 / 2430000000000) * (u ^ 6 * w ^ 0)) by (unfold w, u, P, P'; field).
  assert (0 <= u ^ 0 * w ^ 6) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 1 * w ^ 5) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 2 * w ^ 4) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 3 * w ^ 3) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 4 * w ^ 2) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 5 * w ^ 1) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 6 * w ^ 0) by (apply Rmult_le_pos; apply pow_le; auto). lra.
Qed.
Lemma piece1 t : (13 / 30) <= t <= (13 / 15) -> 0 <= 4 * (1 - t ^ 2 * P t) - P' t ^ 2.
Proof.
  intro H. set (u := (t - (13 / 30)) * (30 / 13)). set (w := 1 - u). assert (0 <= u) by (unfold u; lra). assert (0 <= w) by (unfold w, u; lra).
  replace (4 * (1 - t ^ 2 * P t) - P' t ^ 2) with ((136826911013 / 2430000000000) * (u ^ 0 * w ^ 6) + (579902483407 / 1215000000000) * (u ^ 1 * w ^ 5) + (3901570701197 / 2430000000000) * (u ^ 2 * w ^ 4) + (192574893173 / 75937500000) * (u ^ 3 * w ^ 3) + (589699990061 / 303750000000) * (u ^ 4 * w ^ 2) + (2105647349 / 3037500000) * (u ^ 5 * w ^ 1) + (190319519 / 2025000000) * (u ^ 6 * w ^ 0)) by (unfold w, u, P, P'; field).
  assert (0 <= u ^ 0 * w ^ 6) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 1 * w ^ 5) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 2 * w ^ 4) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 3 * w ^ 3) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 4 * w ^ 2) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 5 * w ^ 1) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 6 * w ^ 0) by (apply Rmult_le_pos; apply pow_le; auto). lra.
Qed.
Lemma piece2 t : (13 / 15) <= t <= (13 / 10) -> 0 <= 4 * (1 - t ^ 2 * P t) - P' t ^ 2.
Proof.
  intro H. set (u := (t - (13 / 15)) * (30 / 13)). set (w := 1 - u). assert (0 <= u) by (unfold u; lra). assert (0 <= w) by (unfold w, u; lra).
  replace (4 * (1 - t ^ 2 * P t) - P' t ^ 2) with ((190319519 / 2025000000) * (u ^ 0 * w ^ 6) + (1320103993 / 3037500000) * (u ^ 1 * w ^ 5) + (65642770687 / 101250000000) * (u ^ 2 * w ^ 4) + (95040543 / 312500000) * (u ^ 3 * w ^ 3) + (2471363453 / 30000000000) * (u ^ 4 * w ^ 2) + (3389525659 / 15000000000) * (u ^ 5 * w ^ 1) + (1308200751 / 10000000000) * (u ^ 6 * w ^ 0)) by (unfold w, u, P, P'; field).
  assert (0 <= u ^ 0 * w ^ 6) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 1 * w ^ 5) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 2 * w ^ 4) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 3 * w ^ 3) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 4 * w ^ 2) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 5 * w ^ 1) by (apply Rmult_le_pos; apply pow_le; auto). assert (0 <= u ^ 6 * w ^ 0) by (apply Rmult_le_pos; apply pow_le; auto). lra.
Qed.
Theorem P_below t : 0 <= t <= 13 / 10 -> P' t ^ 2 <= 4 * (1 - t ^ 2 * P t).
Proof.
  intro H. apply Rminus_le. assert (0 <= 4 * (1 - t ^ 2 * P t) - P' t ^ 2); [|lra].
  destruct (Rle_or_lt t (13 / 30)); [apply piece0; lra|]. destruct (Rle_or_lt t (13 / 15)); [apply piece1; lra|apply piece2; lra].
Qed.
Theorem P_end : P (13 / 10) <= / (13 / 10) ^ 2 - / (13 / 10) ^ 8. Proof. unfold P. lra. Qed.
(* the function 1/xi - 1/xi^4 is also below :  - (1/xi - 1/xi^4)' <= 1/xi^2 *)
Lemma tail x : 0 < x -> / x ^ 2 - 4 * / x ^ 5 <= / x ^ 2. Proof. intro. assert (0 < / x ^ 5) by (apply Rinv_0_lt_compat, pow_lt; auto). lra. Qed.

(* Jensen's inequality for 1/sqrt, with weights p + q = 1 : m = p X + q Y, x = b^2, m = a^2 *)
Lemma tangent a b : 0 < a -> 0 < b -> (3 * a ^ 2 - b ^ 2) / (2 * a ^ 3) <= / b.
Proof.
  intros. apply Rmult_le_reg_r with (2 * a ^ 3 * b). { repeat apply Rmult_lt_0_compat; try lra; apply pow_lt; auto. }
  replace ((3 * a ^ 2 - b ^ 2) / (2 * a ^ 3) * (2 * a ^ 3 * b)) with (3 * a ^ 2 * b - b ^ 3) by (field; lra). replace (/ b * (2 * a ^ 3 * b)) with (2 * a ^ 3) by (field; lra).
  assert (0 <= (a - b) ^ 2 * (2 * a + b)) by (apply Rmult_le_pos; [apply pow2_ge_0|lra]). nra.
Qed.
Theorem jensen p q X Y : 0 <= p -> 0 <= q -> p + q = 1 -> 0 < X -> 0 < Y -> / sqrt (p * X + q * Y) <= p / sqrt X + q / sqrt Y.
Proof.
  intros. set (m := p * X + q * Y). assert (Hm : 0 < m) by (unfold m; destruct (Rle_or_lt p (1/2)); nra).
  assert (Sm := sqrt_lt_R0 _ Hm). assert (SX := sqrt_lt_R0 _ H2). assert (SY := sqrt_lt_R0 _ H3).
  assert (T1 := tangent _ _ Sm SX). assert (T2 := tangent _ _ Sm SY).
  assert (E1 : sqrt m ^ 2 = m) by (simpl; rewrite Rmult_1_r; apply sqrt_sqrt; lra). assert (E2 : sqrt X ^ 2 = X) by (simpl; rewrite Rmult_1_r; apply sqrt_sqrt; lra). assert (E3 : sqrt Y ^ 2 = Y) by (simpl; rewrite Rmult_1_r; apply sqrt_sqrt; lra).
  rewrite E1, E2 in T1. rewrite E1, E3 in T2. unfold Rdiv in *.
  apply Rmult_le_compat_l with (r := p) in T1; auto. apply Rmult_le_compat_l with (r := q) in T2; auto.
  assert (E : / sqrt m = p * ((3 * m - X) * / (2 * sqrt m ^ 3)) + q * ((3 * m - Y) * / (2 * sqrt m ^ 3))).
  { replace (p * ((3 * m - X) * / (2 * sqrt m ^ 3)) + q * ((3 * m - Y) * / (2 * sqrt m ^ 3))) with ((3 * m * (p + q) - (p * X + q * Y)) * / (2 * sqrt m ^ 3)) by ring.
    rewrite H1. fold m. replace (3 * m * 1 - m) with (2 * sqrt m ^ 2) by (rewrite E1; ring). field. lra. }
  lra.
Qed.

Lemma dle a b c : 0 < c -> a <= b * c -> a / c <= b.
Proof. intros. apply Rmult_le_reg_r with c; auto. unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. auto. Qed.
(* the level of Euler's point, compared with the barrier; e = ((m2+m3)/M)^(1/3), v = m2 m3/(m2+m3)^2 *)
Definition Q e v := e ^ 2 * v / (1 - e ^ 3).
Definition c1 e v := 49 / 100 * (1 - e ^ 3) / (1 - 49 / 100 * (e ^ 2 * v)).
Definition d1 e v := (49 / 100 - e) / (2 * (1 + Q e v * e)).
Definition H1 e v := 9 / 4 - e / 2 - 10 / 7 - c1 e v - d1 e v - Q e v * (10 / 7 + c1 e v) * d1 e v.
Theorem H1_pos e v : 0 <= e <= 874 / 1000 -> 0 <= v <= 1 / 4 -> 1 / 100 <= H1 e v.
Proof.
  intros He Hv. assert (E2 : 0 <= e ^ 2 <= 764 / 1000) by (simpl; nra). assert (E3 : 0 <= e ^ 3 <= 668 / 1000) by (simpl; nra).
  assert (K : 0 <= e ^ 2 * v <= e ^ 2 / 4) by nra. assert (HQ0 : 0 <= Q e v). { unfold Q. apply Rmult_le_pos; [lra|]. left; apply Rinv_0_lt_compat; lra. }
  assert (HQe : 0 <= Q e v * e) by (apply Rmult_le_pos; lra).
  assert (Hc0 : 0 <= c1 e v). { unfold c1. apply Rmult_le_pos; [nra|]. left; apply Rinv_0_lt_compat; nra. }
  unfold H1. destruct (Rle_or_lt (49 / 100) e) as [B|B].
  - assert (Hd : d1 e v <= 0). { unfold d1. apply Rmult_le_0_r; [lra|]. left; apply Rinv_0_lt_compat; lra. }
    assert (Hc : c1 e v <= 5410 / 10000 * (1 - e ^ 3)).
    { unfold c1. apply dle; nra. }
    assert (0 <= - (Q e v * (10 / 7 + c1 e v) * d1 e v)). { assert (0 <= Q e v * (10 / 7 + c1 e v)) by (apply Rmult_le_pos; lra). nra. }
    assert (1 / 100 <= 9 / 4 - e / 2 - 10 / 7 - 5410 / 10000 * (1 - e ^ 3)); [|lra]. simpl. nra.
  - assert (E2' : e ^ 2 <= 2401 / 10000) by (simpl; nra). assert (E3' : e ^ 3 <= 11765 / 100000) by (simpl; nra).
    assert (Hd0 : 0 <= d1 e v). { unfold d1. apply Rmult_le_pos; [lra|]. left; apply Rinv_0_lt_compat; lra. }
    assert (Hd : d1 e v <= (49 / 100 - e) / 2).
    { unfold d1. apply dle; [lra|]. assert (0 <= (49 / 100 - e) * (Q e v * e)) by (apply Rmult_le_pos; lra). lra. }
    assert (Hc : c1 e v <= 49 / 100 + 13 / 100 * (e ^ 2 / 2)).
    { unfold c1. apply dle; nra. }
    assert (HQ : Q e v <= 2834 / 10000 * e ^ 2).
    { unfold Q. apply dle; [lra|]. nra. }
    assert (R1 : Q e v * (10 / 7 + c1 e v) * d1 e v <= 2834 / 10000 * e ^ 2 * (195 / 100) * ((49 / 100 - e) / 2)).
    { apply Rmult_le_compat; auto; [apply Rmult_le_pos; lra|]. apply Rmult_le_compat; auto; lra. }
    assert (1 / 100 <= 9 / 4 - e / 2 - 10 / 7 - (49 / 100 + 13 / 100 * (e ^ 2 / 2)) - (49 / 100 - e) / 2 - 2834 / 10000 * e ^ 2 * (195 / 100) * ((49 / 100 - e) / 2)); [|lra]. simpl. nra.
Qed.

(* the reduced form of the comparison *)
Lemma reduced_level e v : 0 < e <= 874 / 1000 -> 0 < v <= 1 / 4 ->
  (1 + Q e v * (10 / 7 + c1 e v)) * (1 + Q e v * d1 e v) < 1 + Q e v * e + Q e v * e * (9 / (4 * e) - 3 / 2).
Proof.
  intros He Hv. assert (H := H1_pos e v ltac:(lra) ltac:(lra)). assert (E3 : 0 < e ^ 3 <= 668 / 1000) by (simpl; split; [repeat apply Rmult_lt_0_compat; lra|nra]).
  assert (HQ : 0 < Q e v). { unfold Q. apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [apply pow_lt|]; lra|apply Rinv_0_lt_compat; lra]. }
  assert (E : 1 + Q e v * e + Q e v * e * (9 / (4 * e) - 3 / 2) - (1 + Q e v * (10 / 7 + c1 e v)) * (1 + Q e v * d1 e v) = Q e v * H1 e v) by (unfold H1; field; lra).
  assert (0 < Q e v * H1 e v) by (apply Rmult_lt_0_compat; lra). lra.
Qed.
Lemma sqrt_mean w : 0 <= w -> sqrt w <= (1 + w) / 2.
Proof. intro. assert (S := sqrt_sqrt w H). assert (0 <= (sqrt w - 1) ^ 2) by apply pow2_ge_0. simpl in H0. nra. Qed.

(* Euler's point with the second body in the middle: the left side is U sqrt(I), divided by its value at Lagrange's triangle, at a collinear shape
   (1 at distance 1 from the centre of mass of 2 and 3, which are at distance x), so it is above the value at Euler's point. *)
Section Level.
Variables m1 m2 m3 e : R.
Hypotheses (h3 : 0 < m3) (h32 : m3 <= m2) (h21 : m2 <= m1) (he : 0 < e) (hc : e ^ 3 * (m1 + m2 + m3) = m2 + m3).
Let S := m1 * m2 + m2 * m3 + m3 * m1.
Let x := 7 / 10 * e.
Let r12 := 1 - m3 / (m2 + m3) * x.
Let r13 := 1 + m2 / (m2 + m3) * x.
Theorem level : (m1 * m2 / r12 + m1 * m3 / r13 + m2 * m3 / x) * sqrt (m1 * m2 * r12 ^ 2 + m1 * m3 * r13 ^ 2 + m2 * m3 * x ^ 2) / (S * sqrt S)
  < 1 + m2 * m3 / S * (9 / (4 * e) - 3 / 2).
Proof.
  set (P0 := m2 + m3) in *. assert (hP : 0 < P0) by (unfold P0; lra). assert (h1 : 0 < m1) by lra.
  assert (HE : e ^ 3 <= 2 / 3). { assert (P0 <= 2 / 3 * (m1 + m2 + m3)) by (unfold P0; lra). rewrite <- hc in H. apply Rmult_le_reg_r with (m1 + m2 + m3); lra. }
  assert (He : e <= 874 / 1000). { destruct (Rle_or_lt e (874 / 1000)); auto. exfalso. assert (874 / 1000 * (874 / 1000) < e * e) by nra. simpl in HE. nra. }
  assert (HE0 : 0 < e ^ 3) by (apply pow_lt; lra).
  set (v := m2 * m3 / P0 ^ 2). assert (Hv : 0 < v <= 1 / 4).
  { unfold v. split. - apply Rmult_lt_0_compat; [nra|apply Rinv_0_lt_compat, pow_lt; lra]. - apply dle; [apply pow_lt; lra|]. unfold P0. assert (0 <= (m2 - m3) ^ 2) by apply pow2_ge_0. simpl in *. nra. }
  assert (M1 : m1 = P0 * (1 - e ^ 3) / e ^ 3). { apply Rmult_eq_reg_r with (e ^ 3); [|lra]. replace (P0 * (1 - e ^ 3) / e ^ 3 * e ^ 3) with (P0 * (1 - e ^ 3)) by (field; lra). replace (m1 + m2 + m3) with (m1 + P0) in hc by (unfold P0; ring). lra. }
  set (th := Q e v * e). assert (HQ : 0 < Q e v). { unfold Q. apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [apply pow_lt|]; lra|apply Rinv_0_lt_compat; lra]. }
  assert (Hth : 0 < th) by (unfold th; apply Rmult_lt_0_compat; lra).
  assert (T : m2 * m3 = m1 * P0 * th). { rewrite M1. unfold th, Q, v. field. repeat split; lra. }
  assert (HS : S = m1 * P0 * (1 + th)). { unfold S. rewrite Rmult_plus_distr_l, Rmult_1_r, <- T. unfold P0. ring. }
  assert (hmP : 0 < m1 * P0) by (apply Rmult_lt_0_compat; auto).
  assert (Hq : 49 / 100 * (e ^ 2 * v) <= 1 / 8). { assert (e ^ 2 <= 764 / 1000) by (simpl; nra). assert (0 <= e ^ 2) by apply pow2_ge_0. nra. }
  set (q := 49 / 100 * (e ^ 2 * v)) in *. assert (Hq0 : 0 < q). { unfold q. apply Rmult_lt_0_compat; [lra|]. apply Rmult_lt_0_compat; [apply pow_lt; lra|apply Hv]. }
  assert (I : m1 * m2 * r12 ^ 2 + m1 * m3 * r13 ^ 2 + m2 * m3 * x ^ 2 = m1 * P0 * (1 + 49 / 100 * Q e v)).
  { replace (m1 * m2 * r12 ^ 2 + m1 * m3 * r13 ^ 2 + m2 * m3 * x ^ 2) with (m1 * P0 + m2 * m3 * x ^ 2 * ((m1 + P0) / P0)) by (unfold r12, r13, P0; field; unfold P0 in hP; lra).
    rewrite T. replace ((m1 + P0) / P0) with (/ e ^ 3) by (rewrite M1; field; lra). unfold th, x. field. lra. }
  assert (hx : 0 < x < 1) by (unfold x; lra).
  assert (f3 : 0 < m3 / P0 <= 1 / 2). { split. - apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]. - apply dle; unfold P0; lra. }
  assert (f2 : m2 / P0 = 1 - m3 / P0) by (unfold P0; field; unfold P0 in hP; lra).
  assert (R12 : 0 < r12) by (unfold r12; nra). assert (R13 : 0 < r13) by (unfold r13; rewrite f2; nra).
  assert (B : m1 * m2 / r12 + m1 * m3 / r13 <= m1 * P0 * (1 + Q e v * c1 e v)).
  { replace (1 + Q e v * c1 e v) with (/ (1 - q)) by (unfold q, c1, Q; field; unfold q in *; repeat split; nra).
    assert (q = m3 / P0 * (m2 / P0) * x ^ 2) by (unfold q, v, x; field; lra).
    replace (m1 * m2 / r12 + m1 * m3 / r13) with (m1 * P0 * ((m2 / P0 * r13 + m3 / P0 * r12) / (r12 * r13))) by (field; repeat split; lra).
    apply Rmult_le_compat_l; [lra|]. apply dle; [apply Rmult_lt_0_compat; auto|]. apply Rmult_le_reg_l with (1 - q); [lra|]. rewrite <- Rmult_assoc, Rinv_r, Rmult_1_l by lra.
    assert (A1 : r12 * r13 = 1 + (m2 / P0 - m3 / P0) * x - q) by (rewrite H; unfold r12, r13; ring).
    assert (A2 : m2 / P0 * r13 + m3 / P0 * r12 = 1 + (m2 / P0 - m3 / P0) * x) by (unfold r12, r13; rewrite f2; ring). rewrite A1, A2.
    assert (0 <= (m2 / P0 - m3 / P0) * x) by (rewrite f2; apply Rmult_le_pos; lra). nra. }
  assert (C : m2 * m3 / x = m1 * P0 * (Q e v * (10 / 7))) by (rewrite T; unfold th, x; field; lra).
  assert (U : m1 * m2 / r12 + m1 * m3 / r13 + m2 * m3 / x <= m1 * P0 * (1 + Q e v * (10 / 7 + c1 e v))) by (rewrite C; lra).
  rewrite I, HS. assert (Hs : 0 < sqrt (m1 * P0)) by (apply sqrt_lt_R0; auto). assert (Hs2 : 0 < sqrt (1 + th)) by (apply sqrt_lt_R0; lra).
  assert (Hc1 : 0 <= c1 e v). { unfold c1. fold q. apply Rmult_le_pos; [nra|left; apply Rinv_0_lt_compat; lra]. }
  rewrite (sqrt_mult (m1 * P0) (1 + 49 / 100 * Q e v)) by lra. rewrite (sqrt_mult (m1 * P0) (1 + th)) by lra.
  assert (W : sqrt (1 + 49 / 100 * Q e v) / sqrt (1 + th) <= 1 + Q e v * d1 e v).
  { rewrite <- sqrt_div by lra. eapply Rle_trans; [apply sqrt_mean; apply Rmult_le_pos; [lra|left; apply Rinv_0_lt_compat; lra]|]. unfold d1. fold th. right. unfold th. field. unfold th in Hth. lra. }
  assert (L := reduced_level e v ltac:(lra) Hv). fold th in L.
  replace (m2 * m3 / (m1 * P0 * (1 + th))) with (th / (1 + th)) by (rewrite T; field; lra).
  set (u := m1 * m2 / r12 + m1 * m3 / r13 + m2 * m3 / x) in *. set (s1 := sqrt (m1 * P0)) in *. set (s2 := sqrt (1 + 49 / 100 * Q e v)) in *. set (s3 := sqrt (1 + th)) in *.
  replace (u * (s1 * s2) / (m1 * P0 * (1 + th) * (s1 * s3))) with (u / (m1 * P0) * (s2 / s3) / (1 + th)) by (field; repeat split; lra).
  apply Rmult_lt_reg_r with (1 + th); [lra|]. replace (u / (m1 * P0) * (s2 / s3) / (1 + th) * (1 + th)) with (u / (m1 * P0) * (s2 / s3)) by (field; repeat split; lra).
  replace ((1 + th / (1 + th) * (9 / (4 * e) - 3 / 2)) * (1 + th)) with (1 + th + th * (9 / (4 * e) - 3 / 2)) by (field; split; lra).
  eapply Rle_lt_trans; [|exact L]. apply Rmult_le_compat; auto.
  - unfold u. apply Rmult_le_pos; [|left; apply Rinv_0_lt_compat; lra]. repeat apply Rplus_le_le_0_compat; (apply Rmult_le_pos; [nra|left; apply Rinv_0_lt_compat; lra]).
  - apply Rmult_le_pos; [apply sqrt_pos|left; apply Rinv_0_lt_compat; auto].
  - apply dle; lra.
Qed.
End Level.

(* The two other double collisions are higher: t phi((t+c)/M) increases with t, for phi(e^3) = 9/(4e) - 3/2 *)
Theorem other_pairs M c e1 e2 : 0 < M -> 0 <= c -> 0 < e1 -> e1 <= e2 -> e2 <= 1 ->
  (M * e1 ^ 3 - c) * (9 / (4 * e1) - 3 / 2) <= (M * e2 ^ 3 - c) * (9 / (4 * e2) - 3 / 2).
Proof.
  intros. replace ((M * e1 ^ 3 - c) * (9 / (4 * e1) - 3 / 2)) with (M * (9 / 4 * e1 ^ 2 - 3 / 2 * e1 ^ 3) - c * (9 / 4) * / e1 + 3 / 2 * c) by (field; lra).
  replace ((M * e2 ^ 3 - c) * (9 / (4 * e2) - 3 / 2)) with (M * (9 / 4 * e2 ^ 2 - 3 / 2 * e2 ^ 3) - c * (9 / 4) * / e2 + 3 / 2 * c) by (field; lra).
  assert (/ e2 <= / e1) by (apply Rinv_le_contravar; lra). assert (c * (9 / 4) * / e2 <= c * (9 / 4) * / e1) by (apply Rmult_le_compat_l; lra).
  assert (K : 9 / 4 * e1 ^ 2 - 3 / 2 * e1 ^ 3 <= 9 / 4 * e2 ^ 2 - 3 / 2 * e2 ^ 3).
  { assert (0 <= (e2 - e1) * (3 * (e2 + e1) - 2 * (e2 ^ 2 + e1 * e2 + e1 ^ 2))) by (apply Rmult_le_pos; [lra|simpl; nra]). simpl in *. nra. }
  assert (M * (9 / 4 * e1 ^ 2 - 3 / 2 * e1 ^ 3) <= M * (9 / 4 * e2 ^ 2 - 3 / 2 * e2 ^ 3)) by (apply Rmult_le_compat_l; lra). lra.
Qed.

(* ---------- 4. The spiral (Fact 1) and the crossing (Proposition 5) ---------- *)
(* A logarithmic spiral seen in any linear coordinate (X, Y): half a turn multiplies it by - exp(-pi/(4 Om)) *)
Lemma half_turn a b c d Om th : 0 < Om ->
  let X t := exp (- t / (4 * Om)) * (a * cos t + b * sin t) in
  let Y t := exp (- t / (4 * Om)) * (c * cos t + d * sin t) in
  X (th + PI) = - exp (- PI / (4 * Om)) * X th /\ Y (th + PI) = - exp (- PI / (4 * Om)) * Y th.
Proof.
  intros H X Y. unfold X, Y. rewrite neg_cos, neg_sin.
  replace (- (th + PI) / (4 * Om)) with (- th / (4 * Om) + - PI / (4 * Om)) by (field; lra). rewrite exp_plus. split; ring.
Qed.
(* The equation phi/(2 Om) = g(k,phi) - g(k',-phi). Here g1 = g(k,.) and g2 = g(k',.) have the period pi and are close to each other.
   The two sides are in one order at -pi/2 and in the other order at pi/2, so there is a solution between them. *)
Theorem crossing g1 g2 Om eta : 0 < Om -> (forall t, g1 (t + PI) = g1 t) -> (forall t, g2 (t + PI) = g2 t) ->
  continuity g1 -> continuity g2 -> (forall t, Rabs (g1 t - g2 t) <= eta) -> eta < PI / (4 * Om) ->
  let f phi := phi / (2 * Om) - (g1 phi - g2 (- phi)) in
  f (- (PI / 2)) < 0 < f (PI / 2) /\ exists phi, - (PI / 2) < phi < PI / 2 /\ f phi = 0.
Proof.
  intros H P1 P2 C1 C2 E L f.
  assert (Q1 : g1 (PI / 2) = g1 (- (PI / 2))) by (rewrite <- (P1 (- (PI / 2))); f_equal; field).
  assert (Q2 : g2 (PI / 2) = g2 (- (PI / 2))) by (rewrite <- (P2 (- (PI / 2))); f_equal; field).
  assert (B := E (PI / 2)). assert (B' := Rabs_def2 _ _ (Rle_lt_trans _ _ _ B L)).
  assert (V : PI / 2 / (2 * Om) = PI / (4 * Om)) by (field; lra).
  assert (F : f (- (PI / 2)) < 0 < f (PI / 2)).
  { unfold f. replace (- (PI / 2) / (2 * Om)) with (- (PI / (4 * Om))) by (field; lra). rewrite V, Ropp_involutive. rewrite <- Q1, <- Q2. lra. }
  split; [exact F|]. assert (PIpos := PI_RGT_0).
  destruct (IVT_interv f (- (PI / 2)) (PI / 2)) as [z [Hz Z]]; try lra.
  { intros a _. unfold f. apply continuity_pt_minus.
    - unfold Rdiv. apply continuity_pt_mult; [apply derivable_continuous_pt, derivable_pt_id|apply continuity_pt_const; intros ? ?; reflexivity].
    - apply continuity_pt_minus; [apply C1|]. apply (continuity_pt_comp (fun x => - x) g2); [|apply C2].
      apply continuity_pt_opp. apply derivable_continuous_pt, derivable_pt_id. }
  exists z. split; [|exact Z]. destruct Hz as [Z1 Z2]. split.
  - destruct Z1 as [|Z1]; auto. rewrite <- Z1 in Z. lra.
  - destruct Z2 as [|Z2]; auto. rewrite Z2 in Z. lra.
Qed.
Print Assumptions chain. Print Assumptions beta_bound. Print Assumptions half_turn. Print Assumptions crossing. Print Assumptions P_below. Print Assumptions level. Print Assumptions other_pairs.
