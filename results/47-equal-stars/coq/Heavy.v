(* Result XLVII, theorem 2. When no mass is much larger than the average, the first trace is negative.
   The tool : Gaussian sums. For weights m i and points of the plane, F(t) = sum of m i m j exp(-|xi-xj|^2/t^2)/t^2 does not increase with t. *)
From Coq Require Import Reals Lra Lia Arith.
From Coquelicot Require Import Coquelicot.
From Interval Require Import Tactic.
Require Import Sums.
Require Plane Blocks.
Open Scope R_scope.

(* ---------- 1. two series ---------- *)
Definition ex (N : nat) (p : R) : R := sm N (fun k => p^k*/INR (fact k)).
Lemma sm_sum_n f N : sm (S N) f = sum_n f N.
Proof. induction N; [simpl; rewrite sum_O; ring|]. rewrite sum_Sn, <- IHN. reflexivity. Qed.
Lemma ex_lim p : is_lim_seq (fun N => ex N p) (exp p).
Proof.
apply is_lim_seq_incr_1. apply (is_lim_seq_ext (sum_n (fun k => scal (pow_n p k) (/INR (fact k))))).
- intros N. unfold ex. rewrite sm_sum_n. apply sum_n_ext. intros k. rewrite pow_n_pow. reflexivity.
- exact (is_exp_Reals p).
Qed.

(* the functions x^k exp(-x^2) and their derivatives *)
Definition ph (k : nat) (x : R) : R := x^k*exp (- (x*x)).
Definition ps (k : nat) (x : R) : R := (INR k*x^(k - 1) - 2*x^(k + 1))*exp (- (x*x)).
Definition ck (k : nat) : R := 2^k*/INR (fact k).
Lemma fact_pos k : 0 < INR (fact k). Proof. apply lt_0_INR, lt_O_fact. Qed.
Lemma ck_pos k : 0 <= ck k.
Proof. unfold ck. apply Rmult_le_pos; [apply pow_le; lra|apply Rlt_le, Rinv_0_lt_compat, fact_pos]. Qed.
Lemma exp3 x y : exp (- (x*x))*exp (- (y*y))*exp (2*x*y) = exp (- ((x - y)*(x - y))).
Proof. rewrite <- !exp_plus. f_equal. ring. Qed.

Lemma ph_sum N x y : sm N (fun k => ck k*ph k x*ph k y) = exp (- (x*x))*exp (- (y*y))*ex N (2*x*y).
Proof. unfold ex. rewrite <- sm_scl. apply sm_ext; intros k _. unfold ck, ph. rewrite !Rpow_mult_distr. ring. Qed.
Lemma ps_sum N x y : sm (S (S N)) (fun k => ck k*ps k x*ps k y) =
  exp (- (x*x))*exp (- (y*y))*(2*(ex (S N) (2*x*y) + 2*x*y*ex N (2*x*y)) - 4*(x*x + y*y)*ex (S N) (2*x*y) + 2*(2*x*y)*ex (S (S N)) (2*x*y)).
Proof.
induction N.
- unfold ex, ck, ps. simpl. field.
- change (sm (S (S (S N))) (fun k => ck k*ps k x*ps k y)) with (sm (S (S N)) (fun k => ck k*ps k x*ps k y) + ck (S (S N))*ps (S (S N)) x*ps (S (S N)) y). rewrite IHN.
  assert (E1 : ex (S (S (S N))) (2*x*y) = ex (S (S N)) (2*x*y) + (2*x*y)^(S (S N))*/INR (fact (S (S N)))) by reflexivity.
  assert (E2 : ex (S (S N)) (2*x*y) = ex (S N) (2*x*y) + (2*x*y)^(S N)*/INR (fact (S N))) by reflexivity.
  assert (E3 : ex (S N) (2*x*y) = ex N (2*x*y) + (2*x*y)^N*/INR (fact N)) by reflexivity.
  rewrite E1, E2, E3. unfold ck, ps. replace (S (S N) - 1)%nat with (S N) by lia. replace (S (S N) + 1)%nat with (S (S (S N))) by lia.
  change (fact (S (S N))) with ((S (S N))*(fact (S N)))%nat. change (fact (S N)) with ((S N)*(fact N))%nat. rewrite !mult_INR, !S_INR.
  assert (F := fact_pos N). assert (P := pos_INR N). simpl pow. rewrite !Rpow_mult_distr. field. repeat split; lra.
Qed.
Lemma ph_lim x y : is_lim_seq (fun N => sm N (fun k => ck k*ph k x*ph k y)) (exp (- ((x - y)*(x - y)))).
Proof.
rewrite <- exp3. apply (is_lim_seq_ext (fun N => exp (- (x*x))*exp (- (y*y))*ex N (2*x*y))); [intros N; symmetry; apply ph_sum|].
apply is_lim_seq_mult'; [apply is_lim_seq_const|apply ex_lim].
Qed.
Lemma ps_lim x y : is_lim_seq (fun N => sm N (fun k => ck k*ps k x*ps k y)) (2*((1 - 2*((x - y)*(x - y)))*exp (- ((x - y)*(x - y))))).
Proof.
apply (is_lim_seq_incr_n _ 2).
replace (2*((1 - 2*((x - y)*(x - y)))*exp (- ((x - y)*(x - y))))) with (exp (- (x*x))*exp (- (y*y))*(2*(exp (2*x*y) + 2*x*y*exp (2*x*y)) - 4*(x*x + y*y)*exp (2*x*y) + 2*(2*x*y)*exp (2*x*y))) by (rewrite <- exp3; ring).
apply (is_lim_seq_ext (fun N => exp (- (x*x))*exp (- (y*y))*(2*(ex (S N) (2*x*y) + 2*x*y*ex N (2*x*y)) - 4*(x*x + y*y)*ex (S N) (2*x*y) + 2*(2*x*y)*ex (S (S N)) (2*x*y)))).
{ intros N. rewrite <- ps_sum. f_equal. lia. }
assert (L0 := ex_lim (2*x*y)). assert (L1 := proj1 (is_lim_seq_incr_1 _ _) L0). assert (L2 := proj1 (is_lim_seq_incr_1 _ _) L1). cbv beta in L1, L2.
apply is_lim_seq_mult'; [apply is_lim_seq_const|]. apply is_lim_seq_plus'; [apply is_lim_seq_minus'|].
- apply is_lim_seq_mult'; [apply is_lim_seq_const|]. apply is_lim_seq_plus'; [exact L1|]. apply is_lim_seq_mult'; [apply is_lim_seq_const|exact L0].
- apply is_lim_seq_mult'; [apply is_lim_seq_const|exact L1].
- apply is_lim_seq_mult'; [apply is_lim_seq_const|exact L2].
Qed.

(* ---------- 2. positivity ---------- *)
Lemma lim_sm n (f : nat -> nat -> R) (l : nat -> R) : (forall i, (i < n)%nat -> is_lim_seq (f i) (l i)) -> is_lim_seq (fun N => sm n (fun i => f i N)) (sm n l).
Proof. induction n; intros H; simpl; [apply is_lim_seq_const|]. apply is_lim_seq_plus'; [apply IHn; intros; apply H; lia|apply H; lia]. Qed.

Lemma sos n N (u : nat -> R) (f g : nat -> nat -> R) :
  0 <= sm n (fun i => sm n (fun j => u i*u j*(sm N (fun k => ck k*f k i*f k j)*sm N (fun l => ck l*g l i*g l j)))).
Proof.
assert (E : sm n (fun i => sm n (fun j => u i*u j*(sm N (fun k => ck k*f k i*f k j)*sm N (fun l => ck l*g l i*g l j))))
  = sm N (fun k => sm N (fun l => ck k*ck l*(sm n (fun i => u i*f k i*g l i)*sm n (fun i => u i*f k i*g l i))))).
{ rewrite (sm_ext n _ (fun i => sm N (fun k => sm N (fun l => sm n (fun j => ck k*ck l*((u i*f k i*g l i)*(u j*f k j*g l j))))))).
  - rewrite sm_swap. apply sm_ext; intros k _. rewrite sm_swap. apply sm_ext; intros l _. rewrite sm_mul, <- sm_scl. apply sm_ext; intros i _. rewrite <- sm_scl. reflexivity.
  - intros i _. rewrite (sm_ext n _ (fun j => sm N (fun k => sm N (fun l => ck k*ck l*((u i*f k i*g l i)*(u j*f k j*g l j)))))).
    + rewrite sm_swap. apply sm_ext; intros k _. apply sm_swap.
    + intros j _. rewrite sm_mul, <- sm_scl. apply sm_ext; intros k _. rewrite <- sm_scl. apply sm_ext; intros l _. ring. }
rewrite E. apply sm_ge0; intros k _. apply sm_ge0; intros l _. apply Rmult_le_pos; [apply Rmult_le_pos; apply ck_pos|apply Rle_0_sqr].
Qed.

(* the function (1 - r^2) exp(-r^2) of the plane is positive definite *)
Lemma hat_pos n (u x y : nat -> R) :
  0 <= sm n (fun i => sm n (fun j => u i*u j*((1 - ((x i - x j)*(x i - x j) + (y i - y j)*(y i - y j)))*exp (- ((x i - x j)*(x i - x j) + (y i - y j)*(y i - y j)))))).
Proof.
set (A := fun (z : nat -> R) N i j => sm N (fun k => ck k*ps k (z i)*ps k (z j))). set (B := fun (z : nat -> R) N i j => sm N (fun k => ck k*ph k (z i)*ph k (z j))).
set (T := fun N => 1/4*(sm n (fun i => sm n (fun j => u i*u j*(A x N i j*B y N i j))) + sm n (fun i => sm n (fun j => u i*u j*(A y N i j*B x N i j))))).
apply (is_lim_seq_le (fun _ => 0) T 0 (sm n (fun i => sm n (fun j => u i*u j*((1 - ((x i - x j)*(x i - x j) + (y i - y j)*(y i - y j)))*exp (- ((x i - x j)*(x i - x j) + (y i - y j)*(y i - y j)))))))).
- intros N. unfold T, A, B. assert (P1 := sos n N u (fun k i => ps k (x i)) (fun k i => ph k (y i))). assert (P2 := sos n N u (fun k i => ps k (y i)) (fun k i => ph k (x i))). cbv beta in P1, P2. lra.
- apply is_lim_seq_const.
- apply (is_lim_seq_ext (fun N => sm n (fun i => sm n (fun j => u i*u j*(1/4*(A x N i j*B y N i j + A y N i j*B x N i j)))))).
  { intros N. unfold T. rewrite <- sm_add, <- sm_scl. apply sm_ext; intros i _. rewrite <- sm_add, <- sm_scl. apply sm_ext; intros j _. ring. }
  apply (lim_sm n (fun i N => sm n (fun j => u i*u j*(1/4*(A x N i j*B y N i j + A y N i j*B x N i j))))). intros i _.
  apply (lim_sm n (fun j N => u i*u j*(1/4*(A x N i j*B y N i j + A y N i j*B x N i j)))). intros j _.
  apply is_lim_seq_mult'; [apply is_lim_seq_const|].
  replace ((1 - ((x i - x j)*(x i - x j) + (y i - y j)*(y i - y j)))*exp (- ((x i - x j)*(x i - x j) + (y i - y j)*(y i - y j)))) with
    (1/4*((2*((1 - 2*((x i - x j)*(x i - x j)))*exp (- ((x i - x j)*(x i - x j)))))*exp (- ((y i - y j)*(y i - y j))) + (2*((1 - 2*((y i - y j)*(y i - y j)))*exp (- ((y i - y j)*(y i - y j)))))*exp (- ((x i - x j)*(x i - x j)))))
    by (rewrite Ropp_plus_distr, exp_plus; field).
  apply is_lim_seq_mult'; [apply is_lim_seq_const|]. apply is_lim_seq_plus'; apply is_lim_seq_mult'; (apply ps_lim || apply ph_lim).
Qed.

(* ---------- 3. Gaussian sums ---------- *)
Lemma d_sm n (f : nat -> R -> R) (l : nat -> R) e : (forall j, (j < n)%nat -> is_derive (f j) e (l j)) -> is_derive (fun e => sm n (fun j => f j e)) e (sm n l).
Proof.
induction n; intros H; simpl; [apply @is_derive_const|]. apply (is_derive_plus (fun e => sm n (fun j => f j e)) (f n)); [apply IHn; intros; apply H; lia|apply H; lia].
Qed.

Section Gauss.
Variable n : nat.
Variables u x y : nat -> R.
Definition q2 (i j : nat) : R := (x i - x j)*(x i - x j) + (y i - y j)*(y i - y j).
Definition F (t : R) : R := sm n (fun i => sm n (fun j => u i*u j*(/(t*t)*exp (- (q2 i j*/(t*t)))))).
Definition dF (t : R) : R := - (2*/(t*t*t))*sm n (fun i => sm n (fun j => u i*u j*((1 - q2 i j*/(t*t))*exp (- (q2 i j*/(t*t)))))).
Lemma F_der t : 0 < t -> is_derive F t (dF t).
Proof.
intros H. unfold dF. rewrite <- sm_scl. apply (d_sm n (fun i t => sm n (fun j => u i*u j*(/(t*t)*exp (- (q2 i j*/(t*t)))))) (fun i => - (2*/(t*t*t))*sm n (fun j => u i*u j*((1 - q2 i j*/(t*t))*exp (- (q2 i j*/(t*t))))))). intros i _.
rewrite <- sm_scl. apply (d_sm n (fun j t => u i*u j*(/(t*t)*exp (- (q2 i j*/(t*t))))) (fun j => - (2*/(t*t*t))*(u i*u j*((1 - q2 i j*/(t*t))*exp (- (q2 i j*/(t*t))))))). intros j _.
auto_derive; [repeat split; nra|]. field. lra.
Qed.
Lemma dF_neg t : 0 < t -> dF t <= 0.
Proof.
intros H. unfold dF. assert (P := hat_pos n u (fun i => x i*/t) (fun i => y i*/t)).
rewrite (sm_ext n _ (fun i => sm n (fun j => u i*u j*((1 - q2 i j*/(t*t))*exp (- (q2 i j*/(t*t))))))) in P.
- assert (Q : 0 < /(t*t*t)) by (apply Rinv_0_lt_compat; repeat apply Rmult_lt_0_compat; exact H). set (Z := sm n _) in *. assert (0 <= /(t*t*t)*Z) by (apply Rmult_le_pos; lra). lra.
- intros i _. apply sm_ext; intros j _. replace ((x i*/t - x j*/t)*(x i*/t - x j*/t) + (y i*/t - y j*/t)*(y i*/t - y j*/t)) with (q2 i j*/(t*t)) by (unfold q2; field; lra). reflexivity.
Qed.
Lemma F_cont t : 0 < t -> continuity_pt F t.
Proof. intros H. apply derivable_continuous_pt. exists (dF t). apply is_derive_Reals. now apply F_der. Qed.
Lemma F_mono s t : 0 < s -> s <= t -> F t <= F s.
Proof.
intros H L. destruct (Req_dec s t) as [->|N]; [lra|]. destruct (MVT_gen F s t dF) as (c & [C1 C2] & E).
- rewrite Rmin_left, Rmax_right by lra. intros z Hz. apply F_der. lra.
- rewrite Rmin_left, Rmax_right by lra. intros z Hz. apply F_cont. lra.
- rewrite Rmin_left in C1 by lra. assert (P := dF_neg c ltac:(lra)). nra.
Qed.

(* the function W, with derivative exp(-v^2) *)
Definition W (v : R) : R := RInt (fun z => exp (- (z*z))) 0 v.
Lemma W_cont : forall z, continuous (fun z => exp (- (z*z))) z.
Proof. intros z. apply (ex_derive_continuous (fun z => exp (- (z*z)))). auto_derive. exact I. Qed.
Lemma W_der v : is_derive W v (exp (- (v*v))).
Proof. apply (is_derive_RInt (fun z => exp (- (z*z))) W 0 v); [|apply W_cont]. exists (mkposreal 1 Rlt_0_1). intros b _. apply (RInt_correct (V := R_CompleteNormedModule)). apply (ex_RInt_continuous (V := R_CompleteNormedModule)). intros z _. apply W_cont. Qed.
Lemma W_0 : W 0 = 0. Proof. unfold W. exact (RInt_point (V := R_CompleteNormedModule) 0 (fun z => exp (- (z*z)))). Qed.

(* its use : a function of t whose derivative is F *)
Hypothesis apart : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < q2 i j.
Definition rr (i j : nat) : R := sqrt (q2 i j).
Lemma rr_pos i j : (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < rr i j. Proof. intros. now apply sqrt_lt_R0, apart. Qed.
Lemma q2_pos i j : 0 <= q2 i j. Proof. unfold q2. assert (A := Rle_0_sqr (x i - x j)). assert (B := Rle_0_sqr (y i - y j)). unfold Rsqr in *. lra. Qed.
Lemma rr_sq i j : rr i j*rr i j = q2 i j. Proof. apply sqrt_sqrt, q2_pos. Qed.
Definition hh (i j : nat) (t : R) : R := if (i =? j)%nat then - /t else - (W (rr i j*/t)*/rr i j).
Definition HH (t : R) : R := sm n (fun i => sm n (fun j => u i*u j*hh i j t)).
Lemma HH_der t : 0 < t -> is_derive HH t (F t).
Proof.
intros H. apply (d_sm n (fun i t => sm n (fun j => u i*u j*hh i j t)) (fun i => sm n (fun j => u i*u j*(/(t*t)*exp (- (q2 i j*/(t*t))))))). intros i Hi.
apply (d_sm n (fun j t => u i*u j*hh i j t) (fun j => u i*u j*(/(t*t)*exp (- (q2 i j*/(t*t)))))). intros j Hj. apply (is_derive_scal (hh i j) t (u i*u j)).
unfold hh. destruct (Nat.eqb_spec i j) as [->|N].
- replace (q2 j j) with 0 by (unfold q2; ring). rewrite Rmult_0_l, Ropp_0, exp_0. auto_derive; [lra|]. field. lra.
- assert (R0 := rr_pos i j Hi Hj N). set (r := rr i j) in *.
  assert (Q : forall z, (- /r)*W (r*/z) = - (W (r*/z)*/r)) by (intros; ring). apply (is_derive_ext _ _ _ _ Q).
  replace (/(t*t)*exp (- (q2 i j*/(t*t)))) with ((- /r)*(- (r*/(t*t))*exp (- ((r*/t)*(r*/t))))).
  + apply (is_derive_scal (fun t => W (r*/t)) t (- /r)). apply (is_derive_comp W (fun t => r*/t)); [apply W_der|]. auto_derive; [lra|]. field. lra.
  + rewrite <- rr_sq. fold r. replace (r*/t*(r*/t)) with (r*r*/(t*t)) by (field; lra). field. lra.
Qed.
Lemma HH_bound s t : 0 < s -> s <= t -> HH t - HH s <= F s*(t - s).
Proof.
intros H L. destruct (Req_dec s t) as [->|N]; [lra|]. destruct (MVT_gen HH s t F) as (c & [C1 C2] & E).
- rewrite Rmin_left, Rmax_right by lra. intros z Hz. apply HH_der. lra.
- rewrite Rmin_left, Rmax_right by lra. intros z Hz. apply derivable_continuous_pt. exists (F z). apply is_derive_Reals. apply HH_der. lra.
- rewrite Rmin_left in C1 by lra. rewrite E. apply Rmult_le_compat_r; [lra|]. now apply F_mono.
Qed.
End Gauss.

(* ---------- 4. one variable ---------- *)
Lemma W_mono a b : a <= b -> W a <= W b.
Proof.
intros L. destruct (Req_dec a b) as [->|N]; [lra|]. destruct (MVT_gen W a b (fun v => exp (- (v*v)))) as (c & _ & E).
- intros z _. apply W_der.
- intros z _. apply derivable_continuous_pt. exists (exp (- (z*z))). apply is_derive_Reals, W_der.
- assert (P := exp_pos (- (c*c))). nra.
Qed.
Lemma W_le z : 0 <= z -> W z <= z.
Proof.
intros L. destruct (Req_dec 0 z) as [<-|N]; [rewrite W_0; lra|]. destruct (MVT_gen W 0 z (fun v => exp (- (v*v)))) as (c & _ & E).
- intros a _. apply W_der.
- intros a _. apply derivable_continuous_pt. exists (exp (- (a*a))). apply is_derive_Reals, W_der.
- rewrite W_0 in E. assert (P : exp (- (c*c)) <= 1) by (rewrite <- exp_0; destruct (Req_dec c 0) as [->|Nc]; [right; f_equal; ring|left; apply exp_increasing; nra]). nra.
Qed.
Lemma W_cubic z : 0 <= z -> z - z*z*z/3 <= W z.
Proof.
intros L. destruct (Req_dec 0 z) as [<-|N]; [rewrite W_0; lra|]. destruct (MVT_gen (fun v => W v - (v - v*v*v/3)) 0 z (fun v => exp (- (v*v)) - (1 - v*v))) as (c & _ & E).
- intros a _. apply (is_derive_minus W (fun v => v - v*v*v/3)); [apply W_der|]. auto_derive; [exact I|field].
- intros a _. apply derivable_continuous_pt. exists (exp (- (a*a)) - (1 - a*a)). apply is_derive_Reals. apply (is_derive_minus W (fun v => v - v*v*v/3)); [apply W_der|]. auto_derive; [exact I|field].
- rewrite W_0 in E. assert (P := exp_ineq1_le (- (c*c))). nra.
Qed.
Lemma W1 : 746/1000 <= W 1. Proof. unfold W. integral. Qed.
Lemma W2 : 817/1000 <= W (5/4). Proof. unfold W. integral. Qed.
Lemma W3 : 856/1000 <= W (3/2). Proof. unfold W. integral. Qed.
Lemma W4 : 881/1000 <= W 2. Proof. unfold W. integral. Qed.
Lemma W_low v : 0 < v -> 7/8 - 7/32*/(v*v) <= W v.
Proof.
intros H. assert (vv : 0 < v*v) by nra. assert (I0 := Rinv_0_lt_compat _ vv).
assert (K : forall a b, 0 < a -> v <= b -> /(b*b) <= /(v*v)) by (intros a b Ha Hb; apply Rinv_le_contravar; nra).
destruct (Rle_dec v (1/2)) as [L|L].
{ assert (Q := W_mono 0 v ltac:(lra)). rewrite W_0 in Q. assert (Q2 := K 1 (1/2) ltac:(lra) L). replace (/(1/2*(1/2))) with 4 in Q2 by field. lra. }
destruct (Rle_dec v 1) as [L1|L1].
{ assert (Q := W_cubic v ltac:(lra)). apply Rle_trans with (2 := Q). apply (Rmult_le_reg_r (v*v)); [exact vv|].
  replace ((7/8 - 7/32*/(v*v))*(v*v)) with (7/8*(v*v) - 7/32) by (field; lra).
  assert (B : 1/2 <= v <= 1) by lra. cut (0 <= (v - v*v*v/3)*(v*v) - (7/8*(v*v) - 7/32)); [lra|interval with (i_bisect v, i_taylor v)]. }
destruct (Rle_dec v (5/4)) as [L2|L2]. { assert (Q := W_mono 1 v ltac:(lra)). assert (Q1 := W1). assert (Q2 := K 1 (5/4) ltac:(lra) L2). replace (/(5/4*(5/4))) with (16/25) in Q2 by field. lra. }
destruct (Rle_dec v (3/2)) as [L3|L3]. { assert (Q := W_mono (5/4) v ltac:(lra)). assert (Q1 := W2). assert (Q2 := K 1 (3/2) ltac:(lra) L3). replace (/(3/2*(3/2))) with (4/9) in Q2 by field. lra. }
destruct (Rle_dec v 2) as [L4|L4]. { assert (Q := W_mono (3/2) v ltac:(lra)). assert (Q1 := W3). assert (Q2 := K 1 2 ltac:(lra) L4). replace (/(2*2)) with (1/4) in Q2 by field. lra. }
assert (Q := W_mono 2 v ltac:(lra)). assert (Q1 := W4). lra.
Qed.

(* the largest value of v^3 exp(-v^2) *)
Lemma top v : 0 <= v -> v*v*v*exp (- (v*v)) <= 100/243.
Proof.
intros H. set (z := v*v). assert (z0 : 0 <= z) by (unfold z; nra).
assert (E : z*exp (- (2/3*z)) <= 3/2*exp (- 1)).
{ assert (Q := exp_ineq1_le (2/3*z - 1)). assert (P := exp_pos (- (2/3*z))). replace (exp (- 1)) with (exp (2/3*z - 1)*exp (- (2/3*z))) by (rewrite <- exp_plus; f_equal; ring). nra. }
assert (P0 := exp_pos (- (2/3*z))). assert (Z : 0 <= z*exp (- (2/3*z))) by (apply Rmult_le_pos; lra).
assert (e1 : exp (- 1) <= 36788/100000) by interval.
set (a := z*exp (- (2/3*z))) in *. assert (A : a <= 3/2*(36788/100000)) by lra.
assert (S : v*v*v*exp (- (v*v))*(v*v*v*exp (- (v*v))) = a*a*a).
{ unfold a. replace (exp (- (v*v))*1) with (exp (- (v*v))) by ring. transitivity (z*z*z*(exp (- z)*exp (- z))); [unfold z; ring|]. replace (exp (- z)*exp (- z)) with (exp (- (2/3*z))*exp (- (2/3*z))*exp (- (2/3*z))) by (rewrite <- !exp_plus; f_equal; field). ring. }
assert (T : 0 <= v*v*v*exp (- (v*v))) by (assert (P := exp_pos (- (v*v))); repeat apply Rmult_le_pos; lra).
cut (forall b, b*b = a*a*a -> 0 <= b -> b <= 100/243); [intros G; exact (G _ S T)|]. clear S T. clearbody a. intros b S T. destruct (Rle_dec b (100/243)) as [L|L]; [exact L|exfalso].
assert (b*b > 100/243*(100/243)) by nra. assert (a*a <= 3/2*(36788/100000)*(3/2*(36788/100000))) by nra. assert (a*a*a <= 3/2*(36788/100000)*(3/2*(36788/100000))*(3/2*(36788/100000))) by nra. lra.
Qed.

(* ---------- 5. the inequality between the sums of 1/r and of 1/r^3 ---------- *)
Lemma sm2_le n (f g : nat -> nat -> R) : (forall i j, (i < n)%nat -> (j < n)%nat -> f i j <= g i j) -> sm n (fun i => sm n (fun j => f i j)) <= sm n (fun i => sm n (fun j => g i j)).
Proof. intros H. apply sm_le; intros i Hi. apply sm_le; intros j Hj. now apply H. Qed.
Lemma sm2_ext n (f g : nat -> nat -> R) : (forall i j, (i < n)%nat -> (j < n)%nat -> f i j = g i j) -> sm n (fun i => sm n (fun j => f i j)) = sm n (fun i => sm n (fun j => g i j)).
Proof. intros H. apply sm_ext; intros i Hi. apply sm_ext; intros j Hj. now apply H. Qed.
Lemma sm2_add n (f g : nat -> nat -> R) : sm n (fun i => sm n (fun j => f i j + g i j)) = sm n (fun i => sm n (fun j => f i j)) + sm n (fun i => sm n (fun j => g i j)).
Proof. rewrite <- sm_add. apply sm_ext; intros i _. apply sm_add. Qed.
Lemma sm2_scl n k (f : nat -> nat -> R) : sm n (fun i => sm n (fun j => k*f i j)) = k*sm n (fun i => sm n (fun j => f i j)).
Proof. rewrite <- sm_scl. apply sm_ext; intros i _. apply sm_scl. Qed.

Section Potential.
Variable n : nat.
Variables u x y : nat -> R.
Notation q2 := (q2 x y). Notation rr := (rr x y). Notation F := (F n u x y).
Hypothesis u0 : forall i, (i < n)%nat -> 0 <= u i.
Hypothesis apart : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < q2 i j.
Hypothesis one : sm n u = 1.
Hypothesis size : sm n (fun i => sm n (fun j => u i*u j*q2 i j)) = 1.
Definition A1 : R := sm n (fun i => sm n (fun j => od i j (u i*u j*/rr i j))).
Definition A3 : R := sm n (fun i => sm n (fun j => od i j (u i*u j*/(rr i j*rr i j*rr i j)))).
Definition qq : R := sm n (fun i => u i*u i).
Lemma uu0 i j : (i < n)%nat -> (j < n)%nat -> 0 <= u i*u j. Proof. intros. apply Rmult_le_pos; now apply u0. Qed.
Lemma all : sm n (fun i => sm n (fun j => u i*u j)) = 1. Proof. rewrite <- sm_mul, one. ring. Qed.
Lemma diag : qq = sm n (fun i => sm n (fun j => if (i =? j)%nat then u i*u j else 0)).
Proof.
unfold qq. apply sm_ext; intros i Hi. rewrite (sm_ext n _ (fun j => (if (j =? i)%nat then 1 else 0)*(u i*u i))); [rewrite sm_sclr, sm_one by exact Hi; ring|].
intros j _. rewrite (Nat.eqb_sym i j). destruct (Nat.eqb_spec j i) as [->|N]; ring.
Qed.

Lemma F_le t : 0 < t -> F t <= /(t*t).
Proof.
intros H. assert (I0 : 0 < /(t*t)) by (apply Rinv_0_lt_compat; nra). rewrite <- (Rmult_1_r (/(t*t))), <- all, <- sm2_scl. unfold Heavy.F. apply sm2_le; intros i j Hi Hj.
assert (E : exp (- (q2 i j*/(t*t))) <= 1).
{ rewrite <- exp_0. assert (P : 0 <= q2 i j*/(t*t)) by (apply Rmult_le_pos; [apply q2_pos|lra]). destruct P as [P|P]; [left; apply exp_increasing; lra|rewrite <- P, Ropp_0; lra]. }
assert (P := uu0 i j Hi Hj). assert (Q : /(t*t)*exp (- (q2 i j*/(t*t))) <= /(t*t)) by nra. apply Rle_trans with (u i*u j*/(t*t)); [now apply Rmult_le_compat_l|right; ring].
Qed.
Lemma F_1 : exp (- 1) <= F 1.
Proof.
apply Rle_trans with (sm n (fun i => sm n (fun j => 2*exp (- 1)*(u i*u j) + - exp (- 1)*(u i*u j*q2 i j)))).
- rewrite sm2_add, !sm2_scl, all, size. right. ring.
- unfold Heavy.F. apply sm2_le; intros i j Hi Hj. replace (1*1) with 1 by ring. rewrite Rinv_1, Rmult_1_r, Rmult_1_l.
  assert (P := uu0 i j Hi Hj). assert (Q := exp_ineq1_le (1 - q2 i j)). assert (E : exp (- q2 i j) = exp (1 - q2 i j)*exp (- 1)) by (rewrite <- exp_plus; f_equal; ring).
  assert (P1 := exp_pos (- 1)). rewrite E. replace (2*exp (- 1)*(u i*u j) + - exp (- 1)*(u i*u j*q2 i j)) with (u i*u j*((1 + (1 - q2 i j))*exp (- 1))) by ring. apply Rmult_le_compat_l; [exact P|]. apply Rmult_le_compat_r; lra.
Qed.
Lemma low3 t : 0 < t -> 243/100*/(t*t*t)*(t*t*F t - qq) <= A3.
Proof.
intros H. assert (I0 : 0 < /(t*t*t)) by (apply Rinv_0_lt_compat; repeat apply Rmult_lt_0_compat; exact H).
unfold Heavy.F. rewrite diag, <- sm2_scl. unfold Rminus. rewrite Ropp_mult_distr_l_reverse || idtac.
replace (- sm n (fun i => sm n (fun j => if (i =? j)%nat then u i*u j else 0))) with (-1*sm n (fun i => sm n (fun j => if (i =? j)%nat then u i*u j else 0))) by ring. rewrite <- sm2_scl, <- sm2_add, <- sm2_scl.
unfold A3. apply sm2_le; intros i j Hi Hj. unfold od. destruct (Nat.eqb_spec i j) as [->|N].
- replace (q2 j j) with 0 by (unfold Heavy.q2; ring). rewrite Rmult_0_l, Ropp_0, exp_0. right. field. lra.
- assert (R0 := rr_pos n x y apart i j Hi Hj N). assert (S := rr_sq x y i j). set (r := rr i j) in *. rewrite <- S. assert (P := uu0 i j Hi Hj).
  assert (T := top (r*/t) ltac:(apply Rmult_le_pos; [lra|apply Rlt_le, Rinv_0_lt_compat, H])). replace (r*/t*(r*/t)) with (r*r*/(t*t)) in T by (field; lra).
  set (E := exp (- (r*r*/(t*t)))) in *. apply Rle_trans with (u i*u j*(243/100*/(t*t*t)*E)); [right; field; lra|]. apply Rmult_le_compat_l; [exact P|].
  apply (Rmult_le_reg_r (r*r*r)); [repeat apply Rmult_lt_0_compat; exact R0|]. rewrite Rinv_l by (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat; exact R0).
  replace (243/100*/(t*t*t)*E*(r*r*r)) with (243/100*(r*r*/(t*t)*(r*/t)*E)) by (field; lra). lra.
Qed.
Lemma up1 s t : 0 < s -> s <= t -> 7/8*A1 - 7/32*(s*s)*A3 <= F s*t + /t.
Proof.
intros H L. assert (B := HH_bound n u x y apart s t H L). assert (it : 0 < /t) by (apply Rinv_0_lt_compat; lra). assert (F0 : 0 <= F s).
{ unfold Heavy.F. apply sm_ge0; intros i Hi. apply sm_ge0; intros j Hj. apply Rmult_le_pos; [now apply uu0|]. apply Rmult_le_pos; [apply Rlt_le, Rinv_0_lt_compat; nra|apply Rlt_le, exp_pos]. }
cut (7/8*A1 - 7/32*(s*s)*A3 - /t <= HH n u x y t - HH n u x y s); [nra|].
assert (E : 7/8*A1 - 7/32*(s*s)*A3 - /t = sm n (fun i => sm n (fun j => 7/8*od i j (u i*u j*/rr i j) + (- (7/32*(s*s))*od i j (u i*u j*/(rr i j*rr i j*rr i j)) + - /t*(u i*u j))))).
{ rewrite !sm2_add, !sm2_scl, all. unfold A1, A3. ring. }
rewrite E. unfold HH. replace (sm n (fun i => sm n (fun j => u i*u j*hh x y i j t)) - sm n (fun i => sm n (fun j => u i*u j*hh x y i j s))) with (sm n (fun i => sm n (fun j => u i*u j*hh x y i j t + -1*(u i*u j*hh x y i j s)))) by (rewrite sm2_add, sm2_scl; ring).
apply sm2_le; intros i j Hi Hj. assert (P := uu0 i j Hi Hj). unfold od, hh. destruct (Nat.eqb_spec i j) as [->|N].
- assert (is : 0 < /s) by (apply Rinv_0_lt_compat, H). nra.
- assert (R0 := rr_pos n x y apart i j Hi Hj N). fold (rr i j). set (r := rr i j) in *. assert (ir : 0 < /r) by (apply Rinv_0_lt_compat, R0).
  assert (w1 := W_low (r*/s) ltac:(apply Rmult_lt_0_compat; [exact R0|apply Rinv_0_lt_compat, H])). assert (w2 := W_le (r*/t) ltac:(apply Rmult_le_pos; lra)).
  replace (/(r*/s*(r*/s))) with (s*s*/(r*r)) in w1 by (field; lra).
  assert (G : 7/8*/r - 7/32*(s*s)*/(r*r*r) - /t <= W (r*/s)*/r - W (r*/t)*/r).
  { assert (G1 : (7/8 - 7/32*(s*s*/(r*r)))*/r <= W (r*/s)*/r) by (apply Rmult_le_compat_r; lra). assert (G2 : W (r*/t)*/r <= r*/t*/r) by (apply Rmult_le_compat_r; lra).
    replace (r*/t*/r) with (/t) in G2 by (field; lra). replace ((7/8 - 7/32*(s*s*/(r*r)))*/r) with (7/8*/r - 7/32*(s*s)*/(r*r*r)) in G1 by (field; lra). lra. }
  apply Rle_trans with (u i*u j*(7/8*/r - 7/32*(s*s)*/(r*r*r) - /t)); [right; ring|]. apply Rle_trans with (u i*u j*(W (r*/s)*/r - W (r*/t)*/r)); [now apply Rmult_le_compat_l|right; ring].
Qed.

Lemma potential T : 0 < T -> T <= 1 -> T*T = 3*exp 1*qq -> A1 <= (T*T/4 + 233/100*T)*A3.
Proof.
intros T0 T1 HT. set (P := F T). assert (e0 := exp_pos 1). assert (e1 := exp_pos (- 1)). assert (ee : exp 1*exp (- 1) = 1) by (rewrite <- exp_plus; replace (1 + -1) with 0 by ring; apply exp_0).
assert (P1 : exp (- 1) <= P) by (apply Rle_trans with (1 := F_1); now apply F_mono). assert (P0 : 0 < P) by lra.
set (s := sqrt P). assert (s0 : 0 < s) by now apply sqrt_lt_R0. assert (ss : s*s = P) by (apply sqrt_sqrt; lra).
assert (is : 0 < /s) by now apply Rinv_0_lt_compat.
assert (L : T <= /s).
{ assert (Q := F_le T T0). fold P in Q. assert (Q2 : P*(T*T) <= 1). { apply (Rmult_le_compat_r (T*T)) in Q; [|nra]. rewrite Rinv_l in Q by nra. exact Q. }
  assert (Q3 : s*T*(s*T) <= 1) by (replace (s*T*(s*T)) with (s*s*(T*T)) by ring; now rewrite ss). assert (Q4 : s*T <= 1) by nra.
  apply (Rmult_le_reg_l s); [exact s0|]. rewrite Rinv_r by lra. exact Q4. }
assert (U := up1 T (/s) T0 L). fold P in U. rewrite Rinv_inv in U. replace (P*/s) with s in U by (rewrite <- ss; field; lra).
assert (V := low3 T T0). fold P in V. assert (i3 : 0 < /(T*T*T)) by (apply Rinv_0_lt_compat; repeat apply Rmult_lt_0_compat; exact T0).
assert (Hq : qq <= T*T*P/3). { assert (Q : qq = T*T*exp (- 1)/3) by (rewrite HT; transitivity (exp 1*exp (- 1)*qq); [rewrite ee; ring|field]). rewrite Q. assert (0 < T*T) by nra. nra. }
assert (V2 : 162/100*P*/T <= A3).
{ apply Rle_trans with (2 := V). apply Rle_trans with (243/100*/(T*T*T)*(2/3*(T*T*P))); [right; field; lra|]. apply Rmult_le_compat_l; [lra|]. lra. }
assert (V3 : P <= 100/162*T*A3).
{ apply (Rmult_le_compat_r (100/162*T)) in V2; [|lra]. replace (162/100*P*/T*(100/162*T)) with P in V2 by (field; lra). lra. }
(* sqrt P <= sqrt e P *)
assert (h : 1 <= 16488/10000*s).
{ assert (Q : 1 <= 16488/10000*s*(16488/10000*s)). { replace (16488/10000*s*(16488/10000*s)) with (16488/10000*(16488/10000)*(s*s)) by ring. rewrite ss. assert (36787/100000 <= exp (- 1)) by interval. nra. }
  nra. }
assert (h2 : s <= 16488/10000*P) by (rewrite <- ss; nra).
assert (A30 : 0 <= A3) by (apply Rle_trans with (2 := V2); apply Rmult_le_pos; [lra|apply Rlt_le, Rinv_0_lt_compat, T0]).
assert (A1b : A1 <= T*T/4*A3 + 16/7*s) by lra. assert (16/7*s <= 233/100*T*A3) by nra. lra.
Qed.
End Potential.

(* ---------- 6. relative equilibria ---------- *)
Lemma q2_scale x y c i j : q2 (fun k => c*x k) (fun k => c*y k) i j = c*c*q2 x y i j. Proof. unfold q2. ring. Qed.
Lemma rr_scale x y c i j : 0 < c -> rr (fun k => c*x k) (fun k => c*y k) i j = c*rr x y i j.
Proof. intros H. unfold rr. rewrite q2_scale, sqrt_mult_alt by nra. now rewrite sqrt_square by lra. Qed.
Lemma A1_scale n u x y c : 0 < c -> (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < q2 x y i j) -> A1 n u (fun k => c*x k) (fun k => c*y k) = /c*A1 n u x y.
Proof.
intros H D. unfold A1. rewrite <- sm2_scl. apply sm2_ext; intros i j Hi Hj. unfold od. destruct (Nat.eqb_spec i j) as [_|N]; [ring|].
rewrite rr_scale by exact H. assert (Q := rr_pos n x y D i j Hi Hj N). field. lra.
Qed.
Lemma A3_scale n u x y c : 0 < c -> (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < q2 x y i j) -> A3 n u (fun k => c*x k) (fun k => c*y k) = /(c*c*c)*A3 n u x y.
Proof.
intros H D. unfold A3. rewrite <- sm2_scl. apply sm2_ext; intros i j Hi Hj. unfold od. destruct (Nat.eqb_spec i j) as [_|N]; [ring|].
rewrite rr_scale by exact H. assert (Q := rr_pos n x y D i j Hi Hj N). field. lra.
Qed.
Lemma sm_od n (f : nat -> nat -> R) : (forall i, f i i = 0) -> sm n (fun i => sm n (fun j => f i j)) = s2 n f.
Proof. intros H. unfold s2. apply sm2_ext; intros i j _ _. unfold od. destruct (Nat.eqb_spec i j) as [->|N]; [apply H|reflexivity]. Qed.

Section Masses.
Variable n : nat.
Variables m x y : nat -> R.
Hypothesis m0 : forall i, (i < n)%nat -> 0 < m i.
Hypothesis n2 : (2 <= n)%nat.
Hypothesis apart : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 x y i j.
Hypothesis centralX : forall i, (i < n)%nat -> sm n (fun j => od i j (m j*((x j - x i)*Plane.w x y i j))) = - x i.
Hypothesis centralY : forall i, (i < n)%nat -> sm n (fun j => od i j (m j*((y j - y i)*Plane.w x y i j))) = - y i.
Notation M := (sm n m).
Lemma r2q i j : Plane.r2 x y i j = q2 x y i j. Proof. unfold Plane.r2, q2. ring. Qed.
Lemma rq i j : Plane.r x y i j = rr x y i j. Proof. unfold Plane.r, rr. now rewrite r2q. Qed.
Lemma apart' i j : (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < q2 x y i j. Proof. intros. rewrite <- r2q. now apply apart. Qed.
Lemma M0 : 0 < M. Proof. rewrite <- (sm_0 n). apply sm_lt; [lia|exact m0]. Qed.

Lemma centre Z : (forall i, (i < n)%nat -> sm n (fun j => od i j (m j*((Z j - Z i)*Plane.w x y i j))) = - Z i) ->
  sm n (fun i => m i*Z i) = 0 /\ s2 n (fun i j => m i*m j*((Z j - Z i)*(Z j - Z i)*Plane.w x y i j)) = 2*sm n (fun i => m i*(Z i*Z i)).
Proof.
intros H. split.
- assert (A : s2 n (fun i j => m i*(m j*((Z j - Z i)*Plane.w x y i j))) = - sm n (fun i => m i*Z i)).
  { unfold s2. rewrite (sm_ext n _ (fun i => (-1)*(m i*Z i))); [rewrite sm_scl; ring|]. intros i Hi. rewrite (sm_ext n _ (fun j => m i*od i j (m j*((Z j - Z i)*Plane.w x y i j)))) by (intros; apply od_scl). rewrite sm_scl, H by exact Hi. ring. }
  assert (B : s2 n (fun i j => m i*(m j*((Z j - Z i)*Plane.w x y i j))) = (-1)*s2 n (fun i j => m i*(m j*((Z j - Z i)*Plane.w x y i j)))).
  { rewrite s2_sym at 1. rewrite <- s2_scl. apply s2_ext; intros i j _ _ _. rewrite (Plane.w_sym x y j i). ring. }
  lra.
- assert (A : s2 n (fun i j => m i*Z i*(m j*((Z j - Z i)*Plane.w x y i j))) = - sm n (fun i => m i*(Z i*Z i))).
  { unfold s2. rewrite (sm_ext n _ (fun i => (-1)*(m i*(Z i*Z i)))); [rewrite sm_scl; ring|]. intros i Hi. rewrite (sm_ext n _ (fun j => m i*Z i*od i j (m j*((Z j - Z i)*Plane.w x y i j)))) by (intros; apply od_scl). rewrite sm_scl, H by exact Hi. ring. }
  assert (B : s2 n (fun i j => m i*Z i*(m j*((Z j - Z i)*Plane.w x y i j))) = s2 n (fun i j => m j*Z j*(m i*((Z i - Z j)*Plane.w x y i j)))).
  { rewrite s2_sym. apply s2_ext; intros i j _ _ _. rewrite (Plane.w_sym x y j i). ring. }
  assert (C : s2 n (fun i j => m i*m j*((Z j - Z i)*(Z j - Z i)*Plane.w x y i j)) = -1*(s2 n (fun i j => m i*Z i*(m j*((Z j - Z i)*Plane.w x y i j))) + s2 n (fun i j => m j*Z j*(m i*((Z i - Z j)*Plane.w x y i j))))).
  { rewrite <- s2_add, <- s2_scl. apply s2_ext; intros i j _ _ _. ring. }
  rewrite C, <- B, A. ring.
Qed.
Lemma lagrange Z : sm n (fun i => m i*Z i) = 0 -> sm n (fun i => sm n (fun j => m i*m j*((Z i - Z j)*(Z i - Z j)))) = 2*M*sm n (fun i => m i*(Z i*Z i)).
Proof.
intros H. rewrite (sm2_ext n _ (fun i j => m i*(Z i*Z i)*m j + (-2*(m i*Z i*(m j*Z j)) + m i*(m j*(Z j*Z j))))) by (intros; ring).
rewrite !sm2_add, sm2_scl, <- !sm_mul, H. ring.
Qed.
(* the virial identity *)
Lemma virial : sm n (fun i => sm n (fun j => m i*m j*q2 x y i j)) = M*s2 n (fun i j => m i*m j*/rr x y i j).
Proof.
destruct (centre x centralX) as [X1 X2]. destruct (centre y centralY) as [Y1 Y2].
rewrite (sm2_ext n _ (fun i j => m i*m j*((x i - x j)*(x i - x j)) + m i*m j*((y i - y j)*(y i - y j)))) by (intros; unfold q2; ring).
rewrite sm2_add, (lagrange x X1), (lagrange y Y1).
transitivity (M*(s2 n (fun i j => m i*m j*((x j - x i)*(x j - x i)*Plane.w x y i j)) + s2 n (fun i j => m i*m j*((y j - y i)*(y j - y i)*Plane.w x y i j)))); [rewrite X2, Y2; ring|]. f_equal.
rewrite <- s2_add. apply s2_ext; intros i j Hi Hj N. unfold Plane.w. rewrite rq. assert (Q := rr_pos n x y apart' i j Hi Hj N). assert (S := rr_sq x y i j). unfold q2 in S at 1.
transitivity (m i*m j*(((x i - x j)*(x i - x j) + (y i - y j)*(y i - y j))*(/rr x y i j*/rr x y i j*/rr x y i j))); [ring|]. rewrite <- S. field. lra.
Qed.

Theorem heavy (K : R) : (forall i, (i < n)%nat -> m i*INR n <= K*M) -> 6*K*(6*K)*(6*K) <= INR n -> Blocks.P1 m n x y < 0.
Proof.
intros HK Hn. destruct (Rlt_dec (Blocks.P1 m n x y) 0) as [L|L]; [exact L|exfalso]. assert (P : 0 <= Blocks.P1 m n x y) by lra. clear L.
assert (Mp := M0). assert (n0 : 2 <= INR n) by (apply (le_INR 2); exact n2).
assert (K1 : 1 <= K).
{ assert (Q : sm n (fun i => m i*INR n) <= sm n (fun _ => K*M)) by (apply sm_le; exact HK). rewrite sm_sclr, sm_cst in Q. apply (Rmult_le_reg_l (INR n*M)); [nra|]. lra. }
set (u := fun i => m i*/M). assert (iM : 0 < /M) by now apply Rinv_0_lt_compat.
assert (u0 : forall i, (i < n)%nat -> 0 <= u i) by (intros i Hi; unfold u; assert (Q := m0 i Hi); apply Rmult_le_pos; lra).
assert (one : sm n u = 1) by (unfold u; rewrite sm_sclr; field; lra).
assert (D := apart').
set (a1 := A1 n u x y). set (a3 := A3 n u x y). set (l2 := sm n (fun i => sm n (fun j => u i*u j*q2 x y i j))).
assert (S1 : s2 n (fun i j => m i*m j*/rr x y i j) = M*M*a1).
{ unfold a1, A1. rewrite <- sm2_scl. apply sm2_ext; intros i j _ _. unfold od, u. destruct (i =? j)%nat; [ring|]. generalize (/rr x y i j). intros z. field. lra. }
assert (S2 : sm n (fun i => sm n (fun j => m i*m j*q2 x y i j)) = M*M*l2).
{ unfold l2. rewrite <- sm2_scl. apply sm2_ext; intros i j _ _. unfold u. field. lra. }
assert (V : l2 = M*a1).
{ assert (Q := virial). rewrite S1, S2 in Q. apply (Rmult_eq_reg_l (M*M)); [rewrite Q; ring|nra]. }
assert (up : forall i, (i < n)%nat -> 0 < u i) by (intros i Hi; unfold u; assert (Q := m0 i Hi); now apply Rmult_lt_0_compat).
assert (l0 : 0 < l2).
{ assert (Pos : forall i j, (i < n)%nat -> (j < n)%nat -> 0 <= u i*u j*q2 x y i j) by (intros i j Hi Hj; apply Rmult_le_pos; [apply Rmult_le_pos; now apply u0|apply q2_pos]).
  apply Rlt_le_trans with (u 0%nat*u 1%nat*q2 x y 0 1); [apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; apply up; lia|apply D; lia]|].
  apply Rle_trans with (sm n (fun j => u 0%nat*u j*q2 x y 0 j)).
  - apply (sm_pick n (fun j => u 0%nat*u j*q2 x y 0 j) 1%nat ltac:(lia)). intros j Hj. apply Pos; lia.
  - apply (sm_pick n (fun i => sm n (fun j => u i*u j*q2 x y i j)) 0%nat ltac:(lia)). intros i Hi. apply sm_ge0; intros j Hj. now apply Pos. }
assert (a0 : 0 < a1) by nra.
(* the trace against the sum of 1/r^3 *)
assert (S3 : INR n*(M*M*a3) <= K*M*s2 n (fun i j => m j*Plane.w x y i j)).
{ unfold a3, A3. rewrite <- sm2_scl, <- sm2_scl. unfold s2. rewrite <- sm2_scl. apply sm2_le; intros i j Hi Hj. unfold od, u. destruct (Nat.eqb_spec i j) as [_|N]; [lra|].
  assert (R0 := rr_pos n x y D i j Hi Hj N). unfold Plane.w. rewrite rq. set (r := rr x y i j) in *. assert (ir : 0 < /r) by now apply Rinv_0_lt_compat.
  apply Rle_trans with (m i*INR n*(m j*(/r*/r*/r))); [right; field; lra|]. assert (Q := m0 j Hj). apply Rmult_le_compat_r; [|now apply HK]. apply Rlt_le. repeat apply Rmult_lt_0_compat; assumption. }
assert (S4 : M*a3 < 2*K).
{ unfold Blocks.P1 in P. set (Z := s2 n (fun i j => m j*Plane.w x y i j)) in *. assert (Z1 : Z < 2*INR n) by lra.
  assert (Q : INR n*(M*M*a3) < K*M*(2*INR n)) by (apply Rle_lt_trans with (1 := S3); apply Rmult_lt_compat_l; [nra|exact Z1]).
  apply (Rmult_lt_reg_l (INR n*M)); [nra|]. lra. }
(* the sum of the squares of the weights *)
assert (q0 : 0 < qq n u).
{ apply Rlt_le_trans with (u 0%nat*u 0%nat); [apply Rmult_lt_0_compat; apply up; lia|]. apply (sm_pick n (fun i => u i*u i) 0%nat ltac:(lia)). intros i Hi. apply Rle_0_sqr. }
assert (q1 : qq n u*INR n <= K).
{ unfold qq. rewrite <- sm_sclr. apply Rle_trans with (sm n (fun i => K*u i)); [|rewrite sm_scl, one; lra]. apply sm_le; intros i Hi.
  assert (Q : u i*INR n <= K). { unfold u. apply (Rmult_le_reg_r M); [exact Mp|]. replace (m i*/M*INR n*M) with (m i*INR n) by (field; lra). now apply HK. }
  assert (Q2 := u0 i Hi). nra. }
set (T := sqrt (3*exp 1*qq n u)). assert (e0 := exp_pos 1). assert (e3 : exp 1 <= 27183/10000) by interval.
assert (T0 : 0 < T) by (apply sqrt_lt_R0; repeat apply Rmult_lt_0_compat; lra). assert (TT : T*T = 3*exp 1*qq n u) by (apply sqrt_sqrt; apply Rlt_le; repeat apply Rmult_lt_0_compat; lra).
assert (KT : K*T*(K*T) <= 378/10000).
{ assert (Q1 : T*T*INR n <= 3*(27183/10000)*K). { rewrite TT. replace (3*exp 1*qq n u*INR n) with (3*exp 1*(qq n u*INR n)) by ring. assert (0 <= qq n u*INR n) by nra. nra. }
  assert (Q2 : T*T*(6*K*(6*K)*(6*K)) <= 3*(27183/10000)*K) by (apply Rle_trans with (2 := Q1); apply Rmult_le_compat_l; [nra|exact Hn]).
  apply (Rmult_le_reg_l (216*K)); [lra|]. replace (216*K*(K*T*(K*T))) with (T*T*(6*K*(6*K)*(6*K))) by ring. lra. }
assert (KT0 : 0 < K*T) by nra. assert (KT1 : K*T <= 195/1000) by nra. assert (T1 : T <= 1) by nra.
set (L := sqrt l2). assert (L0 : 0 < L) by now apply sqrt_lt_R0. assert (LL : L*L = l2) by (apply sqrt_sqrt; lra). assert (iL : 0 < /L) by now apply Rinv_0_lt_compat.
assert (Ds : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < q2 (fun k => /L*x k) (fun k => /L*y k) i j).
{ intros i j Hi Hj N. rewrite q2_scale. apply Rmult_lt_0_compat; [nra|now apply D]. }
assert (size : sm n (fun i => sm n (fun j => u i*u j*q2 (fun k => /L*x k) (fun k => /L*y k) i j)) = 1).
{ rewrite (sm2_ext n _ (fun i j => /L*/L*(u i*u j*q2 x y i j))) by (intros; rewrite q2_scale; ring). rewrite sm2_scl. fold l2. rewrite <- LL. field. lra. }
assert (Q := potential n u (fun k => /L*x k) (fun k => /L*y k) u0 Ds one size T T0 T1 TT).
rewrite A1_scale, A3_scale in Q by assumption. fold a1 a3 in Q. rewrite !Rinv_inv in Q.
replace (/(/L*/L*/L)) with (L*(L*L)) in Q by (field; lra). rewrite LL, V in Q.
assert (C : 1 <= (T*T/4 + 233/100*T)*(M*a3)).
{ apply (Rmult_le_reg_l (L*a1)); [now apply Rmult_lt_0_compat|]. lra. }
assert (a30 : 0 <= M*a3) by (destruct (Rle_dec 0 (M*a3)) as [Z|Z]; [exact Z|exfalso; assert (0 <= T*T/4 + 233/100*T) by nra; nra]).
assert (C2 : (T*T/4 + 233/100*T)*(M*a3) <= (T*T/4 + 233/100*T)*(2*K)) by (apply Rmult_le_compat_l; nra).
assert (C3 : K*(T*T) <= K*T*(K*T)) by nra. lra.
Qed.
End Masses.
