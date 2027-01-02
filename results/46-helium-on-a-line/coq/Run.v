(* Solutions which start from any point of the region (not only from a hit). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five. Open Scope R_scope.

Section Run.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Definition run (x : nat -> R) (z : R -> nat -> R) (U : R) := 0 < U /\ (exists k, 0 < k /\ Sol z (-k) (U+k)) /\ (forall i, (i < 8)%nat -> z 0 i = x i) /\ (forall u, 0 < u < U -> ok (z u)).
Definition adm (x : nat -> R) := inv x /\ 0 < x 6%nat /\ ok x /\ x 7%nat = 0.
Lemma run_reg x z U : adm x -> run x z U -> exists k, 0 < k /\ Sol z (-k) (U+k) /\ (forall u, -k < u < U+k -> inv (z u)) /\ (forall u, -k < u < U+k -> 0 < z u 6%nat).
Proof.
intros (Ix & Px & _) (U0 & (k & kp & S) & Z & O). exists k. split; [exact kp|]. split; [exact S|]. split; intros u Hu.
- apply (inv_keep e z (-k) (U+k) 0 u S ltac:(lra) Hu). apply (inv_ext e x); [intros; symmetry; now apply Z|exact Ix].
- apply (rh_pos e z (-k) (U+k) 0 u S ltac:(lra) Hu). rewrite Z by lia. exact Px.
Qed.
Lemma run_end x z U : run x z U -> 0 <= z U 0%nat /\ 0 <= z U 1%nat /\ z U 4%nat <= 0 /\ z U 5%nat <= 0.
Proof.
intros (U0 & (k & kp & S) & Z & O). assert (C : forall i, (i < 8)%nat -> continuous (fun u => z u i) U) by (intros i Hi; apply (sol_cont 8 (V e) z (-k) (U+k)); [exact S|lra|exact Hi]).
split; [|split; [|split]].
- apply (cont_ge (fun u => z u 0%nat) 0 U U0 (C 0%nat ltac:(lia))). intros u Hu. destruct (O u Hu); lra.
- apply (cont_ge (fun u => z u 1%nat) 0 U U0 (C 1%nat ltac:(lia))). intros u Hu. destruct (O u Hu) as (_ & ? & _); lra.
- assert (0 <= (fun u => - z u 4%nat) U); [|cbv beta in *; lra]. apply (cont_ge (fun u => - z u 4%nat) 0 U U0 (continuous_opp _ _ (C 4%nat ltac:(lia)))). intros u Hu. destruct (O u Hu) as (_ & _ & ? & _); lra.
- assert (0 <= (fun u => - z u 5%nat) U); [|cbv beta in *; lra]. apply (cont_ge (fun u => - z u 5%nat) 0 U U0 (continuous_opp _ _ (C 5%nat ltac:(lia)))). intros u Hu. destruct (O u Hu) as (_ & _ & _ & ?); lra.
Qed.
Lemma run_cut x z U U' : run x z U -> 0 < U' <= U -> run x z U'.
Proof. intros (U0 & (k & kp & S) & Z & O) H. split; [lra|]. split; [exists k; split; [exact kp|eapply sol_inc; [| |exact S]; lra]|]. split; [exact Z|intros; apply O; lra]. Qed.
Lemma run_agree x z U z' U' : run x z U -> run x z' U' -> U <= U' -> forall u, 0 <= u <= U -> forall i, (i < 8)%nat -> z u i = z' u i.
Proof.
intros (U0 & (k & kp & S) & Z & O) (U0' & (k' & kp' & S') & Z' & O') L. set (m := Rmin k k'). assert (m1 := Rmin_l k k'). assert (m2 := Rmin_r k k'). assert (mp : 0 < m) by (apply Rmin_pos; lra). fold m in m1, m2.
apply (unique 8 (V e) (OV e) z z' U m); try lra; [eapply sol_inc; [| |exact S]; lra|eapply sol_inc; [| |exact S']; lra|]. intros i Hi. rewrite Z, Z' by exact Hi. reflexivity.
Qed.
Lemma ok_ext z z' : (forall i, (i < 8)%nat -> z i = z' i) -> ok z -> ok z'. Proof. intros E. unfold ok. now rewrite <- !E by lia. Qed.
(* at the end of an arc *)
Lemma run_hit1 x z U : adm x -> run x z U -> z U 0%nat = 0 -> z U 1%nat = 1 /\ z U 2%nat = - sqrt 2 /\ z U 5%nat = z U 3%nat^2/2 - 1.
Proof.
intros Dx Az H0. destruct (run_end x z U Az) as (E1 & E2 & _). destruct (run_reg x z U Dx Az) as (k & kp & S & I & _). destruct Az as (U0 & _ & Z & O).
destruct (I U ltac:(lra)) as (I1 & I2 & I3 & I4). rewrite H0 in I1, I2. assert (X2 : z U 1%nat = 1) by nra. split; [exact X2|]. rewrite X2 in I3. split; [|lra].
assert (Dd := dX1 e z _ _ U S ltac:(lra)). rewrite H0, X2 in Dd. assert (L := der_le (fun u => z u 0%nat) 0 U _ U0 Dd ltac:(intros u Hu; destruct (O u Hu); assumption) H0).
assert (Q := s2). assert (Q' := s2p). assert (F : (z U 2%nat - sqrt 2)*(z U 2%nat + sqrt 2) = 0) by (ring_simplify; lra). apply Rmult_integral in F. destruct F; lra.
Qed.
Lemma run_hit2 x z U : adm x -> run x z U -> z U 1%nat = 0 -> z U 0%nat = 1 /\ z U 3%nat = - sqrt 2 /\ z U 4%nat = z U 2%nat^2/2 - 1.
Proof.
intros Dx Az H0. destruct (run_end x z U Az) as (E1 & E2 & _). destruct (run_reg x z U Dx Az) as (k & kp & S & I & _). destruct Az as (U0 & _ & Z & O).
destruct (I U ltac:(lra)) as (I1 & I2 & I3 & I4). rewrite H0 in I1, I3. assert (X2 : z U 0%nat = 1) by nra. split; [exact X2|]. rewrite X2 in I2. split; [|lra].
assert (Dd := dX2 e z _ _ U S ltac:(lra)). rewrite H0, X2 in Dd. assert (L := der_le (fun u => z u 1%nat) 0 U _ U0 Dd ltac:(intros u Hu; destruct (O u Hu) as (_ & ? & _); assumption) H0).
assert (Q := s2). assert (Q' := s2p). assert (F : (z U 3%nat - sqrt 2)*(z U 3%nat + sqrt 2) = 0) by (ring_simplify; lra). apply Rmult_integral in F. destruct F; lra.
Qed.
(* an energy which reaches 0 : the electron goes away *)
Lemma run_away2 x z U : adm x -> run x z U -> z U 5%nat = 0 -> 0 < z U 3%nat.
Proof.
intros Dx Az H0. destruct (run_reg x z U Dx Az) as (k & kp & S & I & P). destruct (run_end x z U Az) as (X1 & X2 & _). destruct Az as (U0 & _ & Z & O).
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
Lemma run_away1 x z U : adm x -> run x z U -> z U 4%nat = 0 -> 0 < z U 2%nat.
Proof.
intros Dx Az H0. destruct (run_reg x z U Dx Az) as (k & kp & S & I & P). destruct (run_end x z U Az) as (X1 & X2 & _). destruct Az as (U0 & _ & Z & O).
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
Lemma run_bound x T : adm x -> 0 < T -> exists M, 0 <= M /\ brn 8 x M /\ forall S z k, 0 <= S <= T -> 0 < k -> Sol z (-k) (S+k) -> (forall i, (i < 8)%nat -> z 0 i = x i) -> (forall u, 0 < u < S -> ok (z u)) -> brn 8 (z S) M.
Proof.
intros Dx T0. destruct (brn_ex 8 x) as (M0 & M0p & HM0). set (H := x 6%nat*exp (4*T)). assert (Hp : 0 < H) by (apply Rmult_lt_0_compat; [apply Dx|apply exp_pos]).
set (M := M0 + 3 + H + H^2 + 2*H^3*T). assert (H2 : 0 <= H^2) by apply pow2_ge_0. assert (H3 : 0 < H^3) by (apply pow_lt; exact Hp). assert (H3T : 0 <= 2*H^3*T) by posm.
exists M. split; [unfold M; lra|]. split; [eapply brn_le; [|exact HM0]; unfold M; lra|]. intros S z k HS kp Sz Z O.
destruct (Req_dec S 0) as [->|NS]; [intros i Hi; rewrite Z by exact Hi; eapply Rle_trans; [now apply HM0|unfold M; lra]|].
assert (Az : run x z S) by (split; [lra|]; split; [exists k; auto|]; auto). destruct (run_reg x z S Dx Az) as (k' & kp' & Sz' & I & P).
assert (Cl : forall u, 0 <= u <= S -> 0 <= z u 0%nat /\ 0 <= z u 1%nat /\ z u 4%nat <= 0 /\ z u 5%nat <= 0).
{ intros u Hu. destruct (Req_dec u 0) as [->|N]; [rewrite !Z by lia; destruct Dx as (_ & _ & (D1 & D2 & D3 & D4) & _); repeat split; lra|]. apply (run_end x z u). apply (run_cut x z S u Az). lra. }
assert (Gr : forall u, 0 <= u <= S -> z u 6%nat <= H).
{ intros u Hu. apply Rle_trans with (z 0 6%nat*exp (4*(u-0))).
  - apply (growth_exp (fun u => z u 6%nat) (fun u => z u 6%nat*(z u 0%nat*z u 1%nat*(z u 2%nat*z u 1%nat+z u 3%nat*z u 0%nat)))); [lra|intros v Hv; apply (drh e z (-k') (S+k') v Sz'); lra|].
    intros v Hv. destruct (Cl v ltac:(lra)) as (c1 & c2 & c3 & c4). assert (B := cc_small e He (z v) (I v ltac:(lra)) c1 c2 c3 c4). apply Rabs_le_between in B. rewrite Rmult_comm. apply Rmult_le_compat_r; [apply Rlt_le, P; lra|lra].
  - rewrite Z by lia. unfold H. apply Rmult_le_compat_l; [apply Rlt_le, Dx|]. destruct (Req_dec u T) as [->|N]; [rewrite Rminus_0_r; lra|]. left. apply exp_increasing. lra. }
destruct (Cl S ltac:(lra)) as (c1 & c2 & c3 & c4). destruct (inv_bounds e He (z S) H (I S ltac:(lra)) c1 c2 c3 c4) as ((b0 & b1) & (b2 & b3) & (b4 & b5)); [split; [apply P; lra|apply Gr; lra]|].
assert (T7 : 0 <= z S 7%nat <= 2*H^3*T).
{ assert (Dt : forall v, 0 <= v <= S -> is_derive (fun u => z u 7%nat) v (2*z v 6%nat^3*(z v 0%nat*z v 1%nat)^2)) by (intros v Hv; apply (dt e z (-k') (S+k') v Sz'); lra).
  assert (Z7 : z 0 7%nat = 0) by (rewrite Z by lia; apply Dx).
  assert (Bn : forall v, 0 < v < S -> 0 <= 2*z v 6%nat^3*(z v 0%nat*z v 1%nat)^2 <= 2*H^3).
  { intros v Hv. destruct (Cl v ltac:(lra)) as (v1 & v2 & _). destruct (I v ltac:(lra)) as (i1 & _). assert (Pv := P v ltac:(lra)). assert (Gv := Gr v ltac:(lra)). assert (V3 : 0 <= z v 6%nat^3 <= H^3) by (split; [apply pow_le; lra|apply pow_incr; lra]).
    assert (V4 : 0 <= (z v 0%nat*z v 1%nat)^2 <= 1). { split; [apply pow2_ge_0|]. assert (0 <= z v 0%nat*z v 1%nat <= 1) by nra. nra. } split; [posm|]. nra. }
  split.
  - rewrite <- Z7. apply (incr (fun u => z u 7%nat) (fun v => 2*z v 6%nat^3*(z v 0%nat*z v 1%nat)^2) 0 S ltac:(lra)); [intros; apply Dt; lra|intros v Hv; eapply der_cont; apply Dt; lra|intros v Hv; now apply Bn].
  - assert (L : (fun u => 2*H^3*u - z u 7%nat) 0 <= (fun u => 2*H^3*u - z u 7%nat) S).
    { assert (D2 : forall v, 0 <= v <= S -> is_derive (fun u => 2*H^3*u - z u 7%nat) v (2*H^3 - 2*z v 6%nat^3*(z v 0%nat*z v 1%nat)^2)).
      { intros v Hv. apply (is_derive_minus (fun u => 2*H^3*u) (fun u => z u 7%nat)); [auto_derive; [exact Logic.I|ring]|now apply Dt]. }
      refine (incr (fun u => 2*H^3*u - z u 7%nat) (fun v => 2*H^3 - 2*z v 6%nat^3*(z v 0%nat*z v 1%nat)^2) 0 S ltac:(lra) _ _ _); [intros; apply D2; lra|intros v Hv; eapply der_cont; apply D2; lra|]. intros v Hv. specialize (Bn v Hv). lra. }
    cbv beta in L. rewrite Z7 in L. assert (2*H^3*S <= 2*H^3*T) by (apply Rmult_le_compat_l; lra). lra. }
assert (PS := P S ltac:(lra)). specialize (Gr S ltac:(lra)).
intros i Hi. assert (M1 : 1 <= M) by (unfold M; lra). assert (M2 : 2 <= M) by (unfold M; lra). assert (M3 : 1+H^2 <= M) by (unfold M; lra). assert (M4 : H <= M) by (unfold M; lra). assert (M5 : 2*H^3*T <= M) by (unfold M; lra). clearbody M.
do 8 (destruct i as [|i]; [first [lra | rewrite Rabs_right; lra]|]). lia.
Qed.
Lemma run_start x z k : adm x -> 0 < k -> Sol z (-k) k -> (forall i, (i < 8)%nat -> z 0 i = x i) -> exists d, 0 < d /\ forall u, 0 < u < d -> ok (z u).
Proof.
intros (_ & _ & Ox & _) kp S Z. destruct (ok_open e z (-k) k 0 S ltac:(lra)) as (d & dp & Hd); [apply (ok_ext x); [intros; symmetry; now apply Z|exact Ox]|]. exists d. split; [exact dp|]. intros u Hu. apply Hd. rewrite Rminus_0_r, Rabs_right; lra.
Qed.
Lemma run_stop x T : adm x -> 0 < T -> (exists z, run x z T /\ ok (z T)) \/ exists z U, run x z U /\ U <= T /\ ~ ok (z U).
Proof.
intros Dx T0. destruct (run_bound x T Dx T0) as (M & M0 & B0 & BM).
destruct (stay_or_leave 8 (V e) (OV e) ok (ok_open e) x M T T0 M0 B0) as [(z & k & kp & S & Z & O)|(z & k & U & kp & HU & S & Z & O & N)].
- intros z k kp S Z. now apply (run_start x z k).
- intros S z k HS kp Sz Z O. now apply (BM S z k).
- left. exists z. split; [|apply O; lra]. split; [exact T0|]. split; [exists k; auto|]. split; [exact Z|intros; apply O; lra].
- right. exists z, U. split; [split; [lra|]; split; [exists k; auto|]; auto|]. split; [lra|exact N].
Qed.
Section Ever.
Variable x : nat -> R.
Hypothesis Dx : adm x.
Hypothesis Ev : forall T, 0 < T -> exists z, run x z T /\ ok (z T).
Lemma ev_ok z T u : run x z T -> ok (z T) -> 0 < u <= T -> ok (z u).
Proof. intros (_ & _ & _ & O) OT Hu. destruct (Req_dec u T) as [->|N]; [exact OT|apply O; lra]. Qed.
(* the electron 2 falls and the electron 1 stays at a distance : impossible *)
Lemma no_fall2 z0 T0 al : run x z0 T0 -> ok (z0 T0) -> z0 T0 3%nat < 0 -> 0 < al -> (forall z T, run x z T -> ok (z T) -> T0 <= T -> al <= z T 6%nat*z T 0%nat) -> False.
Proof.
intros A0 O0 W0 Hal Ga. destruct (run_reg x z0 T0 Dx A0) as (k0 & k0p & S0 & I0 & P0). assert (T0p : 0 < T0) by apply A0. assert (O0' := O0). destruct O0 as (o1 & o2 & o3 & o4). assert (Pz := P0 T0 ltac:(lra)).
assert (b0p : 0 < z0 T0 6%nat*z0 T0 1%nat) by (now apply Rmult_lt_0_compat). assert (pp : 0 < - p2 z0 T0). { assert (E : z0 T0 3%nat = p2 z0 T0*(z0 T0 6%nat*z0 T0 1%nat)) by (unfold p2; field; lra). nra. }
destruct (fall e He al (z0 T0 6%nat*z0 T0 1%nat) (- p2 z0 T0) Hal b0p pp) as (C & Cp & F). destruct (Ev (T0+C+1) ltac:(lra)) as (z & Az & Oz). destruct (run_reg x z _ Dx Az) as (k & kp & S & I & P).
assert (Ag := run_agree x z0 T0 z (T0+C+1) A0 Az ltac:(lra) T0 ltac:(lra)). specialize (F z (-k) (T0+C+1+k) T0 (T0+C+1) S I P ltac:(lra) ltac:(lra) ltac:(lra)).
assert (T0+C+1-T0 <= C); [|lra]. apply F.
- intros u Hu. apply (ev_ok z (T0+C+1)); auto; lra.
- intros u Hu. apply Ga; [apply (run_cut x z (T0+C+1)); [exact Az|lra]|apply (ev_ok z (T0+C+1)); auto; lra|lra].
- rewrite <- !Ag by lia. lra.
- unfold p2. rewrite <- !Ag by lia. unfold p2. lra.
Qed.
Lemma no_fall1 z0 T0 al : run x z0 T0 -> ok (z0 T0) -> z0 T0 2%nat < 0 -> 0 < al -> (forall z T, run x z T -> ok (z T) -> T0 <= T -> al <= z T 6%nat*z T 1%nat) -> False.
Proof.
intros A0 O0 W0 Hal Ga. destruct (run_reg x z0 T0 Dx A0) as (k0 & k0p & S0 & I0 & P0). assert (T0p : 0 < T0) by apply A0. assert (O0' := O0). destruct O0 as (o1 & o2 & o3 & o4). assert (Pz := P0 T0 ltac:(lra)).
assert (b0p : 0 < z0 T0 6%nat*z0 T0 0%nat) by (now apply Rmult_lt_0_compat). assert (pp : 0 < - p1 z0 T0). { assert (E : z0 T0 2%nat = p1 z0 T0*(z0 T0 6%nat*z0 T0 0%nat)) by (unfold p1; field; lra). nra. }
destruct (fall e He al (z0 T0 6%nat*z0 T0 0%nat) (- p1 z0 T0) Hal b0p pp) as (C & Cp & F). destruct (Ev (T0+C+1) ltac:(lra)) as (z & Az & Oz). destruct (run_reg x z _ Dx Az) as (k & kp & S & I & P).
assert (Ag := run_agree x z0 T0 z (T0+C+1) A0 Az ltac:(lra) T0 ltac:(lra)).
specialize (F (fun u => exch (z u)) (-k) (T0+C+1+k) T0 (T0+C+1) (exch_sol e z _ _ S) (fun u Hu => exch_inv e _ (I u Hu)) P ltac:(lra) ltac:(lra) ltac:(lra)).
assert (T0+C+1-T0 <= C); [|lra]. apply F.
- intros u Hu. apply ok_exch. apply (ev_ok z (T0+C+1)); auto; lra.
- intros u Hu. cbn [exch]. apply Ga; [apply (run_cut x z (T0+C+1)); [exact Az|lra]|apply (ev_ok z (T0+C+1)); auto; lra|lra].
- cbn [exch]. rewrite <- !Ag by lia. lra.
- unfold p2. cbn [exch]. rewrite <- !Ag by lia. unfold p1. lra.
Qed.
(* the sign of the speeds later *)
Lemma later z0 T0 z T : run x z0 T0 -> ok (z0 T0) -> run x z T -> ok (z T) -> T0 <= T -> (z0 T0 2%nat < 0 -> z T 2%nat < 0) /\ (z0 T0 3%nat < 0 -> z T 3%nat < 0).
Proof.
intros A0 O0 Az Oz L. destruct (run_reg x z T Dx Az) as (k & kp & S & I & P). assert (T0p : 0 < T0) by apply A0. assert (Ag := run_agree x z0 T0 z T A0 Az L T0 ltac:(lra)). rewrite !Ag by lia.
split; intros W; [apply (w1_stays e He z (-k) (T+k) S I P T0 T); auto; try lra|apply (w2_stays e He z (-k) (T+k) S I P T0 T); auto; try lra]; intros u Hu; destruct (ev_ok z T u Az Oz ltac:(lra)) as (? & ? & _); assumption.
Qed.
(* the distances, when the speeds have a sign *)
Lemma a_down z0 T0 z T : run x z0 T0 -> run x z T -> ok (z T) -> T0 <= T -> (forall u, T0 <= u <= T -> z u 2%nat <= 0) -> z T 6%nat*z T 0%nat <= z0 T0 6%nat*z0 T0 0%nat.
Proof.
intros A0 Az Oz L W. destruct (run_reg x z T Dx Az) as (k & kp & S & I & P). assert (T0p : 0 < T0) by apply A0. rewrite !(run_agree x z0 T0 z T A0 Az L T0 ltac:(lra)) by lia. apply Ropp_le_cancel.
apply (incr (fun u => - (z u 6%nat*z u 0%nat)) (fun u => - (z u 6%nat*z u 1%nat^2*z u 2%nat)) T0 T L).
- intros v Hv. apply (is_derive_opp (fun u => z u 6%nat*z u 0%nat)). apply (da e z (-k) (T+k) S I). lra.
- intros v Hv. apply (continuous_opp (fun u => z u 6%nat*z u 0%nat)). eapply der_cont. apply (da e z (-k) (T+k) S I). lra.
- intros v Hv. assert (Pv := P v ltac:(lra)). specialize (W v ltac:(lra)). assert (0 <= z v 6%nat*z v 1%nat^2) by posm. nra.
Qed.
Lemma a_up z0 T0 z T : run x z0 T0 -> run x z T -> ok (z T) -> T0 <= T -> (forall u, T0 <= u <= T -> 0 <= z u 2%nat) -> z0 T0 6%nat*z0 T0 0%nat <= z T 6%nat*z T 0%nat.
Proof.
intros A0 Az Oz L W. destruct (run_reg x z T Dx Az) as (k & kp & S & I & P). assert (T0p : 0 < T0) by apply A0. rewrite !(run_agree x z0 T0 z T A0 Az L T0 ltac:(lra)) by lia.
apply (incr (fun u => z u 6%nat*z u 0%nat) (fun u => z u 6%nat*z u 1%nat^2*z u 2%nat) T0 T L).
- intros v Hv. apply (da e z (-k) (T+k) S I). lra.
- intros v Hv. eapply der_cont. apply (da e z (-k) (T+k) S I). lra.
- intros v Hv. assert (Pv := P v ltac:(lra)). specialize (W v ltac:(lra)). posm.
Qed.
Lemma b_up z0 T0 z T : run x z0 T0 -> run x z T -> ok (z T) -> T0 <= T -> (forall u, T0 <= u <= T -> 0 <= z u 3%nat) -> z0 T0 6%nat*z0 T0 1%nat <= z T 6%nat*z T 1%nat.
Proof.
intros A0 Az Oz L W. destruct (run_reg x z T Dx Az) as (k & kp & S & I & P). assert (T0p : 0 < T0) by apply A0. rewrite !(run_agree x z0 T0 z T A0 Az L T0 ltac:(lra)) by lia.
apply (incr (fun u => z u 6%nat*z u 1%nat) (fun u => z u 6%nat*z u 0%nat^2*z u 3%nat) T0 T L).
- intros v Hv. apply (db e z (-k) (T+k) S I). lra.
- intros v Hv. eapply der_cont. apply (db e z (-k) (T+k) S I). lra.
- intros v Hv. assert (Pv := P v ltac:(lra)). specialize (W v ltac:(lra)). posm.
Qed.
(* both electrons go away for ever : impossible *)
Lemma no_out : (forall z T, run x z T -> ok (z T) -> 0 <= z T 2%nat /\ 0 <= z T 3%nat) -> False.
Proof.
intros W. destruct (Ev 1 ltac:(lra)) as (z0 & A0 & O0). destruct (run_reg x z0 1 Dx A0) as (k0 & k0p & S0 & I0 & P0). assert (Pz := P0 1 ltac:(lra)). destruct O0 as (o1 & o2 & o3 & o4) eqn:Eo.
assert (ap : 0 < z0 1 6%nat*z0 1 0%nat) by (now apply Rmult_lt_0_compat). assert (bp : 0 < z0 1 6%nat*z0 1 1%nat) by (now apply Rmult_lt_0_compat).
set (Q1 := Rmax 1 (p1 z0 1)). set (Q2 := Rmax 1 (p2 z0 1)). assert (q1 := Rmax_l 1 (p1 z0 1)). assert (q1' := Rmax_r 1 (p1 z0 1)). assert (q2 := Rmax_l 1 (p2 z0 1)). assert (q2' := Rmax_r 1 (p2 z0 1)). fold Q1 in q1, q1'. fold Q2 in q2, q2'.
destruct (out1 e He (z0 1 6%nat*z0 1 1%nat) Q1 bp ltac:(lra)) as (C1 & C1p & F1). destruct (out1 e He (z0 1 6%nat*z0 1 0%nat) Q2 ap ltac:(lra)) as (C2 & C2p & F2).
destruct (Ev (1+C1+C2+1) ltac:(lra)) as (z & Az & Oz). set (T := 1+C1+C2+1) in *. destruct (run_reg x z T Dx Az) as (k & kp & S & I & P). assert (TT : 1 <= T) by (unfold T; lra).
assert (Ag := run_agree x z0 1 z T A0 Az TT 1 ltac:(lra)).
assert (OO : forall u, 1 <= u <= T -> ok (z u) /\ 0 <= z u 2%nat /\ 0 <= z u 3%nat).
{ intros u Hu. assert (Ou := ev_ok z T u Az Oz ltac:(lra)). split; [exact Ou|]. apply (W z u); [apply (run_cut x z T u Az); lra|exact Ou]. }
destruct (I T ltac:(lra)) as (_ & _ & _ & I4). assert (PT := P T ltac:(lra)). assert (P2 : 0 < z T 6%nat^2) by (apply pow_lt; exact PT).
assert (Sum : z T 4%nat/z T 6%nat^2 + z T 5%nat/z T 6%nat^2 <= -1). { assert (Ee : z T 4%nat = - e - z T 6%nat^2 - z T 5%nat) by lra. rewrite Ee. replace ((- e - z T 6%nat^2 - z T 5%nat)/z T 6%nat^2 + z T 5%nat/z T 6%nat^2) with (-1 - e*/z T 6%nat^2) by (field; lra). assert (0 < e*/z T 6%nat^2) by (apply Rmult_lt_0_compat; [lra|now apply Rinv_0_lt_compat]). lra. }
destruct (Rle_dec (z T 4%nat/z T 6%nat^2) (-1/2)) as [L|L].
- assert (T - 1 <= C1); [|unfold T in *; lra]. apply (F1 z (-k) (T+k) 1 T S I P); auto; try lra; [rewrite <- !Ag by lia; lra|unfold p1; rewrite <- !Ag by lia; exact q1'].
- assert (T - 1 <= C2); [|unfold T in *; lra]. apply (F2 (fun u => exch (z u)) (-k) (T+k) 1 T (exch_sol e z _ _ S) (fun u Hu => exch_inv e _ (I u Hu)) P); auto; try lra.
  + intros u Hu. destruct (OO u Hu) as (c1 & c2 & c3). split; [now apply ok_exch|]. cbn [exch]. lra.
  + cbn [exch]. rewrite <- !Ag by lia. lra.
  + unfold p1. cbn [exch]. rewrite <- !Ag by lia. exact q2'.
  + cbn [exch]. lra.
Qed.
Lemma ever_triple : forall eta, 0 < eta -> exists z U, run x z U /\ ok (z U) /\ z U 6%nat < eta /\ z U 2%nat < 0 /\ z U 3%nat < 0.
Proof.
intros eta Heta. destruct (classic (exists z U, run x z U /\ ok (z U) /\ z U 6%nat < eta /\ z U 2%nat < 0 /\ z U 3%nat < 0)) as [Y|N]; [exact Y|exfalso].
assert (Big : forall z U, run x z U -> ok (z U) -> z U 2%nat < 0 -> z U 3%nat < 0 -> eta <= z U 6%nat). { intros z U A O W1 W2. destruct (Rle_dec eta (z U 6%nat)) as [L|L]; [exact L|exfalso]. apply N. exists z, U. split; [exact A|]. split; [exact O|]. split; [lra|]. split; assumption. }
destruct (classic (exists z T, run x z T /\ ok (z T) /\ z T 2%nat < 0)) as [(z1 & T1 & A1 & O1 & W1)|N1]; destruct (classic (exists z T, run x z T /\ ok (z T) /\ z T 3%nat < 0)) as [(z2 & T2 & A2 & O2 & W2)|N2].
- (* both fall *)
  set (Tm := Rmax T1 T2). assert (t1 := Rmax_l T1 T2). assert (t2 := Rmax_r T1 T2). fold Tm in t1, t2. assert (T1p : 0 < T1) by apply A1.
  destruct (Ev Tm ltac:(lra)) as (zm & Am & Om).
  assert (Neg : forall z T, run x z T -> ok (z T) -> Tm <= T -> z T 2%nat < 0 /\ z T 3%nat < 0). { intros z T A O L. split; [apply (later z1 T1 z T); auto; lra|apply (later z2 T2 z T); auto; lra]. }
  destruct (Neg zm Tm Am Om ltac:(lra)) as (M1 & M2).
  destruct (classic (exists z T, run x z T /\ ok (z T) /\ Tm <= T /\ z T 6%nat*z T 0%nat < eta/2)) as [(z3 & T3 & A3 & O3 & L3 & S3)|N3].
  + destruct (Neg z3 T3 A3 O3 L3) as (W3 & _). apply (no_fall1 z3 T3 (eta/2) A3 O3 W3 ltac:(lra)). intros z T A O L. destruct (Neg z T A O ltac:(lra)) as (w1 & w2). assert (G := Big z T A O w1 w2).
    assert (Dn : z T 6%nat*z T 0%nat <= z3 T3 6%nat*z3 T3 0%nat).
    { apply (a_down z3 T3 z T A3 A O L). intros u Hu. assert (T3p : 0 < T3) by apply A3. assert (Ou := ev_ok z T u A O ltac:(lra)). destruct (Neg z u (run_cut x z T u A ltac:(lra)) Ou ltac:(lra)). lra. }
    destruct O as (o1 & o2 & _). destruct (run_reg x z T Dx A) as (k & kp & _ & I & P). assert (T3p : 0 < T3) by apply A3. destruct (I T ltac:(lra)) as (I1 & _). assert (PT := P T ltac:(lra)).
    assert (1 <= z T 0%nat + z T 1%nat) by nra. nra.
  + apply (no_fall2 zm Tm (eta/2) Am Om M2 ltac:(lra)). intros z T A O L. destruct (Rle_dec (eta/2) (z T 6%nat*z T 0%nat)) as [H|H]; [exact H|exfalso]. apply N3. exists z, T. split; [exact A|]. split; [exact O|]. split; [exact L|lra].
- (* 1 falls, 2 goes away *)
  destruct (O1) as (o1 & o2 & _). destruct (run_reg x z1 T1 Dx A1) as (k & kp & _ & I & P). assert (T1p : 0 < T1) by apply A1. assert (PT := P T1 ltac:(lra)).
  apply (no_fall1 z1 T1 (z1 T1 6%nat*z1 T1 1%nat) A1 O1 W1 ltac:(now apply Rmult_lt_0_compat)). intros z T A O L. apply (b_up z1 T1 z T A1 A O L). intros u Hu.
  destruct (Rle_dec 0 (z u 3%nat)) as [H|H]; [exact H|exfalso]. apply N2. exists z, u. split; [apply (run_cut x z T u A); lra|]. split; [apply (ev_ok z T u A O); lra|lra].
- destruct (O2) as (o1 & o2 & _). destruct (run_reg x z2 T2 Dx A2) as (k & kp & _ & I & P). assert (T2p : 0 < T2) by apply A2. assert (PT := P T2 ltac:(lra)).
  apply (no_fall2 z2 T2 (z2 T2 6%nat*z2 T2 0%nat) A2 O2 W2 ltac:(now apply Rmult_lt_0_compat)). intros z T A O L. apply (a_up z2 T2 z T A2 A O L). intros u Hu.
  destruct (Rle_dec 0 (z u 2%nat)) as [H|H]; [exact H|exfalso]. apply N1. exists z, u. split; [apply (run_cut x z T u A); lra|]. split; [apply (ev_ok z T u A O); lra|lra].
- apply no_out. intros z T A O. split; [destruct (Rle_dec 0 (z T 2%nat)) as [H|H]; [exact H|exfalso; apply N1; exists z, T; split; [exact A|split; [exact O|lra]]]|destruct (Rle_dec 0 (z T 3%nat)) as [H|H]; [exact H|exfalso; apply N2; exists z, T; split; [exact A|split; [exact O|lra]]]].
Qed.
End Ever.
(* if the size does not tend to 0, the solution leaves the region at some time *)
Theorem run_ends x c : adm x -> 0 < c -> (forall z U, run x z U -> ok (z U) -> c <= z U 6%nat) -> exists z U, run x z U /\ ~ ok (z U).
Proof.
intros Dx cp Hc. destruct (classic (exists z U, run x z U /\ ~ ok (z U))) as [Y|N]; [exact Y|exfalso].
destruct (ever_triple x Dx) with (eta := c) as (z & U & A & O & R1 & _); [|exact cp|specialize (Hc z U A O); lra].
intros T T0. destruct (run_stop x T Dx T0) as [Y|(z & U & A & _ & O)]; [exact Y|exfalso; apply N; now exists z, U].
Qed.
End Run.
