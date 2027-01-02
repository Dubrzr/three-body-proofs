(* The five alternatives : hit by the same electron, hit by the other one, one of the two electrons leaves, or both fall together on the nucleus. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt. Open Scope R_scope.

Section Five.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Notation D := (D e). Notation arc := (arc e). Notation st := (st e). Notation fS := (fS e). Notation fX := (fX e). Notation Oe := (Oe e). Notation Ie := (Ie e). Notation Tr := (Tr e).

Lemma inv_bounds z H : inv z -> 0 <= z 0%nat -> 0 <= z 1%nat -> z 4%nat <= 0 -> z 5%nat <= 0 -> 0 < z 6%nat <= H ->
  (Rabs (z 0%nat) <= 1 /\ Rabs (z 1%nat) <= 1) /\ (Rabs (z 2%nat) <= 2 /\ Rabs (z 3%nat) <= 2) /\ (Rabs (z 4%nat) <= 1+H^2 /\ Rabs (z 5%nat) <= 1+H^2).
Proof.
intros (I1 & I2 & I3 & I4) X1 X2 E1 E2 P. assert (Q1 := pow2_ge_0 (z 0%nat)). assert (Q2 := pow2_ge_0 (z 1%nat)). assert (HH : z 6%nat^2 <= H^2) by (apply pow_incr; lra).
assert (W1 : z 2%nat^2 <= 2) by nra. assert (W2 : z 3%nat^2 <= 2) by nra. repeat split; apply Rabs_le; split; nra.
Qed.
Lemma cc_small z : inv z -> 0 <= z 0%nat -> 0 <= z 1%nat -> z 4%nat <= 0 -> z 5%nat <= 0 -> Rabs (z 0%nat*z 1%nat*(z 2%nat*z 1%nat + z 3%nat*z 0%nat)) <= 4.
Proof.
intros I X1 X2 E1 E2. assert (W : 0 <= z 0%nat*z 1%nat <= 1) by (destruct I as (I1 & _); nra). destruct I as (I1 & I2 & I3 & I4).
assert (Q1 := pow2_ge_0 (z 0%nat)). assert (Q2 := pow2_ge_0 (z 1%nat)). assert (W1 : Rabs (z 2%nat) <= 2) by (apply Rabs_le; split; nra). assert (W2 : Rabs (z 3%nat) <= 2) by (apply Rabs_le; split; nra).
rewrite Rabs_mult, (Rabs_right (_*_)) by lra. apply Rle_trans with (1*4); [|lra]. apply Rmult_le_compat; [lra|apply Rabs_pos|lra|]. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult.
rewrite (Rabs_right (z 1%nat)), (Rabs_right (z 0%nat)) by lra. assert (z 0%nat <= 1) by nra. assert (z 1%nat <= 1) by nra. assert (A1 := Rabs_pos (z 2%nat)). assert (A2 := Rabs_pos (z 3%nat)). nra.
Qed.
Lemma bound x T : D x -> 0 < T -> exists M, 0 <= M /\ brn 8 (st x) M /\ forall S z k, 0 <= S <= T -> 0 < k -> Sol z (-k) (S+k) -> (forall i, (i < 8)%nat -> z 0 i = st x i) -> (forall u, 0 < u < S -> ok (z u)) -> brn 8 (z S) M.
Proof.
intros Dx T0. destruct (brn_ex 8 (st x)) as (M0 & M0p & HM0). set (H := fst x*exp (4*T)). assert (Hp : 0 < H) by (apply Rmult_lt_0_compat; [apply Dx|apply exp_pos]).
set (M := M0 + 3 + H + H^2 + 2*H^3*T). assert (H2 : 0 <= H^2) by apply pow2_ge_0. assert (H3 : 0 < H^3) by (apply pow_lt; exact Hp). assert (H3T : 0 <= 2*H^3*T) by posm.
exists M. split; [unfold M; lra|]. split; [eapply brn_le; [|exact HM0]; unfold M; lra|]. intros S z k HS kp Sz Z O.
destruct (Req_dec S 0) as [->|NS]; [intros i Hi; rewrite Z by exact Hi; eapply Rle_trans; [now apply HM0|unfold M; lra]|].
assert (Az : arc x z S) by (split; [lra|]; split; [exists k; auto|]; auto). destruct (arc_reg e x z S Dx Az) as (k' & kp' & Sz' & I & P).
assert (Cl : forall u, 0 <= u <= S -> 0 <= z u 0%nat /\ 0 <= z u 1%nat /\ z u 4%nat <= 0 /\ z u 5%nat <= 0).
{ intros u Hu. destruct (Req_dec u 0) as [->|N]; [rewrite !Z by lia; destruct Dx as (_ & D1 & D2); cbn [Alt.st]; repeat split; lra|]. apply (arc_end e x z u). apply (arc_cut e x z S u Az). lra. }
assert (Gr : forall u, 0 <= u <= S -> z u 6%nat <= H).
{ intros u Hu. apply Rle_trans with (z 0 6%nat*exp (4*(u-0))).
  - apply (growth_exp (fun u => z u 6%nat) (fun u => z u 6%nat*(z u 0%nat*z u 1%nat*(z u 2%nat*z u 1%nat+z u 3%nat*z u 0%nat)))); [lra|intros v Hv; apply (drh e z (-k') (S+k') v Sz'); lra|].
    intros v Hv. destruct (Cl v ltac:(lra)) as (c1 & c2 & c3 & c4). assert (B := cc_small (z v) (I v ltac:(lra)) c1 c2 c3 c4). apply Rabs_le_between in B. rewrite Rmult_comm. apply Rmult_le_compat_r; [apply Rlt_le, P; lra|lra].
  - rewrite Z by lia. cbn [Alt.st]. unfold H. apply Rmult_le_compat_l; [apply Rlt_le, Dx|]. destruct (Req_dec u T) as [->|N]; [rewrite Rminus_0_r; lra|]. left. apply exp_increasing. lra. }
destruct (Cl S ltac:(lra)) as (c1 & c2 & c3 & c4). destruct (inv_bounds (z S) H (I S ltac:(lra)) c1 c2 c3 c4) as ((b0 & b1) & (b2 & b3) & (b4 & b5)); [split; [apply P; lra|apply Gr; lra]|].
assert (T7 : 0 <= z S 7%nat <= 2*H^3*T).
{ assert (Dt : forall v, 0 <= v <= S -> is_derive (fun u => z u 7%nat) v (2*z v 6%nat^3*(z v 0%nat*z v 1%nat)^2)) by (intros v Hv; apply (dt e z (-k') (S+k') v Sz'); lra).
  assert (Z7 : z 0 7%nat = 0) by (rewrite Z by lia; reflexivity).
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
Lemma ok_open z A B u : Sol z A B -> A < u < B -> ok (z u) -> exists k, 0 < k /\ forall v, Rabs (v-u) < k -> ok (z v).
Proof.
intros S Hu (O1 & O2 & O3 & O4). assert (C : forall i, (i < 8)%nat -> continuous (fun u => z u i) u) by (intros i Hi; now apply (sol_cont 8 (V e) z A B)).
destruct (cont_pos _ _ (C 0%nat ltac:(lia)) O1) as (d1 & p1 & H1). destruct (cont_pos _ _ (C 1%nat ltac:(lia)) O2) as (d2 & p2 & H2).
destruct (cont_pos _ _ (continuous_opp _ _ (C 4%nat ltac:(lia))) ltac:(unfold opp; simpl; lra)) as (d3 & p3 & H3). destruct (cont_pos _ _ (continuous_opp _ _ (C 5%nat ltac:(lia))) ltac:(unfold opp; simpl; lra)) as (d4 & p4 & H4).
set (m := Rmin (Rmin d1 d2) (Rmin d3 d4)). assert (m1 := Rmin_l (Rmin d1 d2) (Rmin d3 d4)). assert (m2 := Rmin_r (Rmin d1 d2) (Rmin d3 d4)). assert (m3 := Rmin_l d1 d2). assert (m4 := Rmin_r d1 d2). assert (m5 := Rmin_l d3 d4). assert (m6 := Rmin_r d3 d4).
exists m. split; [unfold m; repeat apply Rmin_pos; lra|]. fold m in m1, m2. intros v Hv. specialize (H1 v ltac:(lra)). specialize (H2 v ltac:(lra)). specialize (H3 v ltac:(lra)). specialize (H4 v ltac:(lra)). unfold opp in H3, H4; simpl in H3, H4. unfold ok. lra.
Qed.
Lemma ok_start x z k : D x -> 0 < k -> Sol z (-k) k -> (forall i, (i < 8)%nat -> z 0 i = st x i) -> exists d, 0 < d /\ forall u, 0 < u < d -> ok (z u).
Proof.
intros (D0 & D1 & D2) kp S Z. assert (C : forall i, (i < 8)%nat -> continuous (fun u => z u i) 0) by (intros i Hi; apply (sol_cont 8 (V e) z (-k) k); [exact S|lra|exact Hi]).
assert (Dd := dX1 e z (-k) k 0 S ltac:(lra)). rewrite !Z in Dd by lia. cbn [Alt.st] in Dd. destruct (der_pos _ _ _ Dd) as (d1 & p1 & H1); [assert (Q := s2p); lra|rewrite Z by lia; reflexivity|].
destruct (cont_pos _ _ (C 1%nat ltac:(lia))) as (d2 & p2 & H2); [rewrite Z by lia; cbn [Alt.st]; lra|].
destruct (cont_pos _ _ (continuous_opp _ _ (C 4%nat ltac:(lia)))) as (d3 & p3 & H3); [unfold opp; simpl; rewrite Z by lia; cbn [Alt.st]; lra|]. destruct (cont_pos _ _ (continuous_opp _ _ (C 5%nat ltac:(lia)))) as (d4 & p4 & H4); [unfold opp; simpl; rewrite Z by lia; cbn [Alt.st]; lra|].
set (m := Rmin (Rmin d1 d2) (Rmin d3 d4)). assert (m1 := Rmin_l (Rmin d1 d2) (Rmin d3 d4)). assert (m2 := Rmin_r (Rmin d1 d2) (Rmin d3 d4)). assert (m3 := Rmin_l d1 d2). assert (m4 := Rmin_r d1 d2). assert (m5 := Rmin_l d3 d4). assert (m6 := Rmin_r d3 d4).
exists m. split; [unfold m; repeat apply Rmin_pos; lra|]. fold m in m1, m2. intros v Hv. assert (A : Rabs (v-0) < m) by (rewrite Rminus_0_r, Rabs_right; lra). specialize (H1 v ltac:(lra)). specialize (H2 v ltac:(lra)). specialize (H3 v ltac:(lra)). specialize (H4 v ltac:(lra)).
unfold opp in H3, H4; simpl in H3, H4. unfold ok. lra.
Qed.
Lemma stop x T : D x -> 0 < T -> (exists z, arc x z T /\ ok (z T)) \/ (exists x', fS x x') \/ (exists x', fX x x') \/ Oe x \/ Ie x.
Proof.
intros Dx T0. destruct (bound x T Dx T0) as (M & M0 & B0 & BM).
destruct (stay_or_leave 8 (V e) (OV e) ok ok_open (st x) M T T0 M0 B0) as [(z & k & kp & S & Z & O)|(z & k & U & kp & HU & S & Z & O & N)].
- intros z k kp S Z. now apply (ok_start x z k).
- intros S z k HS kp Sz Z O. now apply (BM S z k).
- left. exists z. split; [|apply O; lra]. split; [exact T0|]. split; [exists k; auto|]. split; [exact Z|intros; apply O; lra].
- right. assert (Az : arc x z U) by (split; [lra|]; split; [exists k; auto|]; auto). destruct (arc_end e x z U Az) as (c1 & c2 & c3 & c4).
  destruct (Req_dec (z U 0%nat) 0) as [H1|H1].
  + destruct (hit1 e x z U Dx Az H1) as (X2 & W1 & E2). assert (S2 := s2p).
    destruct (Req_dec (z U 4%nat) 0) as [H4|H4]; [assert (Q := away1 e He x z U Dx Az H4); lra|]. destruct (Req_dec (z U 5%nat) 0) as [H5|H5].
    * right; right; left. exists z, U. split; [exact Az|]. split; [lra|]. split; [exact H5|]. now apply (away2 e He x z U).
    * left. exists (z U 6%nat, z U 3%nat), z, U. split; [exact Az|]. split; [exact H1|]. split; [lra|]. split; [lra|reflexivity].
  + destruct (Req_dec (z U 1%nat) 0) as [H2|H2].
    * destruct (hit2 e x z U Dx Az H2) as (X1 & W2 & E1). assert (S2 := s2p).
      destruct (Req_dec (z U 5%nat) 0) as [H5|H5]; [assert (Q := away2 e He x z U Dx Az H5); lra|]. destruct (Req_dec (z U 4%nat) 0) as [H4|H4].
      -- right; right; right. exists z, U. split; [exact Az|]. split; [lra|]. split; [exact H4|]. now apply (away1 e He x z U).
      -- right; left. exists (z U 6%nat, z U 2%nat), z, U. split; [exact Az|]. split; [exact H2|]. split; [lra|]. split; [lra|reflexivity].
    * destruct (Req_dec (z U 5%nat) 0) as [H5|H5].
      -- right; right; left. exists z, U. split; [exact Az|]. split; [lra|]. split; [exact H5|]. now apply (away2 e He x z U).
      -- destruct (Req_dec (z U 4%nat) 0) as [H4|H4].
         ++ right; right; right. exists z, U. split; [exact Az|]. split; [lra|]. split; [exact H4|]. now apply (away1 e He x z U).
         ++ exfalso. apply N. unfold ok. lra.
Qed.

(* if no alternative happens, the arc continues for ever, and both electrons fall on the nucleus together *)
Section Ever.
Variable x : state.
Hypothesis Dx : D x.
Hypothesis Ev : forall T, 0 < T -> exists z, arc x z T /\ ok (z T).
Lemma ev_ok z T u : arc x z T -> ok (z T) -> 0 < u <= T -> ok (z u).
Proof. intros (_ & _ & _ & O) OT Hu. destruct (Req_dec u T) as [->|N]; [exact OT|apply O; lra]. Qed.
(* the electron 2 falls and the electron 1 stays at a distance : impossible *)
Lemma no_fall2 z0 T0 al : arc x z0 T0 -> ok (z0 T0) -> z0 T0 3%nat < 0 -> 0 < al -> (forall z T, arc x z T -> ok (z T) -> T0 <= T -> al <= z T 6%nat*z T 0%nat) -> False.
Proof.
intros A0 O0 W0 Hal Ga. destruct (arc_reg e x z0 T0 Dx A0) as (k0 & k0p & S0 & I0 & P0). assert (T0p : 0 < T0) by apply A0. assert (O0' := O0). destruct O0 as (o1 & o2 & o3 & o4). assert (Pz := P0 T0 ltac:(lra)).
assert (b0p : 0 < z0 T0 6%nat*z0 T0 1%nat) by (now apply Rmult_lt_0_compat). assert (pp : 0 < - p2 z0 T0). { assert (E : z0 T0 3%nat = p2 z0 T0*(z0 T0 6%nat*z0 T0 1%nat)) by (unfold p2; field; lra). nra. }
destruct (fall e He al (z0 T0 6%nat*z0 T0 1%nat) (- p2 z0 T0) Hal b0p pp) as (C & Cp & F). destruct (Ev (T0+C+1) ltac:(lra)) as (z & Az & Oz). destruct (arc_reg e x z _ Dx Az) as (k & kp & S & I & P).
assert (Ag := agree e x z0 T0 z (T0+C+1) A0 Az ltac:(lra) T0 ltac:(lra)). specialize (F z (-k) (T0+C+1+k) T0 (T0+C+1) S I P ltac:(lra) ltac:(lra) ltac:(lra)).
assert (T0+C+1-T0 <= C); [|lra]. apply F.
- intros u Hu. apply (ev_ok z (T0+C+1)); auto; lra.
- intros u Hu. apply Ga; [apply (arc_cut e x z (T0+C+1)); [exact Az|lra]|apply (ev_ok z (T0+C+1)); auto; lra|lra].
- rewrite <- !Ag by lia. lra.
- unfold p2. rewrite <- !Ag by lia. unfold p2. lra.
Qed.
Lemma no_fall1 z0 T0 al : arc x z0 T0 -> ok (z0 T0) -> z0 T0 2%nat < 0 -> 0 < al -> (forall z T, arc x z T -> ok (z T) -> T0 <= T -> al <= z T 6%nat*z T 1%nat) -> False.
Proof.
intros A0 O0 W0 Hal Ga. destruct (arc_reg e x z0 T0 Dx A0) as (k0 & k0p & S0 & I0 & P0). assert (T0p : 0 < T0) by apply A0. assert (O0' := O0). destruct O0 as (o1 & o2 & o3 & o4). assert (Pz := P0 T0 ltac:(lra)).
assert (b0p : 0 < z0 T0 6%nat*z0 T0 0%nat) by (now apply Rmult_lt_0_compat). assert (pp : 0 < - p1 z0 T0). { assert (E : z0 T0 2%nat = p1 z0 T0*(z0 T0 6%nat*z0 T0 0%nat)) by (unfold p1; field; lra). nra. }
destruct (fall e He al (z0 T0 6%nat*z0 T0 0%nat) (- p1 z0 T0) Hal b0p pp) as (C & Cp & F). destruct (Ev (T0+C+1) ltac:(lra)) as (z & Az & Oz). destruct (arc_reg e x z _ Dx Az) as (k & kp & S & I & P).
assert (Ag := agree e x z0 T0 z (T0+C+1) A0 Az ltac:(lra) T0 ltac:(lra)).
specialize (F (fun u => exch (z u)) (-k) (T0+C+1+k) T0 (T0+C+1) (exch_sol e z _ _ S) (fun u Hu => exch_inv e _ (I u Hu)) P ltac:(lra) ltac:(lra) ltac:(lra)).
assert (T0+C+1-T0 <= C); [|lra]. apply F.
- intros u Hu. apply ok_exch. apply (ev_ok z (T0+C+1)); auto; lra.
- intros u Hu. cbn [exch]. apply Ga; [apply (arc_cut e x z (T0+C+1)); [exact Az|lra]|apply (ev_ok z (T0+C+1)); auto; lra|lra].
- cbn [exch]. rewrite <- !Ag by lia. lra.
- unfold p2. cbn [exch]. rewrite <- !Ag by lia. unfold p1. lra.
Qed.
(* the sign of the speeds later *)
Lemma later z0 T0 z T : arc x z0 T0 -> ok (z0 T0) -> arc x z T -> ok (z T) -> T0 <= T -> (z0 T0 2%nat < 0 -> z T 2%nat < 0) /\ (z0 T0 3%nat < 0 -> z T 3%nat < 0).
Proof.
intros A0 O0 Az Oz L. destruct (arc_reg e x z T Dx Az) as (k & kp & S & I & P). assert (T0p : 0 < T0) by apply A0. assert (Ag := agree e x z0 T0 z T A0 Az L T0 ltac:(lra)). rewrite !Ag by lia.
split; intros W; [apply (w1_stays e He z (-k) (T+k) S I P T0 T); auto; try lra|apply (w2_stays e He z (-k) (T+k) S I P T0 T); auto; try lra]; intros u Hu; destruct (ev_ok z T u Az Oz ltac:(lra)) as (? & ? & _); assumption.
Qed.
(* the distances, when the speeds have a sign *)
Lemma a_down z0 T0 z T : arc x z0 T0 -> arc x z T -> ok (z T) -> T0 <= T -> (forall u, T0 <= u <= T -> z u 2%nat <= 0) -> z T 6%nat*z T 0%nat <= z0 T0 6%nat*z0 T0 0%nat.
Proof.
intros A0 Az Oz L W. destruct (arc_reg e x z T Dx Az) as (k & kp & S & I & P). assert (T0p : 0 < T0) by apply A0. rewrite !(agree e x z0 T0 z T A0 Az L T0 ltac:(lra)) by lia. apply Ropp_le_cancel.
apply (incr (fun u => - (z u 6%nat*z u 0%nat)) (fun u => - (z u 6%nat*z u 1%nat^2*z u 2%nat)) T0 T L).
- intros v Hv. apply (is_derive_opp (fun u => z u 6%nat*z u 0%nat)). apply (da e z (-k) (T+k) S I). lra.
- intros v Hv. apply (continuous_opp (fun u => z u 6%nat*z u 0%nat)). eapply der_cont. apply (da e z (-k) (T+k) S I). lra.
- intros v Hv. assert (Pv := P v ltac:(lra)). specialize (W v ltac:(lra)). assert (0 <= z v 6%nat*z v 1%nat^2) by posm. nra.
Qed.
Lemma a_up z0 T0 z T : arc x z0 T0 -> arc x z T -> ok (z T) -> T0 <= T -> (forall u, T0 <= u <= T -> 0 <= z u 2%nat) -> z0 T0 6%nat*z0 T0 0%nat <= z T 6%nat*z T 0%nat.
Proof.
intros A0 Az Oz L W. destruct (arc_reg e x z T Dx Az) as (k & kp & S & I & P). assert (T0p : 0 < T0) by apply A0. rewrite !(agree e x z0 T0 z T A0 Az L T0 ltac:(lra)) by lia.
apply (incr (fun u => z u 6%nat*z u 0%nat) (fun u => z u 6%nat*z u 1%nat^2*z u 2%nat) T0 T L).
- intros v Hv. apply (da e z (-k) (T+k) S I). lra.
- intros v Hv. eapply der_cont. apply (da e z (-k) (T+k) S I). lra.
- intros v Hv. assert (Pv := P v ltac:(lra)). specialize (W v ltac:(lra)). posm.
Qed.
Lemma b_up z0 T0 z T : arc x z0 T0 -> arc x z T -> ok (z T) -> T0 <= T -> (forall u, T0 <= u <= T -> 0 <= z u 3%nat) -> z0 T0 6%nat*z0 T0 1%nat <= z T 6%nat*z T 1%nat.
Proof.
intros A0 Az Oz L W. destruct (arc_reg e x z T Dx Az) as (k & kp & S & I & P). assert (T0p : 0 < T0) by apply A0. rewrite !(agree e x z0 T0 z T A0 Az L T0 ltac:(lra)) by lia.
apply (incr (fun u => z u 6%nat*z u 1%nat) (fun u => z u 6%nat*z u 0%nat^2*z u 3%nat) T0 T L).
- intros v Hv. apply (db e z (-k) (T+k) S I). lra.
- intros v Hv. eapply der_cont. apply (db e z (-k) (T+k) S I). lra.
- intros v Hv. assert (Pv := P v ltac:(lra)). specialize (W v ltac:(lra)). posm.
Qed.
(* both electrons go away for ever : impossible *)
Lemma no_out : (forall z T, arc x z T -> ok (z T) -> 0 <= z T 2%nat /\ 0 <= z T 3%nat) -> False.
Proof.
intros W. destruct (Ev 1 ltac:(lra)) as (z0 & A0 & O0). destruct (arc_reg e x z0 1 Dx A0) as (k0 & k0p & S0 & I0 & P0). assert (Pz := P0 1 ltac:(lra)). destruct O0 as (o1 & o2 & o3 & o4) eqn:Eo.
assert (ap : 0 < z0 1 6%nat*z0 1 0%nat) by (now apply Rmult_lt_0_compat). assert (bp : 0 < z0 1 6%nat*z0 1 1%nat) by (now apply Rmult_lt_0_compat).
set (Q1 := Rmax 1 (p1 z0 1)). set (Q2 := Rmax 1 (p2 z0 1)). assert (q1 := Rmax_l 1 (p1 z0 1)). assert (q1' := Rmax_r 1 (p1 z0 1)). assert (q2 := Rmax_l 1 (p2 z0 1)). assert (q2' := Rmax_r 1 (p2 z0 1)). fold Q1 in q1, q1'. fold Q2 in q2, q2'.
destruct (out1 e He (z0 1 6%nat*z0 1 1%nat) Q1 bp ltac:(lra)) as (C1 & C1p & F1). destruct (out1 e He (z0 1 6%nat*z0 1 0%nat) Q2 ap ltac:(lra)) as (C2 & C2p & F2).
destruct (Ev (1+C1+C2+1) ltac:(lra)) as (z & Az & Oz). set (T := 1+C1+C2+1) in *. destruct (arc_reg e x z T Dx Az) as (k & kp & S & I & P). assert (TT : 1 <= T) by (unfold T; lra).
assert (Ag := agree e x z0 1 z T A0 Az TT 1 ltac:(lra)).
assert (OO : forall u, 1 <= u <= T -> ok (z u) /\ 0 <= z u 2%nat /\ 0 <= z u 3%nat).
{ intros u Hu. assert (Ou := ev_ok z T u Az Oz ltac:(lra)). split; [exact Ou|]. apply (W z u); [apply (arc_cut e x z T u Az); lra|exact Ou]. }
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
Lemma ever_triple : Tr x.
Proof.
intros eta Heta. destruct (classic (exists z U, arc x z U /\ ok (z U) /\ z U 6%nat < eta /\ z U 2%nat < 0 /\ z U 3%nat < 0)) as [Y|N]; [exact Y|exfalso].
assert (Big : forall z U, arc x z U -> ok (z U) -> z U 2%nat < 0 -> z U 3%nat < 0 -> eta <= z U 6%nat). { intros z U A O W1 W2. destruct (Rle_dec eta (z U 6%nat)) as [L|L]; [exact L|exfalso]. apply N. exists z, U. split; [exact A|]. split; [exact O|]. split; [lra|]. split; assumption. }
destruct (classic (exists z T, arc x z T /\ ok (z T) /\ z T 2%nat < 0)) as [(z1 & T1 & A1 & O1 & W1)|N1]; destruct (classic (exists z T, arc x z T /\ ok (z T) /\ z T 3%nat < 0)) as [(z2 & T2 & A2 & O2 & W2)|N2].
- (* both fall *)
  set (Tm := Rmax T1 T2). assert (t1 := Rmax_l T1 T2). assert (t2 := Rmax_r T1 T2). fold Tm in t1, t2. assert (T1p : 0 < T1) by apply A1.
  destruct (Ev Tm ltac:(lra)) as (zm & Am & Om).
  assert (Neg : forall z T, arc x z T -> ok (z T) -> Tm <= T -> z T 2%nat < 0 /\ z T 3%nat < 0). { intros z T A O L. split; [apply (later z1 T1 z T); auto; lra|apply (later z2 T2 z T); auto; lra]. }
  destruct (Neg zm Tm Am Om ltac:(lra)) as (M1 & M2).
  destruct (classic (exists z T, arc x z T /\ ok (z T) /\ Tm <= T /\ z T 6%nat*z T 0%nat < eta/2)) as [(z3 & T3 & A3 & O3 & L3 & S3)|N3].
  + destruct (Neg z3 T3 A3 O3 L3) as (W3 & _). apply (no_fall1 z3 T3 (eta/2) A3 O3 W3 ltac:(lra)). intros z T A O L. destruct (Neg z T A O ltac:(lra)) as (w1 & w2). assert (G := Big z T A O w1 w2).
    assert (Dn : z T 6%nat*z T 0%nat <= z3 T3 6%nat*z3 T3 0%nat).
    { apply (a_down z3 T3 z T A3 A O L). intros u Hu. assert (T3p : 0 < T3) by apply A3. assert (Ou := ev_ok z T u A O ltac:(lra)). destruct (Neg z u (arc_cut e x z T u A ltac:(lra)) Ou ltac:(lra)). lra. }
    destruct O as (o1 & o2 & _). destruct (arc_reg e x z T Dx A) as (k & kp & _ & I & P). assert (T3p : 0 < T3) by apply A3. destruct (I T ltac:(lra)) as (I1 & _). assert (PT := P T ltac:(lra)).
    assert (1 <= z T 0%nat + z T 1%nat) by nra. nra.
  + apply (no_fall2 zm Tm (eta/2) Am Om M2 ltac:(lra)). intros z T A O L. destruct (Rle_dec (eta/2) (z T 6%nat*z T 0%nat)) as [H|H]; [exact H|exfalso]. apply N3. exists z, T. split; [exact A|]. split; [exact O|]. split; [exact L|lra].
- (* 1 falls, 2 goes away *)
  destruct (O1) as (o1 & o2 & _). destruct (arc_reg e x z1 T1 Dx A1) as (k & kp & _ & I & P). assert (T1p : 0 < T1) by apply A1. assert (PT := P T1 ltac:(lra)).
  apply (no_fall1 z1 T1 (z1 T1 6%nat*z1 T1 1%nat) A1 O1 W1 ltac:(now apply Rmult_lt_0_compat)). intros z T A O L. apply (b_up z1 T1 z T A1 A O L). intros u Hu.
  destruct (Rle_dec 0 (z u 3%nat)) as [H|H]; [exact H|exfalso]. apply N2. exists z, u. split; [apply (arc_cut e x z T u A); lra|]. split; [apply (ev_ok z T u A O); lra|lra].
- destruct (O2) as (o1 & o2 & _). destruct (arc_reg e x z2 T2 Dx A2) as (k & kp & _ & I & P). assert (T2p : 0 < T2) by apply A2. assert (PT := P T2 ltac:(lra)).
  apply (no_fall2 z2 T2 (z2 T2 6%nat*z2 T2 0%nat) A2 O2 W2 ltac:(now apply Rmult_lt_0_compat)). intros z T A O L. apply (a_up z2 T2 z T A2 A O L). intros u Hu.
  destruct (Rle_dec 0 (z u 2%nat)) as [H|H]; [exact H|exfalso]. apply N1. exists z, u. split; [apply (arc_cut e x z T u A); lra|]. split; [apply (ev_ok z T u A O); lra|lra].
- apply no_out. intros z T A O. split; [destruct (Rle_dec 0 (z T 2%nat)) as [H|H]; [exact H|exfalso; apply N1; exists z, T; split; [exact A|split; [exact O|lra]]]|destruct (Rle_dec 0 (z T 3%nat)) as [H|H]; [exact H|exfalso; apply N2; exists z, T; split; [exact A|split; [exact O|lra]]]].
Qed.
End Ever.
Theorem five x : D x -> (exists x', fS x x') \/ (exists x', fX x x') \/ Oe x \/ Ie x \/ Tr x.
Proof.
intros Dx. destruct (classic ((exists x', fS x x') \/ (exists x', fX x x') \/ Oe x \/ Ie x)) as [Y|N]; [tauto|]. right; right; right; right. apply ever_triple; [exact Dx|]. intros T T0.
destruct (stop x T Dx T0) as [Y|Y]; [exact Y|tauto].
Qed.
End Five.
