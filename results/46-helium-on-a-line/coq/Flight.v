(* Between two hits of a physical motion : an arc of the regular equations, from state to state. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Run Rev Open Alg Grow Phys. Require Motion. Open Scope R_scope.

Section Flight.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Notation Fo := (Motion.Fo e).
Notation run := (run e). Notation adm := (adm e). Notation newt := (newt e).
Notation D := (D e). Notation arc := (arc e). Notation st := (st e). Notation fS := (fS e). Notation fX := (fX e).

Definition bk (f : R -> R) t := f (-t).
Definition mbk (f : R -> R) t := - f (-t).
Lemma dneg t : is_derive (fun t : R => - t) t (-1). Proof. auto_derive; [exact I|ring]. Qed.
Lemma dbk f t l : is_derive f (-t) l -> is_derive (bk f) t (-l).
Proof. intros H. assert (K := is_derive_comp f (fun t : R => - t) t l (-1) H (dneg t)). replace (-l) with (scal (-1) l); [exact K|]. unfold scal; simpl; unfold mult; simpl. ring. Qed.
Lemma dmbk f t l : is_derive f (-t) l -> is_derive (mbk f) t l.
Proof. intros H. assert (K := is_derive_opp _ _ _ (dbk f t l H)). replace l with (opp (-l)); [exact K|]. unfold opp; simpl. ring. Qed.
Lemma cneg t : continuous (fun t : R => - t) t. Proof. exact (der_cont _ _ _ (dneg t)). Qed.
Lemma cbk f t : continuous f (-t) -> continuous (bk f) t.
Proof. intros H. exact (continuous_comp (fun t : R => -t) f t (cneg t) H). Qed.
Lemma cmbk f t : continuous f (-t) -> continuous (mbk f) t.
Proof. intros H. exact (continuous_opp (bk f) t (cbk f t H)). Qed.
Lemma newt_bk f f1 g g1 t : newt f f1 g g1 (-t) -> newt (bk f) (mbk f1) (bk g) (mbk g1) t.
Proof.
intros (F & G & D1 & D2 & D3 & D4 & E1 & E2 & En). split; [exact F|]. split; [exact G|]. split; [exact (dbk f t _ D1)|]. split; [exact (dmbk f1 t _ D2)|]. split; [exact (dbk g t _ D3)|]. split; [exact (dmbk g1 t _ D4)|].
unfold bk, mbk. replace ((- f1 (-t))^2) with (f1 (-t)^2) by ring. replace ((- g1 (-t))^2) with (g1 (-t)^2) by ring. auto.
Qed.
Definition shi (z : nat -> R) (c : R) (i : nat) : R := match i with 7%nat => z 7%nat + c | _ => z i end.
Lemma shi_sol z A B T c : Sol z A B -> Sol (fun u => shi (z (u-T)) c) (A+T) (B+T).
Proof.
intros S. assert (S' := sol_shift 8 (V e) z A B (-T) S). intros u Hu i Hi. specialize (S' u ltac:(lra) i Hi). cbv beta in S'. unfold Rminus.
do 7 (destruct i as [|i]; [exact S'|]). destruct i as [|i]; [|lia]. evar_last; [exact (is_derive_plus (fun u => z (u + -T) 7%nat) (fun _ => c) u _ _ S' (is_derive_const c u))|unfold plus, zero; simpl; ring].
Qed.
Lemma shi_ok z c : ok z -> ok (shi z c). Proof. intros H; exact H. Qed.
(* state at a hit made by the other electron : g distance, g1 speed *)
Definition sta (r p : R) : state := (sqrt r, sqrt r*p).

Lemma rr1_0 (z : R -> nat -> R) u : 0 < z u 6%nat -> rr1 z u = 0 -> z u 0%nat = 0.
Proof. intros P H. unfold rr1 in H. assert (K : z u 6%nat*z u 0%nat = 0) by (destruct (Req_dec (z u 6%nat*z u 0%nat) 0) as [E|N]; [exact E|exfalso; exact (pow_nonzero _ 2 N H)]). apply Rmult_integral in K. destruct K; [lra|assumption]. Qed.
Lemma rr2_0 (z : R -> nat -> R) u : 0 < z u 6%nat -> rr2 z u = 0 -> z u 1%nat = 0.
Proof. intros P H. unfold rr2 in H. assert (K : z u 6%nat*z u 1%nat = 0) by (destruct (Req_dec (z u 6%nat*z u 1%nat) 0) as [E|N]; [exact E|exfalso; exact (pow_nonzero _ 2 N H)]). apply Rmult_integral in K. destruct K; [lra|assumption]. Qed.
Lemma end1 (z : R -> nat -> R) U r p : 0 < z U 6%nat -> z U 1%nat = 1 -> rr2 z U = r -> pp2 z U = p -> z U 6%nat = sqrt r /\ z U 3%nat = sqrt r*p.
Proof. intros P X R1 P1. unfold rr2, pp2 in *. rewrite X in *. rewrite Rmult_1_r in *. assert (E : z U 6%nat = sqrt r) by (rewrite <- R1, sqrt_pow2; lra). split; [exact E|]. rewrite <- E, <- P1. field. lra. Qed.
Lemma end2 (z : R -> nat -> R) U r p : 0 < z U 6%nat -> z U 0%nat = 1 -> rr1 z U = r -> pp1 z U = p -> z U 6%nat = sqrt r /\ z U 2%nat = sqrt r*p.
Proof. intros P X R1 P1. unfold rr1, pp1 in *. rewrite X in *. rewrite Rmult_1_r in *. assert (E : z U 6%nat = sqrt r) by (rewrite <- R1, sqrt_pow2; lra). split; [exact E|]. rewrite <- E, <- P1. field. lra. Qed.
Lemma e2_neg r p : 0 < r -> p^2/2 - /r < 0 -> (sqrt r*p)^2/2 - 1 < 0.
Proof. intros H E. replace ((sqrt r*p)^2) with (sqrt r^2*p^2) by ring. rewrite sq by lra. replace (r*p^2/2-1) with (r*(p^2/2-/r)) by (field; lra). nra. Qed.

Variables (f f1 g g1 : R -> R) (a b : R).
Hypothesis ab : a < b. Hypothesis Nw : forall t, a < t < b -> newt f f1 g g1 t.
Hypothesis Cfa : continuous f a. Hypothesis Cga : continuous g a. Hypothesis Cfb : continuous f b. Hypothesis Cgb : continuous g b.
Hypothesis Fa : f a = 0. Hypothesis Ga : 0 < g a. Hypothesis Cg1a : continuous g1 a. Hypothesis Ea : g1 a^2/2 - /g a < 0.
Hypothesis Hb : 0 <= f b /\ 0 <= g b /\ 0 < f b + g b /\ (f b = 0 \/ g b = 0).
Hypothesis Cf1b : 0 < f b -> continuous f1 b /\ f1 b^2/2 - /f b < 0. Hypothesis Cg1b : 0 < g b -> continuous g1 b /\ g1 b^2/2 - /g b < 0.

Theorem flight_arc : D (sta (g a) (g1 a)) /\ exists z U, arc (sta (g a) (g1 a)) z U /\ z U 7%nat = b - a /\ (forall u, 0 <= u <= U -> rr1 z u = f (a + z u 7%nat) /\ rr2 z u = g (a + z u 7%nat)) /\
  z U 4%nat < 0 /\ z U 5%nat < 0 /\ (f b = 0 -> z U 0%nat = 0 /\ sta (g b) (g1 b) = (z U 6%nat, z U 3%nat)) /\ (g b = 0 -> z U 1%nat = 0 /\ sta (f b) (f1 b) = (z U 6%nat, z U 2%nat)).
Proof.
set (t0 := (a+b)/2). assert (t0a : a < t0 < b) by (unfold t0; lra).
destruct (reach_b e He f f1 g g1 t0 b ltac:(lra) (fun t Ht => Nw t ltac:(lra)) Cfb Cgb Hb (fun h => proj1 (Cf1b h)) (fun h => proj1 (Cg1b h))) as (z1 & U1 & A1 & NO1 & T1 & S1 & R1 & R1' & P1 & P1').
assert (ra : - - a = a) by ring. assert (r0 : - - t0 = t0) by ring.
assert (NR : forall t, -t0 <= t < -a -> newt (bk f) (mbk f1) (bk g) (mbk g1) t) by (intros t Ht; apply newt_bk, Nw; lra).
assert (CR1 : continuous (bk f) (-a)) by (apply cbk; rewrite ra; exact Cfa). assert (CR2 : continuous (bk g) (-a)) by (apply cbk; rewrite ra; exact Cga).
assert (v1 : bk f (-a) = 0) by (unfold bk; rewrite ra; exact Fa). assert (v2 : bk g (-a) = g a) by (unfold bk; now rewrite ra). assert (v3 : mbk g1 (-a) = - g1 a) by (unfold mbk; now rewrite ra).
assert (HR : 0 <= bk f (-a) /\ 0 <= bk g (-a) /\ 0 < bk f (-a) + bk g (-a) /\ (bk f (-a) = 0 \/ bk g (-a) = 0)) by (rewrite v1, v2; repeat split; try lra; now left).
assert (CR3 : 0 < bk f (-a) -> continuous (mbk f1) (-a)) by (rewrite v1; lra). assert (CR4 : 0 < bk g (-a) -> continuous (mbk g1) (-a)) by (intros _; apply cmbk; rewrite ra; exact Cg1a).
destruct (reach_b e He (bk f) (mbk f1) (bk g) (mbk g1) (-t0) (-a) ltac:(lra) NR CR1 CR2 HR CR3 CR4) as (z2 & U2 & A2 & NO2 & T2 & S2 & R2 & R2' & P2 & P2').
assert (Ad1 : adm (rg f f1 g g1 t0)) by (apply rg_adm, Nw; exact t0a). assert (Ad2 : adm (rg (bk f) (mbk f1) (bk g) (mbk g1) (-t0))) by (apply rg_adm, NR; lra).
destruct (run_reg e _ z1 U1 Ad1 A1) as (k1 & kp1 & Sz1 & I1 & H1). destruct (run_reg e _ z2 U2 Ad2 A2) as (k2 & kp2 & Sz2 & I2 & H2).
assert (Up1 : 0 < U1) by apply A1. assert (Up2 : 0 < U2) by apply A2. set (c := z2 U2 7%nat). assert (Ec : c = t0 - a) by (unfold c; lra).
set (y := fun u => back (z2 (U2-u)) c). set (w := fun u => shi (z1 (u-U2)) c). set (k := Rmin k1 k2). assert (m1 := Rmin_l k1 k2). assert (m2 := Rmin_r k1 k2). assert (kp : 0 < k) by (now apply Rmin_pos). fold k in m1, m2.
assert (Sy : Sol y (-k) (U2+k)) by (apply (sol_inc 8 (V e) y (U2-(U2+k2)) (U2-(-k2))); [lra|lra|exact (back_sol e z2 (-k2) (U2+k2) U2 c Sz2)]).
assert (Sw : Sol w (U2-k) (U2+U1+k)) by (apply (sol_inc 8 (V e) w (-k1+U2) (U1+k1+U2)); [lra|lra|exact (shi_sol z1 (-k1) (U1+k1) U2 c Sz1)]).
assert (Em : forall i, (i < 8)%nat -> y U2 i = w U2 i).
{ assert (Z1 : forall i, (i < 8)%nat -> z1 0 i = rg f f1 g g1 t0 i) by apply A1. assert (Z2 : forall i, (i < 8)%nat -> z2 0 i = rg (bk f) (mbk f1) (bk g) (mbk g1) (-t0) i) by apply A2.
  unfold y, w. rewrite Rminus_eq_0 by reflexivity. apply all8; cbn [back shi]; rewrite Z1, Z2 by lia; cbn [rg]; unfold bk, mbk; rewrite ?r0; try reflexivity; try ring; unfold Rdiv; f_equal; f_equal; f_equal; ring. }
set (Z := glue y w U2). assert (SZ : Sol Z (-k) (U2+U1+k)) by (apply (glue_sol 8 (V e) (OV e) y w U2 (-k) (U2+U1+k) k kp); [lra|exact Sy|exact Sw|exact Em]).
assert (Zl : forall u, u <= U2 -> Z u = y u) by (intros u Hu; unfold Z, glue; destruct (Rle_dec u U2); [reflexivity|lra]). assert (Zr : forall u, U2 < u -> Z u = w u) by (intros u Hu; unfold Z, glue; destruct (Rle_dec u U2); [lra|reflexivity]).
(* the state at a *)
assert (P6 := H2 U2 ltac:(lra)). assert (IU := I2 U2 ltac:(lra)). rewrite v1 in R2. rewrite v2 in R2'. assert (X0 := rr1_0 z2 U2 P6 R2). destruct (run_hit1 e _ z2 U2 Ad2 A2 X0) as (X1 & W1 & E2).
assert (P2s : pp2 z2 U2 = - g1 a) by (rewrite <- v3; apply P2'; rewrite v2; exact Ga). destruct (end1 z2 U2 (g a) (- g1 a) P6 X1 R2' P2s) as (Q6 & Q3).
assert (St : forall i, (i < 8)%nat -> Z 0 i = st (sta (g a) (g1 a)) i).
{ rewrite Zl by lra. unfold y. replace (U2-0) with U2 by ring. destruct IU as (i1 & i2 & i3 & i4). assert (e2v : z2 U2 5%nat = e2 (sta (g a) (g1 a))) by (rewrite E2, Q3; unfold e2, sta; cbn [fst snd]; field).
  apply all8; cbn [back Alt.st]; [exact X0|exact X1|rewrite W1; ring|unfold sta; cbn [snd]; rewrite Q3; ring| |exact e2v|unfold sta; cbn [fst]; exact Q6|unfold c; ring].
  unfold Alt.e1. rewrite <- e2v. unfold sta; cbn [fst]. rewrite <- Q6. lra. }
assert (s2p' := s2p). assert (D4 : z2 U2 4%nat < 0). { destruct (run_end e _ z2 U2 A2) as (_ & _ & [L|L] & _); [exact L|]. assert (Q := run_away1 e He _ z2 U2 Ad2 A2 L). lra. }
assert (Dx : D (sta (g a) (g1 a))).
{ split; [apply sqrt_lt_R0; exact Ga|]. split; [|apply e2_neg; assumption]. assert (Q := St 4%nat ltac:(lia)). cbn [Alt.st] in Q. rewrite <- Q, Zl by lra. unfold y. cbn [back]. replace (U2-0) with U2 by ring. exact D4. }
split; [exact Dx|]. exists Z, (U2+U1).
assert (AZ : arc (sta (g a) (g1 a)) Z (U2+U1)).
{ split; [lra|]. split; [exists k; split; [exact kp|exact SZ]|]. split; [exact St|]. intros u Hu. destruct (Rle_dec u U2) as [L|L].
  - rewrite Zl by exact L. unfold y. apply ok_back. destruct (Req_dec u U2) as [->|N]; [|apply A2; lra]. rewrite Rminus_eq_0 by reflexivity. apply (ok_ext (rg (bk f) (mbk f1) (bk g) (mbk g1) (-t0))); [intros i Hi; symmetry; now apply A2|apply Ad2].
  - rewrite Zr by lra. unfold w. apply shi_ok. apply A1. lra. }
split; [exact AZ|]. assert (ZU : Z (U2+U1) = shi (z1 U1) c) by (rewrite Zr by lra; unfold w; f_equal; f_equal; ring).
split; [rewrite ZU; cbn [shi]; lra|]. split.
{ intros u Hu. destruct (Rle_dec u U2) as [L|L].
  - assert (T : a + Z u 7%nat = - (-t0 + z2 (U2-u) 7%nat)) by (rewrite Zl by exact L; unfold y; cbn [back]; lra). rewrite T. assert (E1 : rr1 Z u = rr1 z2 (U2-u)) by (unfold rr1; rewrite Zl by exact L; reflexivity). assert (E3 : rr2 Z u = rr2 z2 (U2-u)) by (unfold rr2; rewrite Zl by exact L; reflexivity). rewrite E1, E3.
    destruct (Req_dec u 0) as [->|N]; [|exact (conj (proj1 (S2 (U2-u) ltac:(lra))) (proj1 (proj2 (S2 (U2-u) ltac:(lra)))))]. replace (U2-0) with U2 by ring. rewrite T2, ra, R2, R2', Fa. now split.
  - assert (T : a + Z u 7%nat = t0 + z1 (u-U2) 7%nat) by (rewrite Zr by lra; unfold w; cbn [shi]; lra). rewrite T. assert (E1 : rr1 Z u = rr1 z1 (u-U2)) by (unfold rr1; rewrite Zr by lra; reflexivity). assert (E3 : rr2 Z u = rr2 z1 (u-U2)) by (unfold rr2; rewrite Zr by lra; reflexivity). rewrite E1, E3.
    destruct (Req_dec u (U2+U1)) as [->|N]; [|exact (conj (proj1 (S1 (u-U2) ltac:(lra))) (proj1 (proj2 (S1 (u-U2) ltac:(lra)))))]. replace (U2+U1-U2) with U1 by ring. rewrite T1. now split. }
rewrite ZU. cbn [shi]. assert (P6' := H1 U1 ltac:(lra)). destruct (run_end e _ z1 U1 A1) as (_ & _ & L4 & L5). destruct Hb as (B1 & B2 & B3 & B4).
destruct B4 as [B4|B4].
- assert (Gb : 0 < g b) by lra. destruct (Cg1b Gb) as (Cg & Eg). rewrite B4 in R1. assert (Y0 := rr1_0 z1 U1 P6' R1). destruct (run_hit1 e _ z1 U1 Ad1 A1 Y0) as (Y1 & V1 & F2). destruct (end1 z1 U1 (g b) (g1 b) P6' Y1 R1' (P1' Gb)) as (q6 & q3).
  split; [destruct L4 as [L4|L4]; [exact L4|]; assert (Q := run_away1 e He _ z1 U1 Ad1 A1 L4); lra|]. split; [rewrite F2, q3; now apply e2_neg|]. split; [intros _; split; [exact Y0|]; unfold sta; now rewrite q6, q3|intros K; lra].
- assert (Fb : 0 < f b) by lra. destruct (Cf1b Fb) as (Cf & Ef). rewrite B4 in R1'. assert (Y0 := rr2_0 z1 U1 P6' R1'). destruct (run_hit2 e _ z1 U1 Ad1 A1 Y0) as (Y1 & V1 & F2). destruct (end2 z1 U1 (f b) (f1 b) P6' Y1 R1 (P1 Fb)) as (q6 & q2).
  split; [rewrite F2, q2; now apply e2_neg|]. split; [destruct L5 as [L5|L5]; [exact L5|]; assert (Q := run_away2 e He _ z1 U1 Ad1 A1 L5); lra|]. split; [intros K; lra|intros _; split; [exact Y0|]; unfold sta; now rewrite q6, q2].
Qed.

End Flight.
