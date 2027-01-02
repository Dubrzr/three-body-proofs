(* For every list of hits, a motion which follows it. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Run Rev Open Curve Exist Limit Uniq Alg Grow Phys Flight Atom One Clock Regular. Require Motion. Open Scope R_scope.

Section Build.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Notation D := (D e). Notation arc := (arc e). Notation st := (st e). Notation fl := (fl e). Notation path := (path e). Notation ork := (ork e).
Notation good := (good e).
Notation mot := (motion 1 e (-1)).

Lemma arc_good x z U : D x -> arc x z U -> exists k, 0 < k /\ good z (-k) (U+k).
Proof. intros Dx A. destruct (arc_reg e x z U Dx A) as (k & kp & S & I & P). exists k. split; [exact kp|]. split; [exact S|split; assumption]. Qed.
Lemma arc_0 x z U i : arc x z U -> (i < 8)%nat -> z 0 i = st x i. Proof. intros (_ & _ & Z & _) Hi. now apply Z. Qed.
Lemma arc_clock x z U : D x -> arc x z U -> z 0 7%nat = 0 /\ forall u v, 0 <= u -> u < v -> v <= U -> z u 7%nat < z v 7%nat.
Proof. intros Dx A. split; [exact (arc_0 x z U 7 A ltac:(lia))|]. destruct (arc_good x z U Dx A) as (k & kp & G). intros u v a b c. apply (clock_lt e z (-k) (U+k) u v G); lra. Qed.
(* an electron at the distance fst x^2 needs some time to reach the nucleus *)
Lemma long x z U : D x -> arc x z U -> z U 1%nat = 0 -> fst x^3/3 <= z U 7%nat.
Proof.
intros Dx A Z1. assert (U0 : 0 < U) by apply A. destruct (arc_good x z U Dx A) as (k & kp & (S & I & P)).
assert (K : (z 0 6%nat*z 0 1%nat)^3 + 3*z 0 7%nat <= (z U 6%nat*z U 1%nat)^3 + 3*z U 7%nat).
{ assert (Dt : forall u, 0 <= u <= U -> is_derive (fun u => (z u 6%nat*z u 1%nat)^3 + 3*z u 7%nat) u (3*z u 6%nat^3*z u 0%nat^2*z u 1%nat^2*(z u 3%nat+2))).
  { intros u Hu. assert (D1 := db e z (-k) (U+k) S I u ltac:(lra)). assert (D7 := dt e z (-k) (U+k) u S ltac:(lra)). evar_last; [exact (is_derive_plus _ _ u _ _ (is_derive_pow _ 3 u _ D1) (is_derive_scal _ u 3 _ D7))|]. unfold plus; simpl. ring. }
  apply (incr (fun u => (z u 6%nat*z u 1%nat)^3 + 3*z u 7%nat) (fun u => 3*z u 6%nat^3*z u 0%nat^2*z u 1%nat^2*(z u 3%nat+2)) 0 U); [lra|intros u Hu; apply Dt; lra|intros u Hu; exact (der_cont _ _ _ (Dt u Hu))|].
  intros u Hu. destruct A as (_ & _ & _ & O). destruct (O u Hu) as (o1 & o2 & o3 & o4). destruct (I u ltac:(lra)) as (i1 & i2 & i3 & i4). assert (p := P u ltac:(lra)).
  assert (w : z u 3%nat^2 <= 2) by (rewrite i3; assert (0 <= z u 1%nat^2) by apply pow2_ge_0; nra). assert (0 <= z u 3%nat + 2) by nra.
  apply Rmult_le_pos; [|assumption]. apply Rmult_le_pos; [|apply pow2_ge_0]. apply Rmult_le_pos; [|apply pow2_ge_0]. apply Rmult_le_pos; [lra|apply pow_le; lra]. }
rewrite (arc_0 x z U 6 A ltac:(lia)), (arc_0 x z U 1 A ltac:(lia)), (arc_0 x z U 7 A ltac:(lia)), Z1 in K. cbn [Alt.st] in K. replace ((fst x*1)^3) with (fst x^3) in K by ring. replace ((z U 6%nat*0)^3) with 0 in K by ring. lra.
Qed.

Variable c : Z -> bool.
Hypothesis Bo : both c.
Variable z0 : state.
Hypothesis Bz : bi e (fut c) (pas c) z0.
Definition X (k : Z) : state := if (0 <=? k)%Z then ork (fut c) (Z.to_nat k) z0 else Rv (ork (pas c) (Z.to_nat (-k)) (Rv z0)).
Lemma X_up n : X (Z.of_nat n) = ork (fut c) n z0.
Proof. unfold X. destruct (Z.leb_spec 0 (Z.of_nat n)) as [L|L]; [|lia]. now rewrite Nat2Z.id. Qed.
Lemma X_dn n : X (- Z.of_nat n)%Z = Rv (ork (pas c) n (Rv z0)).
Proof. destruct n as [|n]; [cbn; now rewrite Rv_Rv|]. unfold X. destruct (Z.leb_spec 0 (- Z.of_nat (S n))) as [L|L]; [lia|]. now replace (Z.to_nat (- - Z.of_nat (S n))) with (S n) by lia. Qed.
Lemma Z_two k : (exists n, k = Z.of_nat n) \/ exists n, k = (- Z.of_nat n - 1)%Z.
Proof. destruct (Z_le_gt_dec 0 k); [left; exists (Z.to_nat k); lia|right; exists (Z.to_nat (-k-1)); lia]. Qed.
Lemma X_conf k : D (X k) /\ e/50 <= fst (X k)^2.
Proof.
assert (Bz' := bi_rev e _ _ _ Bz). destruct (Z_two k) as [(n & ->)|(n & ->)].
- rewrite X_up. destruct (ork_conf e He _ _ z0 (fut_often c Bo) (pas_often c Bo) Bz n) as (C & _). split; [apply C|exact (conf_far e He _ C)].
- replace (- Z.of_nat n - 1)%Z with (- Z.of_nat (S n))%Z by lia. rewrite X_dn. destruct (ork_conf e He _ _ (Rv z0) (pas_often c Bo) (fut_often c Bo) Bz' (S n)) as (C & _). split; [apply Rv_D, C|]. unfold Rv; cbn [fst]. exact (conf_far e He _ C).
Qed.
Lemma X_D k : D (X k). Proof. apply X_conf. Qed.
Lemma X_fl k : fl (Bool.eqb (c k) (c (k+1)%Z)) (X k) (X (k+1)%Z).
Proof.
assert (Bz' := bi_rev e _ _ _ Bz). destruct (Z_two k) as [(n & ->)|(n & ->)].
- replace (Z.of_nat n + 1)%Z with (Z.of_nat (S n)) by lia. rewrite !X_up. destruct (ork_path e He (fut c) z0 (fun n => proj1 (proj2 Bz n)) n) as (_ & F). unfold fut in F at 1. now replace (Z.of_nat n + 1)%Z with (Z.of_nat (S n)) in F by lia.
- destruct (ork_path e He (pas c) (Rv z0) (fun n => proj1 (proj2 Bz' n)) n) as (_ & F). apply (fl_rev e) in F; [|destruct (ork_conf e He _ _ (Rv z0) (pas_often c Bo) (fut_often c Bo) Bz' n) as (C & _); apply C].
  rewrite <- !X_dn in F. unfold pas in F at 1. replace (- Z.of_nat (S n))%Z with (- Z.of_nat n - 1)%Z in F by lia. replace (- Z.of_nat n - 1 + 1)%Z with (- Z.of_nat n)%Z in * by lia. exact F.
Qed.
Definition ends (k : Z) (z : R -> nat -> R) (U : R) : Prop := if Bool.eqb (c k) (c (k+1)%Z) then z U 0%nat = 0 /\ X (k+1)%Z = (z U 6%nat, z U 3%nat) else z U 1%nat = 0 /\ X (k+1)%Z = (z U 6%nat, z U 2%nat).
Lemma ends_ok k z U : ends k z U -> ~ ok (z U).
Proof. unfold ends. intros E (o1 & o2 & _). destruct (Bool.eqb (c k) (c (k+1)%Z)); lra. Qed.
Lemma X_arc k : exists z U, arc (X k) z U /\ ends k z U.
Proof. assert (F := X_fl k). unfold ends. destruct (Bool.eqb (c k) (c (k+1)%Z)); cbn [Curve.fl] in F; destruct F as (z & U & A & a & _ & _ & b); exists z, U; split; [exact A|now split|exact A|now split]. Qed.
Lemma arc_same k z U z' U' : arc (X k) z U -> ends k z U -> arc (X k) z' U' -> ends k z' U' -> U = U' /\ forall u, 0 <= u <= U -> forall i, (i < 8)%nat -> z u i = z' u i.
Proof. intros A E A' E'. assert (EU := end_time e _ _ _ _ _ A A' (ends_ok k z U E) (ends_ok k z' U' E')). subst U'. split; [reflexivity|]. exact (agree e _ z U z' U A A' ltac:(lra)). Qed.

(* durations and times *)
Definition tau (k : Z) : R := the (fun d => exists z U, arc (X k) z U /\ ends k z U /\ d = z U 7%nat).
Lemma tau_ok k z U : arc (X k) z U -> ends k z U -> tau k = z U 7%nat.
Proof.
intros A E. assert (Q : forall d, (exists z U, arc (X k) z U /\ ends k z U /\ d = z U 7%nat) -> d = z U 7%nat).
{ intros d (z' & U' & A' & E' & ->). destruct (arc_same k z U z' U' A E A' E') as (<- & Ag). symmetry. apply Ag; [assert (0 < U) by apply A; lra|lia]. }
apply Q. unfold tau. apply the_ok. exists (z U 7%nat). split; [exists z, U; auto|]. intros d Hd. symmetry. now apply Q.
Qed.
Lemma tau_pos k : 0 < tau k.
Proof. destruct (X_arc k) as (z & U & A & E). rewrite (tau_ok k z U A E). assert (U0 : 0 < U) by apply A. destruct (arc_clock _ z U (X_D k) A) as (Z0 & L). rewrite <- Z0. apply L; lra. Qed.
Definition c0 := sqrt (e/50)^3/3.
Lemma c0_pos : 0 < c0. Proof. unfold c0. assert (0 < sqrt (e/50)^3) by (apply pow_lt, sqrt_lt_R0; lra). lra. Qed.
Lemma tau_long k : Bool.eqb (c k) (c (k+1)%Z) = false -> c0 <= tau k.
Proof.
intros F. destruct (X_arc k) as (z & U & A & E). rewrite (tau_ok k z U A E). unfold ends in E. rewrite F in E. destruct (X_conf k) as (Dx & Far). eapply Rle_trans; [|exact (long _ z U Dx A (proj1 E))]. unfold c0. assert (P : 0 < fst (X k)) by apply Dx.
assert (sqrt (e/50) <= fst (X k)) by (rewrite <- (sqrt_pow2 (fst (X k))) by lra; now apply sqrt_le_1_alt). assert (0 <= sqrt (e/50)) by apply sqrt_pos. assert (sqrt (e/50)^3 <= fst (X k)^3) by (apply pow_incr; lra). lra.
Qed.
Definition T (k : Z) : R := if (0 <=? k)%Z then som (Z.to_nat k) (fun i => tau (Z.of_nat i)) else - som (Z.to_nat (-k)) (fun i => tau (- Z.of_nat i - 1)%Z).
Lemma T_up0 n : T (Z.of_nat n) = som n (fun i => tau (Z.of_nat i)).
Proof. unfold T. destruct (Z.leb_spec 0 (Z.of_nat n)) as [L|L]; [|lia]. now rewrite Nat2Z.id. Qed.
Lemma T_dn0 n : T (- Z.of_nat n)%Z = - som n (fun i => tau (- Z.of_nat i - 1)%Z).
Proof. destruct n as [|n]; [cbn; lra|]. unfold T. destruct (Z.leb_spec 0 (- Z.of_nat (S n))) as [L|L]; [lia|]. now replace (Z.to_nat (- - Z.of_nat (S n))) with (S n) by lia. Qed.
Lemma T_step k : T (k+1)%Z = T k + tau k.
Proof.
destruct (Z_two k) as [(n & ->)|(n & ->)].
- replace (Z.of_nat n + 1)%Z with (Z.of_nat (S n)) by lia. rewrite !T_up0. reflexivity.
- replace (- Z.of_nat n - 1 + 1)%Z with (- Z.of_nat n)%Z by lia. replace (T (- Z.of_nat n - 1)%Z) with (T (- Z.of_nat (S n))%Z) by (f_equal; lia). rewrite !T_dn0. cbn [som]. ring.
Qed.
Lemma T_inc k : T k < T (k+1)%Z. Proof. rewrite T_step. assert (P := tau_pos k). lra. Qed.
Lemma T_lt' j k : (j < k)%Z -> T j < T k. Proof. exact (seq_lt T T_inc j k). Qed.
Lemma T_le' j k : (j <= k)%Z -> T j <= T k. Proof. exact (seq_le T T_inc j k). Qed.
Lemma T_far M : (exists k, M < T k) /\ exists k, T k < M.
Proof.
assert (Cp := c0_pos). assert (Up : forall n : nat, exists m : nat, INR n*c0 <= T (Z.of_nat m)).
{ induction n as [|n (m & IH)]; [exists 0%nat; cbn; lra|]. destruct (fut_often c Bo m) as (j & Lj & Fj). exists (S j). rewrite S_INR. replace (Z.of_nat (S j)) with (Z.of_nat j + 1)%Z by lia. rewrite T_step. assert (L := tau_long (Z.of_nat j) Fj). assert (Q := T_le' (Z.of_nat m) (Z.of_nat j) ltac:(lia)). lra. }
assert (Dn : forall n : nat, exists m : nat, T (- Z.of_nat m)%Z <= - (INR n*c0)).
{ induction n as [|n (m & IH)]; [exists 0%nat; cbn; lra|]. destruct (pas_often c Bo m) as (j & Lj & Fj). exists (S j). rewrite S_INR. replace (- Z.of_nat (S j))%Z with (- Z.of_nat j - 1)%Z by lia. assert (L := tau_long (- Z.of_nat j - 1)%Z Fj). assert (Q := T_le' (- Z.of_nat j)%Z (- Z.of_nat m)%Z ltac:(lia)). assert (St := T_step (- Z.of_nat j - 1)%Z). replace (- Z.of_nat j - 1 + 1)%Z with (- Z.of_nat j)%Z in St by lia. lra. }
destruct (INR_unbounded (Rabs M/c0)) as (n & Hn). assert (Hn' : Rabs M < INR n*c0). { apply (Rmult_lt_compat_r c0) in Hn; [|exact Cp]. unfold Rdiv in Hn. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Hn by lra. exact Hn. }
assert (a1 := Rle_abs M). assert (a2 := Rle_abs (-M)). rewrite Rabs_Ropp in a2. split; [destruct (Up n) as (m & Hm); exists (Z.of_nat m); lra|destruct (Dn n) as (m & Hm); exists (- Z.of_nat m)%Z; lra].
Qed.
Lemma T_in' t : exists k, T k <= t < T (k+1)%Z. Proof. exact (seq_in' T T_inc t (proj1 (T_far t)) (proj2 (T_far t))). Qed.

(* positions at time t *)
Definition at_ (t a b : R) : Prop := exists k z U u, arc (X k) z U /\ ends k z U /\ 0 <= u <= U /\ t = T k + z u 7%nat /\ a = (if c k then rr1 z u else rr2 z u) /\ b = (if c k then rr2 z u else rr1 z u).
Lemma at_ex t : exists a b, at_ t a b.
Proof.
destruct (T_in' t) as (k & Hk). destruct (X_arc k) as (z & U & A & E). assert (St := T_step k). rewrite (tau_ok k z U A E) in St. destruct (clock e _ z U (t - T k) (X_D k) A ltac:(lra)) as (u & Hu & Eu).
exists (if c k then rr1 z u else rr2 z u), (if c k then rr2 z u else rr1 z u), k, z, U, u. repeat (split; [assumption|]). split; [rewrite Eu; ring|now split].
Qed.
(* the end of a flight is the beginning of the next one *)
Lemma joint k z U z' U' : arc (X k) z U -> ends k z U -> arc (X (k+1)%Z) z' U' -> (if c k then rr1 z U else rr2 z U) = (if c (k+1)%Z then rr1 z' 0 else rr2 z' 0) /\ (if c k then rr2 z U else rr1 z U) = (if c (k+1)%Z then rr2 z' 0 else rr1 z' 0).
Proof.
intros A E A'. assert (b0 : rr1 z' 0 = 0) by (unfold rr1; rewrite (arc_0 _ z' U' 0 A' ltac:(lia)); cbn [Alt.st]; ring). assert (b1 : rr2 z' 0 = fst (X (k+1)%Z)^2) by (unfold rr2; rewrite (arc_0 _ z' U' 1 A' ltac:(lia)), (arc_0 _ z' U' 6 A' ltac:(lia)); cbn [Alt.st]; ring).
unfold ends in E. assert (Dx := X_D k). destruct (c k), (c (k+1)%Z); cbn [Bool.eqb] in E; destruct E as (E & F); rewrite b0, b1, F; cbn [fst]; unfold rr1, rr2.
- destruct (hit1 e _ z U Dx A E) as (q & _). rewrite E, q. split; ring. - destruct (hit2 e _ z U Dx A E) as (q & _). rewrite E, q. split; ring.
- destruct (hit2 e _ z U Dx A E) as (q & _). rewrite E, q. split; ring. - destruct (hit1 e _ z U Dx A E) as (q & _). rewrite E, q. split; ring.
Qed.
Lemma at_le t a b a' b' k k' z U u z' U' u' : (k <= k')%Z -> arc (X k) z U -> ends k z U -> 0 <= u <= U -> t = T k + z u 7%nat -> a = (if c k then rr1 z u else rr2 z u) -> b = (if c k then rr2 z u else rr1 z u) ->
  arc (X k') z' U' -> ends k' z' U' -> 0 <= u' <= U' -> t = T k' + z' u' 7%nat -> a' = (if c k' then rr1 z' u' else rr2 z' u') -> b' = (if c k' then rr2 z' u' else rr1 z' u') -> a = a' /\ b = b'.
Proof.
intros L A E Hu Et Ea Eb A' E' Hu' Et' Ea' Eb'. destruct (arc_clock _ z U (X_D k) A) as (Z0 & Inc). destruct (arc_clock _ z' U' (X_D k') A') as (Z0' & Inc'). assert (Tk := tau_ok k z U A E). assert (St := T_step k).
destruct (Z.eq_dec k k') as [<-|N].
- destruct (arc_same k z U z' U' A E A' E') as (<- & Ag). assert (Eu : u = u'). { rewrite <- (Ag u' Hu' 7%nat ltac:(lia)) in Et'. destruct (Rtotal_order u u') as [Q|[Q|Q]]; [|exact Q|]; [assert (J := Inc u u' ltac:(lra) Q ltac:(lra))|assert (J := Inc u' u ltac:(lra) Q ltac:(lra))]; lra. }
  subst u'. assert (q1 : rr1 z u = rr1 z' u) by (unfold rr1; now rewrite (Ag u Hu 6%nat ltac:(lia)), (Ag u Hu 0%nat ltac:(lia))). assert (q2 : rr2 z u = rr2 z' u) by (unfold rr2; now rewrite (Ag u Hu 6%nat ltac:(lia)), (Ag u Hu 1%nat ltac:(lia))). destruct (c k); split; congruence.
- assert (L1 : z u 7%nat <= z U 7%nat) by (destruct (Req_dec u U) as [->|Q]; [lra|left; apply Inc; lra]). assert (L2 : 0 <= z' u' 7%nat) by (rewrite <- Z0'; destruct (Req_dec u' 0) as [->|Q]; [lra|left; apply Inc'; lra]).
  assert (Ek : k' = (k+1)%Z). { destruct (Z.eq_dec k' (k+1)%Z) as [Q|Q]; [exact Q|]. assert (J := T_lt' (k+1) k' ltac:(lia)). lra. } subst k'.
  assert (Eu : u = U) by (destruct (Req_dec u U) as [Q|Q]; [exact Q|assert (J := Inc u U ltac:(lra) ltac:(lra) ltac:(lra)); lra]). assert (Eu' : u' = 0) by (destruct (Req_dec u' 0) as [Q|Q]; [exact Q|assert (J := Inc' 0 u' ltac:(lra) ltac:(lra) ltac:(lra)); lra]). subst u u'.
  destruct (joint k z U z' U' A E A') as (j1 & j2). rewrite Ea, Eb, Ea', Eb'. now split.
Qed.
Lemma at_one t a b a' b' : at_ t a b -> at_ t a' b' -> a = a' /\ b = b'.
Proof.
intros (k & z & U & u & A & E & Hu & Et & Ea & Eb) (k' & z' & U' & u' & A' & E' & Hu' & Et' & Ea' & Eb'). destruct (Z_le_gt_dec k k') as [L|L].
- exact (at_le t a b a' b' k k' z U u z' U' u' L A E Hu Et Ea Eb A' E' Hu' Et' Ea' Eb').
- destruct (at_le t a' b' a b k' k z' U' u' z U u ltac:(lia) A' E' Hu' Et' Ea' Eb' A E Hu Et Ea Eb) as (q1 & q2). now split.
Qed.
Definition R1 (t : R) : R := the (fun a => exists b, at_ t a b).
Definition R2 (t : R) : R := the (fun b => exists a, at_ t a b).
Lemma at_R t a b : at_ t a b -> R1 t = a /\ R2 t = b.
Proof.
intros H. split.
- assert (Q : exists b, at_ t (R1 t) b) by (unfold R1; apply (the_ok (fun a => exists b, at_ t a b)); exists a; split; [now exists b|]; intros a' (b' & H'); exact (proj1 (at_one t a b a' b' H H'))). destruct Q as (b' & Q). exact (proj1 (at_one t _ _ _ _ Q H)).
- assert (Q : exists a, at_ t a (R2 t)) by (unfold R2; apply (the_ok (fun b => exists a, at_ t a b)); exists b; split; [now exists a|]; intros b' (a' & H'); exact (proj2 (at_one t a b a' b' H H'))). destruct Q as (a' & Q). exact (proj2 (at_one t _ _ _ _ Q H)).
Qed.
Lemma val k z U u : arc (X k) z U -> ends k z U -> 0 <= u <= U -> R1 (T k + z u 7%nat) = (if c k then rr1 z u else rr2 z u) /\ R2 (T k + z u 7%nat) = (if c k then rr2 z u else rr1 z u).
Proof. intros A E Hu. apply at_R. exists k, z, U, u. repeat (split; [assumption|]). auto. Qed.

(* the hits *)
Lemma hit_zero k : if c k then R1 (T k) = 0 else R2 (T k) = 0.
Proof.
destruct (X_arc k) as (z & U & A & E). assert (U0 : 0 < U) by apply A. destruct (val k z U 0 A E ltac:(lra)) as (a & b). rewrite (arc_0 _ z U 7 A ltac:(lia)) in a, b. cbn [Alt.st] in a, b. rewrite Rplus_0_r in a, b.
assert (b0 : rr1 z 0 = 0) by (unfold rr1; rewrite (arc_0 _ z U 0 A ltac:(lia)); cbn [Alt.st]; ring). destruct (c k); congruence.
Qed.
Lemma off_hit k t : T k < t < T (k+1)%Z -> 0 < R1 t /\ 0 < R2 t.
Proof.
intros Ht. destruct (X_arc k) as (z & U & A & E). assert (St := T_step k). rewrite (tau_ok k z U A E) in St. destruct (clock e _ z U (t - T k) (X_D k) A ltac:(lra)) as (u & Hu & Eu). destruct (arc_clock _ z U (X_D k) A) as (Z0 & Inc).
assert (Nu : 0 < u < U) by (split; [destruct (Req_dec u 0) as [->|]; lra|destruct (Req_dec u U) as [->|]; lra]). assert (O : ok (z u)) by (apply A; exact Nu). destruct O as (o1 & o2 & _). destruct (arc_reg e _ z U (X_D k) A) as (d & dp & _ & _ & P). assert (p := P u ltac:(lra)).
destruct (val k z U u A E Hu) as (a & b). replace (T k + z u 7%nat) with t in a, b by (rewrite Eu; ring). assert (q1 : 0 < rr1 z u) by (apply pow_lt; now apply Rmult_lt_0_compat). assert (q2 : 0 < rr2 z u) by (apply pow_lt; now apply Rmult_lt_0_compat). rewrite a, b. destruct (c k); now split.
Qed.
Lemma build_isolated t : exists d, 0 < d /\ forall u, 0 < Rabs (u-t) < d -> 0 < R1 u /\ 0 < R2 u.
Proof.
destruct (T_in' t) as (k & Hk). destruct (Req_dec t (T k)) as [->|N].
- assert (L := T_inc (k-1)%Z). replace (k-1+1)%Z with k in L by lia. exists (Rmin (T k - T (k-1)%Z) (T (k+1)%Z - T k)). split; [apply Rmin_pos; lra|]. intros u (Nu & Hu). assert (m1 := Rmin_l (T k - T (k-1)%Z) (T (k+1)%Z - T k)). assert (m2 := Rmin_r (T k - T (k-1)%Z) (T (k+1)%Z - T k)). apply Rabs_def2 in Hu.
  destruct (Rtotal_order u (T k)) as [Q|[Q|Q]]; [|subst u; rewrite Rminus_eq_0, Rabs_R0 in Nu by reflexivity; lra|apply (off_hit k); lra]. apply (off_hit (k-1)%Z). replace (k-1+1)%Z with k by lia. lra.
- exists (Rmin (t - T k) (T (k+1)%Z - t)). split; [apply Rmin_pos; lra|]. intros u (Nu & Hu). assert (m1 := Rmin_l (t - T k) (T (k+1)%Z - t)). assert (m2 := Rmin_r (t - T k) (T (k+1)%Z - t)). apply Rabs_def2 in Hu. apply (off_hit k). lra.
Qed.
Lemma build_hits : hits c R1 R2 T.
Proof.
split; [exact T_inc|]. split; [|exact hit_zero]. intros t. split.
- intros Z0. destruct (T_in' t) as (k & Hk). exists k. destruct (Req_dec t (T k)) as [Q|Q]; [exact Q|]. destruct (off_hit k t ltac:(lra)). lra.
- intros (k & ->). assert (Q := hit_zero k). destruct (c k); auto.
Qed.

(* around every time, the positions are read on a regular curve *)
Lemma good_shi z A B s : good z A B -> good (fun u => shi (z u) s) A B.
Proof.
intros (S & I & P). split; [|split; intros u Hu; [exact (I u Hu)|exact (P u Hu)]]. assert (Q := shi_sol e z A B 0 s S). apply (sol_ext 8 (V e) (OV e) (fun u => shi (z (u-0)) s)); [intros u Hu i Hi; now rewrite Rminus_0_r|]. replace A with (A+0) by ring. replace B with (B+0) by ring. exact Q.
Qed.
Definition lab (b : bool) (z : nat -> R) : nat -> R := if b then z else exch z.
Lemma good_lab b z A B : good z A B -> good (fun u => lab b (z u)) A B.
Proof. destruct b; [intros H; exact H|apply good_exch]. Qed.
Lemma beyond k z U z' U' d h : arc (X k) z U -> ends k z U -> arc (X (k+1)%Z) z' U' -> good z (-d) (U+d) -> good z' (-d) (U'+d) -> 0 < h -> 2*h <= d -> forall v, 0 <= v <= h ->
  z (v+U) 7%nat = z U 7%nat + z' v 7%nat /\ (if c k then rr1 z (v+U) else rr2 z (v+U)) = (if c (k+1)%Z then rr1 z' v else rr2 z' v) /\ (if c k then rr2 z (v+U) else rr1 z (v+U)) = (if c (k+1)%Z then rr2 z' v else rr1 z' v).
Proof.
intros A E A' G G' hp hd v Hv. assert (Dx := X_D k). assert (U0 : 0 < U) by apply A. assert (U0' : 0 < U') by apply A'. unfold ends in E.
assert (Gs : good (fun v => z (v+U)) (-d-U) d). { destruct G as (S & I & P). split; [replace d with (U+d-U) at 2 by ring; exact (sol_shift 8 (V e) z (-d) (U+d) U S)|]. split; intros w Hw; [apply I|apply P]; lra. }
destruct (c k), (c (k+1)%Z); cbn [Bool.eqb] in E; destruct E as (E & F).
1,4 : assert (G1 := good_shi _ _ _ (- z U 7%nat) (good_flip e _ _ _ Gs)); destruct (hit1 e _ z U Dx A E) as (h1 & h2 & _); destruct (end_S e _ z U Dx A E) as (q4 & q5 & _);
  assert (K : forall i, (i < 8)%nat -> shi (flip (z (v+U))) (- z U 7%nat) i = z' v i) by (
    apply (unique 8 (V e) (OV e) (fun v => shi (flip (z (v+U))) (- z U 7%nat)) z' h h); try lra; [apply (sol_inc 8 (V e) _ (-d-U) d); [lra|lra|apply G1]|apply (sol_inc 8 (V e) _ (-d) (U'+d)); [lra|lra|apply G']|];
    intros i Hi; rewrite (arc_0 _ z' U' i A' Hi), F; cbv beta; rewrite Rplus_0_l; revert i Hi; apply all8; cbn [shi flip Alt.st fst snd]; [rewrite E; ring|exact h1|rewrite h2; ring|reflexivity|exact q4|exact q5|reflexivity|ring]);
  assert (k0 := K 0%nat ltac:(lia)); assert (k1 := K 1%nat ltac:(lia)); assert (k6 := K 6%nat ltac:(lia)); assert (k7 := K 7%nat ltac:(lia)); cbn [shi flip] in k0, k1, k6, k7; unfold rr1, rr2; rewrite <- k0, <- k1, <- k6, <- k7; (split; [ring|split; ring]).
all : assert (G1 := good_shi _ _ _ (- z U 7%nat) (good_flip e _ _ _ (good_exch e _ _ _ Gs))); destruct (hit2 e _ z U Dx A E) as (h1 & h2 & _); destruct (end_X e _ z U Dx A E) as (q5 & q4 & _);
  assert (K : forall i, (i < 8)%nat -> shi (flip (exch (z (v+U)))) (- z U 7%nat) i = z' v i) by (
    apply (unique 8 (V e) (OV e) (fun v => shi (flip (exch (z (v+U)))) (- z U 7%nat)) z' h h); try lra; [apply (sol_inc 8 (V e) _ (-d-U) d); [lra|lra|apply G1]|apply (sol_inc 8 (V e) _ (-d) (U'+d)); [lra|lra|apply G']|];
    intros i Hi; rewrite (arc_0 _ z' U' i A' Hi), F; cbv beta; rewrite Rplus_0_l; revert i Hi; apply all8; cbn [shi flip exch Alt.st fst snd]; [rewrite E; ring|exact h1|rewrite h2; ring|reflexivity|exact q5|exact q4|reflexivity|ring]);
  assert (k0 := K 0%nat ltac:(lia)); assert (k1 := K 1%nat ltac:(lia)); assert (k6 := K 6%nat ltac:(lia)); assert (k7 := K 7%nat ltac:(lia)); cbn [shi flip exch] in k0, k1, k6, k7; unfold rr1, rr2; rewrite <- k0, <- k1, <- k6, <- k7; (split; [ring|split; ring]).
Qed.
Lemma lab_rr b s z u : rr1 (fun u => shi (lab b (z u)) s) u = (if b then rr1 z u else rr2 z u) /\ rr2 (fun u => shi (lab b (z u)) s) u = (if b then rr2 z u else rr1 z u).
Proof. destruct b; split; reflexivity. Qed.
Lemma build_loc t : loc e R1 R2 t.
Proof.
destruct (T_in' t) as (j & Hj). destruct (Req_dec t (T j)) as [Et|N].
- set (k := (j-1)%Z). assert (Ej : j = (k+1)%Z) by (unfold k; lia). rewrite Ej in Et. clearbody k. clear Hj Ej j. destruct (X_arc k) as (z & U & A & E). destruct (X_arc (k+1)%Z) as (z' & U' & A' & E'). destruct (arc_good _ z U (X_D k) A) as (d1 & dp1 & G1). destruct (arc_good _ z' U' (X_D _) A') as (d2 & dp2 & G2).
  assert (U0 : 0 < U) by apply A. assert (U0' : 0 < U') by apply A'. set (d := Rmin (Rmin d1 d2) (Rmin U U')). assert (m1 := Rmin_l (Rmin d1 d2) (Rmin U U')). assert (m2 := Rmin_r (Rmin d1 d2) (Rmin U U')). assert (m3 := Rmin_l d1 d2). assert (m4 := Rmin_r d1 d2). assert (m5 := Rmin_l U U'). assert (m6 := Rmin_r U U'). assert (dp : 0 < d) by (unfold d; repeat apply Rmin_pos; lra). fold d in m1, m2. set (h := d/2).
  assert (By := beyond k z U z' U' d h A E A' (good_sub e z (-d1) (U+d1) (-d) (U+d) ltac:(lra) ltac:(lra) G1) (good_sub e z' (-d2) (U'+d2) (-d) (U'+d) ltac:(lra) ltac:(lra) G2) ltac:(unfold h; lra) ltac:(unfold h; lra)).
  assert (St := T_step k). rewrite (tau_ok k z U A E) in St.
  exists (fun u => shi (lab (c k) (z u)) (T k)), (U-h), (U+h), U. split; [unfold h; lra|]. split; [apply good_shi, good_lab; apply (good_sub e z (-d1) (U+d1)); [unfold h; lra|unfold h; lra|exact G1]|].
  split; [cbn [shi]; destruct (c k); cbn [lab exch]; lra|]. intros u Hu. destruct (lab_rr (c k) (T k) z u) as (r1 & r2). rewrite r1, r2. replace (shi (lab (c k) (z u)) (T k) 7%nat) with (T k + z u 7%nat) by (cbn [shi]; destruct (c k); cbn [lab exch]; ring).
  destruct (Rle_dec u U) as [L|L]; [apply (val k z U u A E); unfold h in Hu; lra|]. destruct (By (u-U) ltac:(lra)) as (b1 & b2 & b3). replace (u-U+U) with u in b1, b2, b3 by ring. rewrite b1, b2, b3. replace (T k + (z U 7%nat + z' (u-U) 7%nat)) with (T (k+1)%Z + z' (u-U) 7%nat) by (rewrite St; ring). apply (val (k+1)%Z z' U' (u-U) A' E'). unfold h in Hu. lra.
- destruct (X_arc j) as (z & U & A & E). assert (St := T_step j). rewrite (tau_ok j z U A E) in St. destruct (clock e _ z U (t - T j) (X_D j) A ltac:(lra)) as (u & Hu & Eu). destruct (arc_clock _ z U (X_D j) A) as (Z0 & Inc). destruct (arc_good _ z U (X_D j) A) as (d1 & dp1 & G1).
  exists (fun u => shi (lab (c j) (z u)) (T j)), 0, U, u. split; [split; [destruct (Req_dec u 0) as [->|]; lra|destruct (Req_dec u U) as [->|]; lra]|]. split; [apply good_shi, good_lab; apply (good_sub e z (-d1) (U+d1)); [lra|lra|exact G1]|].
  split; [cbn [shi]; destruct (c j); cbn [lab exch]; lra|]. intros v Hv. destruct (lab_rr (c j) (T j) z v) as (r1 & r2). rewrite r1, r2. replace (shi (lab (c j) (z v)) (T j) 7%nat) with (T j + z v 7%nat) by (cbn [shi]; destruct (c j); cbn [lab exch]; ring). apply (val j z U v A E). lra.
Qed.
Theorem build_motion : mot R1 R2.
Proof. apply (loc_motion e He); [exact build_loc|exact build_isolated]. Qed.
End Build.

Section All.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation mot := (motion 1 e (-1)).
Lemma change c : both c -> exists n, c n <> c (n+1)%Z.
Proof. intros Bo. destruct (fut_often c Bo 0%nat) as (k & _ & H). exists (Z.of_nat k). intros E. unfold fut in H. rewrite <- E, Bool.eqb_reflx in H. discriminate. Qed.
Theorem some_motion c : both c -> exists R1 R2 T, mot R1 R2 /\ hits c R1 R2 T.
Proof.
intros Bo. destruct (change c Bo) as (n & Hn). set (c' := fun k => c (k+n)%Z). assert (Bo' : both c').
{ intros m b. destruct (Bo (m+n)%Z b) as ((k & Lk & Ck) & (j & Lj & Cj)). split; [exists (k-n)%Z|exists (j-n)%Z]; (split; [lia|unfold c']); [replace (k-n+n)%Z with k by lia|replace (j-n+n)%Z with j by lia]; assumption. }
assert (F0 : fut c' 0%nat = false). { unfold fut, c'. cbn [Z.of_nat]. replace (0+n)%Z with n by lia. replace (0+1+n)%Z with (n+1)%Z by lia. destruct (Bool.eqb (c n) (c (n+1)%Z)) eqn:E; [apply Bool.eqb_prop in E; contradiction|reflexivity]. }
destruct (bi_exists e He (fut c') (pas c') (fut_often c' Bo') (pas_often c' Bo') F0) as (z0 & Bz). exists (R1 e c' z0), (R2 e c' z0), (fun k => T e c' z0 (k-n)%Z). split; [exact (build_motion e He c' Bo' z0 Bz)|].
destruct (build_hits e He c' Bo' z0 Bz) as (H1 & H2 & H3). split; [|split].
- intros k. replace (k+1-n)%Z with (k-n+1)%Z by lia. apply H1.
- intros t. rewrite H2. split; intros (k & ->); [exists (k+n)%Z; f_equal; lia|now exists (k-n)%Z].
- intros k. assert (Q := H3 (k-n)%Z). unfold c' in Q at 1. now replace (k-n+n)%Z with k in Q by lia.
Qed.
End All.
