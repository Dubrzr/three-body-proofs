(* Flights of the electrons and flights of the regular equations are the same thing. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Run Rev Open Alg Var Grow Deriv Curve Exist Omega Phys Matrix Chain Flight Statement Atom One Clock Regular Scale. Require Motion. Open Scope R_scope.

Lemma in_state_scale A k n g g1 t x : 0 < k -> 0 < n -> in_state A g g1 (n*t) x -> in_state (A*(k^3*n^2)) (sc k n g) (sc (k*n) n g1) t (k*fst x, k*n*snd x).
Proof.
intros kp np (G & C & E & ->). split; [unfold sc; now apply Rmult_lt_0_compat|]. split; [now apply csc|]. split; [|reflexivity]. unfold sc.
replace ((k*n*g1 (n*t))^2/2 - A*(k^3*n^2)/(k*g (n*t))) with (k^2*n^2*(g1 (n*t)^2/2 - A/g (n*t))) by (field; lra). assert (0 < k^2*n^2) by (apply Rmult_lt_0_compat; now apply pow_lt). nra.
Qed.
Lemma flight_scale A B E k n s x x' : 0 < k -> 0 < n -> flight A B E s x x' -> flight (A*(k^3*n^2)) (B*(k^3*n^2)) (E*(k^2*n^2)) s (k*fst x, k*n*snd x) (k*fst x', k*n*snd x').
Proof.
intros kp np (tau & f & g & f1 & g1 & tp & C & N & F0 & S0 & S1). exists (tau/n), (sc k n f), (sc k n g), (sc (k*n) n f1), (sc (k*n) n g1). assert (Et : n*(tau/n) = tau) by (field; lra).
assert (In : forall t, 0 <= t <= tau/n -> 0 <= n*t <= tau) by (intros t Ht; split; [apply Rmult_le_pos; lra|rewrite <- Et; apply Rmult_le_compat_l; lra]). assert (In' : forall t, 0 < t < tau/n -> 0 < n*t < tau) by (intros t Ht; split; [apply Rmult_lt_0_compat; lra|rewrite <- Et; apply Rmult_lt_compat_l; lra]).
split; [apply Rdiv_lt_0_compat; lra|]. split; [intros t Ht; split; apply csc, C, In, Ht|]. split; [|split; [unfold sc; rewrite Rmult_0_r, F0; ring|split]].
- intros t Ht. destruct (N (n*t) (In' t Ht)) as (Pf & Pg & D1 & D2 & D3 & D4 & E1 & E2 & En). unfold sc at 1 2. split; [now apply Rmult_lt_0_compat|]. split; [now apply Rmult_lt_0_compat|].
  split; [replace (sc (k*n) n f1 t) with (k*(n*f1 (n*t))) by (unfold sc; ring); now apply dsc|].
  split; [replace (- (A*(k^3*n^2)/sc k n f t^2) + B*(k^3*n^2)/(sc k n f t+sc k n g t)^2) with (k*n*(n*(- (A/f (n*t)^2) + B/(f (n*t)+g (n*t))^2))) by (unfold sc; replace (k*f (n*t)+k*g (n*t)) with (k*(f (n*t)+g (n*t))) by ring; field; lra); now apply dsc|].
  split; [replace (sc (k*n) n g1 t) with (k*(n*g1 (n*t))) by (unfold sc; ring); now apply dsc|].
  split; [replace (- (A*(k^3*n^2)/sc k n g t^2) + B*(k^3*n^2)/(sc k n f t+sc k n g t)^2) with (k*n*(n*(- (A/g (n*t)^2) + B/(f (n*t)+g (n*t))^2))) by (unfold sc; replace (k*f (n*t)+k*g (n*t)) with (k*(f (n*t)+g (n*t))) by ring; field; lra); now apply dsc|].
  assert (kn : 0 < k^2*n^2) by (apply Rmult_lt_0_compat; now apply pow_lt). unfold sc.
  split; [replace ((k*n*f1 (n*t))^2/2 - A*(k^3*n^2)/(k*f (n*t))) with (k^2*n^2*(f1 (n*t)^2/2 - A/f (n*t))) by (field; lra); nra|].
  split; [replace ((k*n*g1 (n*t))^2/2 - A*(k^3*n^2)/(k*g (n*t))) with (k^2*n^2*(g1 (n*t)^2/2 - A/g (n*t))) by (field; lra); nra|].
  rewrite <- En. replace (k*f (n*t)+k*g (n*t)) with (k*(f (n*t)+g (n*t))) by ring. field. lra.
- apply in_state_scale; [exact kp|exact np|now rewrite Rmult_0_r].
- destruct s; destruct S1 as (Z1 & S1); (split; [unfold sc; rewrite Et, Z1; ring|apply in_state_scale; [exact kp|exact np|now rewrite Et]]).
Qed.

Section Same.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Notation Fo := (Motion.Fo e).
Notation D := (D e). Notation arc := (arc e). Notation fl := (fl e). Notation good := (good e).
Notation nfl := (flight 1 e (-1)).
Definition stp (x : R*R) : state := sta (fst x) (snd x).
Definition ph (x : state) : R*R := (fst x^2, snd x/fst x).
Lemma ph_stp x : 0 < fst x -> ph (stp x) = x.
Proof. intros H. assert (S := sqrt_lt_R0 _ H). destruct x as [r v]. unfold ph, stp, sta; cbn [fst snd] in *. f_equal; [apply sq; lra|field; lra]. Qed.
Lemma stp_ph x : 0 < fst x -> stp (ph x) = x.
Proof. intros H. destruct x as [r w]. unfold ph, stp, sta; cbn [fst snd] in *. rewrite sqrt_pow2 by lra. f_equal. field. lra. Qed.
Lemma one_div x : 1/x = /x. Proof. unfold Rdiv. ring. Qed.
Lemma to_arc s x x' : nfl s x x' -> D (stp x) /\ fl s (stp x) (stp x') /\ 0 < fst x /\ 0 < fst x'.
Proof.
intros (tau & f & g & f1 & g1 & tp & C & N & F0 & (G0 & Cg0 & E0 & ->) & S1). rewrite one_div in E0.
assert (Nw : forall t, 0 < t < tau -> newt e f f1 g g1 t).
{ intros t Ht. destruct (N t Ht) as (Pf & Pg & D1 & D2 & D3 & D4 & E1 & E2 & En). rewrite one_div in E1. rewrite one_div in E2. rewrite Fo_1 in D2. rewrite (Rplus_comm (f t)), Fo_1 in D4. repeat (split; [assumption|]). rewrite <- En. rewrite !one_div. ring. }
assert (Pos : 0 <= f tau /\ 0 <= g tau).
{ split; [apply (cont_ge f 0 tau tp); [apply C; lra|intros u Hu; left; apply (N u Hu)]|apply (cont_ge g 0 tau tp); [apply C; lra|intros u Hu; left; apply (N u Hu)]]. }
assert (Hb : 0 <= f tau /\ 0 <= g tau /\ 0 < f tau + g tau /\ (f tau = 0 \/ g tau = 0)). { split; [apply Pos|]. split; [apply Pos|]. destruct s; destruct S1 as (Z1 & (P1 & _)); split; lra. }
destruct (flight_arc e He f f1 g g1 0 tau tp Nw (proj1 (C 0 ltac:(lra))) (proj2 (C 0 ltac:(lra))) (proj1 (C tau ltac:(lra))) (proj2 (C tau ltac:(lra))) F0 G0 Cg0 E0 Hb) as (Dx & z & U & A & _ & _ & h4 & h5 & H1 & H2).
- intros H. destruct s; destruct S1 as (Z1 & (P1 & C1 & E1 & _)); [lra|]. rewrite one_div in E1. now split.
- intros H. destruct s; destruct S1 as (Z1 & (P1 & C1 & E1 & _)); [|lra]. rewrite one_div in E1. now split.
- unfold stp; cbn [fst snd]. split; [exact Dx|]. destruct s; destruct S1 as (Z1 & (P1 & C1 & E1 & ->)); cbn [fst snd]; (split; [|now split]); cbn [Curve.fl]; exists z, U; (split; [exact A|]); [destruct (H1 Z1)|destruct (H2 Z1)]; auto.
Qed.
(* reading a function on a curve, with its clock *)
Definition rd (z : R -> nat -> R) A B (h : R -> R) (t : R) : R := the (fun y => exists u, A < u < B /\ z u 7%nat = t /\ y = h u).
Lemma rd_val z A B h u : good z A B -> A < u < B -> rd z A B h (z u 7%nat) = h u.
Proof.
intros G Hu. assert (Inj : forall v, A < v < B -> z v 7%nat = z u 7%nat -> v = u). { intros v Hv E. destruct (Rtotal_order v u) as [L|[L|L]]; [assert (Q := clock_lt e z A B v u G ltac:(lra) L ltac:(lra)); lra|exact L|assert (Q := clock_lt e z A B u v G ltac:(lra) L ltac:(lra)); lra]. }
assert (Q : exists v, A < v < B /\ z v 7%nat = z u 7%nat /\ rd z A B h (z u 7%nat) = h v).
{ unfold rd. apply (the_ok (fun y => exists v, A < v < B /\ z v 7%nat = z u 7%nat /\ y = h v)). exists (h u). split; [exists u; auto|]. intros y (v & Hv & Ev & ->). now rewrite (Inj v Hv Ev). }
destruct Q as (v & Hv & Ev & ->). now rewrite (Inj v Hv Ev).
Qed.
Lemma of_arc s x x' : D x -> fl s x x' -> nfl s (ph x) (ph x').
Proof.
intros Dx F. assert (K : exists z U, arc x z U /\ z U 4%nat < 0 /\ z U 5%nat < 0 /\ if s then z U 0%nat = 0 /\ x' = (z U 6%nat, z U 3%nat) else z U 1%nat = 0 /\ x' = (z U 6%nat, z U 2%nat)) by (destruct s; destruct F as (z & U & A & h0 & h4 & h5 & E); exists z, U; auto).
clear F. destruct K as (z & U & A & h4 & h5 & K). assert (U0 : 0 < U) by apply A. destruct (arc_reg e x z U Dx A) as (k & kp & S & I & P). assert (G : good z (-k) (U+k)) by (split; [exact S|now split]). assert (Z0 : forall i, (i < 8)%nat -> z 0 i = st e x i) by apply A. assert (Ok : forall u, 0 < u < U -> ok (z u)) by apply A.
assert (T0 : z 0 7%nat = 0) by (rewrite Z0 by lia; reflexivity). set (rf := rd z (-k) (U+k)). assert (Rv : forall h u, -k < u < U+k -> rf h (z u 7%nat) = h u) by (intros h u Hu; now apply rd_val).
assert (Cl : forall t, 0 <= t <= z U 7%nat -> exists u, 0 <= u <= U /\ z u 7%nat = t) by (intros t Ht; exact (clock e x z U t Dx A Ht)).
assert (Cz : forall i u, -k < u < U+k -> (i < 8)%nat -> continuous (fun u => z u i) u) by (intros i u Hu Hi; exact (good_cont e z _ _ i u G Hu Hi)).
assert (Crh : forall i u, -k < u < U+k -> (i < 8)%nat -> continuous (fun u => z u 6%nat*z u i) u) by (intros i u Hu Hi; exact (continuous_mult (fun u => z u 6%nat) (fun u => z u i) u (Cz 6%nat u Hu ltac:(lia)) (Cz i u Hu Hi))).
assert (Tp : 0 < z U 7%nat) by (rewrite <- T0; apply (clock_lt e z (-k) (U+k)); [exact G|lra|exact U0|lra]).
assert (e1' : forall u, -k < u < U+k -> z u 0%nat <> 0 -> pp1 z u^2/2 - 1/rr1 z u = z u 4%nat/z u 6%nat^2) by (intros u Hu N; destruct (I u Hu) as (_ & i2 & _); assert (p := P u Hu); unfold pp1, rr1; field_simplify_eq; [rewrite i2; ring|split; lra]).
assert (e2' : forall u, -k < u < U+k -> z u 1%nat <> 0 -> pp2 z u^2/2 - 1/rr2 z u = z u 5%nat/z u 6%nat^2) by (intros u Hu N; destruct (I u Hu) as (_ & _ & i3 & _); assert (p := P u Hu); unfold pp2, rr2; field_simplify_eq; [rewrite i3; ring|split; lra]).
assert (Neg : forall u E, -k < u < U+k -> E < 0 -> E/z u 6%nat^2 < 0) by (intros u E Hu H; assert (p := P u Hu); assert (0 < /z u 6%nat^2) by (apply Rinv_0_lt_compat; now apply pow_lt); unfold Rdiv; nra).
exists (z U 7%nat), (rf (rr1 z)), (rf (rr2 z)), (rf (pp1 z)), (rf (pp2 z)). split; [exact Tp|]. split.
{ intros t Ht. destruct (Cl t Ht) as (u & Hu & <-). destruct (rr_diff e z (-k) (U+k) u G ltac:(lra)) as ((l1 & d1) & (l2 & d2)). split; [exact (cl e z (-k) (U+k) u _ (rr1 z) G ltac:(lra) (Rv (rr1 z)) (der_cont _ _ _ d1))|exact (cl e z (-k) (U+k) u _ (rr2 z) G ltac:(lra) (Rv (rr2 z)) (der_cont _ _ _ d2))]. }
split.
{ intros t Ht. destruct (Cl t ltac:(lra)) as (u & Hu & Eu). assert (Hu' : 0 < u < U) by (split; [destruct (Req_dec u 0) as [->|]; lra|destruct (Req_dec u U) as [->|]; lra]). subst t. rewrite !Rv by lra. destruct (Ok u Hu') as (o1 & o2 & o3 & o4). assert (p := P u ltac:(lra)).
  assert (G' : good z 0 U) by (apply (good_sub e z (-k) (U+k)); [lra|lra|exact G]). destruct G' as (S' & I' & P'). assert (G' : good z 0 U) by (split; [exact S'|now split]).
  assert (R1 : reads (rf (rr1 z)) (rf (rr2 z)) z 0 U) by (intros v Hv; split; apply Rv; lra).
  assert (d1 : forall v, 0 < v < U -> is_derive (rr1 z) v (pp1 z v*kk (z v))) by (intros v Hv; apply (drr1 e z 0 U S' I' P' v Hv); apply (Ok v Hv)). assert (d2 : forall v, 0 < v < U -> is_derive (pp1 z) v (Fo (rr1 z v) (rr2 z v)*kk (z v))) by (intros v Hv; apply (dpp1 e z 0 U S' I' P' v Hv); apply (Ok v Hv)).
  assert (d3 : forall v, 0 < v < U -> is_derive (rr2 z) v (pp2 z v*kk (z v))) by (intros v Hv; apply (drr2 e z 0 U S' I' P' v Hv); apply (Ok v Hv)). assert (d4 : forall v, 0 < v < U -> is_derive (pp2 z) v (Fo (rr2 z v) (rr1 z v)*kk (z v))) by (intros v Hv; apply (dpp2 e z 0 U S' I' P' v Hv); apply (Ok v Hv)).
  assert (q1 : 0 < rr1 z u) by (apply pow_lt; now apply Rmult_lt_0_compat). assert (q2 : 0 < rr2 z u) by (apply pow_lt; now apply Rmult_lt_0_compat).
  split; [exact q1|]. split; [exact q2|]. split; [exact (dl e z 0 U u _ (rr1 z) (pp1 z) G' Hu' (fun v Hv => Rv (rr1 z) v ltac:(lra)) d1 (der_cont _ _ _ (d2 u Hu')))|].
  split; [rewrite Fo_1; exact (dl e z 0 U u _ (pp1 z) (fun v => Fo (rr1 z v) (rr2 z v)) G' Hu' (fun v Hv => Rv (pp1 z) v ltac:(lra)) d2 (der_cont _ _ _ (dFo e _ _ u _ _ (d1 u Hu') (d3 u Hu') ltac:(lra) ltac:(lra))))|].
  split; [exact (dl e z 0 U u _ (rr2 z) (pp2 z) G' Hu' (fun v Hv => Rv (rr2 z) v ltac:(lra)) d3 (der_cont _ _ _ (d4 u Hu')))|].
  split; [rewrite (Rplus_comm (rr1 z u)), Fo_1; exact (dl e z 0 U u _ (pp2 z) (fun v => Fo (rr2 z v) (rr1 z v)) G' Hu' (fun v Hv => Rv (pp2 z) v ltac:(lra)) d4 (der_cont _ _ _ (dFo e _ _ u _ _ (d3 u Hu') (d1 u Hu') ltac:(lra) ltac:(lra))))|].
  rewrite (e1' u ltac:(lra) ltac:(lra)), (e2' u ltac:(lra) ltac:(lra)). split; [apply Neg; lra|]. split; [apply Neg; lra|].
  replace (pp1 z u^2/2 + pp2 z u^2/2 - 1/rr1 z u - 1/rr2 z u + e/(rr1 z u+rr2 z u)) with ((pp1 z u^2/2 - 1/rr1 z u) + (pp2 z u^2/2 - 1/rr2 z u) + e/(rr1 z u+rr2 z u)) by ring.
  rewrite (e1' u ltac:(lra) ltac:(lra)), (e2' u ltac:(lra) ltac:(lra)), (rr_sum e z u (I u ltac:(lra))). destruct (I u ltac:(lra)) as (_ & _ & _ & i4). replace (z u 4%nat/z u 6%nat^2 + z u 5%nat/z u 6%nat^2 + e/z u 6%nat^2) with ((z u 4%nat+z u 5%nat+e)/z u 6%nat^2) by (field; lra). rewrite i4. field. lra. }
assert (St1 : forall u, -k < u < U+k -> z u 0%nat <> 0 -> z u 4%nat < 0 -> in_state 1 (rf (rr1 z)) (rf (pp1 z)) (z u 7%nat) (rr1 z u, pp1 z u)).
{ intros u Hu N E. assert (p := P u Hu). assert (pz : z u 6%nat*z u 0%nat <> 0) by (apply Rmult_integral_contrapositive_currified; [lra|exact N]). split; [rewrite Rv by exact Hu; now apply pow2_gt_0|]. split; [exact (cl e z (-k) (U+k) u _ (pp1 z) G Hu (Rv (pp1 z)) (quo_cont _ _ u (Cz 2%nat u Hu ltac:(lia)) (Crh 0%nat u Hu ltac:(lia)) pz))|]. rewrite !Rv by exact Hu. split; [rewrite (e1' u Hu N); now apply Neg|reflexivity]. }
assert (St2 : forall u, -k < u < U+k -> z u 1%nat <> 0 -> z u 5%nat < 0 -> in_state 1 (rf (rr2 z)) (rf (pp2 z)) (z u 7%nat) (rr2 z u, pp2 z u)).
{ intros u Hu N E. assert (p := P u Hu). assert (pz : z u 6%nat*z u 1%nat <> 0) by (apply Rmult_integral_contrapositive_currified; [lra|exact N]). split; [rewrite Rv by exact Hu; now apply pow2_gt_0|]. split; [exact (cl e z (-k) (U+k) u _ (pp2 z) G Hu (Rv (pp2 z)) (quo_cont _ _ u (Cz 3%nat u Hu ltac:(lia)) (Crh 1%nat u Hu ltac:(lia)) pz))|]. rewrite !Rv by exact Hu. split; [rewrite (e2' u Hu N); now apply Neg|reflexivity]. }
split; [transitivity (rf (rr1 z) (z 0 7%nat)); [now rewrite T0|]; rewrite Rv by lra; unfold rr1; rewrite (Z0 0%nat) by lia; cbn [Alt.st]; ring|]. split.
{ assert (Q := St2 0 ltac:(lra)). rewrite T0, (Z0 1%nat), (Z0 5%nat) in Q by lia. cbn [Alt.st] in Q. specialize (Q ltac:(lra) ltac:(apply Dx)). replace (rr2 z 0, pp2 z 0) with (ph x) in Q; [exact Q|]. unfold ph, rr2, pp2. rewrite (Z0 6%nat), (Z0 1%nat), (Z0 3%nat) by lia. cbn [Alt.st]. f_equal; [ring|now rewrite Rmult_1_r]. }
destruct s; destruct K as (Zk & ->).
- destruct (hit1 e x z U Dx A Zk) as (x1 & _). split; [rewrite Rv by lra; unfold rr1; rewrite Zk; ring|]. assert (Q := St2 U ltac:(lra) ltac:(lra) h5). replace (ph (z U 6%nat, z U 3%nat)) with (rr2 z U, pp2 z U); [exact Q|]. unfold ph, rr2, pp2; cbn [fst snd]. rewrite x1. f_equal; [ring|now rewrite Rmult_1_r].
- destruct (hit2 e x z U Dx A Zk) as (x1 & _). split; [rewrite Rv by lra; unfold rr2; rewrite Zk; ring|]. assert (Q := St1 U ltac:(lra) ltac:(lra) h4). replace (ph (z U 6%nat, z U 2%nat)) with (rr1 z U, pp1 z U); [exact Q|]. unfold ph, rr1, pp1; cbn [fst snd]. rewrite x1. f_equal; [ring|now rewrite Rmult_1_r].
Qed.
End Same.
