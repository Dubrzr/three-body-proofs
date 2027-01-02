(* A pair of functions which is locally read on regular curves is a motion. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Run Rev Open Curve Exist Limit Uniq Alg Grow Phys Flight Atom Clock. Require Motion. Open Scope R_scope.

Section Regular.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Notation Fo := (Motion.Fo e).
Notation good := (good e).
Notation mot := (motion 1 e (-1)).
Definition reads (R1 R2 : R -> R) (z : R -> nat -> R) A B := forall u, A < u < B -> R1 (z u 7%nat) = rr1 z u /\ R2 (z u 7%nat) = rr2 z u.
Definition loc (R1 R2 : R -> R) t := exists z A B u, A < u < B /\ good z A B /\ z u 7%nat = t /\ reads R1 R2 z A B.

Lemma loc_swap R1 R2 t : loc R1 R2 t -> loc R2 R1 t.
Proof. intros (z & A & B & u & Hu & G & T & Rd). exists (fun u => exch (z u)), A, B, u. split; [exact Hu|]. split; [now apply good_exch|]. split; [exact T|]. intros v Hv. destruct (Rd v Hv) as (a & b). now split. Qed.
Lemma good_flip z A B : good z A B -> good (fun u => flip (z u)) A B.
Proof. intros (S & I & P). split; [exact (flip_sol e z A B S)|]. split; intros u Hu; [|exact (P u Hu)]. destruct (I u Hu) as (i1 & i2 & i3 & i4). unfold Field.inv; cbn [flip]. replace ((- z u 0%nat)^2) with (z u 0%nat^2) by ring. replace ((- z u 2%nat)^2) with (z u 2%nat^2) by ring. auto. Qed.
Lemma flip_rr1 z u : rr1 (fun u => flip (z u)) u = rr1 z u. Proof. unfold rr1; cbn [flip]. ring. Qed.
Lemma reads_flip R1 R2 z A B : reads R1 R2 z A B -> reads R1 R2 (fun u => flip (z u)) A B.
Proof. intros Rd u Hu. destruct (Rd u Hu) as (a & b). split; [rewrite flip_rr1; exact a|exact b]. Qed.
Lemma reads_sub R1 R2 z A B A' B' : A <= A' -> B' <= B -> reads R1 R2 z A B -> reads R1 R2 z A' B'. Proof. intros a b Rd u Hu. apply Rd. lra. Qed.
Lemma reads_exch R1 R2 z A B : reads R1 R2 z A B -> reads R2 R1 (fun u => exch (z u)) A B. Proof. intros Rd u Hu. destruct (Rd u Hu). now split. Qed.

(* one may choose the sign of X1 *)
Lemma loc_pos1 R1 R2 t : loc R1 R2 t -> 0 < R1 t -> exists z A B u, A < u < B /\ good z A B /\ z u 7%nat = t /\ reads R1 R2 z A B /\ forall v, A < v < B -> 0 < z v 0%nat.
Proof.
intros (z & A & B & u & Hu & G & T & Rd) H.
assert (K : exists z, good z A B /\ z u 7%nat = t /\ reads R1 R2 z A B /\ 0 < z u 0%nat).
{ destruct (Rd u Hu) as (a & _). rewrite T in a. rewrite a in H. destruct (Rtotal_order (z u 0%nat) 0) as [L|[L|L]].
  - exists (fun u => flip (z u)). split; [now apply good_flip|]. split; [exact T|]. split; [now apply reads_flip|]. cbn [flip]. lra.
  - unfold rr1 in H. rewrite L in H. replace ((z u 6%nat*0)^2) with 0 in H by ring. lra.
  - now exists z. }
clear z G T Rd. destruct K as (z & G & T & Rd & P). destruct (cont_pos (fun u => z u 0%nat) u (good_cont e z A B 0 u G Hu ltac:(lia)) P) as (d & dp & Hd).
exists z, (Rmax A (u-d)), (Rmin B (u+d)), u. assert (m1 := Rmax_l A (u-d)). assert (m2 := Rmax_r A (u-d)). assert (m3 := Rmin_l B (u+d)). assert (m4 := Rmin_r B (u+d)).
split; [split; [apply Rmax_lub_lt; lra|apply Rmin_glb_lt; lra]|]. split; [exact (good_sub e z A B _ _ m1 m3 G)|]. split; [exact T|]. split; [exact (reads_sub _ _ z A B _ _ m1 m3 Rd)|]. intros v Hv. apply Hd. apply Rabs_def1; lra.
Qed.
Lemma loc_pos2 R1 R2 t : loc R1 R2 t -> 0 < R1 t -> 0 < R2 t -> exists z A B u, A < u < B /\ good z A B /\ z u 7%nat = t /\ reads R1 R2 z A B /\ forall v, A < v < B -> 0 < z v 0%nat /\ 0 < z v 1%nat.
Proof.
intros L H1 H2. destruct (loc_pos1 R1 R2 t L H1) as (z & A & B & u & Hu & G & T & Rd & P1).
assert (K : exists z, good z A B /\ z u 7%nat = t /\ reads R1 R2 z A B /\ (forall v, A < v < B -> 0 < z v 0%nat) /\ 0 < z u 1%nat).
{ destruct (Rd u Hu) as (_ & b). rewrite T in b. rewrite b in H2. destruct (Rtotal_order (z u 1%nat) 0) as [Q|[Q|Q]].
  - exists (fun u => exch (flip (exch (z u)))). split; [exact (good_exch e _ A B (good_flip _ A B (good_exch e z A B G)))|]. split; [exact T|]. split; [exact (reads_exch _ _ _ A B (reads_flip _ _ _ A B (reads_exch _ _ _ A B Rd)))|]. cbn [exch flip]. split; [exact P1|lra].
  - unfold rr2 in H2. rewrite Q in H2. replace ((z u 6%nat*0)^2) with 0 in H2 by ring. lra.
  - now exists z. }
clear z G T Rd P1. destruct K as (z & G & T & Rd & P1 & P). destruct (cont_pos (fun u => z u 1%nat) u (good_cont e z A B 1 u G Hu ltac:(lia)) P) as (d & dp & Hd).
exists z, (Rmax A (u-d)), (Rmin B (u+d)), u. assert (m1 := Rmax_l A (u-d)). assert (m2 := Rmax_r A (u-d)). assert (m3 := Rmin_l B (u+d)). assert (m4 := Rmin_r B (u+d)).
split; [split; [apply Rmax_lub_lt; lra|apply Rmin_glb_lt; lra]|]. split; [exact (good_sub e z A B _ _ m1 m3 G)|]. split; [exact T|]. split; [exact (reads_sub _ _ z A B _ _ m1 m3 Rd)|]. intros v Hv. split; [apply P1; lra|]. apply Hd. apply Rabs_def1; lra.
Qed.
Lemma rr_diff z A B u : good z A B -> A < u < B -> (exists l, is_derive (rr1 z) u l) /\ exists l, is_derive (rr2 z) u l.
Proof.
intros (S & _) Hu. assert (d6 := drh e z A B u S Hu). assert (d0 := dX1 e z A B u S Hu). assert (d1 := dX2 e z A B u S Hu).
split; eexists; [exact (is_derive_pow _ 2 u _ (is_derive_mult _ _ u _ _ d6 d0 Rmult_comm))|exact (is_derive_pow _ 2 u _ (is_derive_mult _ _ u _ _ d6 d1 Rmult_comm))].
Qed.
Lemma loc_cont R1 R2 t : loc R1 R2 t -> continuous R1 t /\ continuous R2 t.
Proof.
intros (z & A & B & u & Hu & G & <- & Rd). destruct (rr_diff z A B u G Hu) as ((l1 & D1) & (l2 & D2)).
split; [exact (cl e z A B u R1 (rr1 z) G Hu (fun v Hv => proj1 (Rd v Hv)) (der_cont _ _ _ D1))|exact (cl e z A B u R2 (rr2 z) G Hu (fun v Hv => proj2 (Rd v Hv)) (der_cont _ _ _ D2))].
Qed.
Lemma loc_signs R1 R2 t : loc R1 R2 t -> 0 <= R1 t /\ 0 <= R2 t /\ 0 < R1 t + R2 t.
Proof.
intros (z & A & B & u & Hu & G & <- & Rd). destruct (Rd u Hu) as (a & b). rewrite a, b. destruct G as (_ & I & P). rewrite (rr_sum e z u (I u Hu)). split; [apply pow2_ge_0|]. split; [apply pow2_ge_0|]. apply pow_lt. now apply P.
Qed.
Lemma speed R1 R2 z A B u : good z A B -> reads R1 R2 z A B -> (forall v, A < v < B -> 0 < z v 0%nat) -> A < u < B -> is_derive R1 (z u 7%nat) (pp1 z u) /\ is_derive (Derive R1) (z u 7%nat) (Fo (rr1 z u) (rr2 z u)).
Proof.
intros G Rd P Hu. assert (G' := G). destruct G' as (S & I & Pr). assert (D1 : forall v, A < v < B -> is_derive (rr1 z) v (pp1 z v*kk (z v))) by (intros v Hv; exact (drr1 e z A B S I Pr v Hv (P v Hv))). assert (D2 : forall v, A < v < B -> is_derive (pp1 z) v (Fo (rr1 z v) (rr2 z v)*kk (z v))) by (intros v Hv; exact (dpp1 e z A B S I Pr v Hv (P v Hv))).
assert (K : forall v, A < v < B -> is_derive R1 (z v 7%nat) (pp1 z v)) by (intros v Hv; exact (dl e z A B v R1 (rr1 z) (pp1 z) G Hv (fun w Hw => proj1 (Rd w Hw)) D1 (der_cont _ _ _ (D2 v Hv)))).
split; [exact (K u Hu)|]. apply (dl e z A B u (Derive R1) (pp1 z) (fun v => Fo (rr1 z v) (rr2 z v)) G Hu); [intros v Hv; exact (is_derive_unique _ _ _ (K v Hv))|exact D2|].
destruct (rr_diff z A B u G Hu) as ((l1 & q1) & (l2 & q2)). assert (p1 : 0 < rr1 z u) by (apply pow_lt, Rmult_lt_0_compat; [now apply Pr|now apply P]). assert (p2 : 0 <= rr2 z u) by apply pow2_ge_0.
exact (der_cont _ _ _ (dFo e (rr1 z) (rr2 z) u l1 l2 q1 q2 ltac:(lra) ltac:(lra))).
Qed.
Lemma loc_newton R1 R2 t : loc R1 R2 t -> 0 < R1 t -> ex_derive R1 t /\ is_derive (Derive R1) t (- (1/R1 t^2) + e/(R1 t+R2 t)^2).
Proof.
intros L H. destruct (loc_pos1 R1 R2 t L H) as (z & A & B & u & Hu & G & T & Rd & P). destruct (speed R1 R2 z A B u G Rd P Hu) as (D1 & D2). destruct (Rd u Hu) as (a & b). rewrite T in D1, D2, a, b. split; [now exists (pp1 z u)|]. rewrite Fo_1, a, b. exact D2.
Qed.
Lemma loc_energy R1 R2 t : loc R1 R2 t -> 0 < R1 t -> 0 < R2 t -> Derive R1 t^2/2 + Derive R2 t^2/2 - 1/R1 t - 1/R2 t + e/(R1 t+R2 t) = -1.
Proof.
intros L H1 H2. destruct (loc_pos2 R1 R2 t L H1 H2) as (z & A & B & u & Hu & G & T & Rd & P).
destruct (speed R1 R2 z A B u G Rd (fun v Hv => proj1 (P v Hv)) Hu) as (D1 & _). destruct (speed R2 R1 (fun u => exch (z u)) A B u (good_exch e z A B G) (reads_exch _ _ z A B Rd) (fun v Hv => proj2 (P v Hv)) Hu) as (D2 & _). cbn [exch] in D2. destruct (Rd u Hu) as (a & b). rewrite T in *.
rewrite (is_derive_unique _ _ _ D1), (is_derive_unique _ _ _ D2), a, b. destruct (P u Hu) as (p0 & p1). destruct G as (S & I & Pr). assert (pr := Pr u Hu). destruct (I u Hu) as (i1 & i2 & i3 & i4). rewrite (rr_sum e z u (I u Hu)).
assert (q1 : pp1 z u^2/2 - 1/rr1 z u = z u 4%nat/z u 6%nat^2) by (unfold pp1, rr1; field_simplify_eq; [|split; lra]; rewrite i2; ring).
assert (q2 : pp1 (fun u => exch (z u)) u^2/2 - 1/rr2 z u = z u 5%nat/z u 6%nat^2) by (unfold pp1, rr2; cbn [exch]; field_simplify_eq; [|split; lra]; rewrite i3; ring).
replace (pp1 z u^2/2 + pp1 (fun u => exch (z u)) u^2/2 - 1/rr1 z u - 1/rr2 z u + e/z u 6%nat^2) with ((pp1 z u^2/2 - 1/rr1 z u) + (pp1 (fun u => exch (z u)) u^2/2 - 1/rr2 z u) + e/z u 6%nat^2) by ring.
rewrite q1, q2. replace (z u 4%nat/z u 6%nat^2 + z u 5%nat/z u 6%nat^2 + e/z u 6%nat^2) with ((z u 4%nat + z u 5%nat + e)/z u 6%nat^2) by (field; lra). rewrite i4. field. lra.
Qed.
Theorem loc_motion R1 R2 : (forall t, loc R1 R2 t) -> (forall t, exists d, 0 < d /\ forall u, 0 < Rabs (u-t) < d -> 0 < R1 u /\ 0 < R2 u) -> mot R1 R2.
Proof.
intros L Is. split; [intros t; now apply loc_cont|]. split; [intros t; now apply loc_signs|]. split; [intros t; now apply loc_newton|]. split; [intros t Ht; rewrite (Rplus_comm (R1 t)); apply loc_newton; [now apply loc_swap|exact Ht]|]. split; [intros t; now apply loc_energy|exact Is].
Qed.
End Regular.
