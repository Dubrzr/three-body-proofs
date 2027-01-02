(* A bound motion : each electron hits the nucleus again and again ; its hits can be numbered. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Run Rev Open Curve Exist Limit Uniq Alg Grow Phys Flight Atom Scale. Open Scope R_scope.

Lemma bound_swap R1 R2 : bound R1 R2 -> bound R2 R1. Proof. unfold bound. tauto. Qed.
Notation rv := (sc 1 (-1)).
Lemma rv_at f t : rv f t = f (- t). Proof. unfold sc. rewrite Rmult_1_l. f_equal. ring. Qed.
Lemma motion_rv A B E R1 R2 : motion A B E R1 R2 -> motion A B E (rv R1) (rv R2).
Proof. intros Mo. assert (H := motion_scale A B E 1 (-1) R1 R2 ltac:(lra) ltac:(lra) Mo). replace (A*(1^3*(-1)^2)) with A in H by ring. replace (B*(1^3*(-1)^2)) with B in H by ring. replace (E*(1^2*(-1)^2)) with E in H by ring. exact H. Qed.
Lemma lim_rv f : is_lim (rv f) p_infty p_infty -> is_lim f m_infty p_infty.
Proof. intros H. apply is_lim_spec in H. apply is_lim_spec. intros M. destruct (H M) as (N & HN). exists (-N). intros t Ht. assert (Q := HN (-t) ltac:(lra)). rewrite rv_at, Ropp_involutive in Q. exact Q. Qed.

Lemma goes A B E R1 R2 t : motion A B E R1 R2 -> 0 <= B < A -> (forall t', t < t' -> R1 t' <> 0) -> is_lim R1 p_infty p_infty.
Proof.
intros (C & P & N1 & _) AB H. apply (drift A B R1 (Derive R1) R2 (t+1) AB). intros s Hs. destruct (P s) as (p1 & p2 & _). assert (q : 0 < R1 s) by (assert (Q := H s ltac:(lra)); lra). destruct (N1 s q) as (Ex & D2). split; [exact q|]. split; [now apply Derive_correct|]. split; [exact D2|exact p2].
Qed.
Lemma bound_again A B E R1 R2 : motion A B E R1 R2 -> 0 <= B < A -> bound R1 R2 -> back_again R1.
Proof.
intros Mo AB ((L1 & _) & (L2 & _)) t. split.
- destruct (classic (exists t', t < t' /\ R1 t' = 0)) as [Q|Q]; [exact Q|exfalso]. apply L1. apply (goes A B E R1 R2 t Mo AB). intros t' Ht' Z. apply Q. now exists t'.
- destruct (classic (exists t', t' < t /\ R1 t' = 0)) as [Q|Q]; [exact Q|exfalso]. apply L2, lim_rv. apply (goes A B E (rv R1) (rv R2) (-t) (motion_rv _ _ _ _ _ Mo) AB). intros t' Ht' Z. rewrite rv_at in Z. apply Q. exists (-t'). split; [lra|exact Z].
Qed.

Definition after (R1 R2 : R -> R) t b := t < b /\ (R1 b = 0 \/ R2 b = 0) /\ forall u, t < u < b -> 0 < R1 u /\ 0 < R2 u.
Lemma next_ex A B E R1 R2 t : motion A B E R1 R2 -> back_again R1 -> exists b, after R1 R2 t b.
Proof.
intros (C & P & _ & _ & _ & Is) Re. destruct (Re t) as ((t' & Lt & Zt) & _). destruct (Is t) as (d & dp & Hd). set (q := fun u => R1 u*R2 u).
assert (Cq : forall u, continuous q u) by (intros u; exact (continuous_mult R1 R2 u (proj1 (C u)) (proj2 (C u)))). assert (Pq : forall u, 0 <= q u) by (intros u; destruct (P u) as (a & b & _); now apply Rmult_le_pos).
assert (Pos : forall u, 0 < q u -> 0 < R1 u /\ 0 < R2 u). { intros u Hu. destruct (P u) as ([a|a] & [b|b] & _); [now split| | |]; unfold q in Hu; exfalso; [rewrite <- b in Hu|rewrite <- a in Hu|rewrite <- a in Hu]; lra. }
set (s := t + Rmin d (t'-t)/2). assert (m1 := Rmin_l d (t'-t)). assert (m2 := Rmin_r d (t'-t)). assert (mp : 0 < Rmin d (t'-t)) by (apply Rmin_pos; lra). assert (Hs : t < s /\ s < t' /\ s < t+d) by (unfold s; lra).
assert (Qs : 0 < q s). { destruct (Hd s) as (a & b); [rewrite Rabs_right; lra|]. now apply Rmult_lt_0_compat. }
destruct (first_zero q s t' Cq Pq Qs ltac:(lra)) as (b & Hb & Zb & Fb); [unfold q; rewrite Zt; ring|]. exists b. split; [lra|]. split; [apply Rmult_integral; exact Zb|].
intros u Hu. destruct (Rlt_le_dec u s) as [L|L]; [apply Hd; rewrite Rabs_right; lra|apply Pos, Fb; lra].
Qed.
Lemma after_one R1 R2 t b b' : after R1 R2 t b -> after R1 R2 t b' -> b = b'.
Proof. intros (a1 & a2 & a3) (c1 & c2 & c3). destruct (Rtotal_order b b') as [L|[L|L]]; [|exact L|]; exfalso; [destruct (c3 b ltac:(lra))|destruct (a3 b' ltac:(lra))]; lra. Qed.
Lemma the_after R1 R2 t : (exists b, after R1 R2 t b) -> after R1 R2 t (the (after R1 R2 t)).
Proof. intros (b & Hb). apply the_ok. exists b. split; [exact Hb|]. intros b' Hb'. exact (after_one _ _ _ _ _ Hb Hb'). Qed.

Section Count.
Variables (A B E : R) (R1 R2 : R -> R).
Hypothesis Mo : motion A B E R1 R2. Hypothesis B1 : back_again R1. Hypothesis B2 : back_again R2.
Definition nxt t := the (after R1 R2 t).
Definition prv t := - the (after (rv R1) (rv R2) (-t)).
Lemma nxt_ok t : after R1 R2 t (nxt t). Proof. apply the_after. exact (next_ex A B E R1 R2 t Mo B1). Qed.
Lemma prv_ok t : prv t < t /\ (R1 (prv t) = 0 \/ R2 (prv t) = 0) /\ forall u, prv t < u < t -> 0 < R1 u /\ 0 < R2 u.
Proof.
assert (Re : back_again (rv R1)). { intros s. destruct (B1 (-s)) as ((a & La & Za) & (b & Lb & Zb)). split; [exists (-b)|exists (-a)]; (split; [lra|rewrite rv_at, Ropp_involutive; assumption]). }
destruct (the_after (rv R1) (rv R2) (-t) (next_ex A B E _ _ (-t) (motion_rv _ _ _ _ _ Mo) Re)) as (a1 & a2 & a3). unfold prv. set (b := the (after (rv R1) (rv R2) (- t))) in *. rewrite !rv_at in a2. split; [lra|]. split; [exact a2|]. intros u Hu. assert (Q := a3 (-u) ltac:(lra)). now rewrite !rv_at, Ropp_involutive in Q.
Qed.
Definition TT (k : Z) : R := if (0 <=? k)%Z then Nat.iter (Z.to_nat k) nxt (nxt 0) else Nat.iter (Z.to_nat (-k)) prv (nxt 0).
Lemma TT_up n : TT (Z.of_nat n) = Nat.iter n nxt (nxt 0). Proof. unfold TT. destruct (Z.leb_spec 0 (Z.of_nat n)) as [L|L]; [|lia]. now rewrite Nat2Z.id. Qed.
Lemma TT_dn n : TT (- Z.of_nat n)%Z = Nat.iter n prv (nxt 0).
Proof. destruct n as [|n]; [reflexivity|]. unfold TT. destruct (Z.leb_spec 0 (- Z.of_nat (S n))) as [L|L]; [lia|]. now replace (Z.to_nat (- - Z.of_nat (S n))) with (S n) by lia. Qed.
Lemma TT_step k : TT k < TT (k+1)%Z /\ forall u, TT k < u < TT (k+1)%Z -> 0 < R1 u /\ 0 < R2 u.
Proof.
destruct (Z_le_gt_dec 0 k) as [L|L].
- replace k with (Z.of_nat (Z.to_nat k)) by lia. replace (Z.of_nat (Z.to_nat k) + 1)%Z with (Z.of_nat (S (Z.to_nat k))) by lia. rewrite !TT_up. cbn [Nat.iter nat_rect]. destruct (nxt_ok (Nat.iter (Z.to_nat k) nxt (nxt 0))) as (a & _ & b). now split.
- replace k with (- Z.of_nat (S (Z.to_nat (-k-1))))%Z by lia. replace (- Z.of_nat (S (Z.to_nat (-k-1))) + 1)%Z with (- Z.of_nat (Z.to_nat (-k-1)))%Z by lia. rewrite !TT_dn. cbn [Nat.iter nat_rect]. destruct (prv_ok (Nat.iter (Z.to_nat (-k-1)) prv (nxt 0))) as (a & _ & b). now split.
Qed.
Lemma TT_zero k : R1 (TT k) = 0 \/ R2 (TT k) = 0.
Proof.
destruct (Z_le_gt_dec 0 k) as [L|L].
- replace k with (Z.of_nat (Z.to_nat k)) by lia. rewrite TT_up. destruct (Z.to_nat k) as [|n]; cbn [Nat.iter nat_rect]; apply nxt_ok.
- replace k with (- Z.of_nat (S (Z.to_nat (-k-1))))%Z by lia. rewrite TT_dn. cbn [Nat.iter nat_rect]. apply prv_ok.
Qed.
Definition cc (k : Z) : bool := if Req_EM_T (R1 (TT k)) 0 then true else false.
Theorem numbered : hits cc R1 R2 TT /\ both cc.
Proof.
destruct Mo as (_ & P & _ & _ & _ & Is). assert (Inc : forall k, TT k < TT (k+1)%Z) by (intros k; apply TT_step). assert (Nz : forall k, ~ (0 < R1 (TT k) /\ 0 < R2 (TT k))) by (intros k (a & b); destruct (TT_zero k); lra).
assert (Hz : forall t, R1 t = 0 \/ R2 t = 0 <-> exists k, t = TT k).
{ intros t. split; [|intros (k & ->); apply TT_zero]. intros Z0. destruct (seq_in R1 R2 TT Inc Nz Is t) as (k & Hk). exists k. destruct (Req_dec t (TT k)) as [Q|Q]; [exact Q|exfalso]. destruct (TT_step k) as (_ & F). destruct (F t ltac:(lra)). lra. }
split; [split; [exact Inc|split; [exact Hz|]]|].
- intros k. unfold cc. destruct (Req_EM_T (R1 (TT k)) 0) as [Q|Q]; [exact Q|]. destruct (TT_zero k); [contradiction|assumption].
- assert (K1 : forall k, R1 (TT k) = 0 -> cc k = true) by (intros k Q; unfold cc; destruct (Req_EM_T (R1 (TT k)) 0); [reflexivity|contradiction]).
  assert (K2 : forall k, R2 (TT k) = 0 -> cc k = false) by (intros k Q; unfold cc; destruct (Req_EM_T (R1 (TT k)) 0) as [q|q]; [destruct (P (TT k)) as (_ & _ & S); lra|reflexivity]).
  intros n b. destruct (B1 (TT n)) as ((a & La & Za) & (a' & La' & Za')). destruct (B2 (TT n)) as ((d & Ld & Zd) & (d' & Ld' & Zd')). destruct b.
  + destruct (proj1 (Hz a) (or_introl Za)) as (k & ->). destruct (proj1 (Hz a') (or_introl Za')) as (k' & ->). apply (seq_inj TT Inc) in La. apply (seq_inj TT Inc) in La'. split; [exists k|exists k']; (split; [lia|now apply K1]).
  + destruct (proj1 (Hz d) (or_intror Zd)) as (k & ->). destruct (proj1 (Hz d') (or_intror Zd')) as (k' & ->). apply (seq_inj TT Inc) in Ld. apply (seq_inj TT Inc) in Ld'. split; [exists k|exists k']; (split; [lia|now apply K2]).
Qed.
End Count.
(* conversely a motion which hits again and again is bound *)
Lemma again_bound R1 R2 : back_again R1 -> back_again R2 -> bound R1 R2.
Proof.
assert (K : forall f, back_again f -> ~ is_lim f p_infty p_infty /\ ~ is_lim f m_infty p_infty).
{ intros f Re. split; intros H; apply is_lim_spec in H; destruct (H 0) as (N & HN); destruct (Re N) as ((a & La & Za) & (b & Lb & Zb)); [assert (Q := HN a La)|assert (Q := HN b Lb)]; lra. }
intros H1 H2. destruct (K R1 H1), (K R2 H2). unfold bound. tauto.
Qed.
