(* Induction on an interval of the real line ; a solution either stays in an open region until the time T, or leaves it at some first time. *)
From Coq Require Import Reals ZArith Lra Lia List Classical. From Coquelicot Require Import Coquelicot.
Require Import Ode. Open Scope R_scope.

(* first time at which an open condition fails *)
Lemma first_fail (Q : R -> Prop) T : 0 < T -> (exists d, 0 < d /\ forall u, 0 < u < d -> Q u) -> (forall u, 0 < u <= T -> Q u -> exists d, 0 < d /\ forall v, u <= v < u+d -> Q v) ->
  (forall u, 0 < u <= T -> Q u) \/ (exists U, 0 < U <= T /\ (forall u, 0 < u < U -> Q u) /\ ~ Q U).
Proof.
intros T0 (d0 & d0p & H0) Op. destruct (classic (forall u, 0 < u <= T -> Q u)) as [A|A]; [now left|right].
assert (B : exists u, 0 < u <= T /\ ~ Q u) by (apply not_all_ex_not in A; destruct A as (u & A); exists u; tauto). destruct B as (b & Hb & Nb).
set (E := fun v => 0 <= v <= T /\ forall u, 0 < u < v -> Q u). destruct (completeness E) as (U & Ub & Le).
- exists T. intros v Hv. apply Hv. - exists 0. split; [lra|]. intros; lra.
- assert (U1 : 0 < U). { assert (Hm : 0 < Rmin d0 T) by (apply Rmin_pos; lra). assert (m1 := Rmin_l d0 T). assert (m2 := Rmin_r d0 T). apply Rlt_le_trans with (Rmin d0 T); [exact Hm|]. apply Ub. split; [lra|]. intros; apply H0; lra. }
  assert (U2 : U <= T) by (apply Le; intros v Hv; apply Hv).
  assert (U3 : forall u, 0 < u < U -> Q u). { intros u Hu. destruct (classic (Q u)) as [q|q]; [exact q|exfalso]. assert (U <= u); [|lra]. apply Le. intros v (Hv & Hv'). destruct (Rle_dec v u) as [L|L]; [exact L|exfalso; apply q, Hv'; lra]. }
  exists U. split; [lra|]. split; [exact U3|]. intro q. destruct (Op U ltac:(lra) q) as (d & dp & Hd).
  assert (b1 : U <= b) by (destruct (Rle_dec U b) as [L|L]; [exact L|exfalso; apply Nb, U3; lra]). assert (b2 : U+d <= b) by (destruct (Rle_dec (U+d) b) as [L|L]; [exact L|exfalso; apply Nb, Hd; lra]).
  assert (U+d/2 <= U); [|lra]. apply Ub. split; [lra|]. intros u Hu. destruct (Rlt_dec u U) as [L|L]; [apply U3; lra|apply Hd; lra].
Qed.
(* real induction *)
Lemma cind (Q : R -> Prop) T : 0 < T -> (exists d, 0 < d /\ forall u, 0 < u < d -> Q u) -> (forall u, 0 < u < T -> Q u -> exists d, 0 < d /\ forall v, u <= v < u+d -> Q v) ->
  (forall u, 0 < u < T -> (forall v, 0 < v < u -> Q v) -> Q u) -> forall u, 0 < u < T -> Q u.
Proof.
intros T0 I Op Cl u Hu. destruct (first_fail Q u) as [A|(U & HU & A & B)]; [lra|exact I|intros v Hv; apply Op; lra|apply A; lra|]. exfalso. apply B, Cl; [lra|exact A].
Qed.
Lemma cont_pos (f : R -> R) u : continuous f u -> 0 < f u -> exists d, 0 < d /\ forall v, Rabs (v-u) < d -> 0 < f v.
Proof.
intros C P. destruct (proj1 (filterlim_locally f (f u)) C (mkposreal _ P)) as (d & Hd). exists d. split; [apply cond_pos|]. intros v Hv. specialize (Hd v Hv). simpl in Hd. unfold ball in Hd; simpl in Hd; unfold AbsRing_ball, abs, minus, plus, opp in Hd; simpl in Hd. apply Rabs_lt_between in Hd. lra.
Qed.
Lemma cont_ge (f : R -> R) a b : a < b -> continuous f b -> (forall u, a < u < b -> 0 <= f u) -> 0 <= f b.
Proof.
intros ab C H. destruct (Rle_dec 0 (f b)) as [L|L]; [exact L|exfalso]. destruct (cont_pos (fun u => - f u) b) as (d & dp & Hd); [apply (continuous_opp f); exact C|lra|].
set (v := Rmax ((a+b)/2) (b-d/2)). assert (v1 := Rmax_l ((a+b)/2) (b-d/2)). assert (v2 := Rmax_r ((a+b)/2) (b-d/2)). assert (v3 : v < b) by (apply Rmax_lub_lt; lra). fold v in v1, v2.
specialize (Hd v ltac:(apply Rabs_lt_between'; lra)). specialize (H v ltac:(lra)). lra.
Qed.
(* f > 0 before b and f b = 0 : the derivative at b is <= 0 *)
Lemma der_le (f : R -> R) a b l : a < b -> is_derive f b l -> (forall u, a < u < b -> 0 < f u) -> f b = 0 -> l <= 0.
Proof.
intros ab D H Z. destruct (Rle_dec l 0) as [L|L]; [exact L|exfalso]. apply is_derive_Reals in D. destruct (D (l/2)) as (d & Hd); [lra|].
set (k := Rmin (d/2) ((b-a)/2)). assert (dp := cond_pos d). assert (k1 := Rmin_l (d/2) ((b-a)/2)). assert (k2 := Rmin_r (d/2) ((b-a)/2)). assert (k3 : 0 < k) by (apply Rmin_pos; lra). fold k in k1, k2.
specialize (Hd (-k) ltac:(lra) ltac:(rewrite Rabs_Ropp, Rabs_right; lra)). specialize (H (b+-k) ltac:(lra)). rewrite Z, Rminus_0_r in Hd. apply Rabs_lt_between in Hd.
assert (f (b+-k)/(-k) < 0); [|lra]. replace (f (b+-k)/(-k)) with (- (f (b+-k)*/k)) by (field; lra). assert (0 < f (b+-k)*/k) by (apply Rmult_lt_0_compat; [exact H|now apply Rinv_0_lt_compat]). lra.
Qed.
(* a function with a derivative >= 0 *)
Lemma incr (f df : R -> R) a b : a <= b -> (forall u, a < u < b -> is_derive f u (df u)) -> (forall u, a <= u <= b -> continuous f u) -> (forall u, a < u < b -> 0 <= df u) -> f a <= f b.
Proof.
intros ab D C P. destruct (Req_dec a b) as [<-|N]; [lra|].
assert (I : forall x y, a < x -> x <= y -> y < b -> f x <= f y).
{ intros x y Hx Hxy Hy. destruct (MVT_gen f x y df) as (c & Hc & E).
  - intros t Ht. rewrite Rmin_left, Rmax_right in Ht by lra. apply D. lra.
  - intros t Ht. rewrite Rmin_left, Rmax_right in Ht by lra. apply continuity_pt_filterlim. apply C. lra.
  - rewrite Rmin_left, Rmax_right in Hc by lra. assert (0 <= df c*(y-x)) by (apply Rmult_le_pos; [apply P|]; lra). lra. }
assert (I2 : forall y, a < y < b -> f a <= f y).
{ intros y Hy. assert (0 <= (fun t => f y - f (a-t)) 0); [|cbv beta in *; rewrite Rminus_0_r in *; lra]. apply (cont_ge (fun t => f y - f (a-t)) (-(y-a)) 0); [lra| |].
  - apply (continuous_minus (fun _ => f y) (fun t => f (a-t))); [apply continuous_const|]. apply (continuous_comp (fun t => a-t) f); [apply (ex_derive_continuous (fun t : R => a-t)); auto_derive; exact Logic.I|rewrite Rminus_0_r; apply C; lra].
  - intros t Ht. specialize (I (a-t) y ltac:(lra) ltac:(lra) ltac:(lra)). lra. }
assert (0 <= (fun t => f t - f a) b); [|cbv beta in *; lra]. apply (cont_ge (fun t => f t - f a) a b); [lra| |intros u Hu; specialize (I2 u Hu); lra].
apply (continuous_minus f (fun _ => f a)); [apply C; lra|apply continuous_const].
Qed.

Ltac posm := repeat first [assumption | apply pow2_ge_0 | lra | apply Rmult_le_pos].
Lemma der_cont (f : R -> R) x l : is_derive f x l -> continuous f x. Proof. intros H. apply (ex_derive_continuous f). now exists l. Qed.

Lemma der_pos (f : R -> R) a l : is_derive f a l -> 0 < l -> f a = 0 -> exists d, 0 < d /\ forall u, a < u < a+d -> 0 < f u.
Proof.
intros D L Z. apply is_derive_Reals in D. destruct (D (l/2)) as (d & Hd); [lra|]. exists d. split; [apply cond_pos|]. intros u Hu.
specialize (Hd (u-a) ltac:(lra) ltac:(rewrite Rabs_right; lra)). replace (a+(u-a)) with u in Hd by ring. rewrite Z, Rminus_0_r in Hd. apply Rabs_lt_between in Hd.
assert (H : f u = f u/(u-a)*(u-a)) by (field; lra). rewrite H. apply Rmult_lt_0_compat; lra.
Qed.

Section Stop.
Variables (d : nat) (F : nat -> pol).
Hypothesis OF : forall i, (i < d)%nat -> okv d (F i).
Variable P : (nat -> R) -> Prop.
Hypothesis Pext : forall z z', (forall i, (i < d)%nat -> z i = z' i) -> P z -> P z'.
Hypothesis Pop : forall z A B u, sol d F z A B -> A < u < B -> P (z u) -> exists k, 0 < k /\ forall v, Rabs (v-u) < k -> P (z v).
Variables (x : nat -> R) (M T : R).
Hypothesis T0 : 0 < T. Hypothesis M0 : 0 <= M. Hypothesis Bx : brn d x M.
Hypothesis Ini : forall z e, 0 < e -> sol d F z (-e) e -> (forall i, (i < d)%nat -> z 0 i = x i) -> exists k, 0 < k /\ forall u, 0 < u < k -> P (z u).
Hypothesis Bnd : forall S z e, 0 <= S <= T -> 0 < e -> sol d F z (-e) (S+e) -> (forall i, (i < d)%nat -> z 0 i = x i) -> (forall u, 0 < u < S -> P (z u)) -> brn d (z S) M.
Definition stays S := exists z e, 0 < e /\ sol d F z (-e) (S+e) /\ (forall i, (i < d)%nat -> z 0 i = x i) /\ forall u, 0 < u <= S -> P (z u).
Definition leaves := exists z e U, 0 < e /\ 0 < U <= T /\ sol d F z (-e) (U+e) /\ (forall i, (i < d)%nat -> z 0 i = x i) /\ (forall u, 0 < u < U -> P (z u)) /\ ~ P (z U).
Theorem stay_or_leave : stays T \/ leaves.
Proof.
destruct (local_b d F OF M M0) as (h & hp & Loc). set (q := h/2). assert (qp : 0 < q) by (unfold q; lra). assert (Eq : h = 2*q) by (unfold q; field).
assert (A : forall n, stays (Rmin (INR n*q) T) \/ leaves).
{ induction n as [|n [(z & e & ep & Sz & z0 & Pz)|Lv]]; [left| |now right].
  - simpl. rewrite Rmult_0_l, Rmin_left by lra. destruct (Loc x Bx) as (z & Sz & z0 & _). exists z, h. rewrite Rplus_0_l. split; [exact hp|]. split; [exact Sz|]. split; [intros i _; apply z0|]. intros u Hu. exfalso. lra.
  - assert (Tp : 0 <= INR n*q) by (apply Rmult_le_pos; [apply pos_INR|lra]). set (Tn := Rmin (INR n*q) T) in *. assert (Tn0 : 0 <= Tn) by (unfold Tn; apply Rmin_glb; lra). assert (TnT : Tn <= T) by apply Rmin_r.
    destruct (Loc (z Tn) (Bnd Tn z e ltac:(lra) ep Sz z0 ltac:(intros; apply Pz; lra))) as (g & Sg & g0 & _).
    set (T' := Rmin (INR (S n)*q) T). assert (HT' : Tn <= T' <= Tn + q). { unfold T', Tn. rewrite S_INR. unfold Rmin. repeat destruct (Rle_dec _ _); lra. }
    assert (T'0 : 0 < T'). { unfold T'. apply Rmin_pos; [|exact T0]. apply Rmult_lt_0_compat; [apply lt_0_INR; lia|exact qp]. } assert (T'T : T' <= T) by apply Rmin_r.
    set (Z := glue z (fun t => g (t+-Tn)) Tn). set (k := Rmin e q). assert (E1 := Rmin_l e q). assert (E2 := Rmin_r e q). assert (E3 : 0 < Rmin e q) by (apply Rmin_pos; lra). fold k in E1, E2, E3.
    assert (SZ : sol d F Z (-k) (T'+k)).
    { apply (glue_sol d F OF z (fun t => g (t+-Tn)) Tn _ _ k); auto; try lra.
      - eapply sol_inc; [| |exact Sz]; lra.
      - eapply sol_inc; [| |apply (sol_shift d F g (-h) h (-Tn) Sg)]; lra.
      - intros i Hi. replace (Tn+-Tn) with 0 by ring. symmetry. apply g0. }
    assert (Z0 : forall i, (i < d)%nat -> Z 0 i = x i) by (intros i Hi; unfold Z, glue; destruct (Rle_dec 0 Tn); [now apply z0|lra]).
    destruct (first_fail (fun u => P (Z u)) T' T'0) as [A|(U & HU & A & B)].
    + apply (Ini Z k E3); [eapply sol_inc; [| |exact SZ]; lra|exact Z0].
    + intros u Hu Pu. destruct (Pop Z _ _ u SZ ltac:(lra) Pu) as (k' & k'p & Hk'). exists k'. split; [exact k'p|]. intros v Hv. apply Hk'. apply Rabs_lt_between'. lra.
    + left. exists Z, k. auto.
    + right. exists Z, k, U. split; [exact E3|]. split; [lra|]. split; [eapply sol_inc; [| |exact SZ]; lra|]. auto. }
destruct (archimed (T/q)) as [A1 _]. assert (Tq : 0 <= T/q) by (apply Rmult_le_pos; [lra|apply Rlt_le, Rinv_0_lt_compat, qp]).
assert (Hup : (0 <= up (T/q))%Z) by (apply le_IZR; lra). specialize (A (Z.to_nat (up (T/q)))).
assert (NE : INR (Z.to_nat (up (T/q))) = IZR (up (T/q))) by (rewrite INR_IZR_INZ, Z2Nat.id by exact Hup; reflexivity). rewrite NE in A.
assert (T <= IZR (up (T/q))*q). { apply (Rmult_le_reg_r (/q)); [now apply Rinv_0_lt_compat|]. rewrite Rmult_assoc, Rinv_r, Rmult_1_r by lra. unfold Rdiv in A1. lra. }
rewrite Rmin_right in A by lra. exact A.
Qed.
End Stop.
