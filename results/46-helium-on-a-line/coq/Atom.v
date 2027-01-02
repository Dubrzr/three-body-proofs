(* Motions of the atom, in time ; energies ; from one hit to the next. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Run Rev Open Curve Exist Limit Uniq Alg Grow Phys Flight. Require Motion. Require Export Statement. Open Scope R_scope.

Lemma motion_swap A B E R1 R2 : motion A B E R1 R2 -> motion A B E R2 R1.
Proof.
intros (C & P & N1 & N2 & En & Is). split; [intros t; split; apply C|]. split; [intros t; destruct (P t) as (a & b & c); repeat split; lra|]. split; [intros t Ht; rewrite (Rplus_comm (R2 t)); now apply N2|]. split; [intros t Ht; rewrite (Rplus_comm (R2 t)); now apply N1|].
split; [intros t H2 H1; rewrite (Rplus_comm (R2 t)); rewrite <- (En t H1 H2); ring|]. intros t. destruct (Is t) as (d & dp & H). exists d. split; [exact dp|]. intros u Hu. destruct (H u Hu). now split.
Qed.

(* an increasing sequence of zeros, when the zeros are isolated, covers the whole line *)
Section Seq.
Variables (R1 R2 : R -> R) (T : Z -> R).
Hypothesis Inc : forall k, T k < T (k+1)%Z.
Lemma seq_lt j k : (j < k)%Z -> T j < T k.
Proof. intros H. replace k with (j + Z.of_nat (S (Z.to_nat (k-j-1))))%Z by lia. induction (Z.to_nat (k-j-1)) as [|n IH]; [apply Inc|]. eapply Rlt_trans; [exact IH|]. replace (j + Z.of_nat (S (S n)))%Z with (j + Z.of_nat (S n) + 1)%Z by lia. apply Inc. Qed.
Lemma seq_le j k : (j <= k)%Z -> T j <= T k. Proof. intros H. destruct (Z.eq_dec j k) as [->|N]; [lra|]. assert (K := seq_lt j k ltac:(lia)). lra. Qed.
Lemma seq_inj j k : T j < T k -> (j < k)%Z. Proof. intros H. destruct (Z_lt_le_dec j k) as [L|L]; [exact L|]. assert (K := seq_le k j L). lra. Qed.
Lemma seq_in' t : (exists k, t < T k) -> (exists k, T k < t) -> exists k, T k <= t < T (k+1)%Z.
Proof.
intros (m & Hm) (j & Hj). assert (L := seq_inj j m ltac:(lra)). replace m with (j + Z.of_nat (Z.to_nat (m-j)))%Z in Hm by lia. clear L. induction (Z.to_nat (m-j)) as [|n IH]; [replace (j + Z.of_nat 0)%Z with j in Hm by lia; lra|].
destruct (Rlt_le_dec t (T (j + Z.of_nat n)%Z)) as [H|H]; [now apply IH|]. exists (j + Z.of_nat n)%Z. split; [exact H|]. replace (j + Z.of_nat n + 1)%Z with (j + Z.of_nat (S n))%Z by lia. exact Hm.
Qed.
Hypothesis Nz : forall k, ~ (0 < R1 (T k) /\ 0 < R2 (T k)).
Hypothesis Is : forall t, exists d, 0 < d /\ forall u, 0 < Rabs (u-t) < d -> 0 < R1 u /\ 0 < R2 u.
Lemma seq_up M : exists k, M < T k.
Proof.
destruct (classic (exists k, M < T k)) as [H|H]; [exact H|exfalso]. assert (H' : forall k, T k <= M) by (intros k; destruct (Rle_dec (T k) M) as [L|L]; [exact L|exfalso; apply H; exists k; lra]).
destruct (completeness (fun x => exists k, x = T k)) as (s & Ub & Le); [exists M; intros x (k & ->); apply H'|exists (T 0%Z), 0%Z; reflexivity|]. destruct (Is s) as (d & dp & Hd).
destruct (classic (exists k, s - d < T k)) as [(k & Hk)|N].
- assert (a1 : T (k+1)%Z <= s) by (apply Ub; now exists (k+1)%Z). assert (a2 := Inc k). apply (Nz k), Hd. rewrite Rabs_left; lra.
- assert (s <= s - d); [|lra]. apply Le. intros x (k & ->). destruct (Rle_dec (T k) (s-d)) as [L|L]; [exact L|exfalso; apply N; exists k; lra].
Qed.
Lemma seq_dn M : exists k, T k < M.
Proof.
destruct (classic (exists k, T k < M)) as [H|H]; [exact H|exfalso]. assert (H' : forall k, M <= T k) by (intros k; destruct (Rle_dec M (T k)) as [L|L]; [exact L|exfalso; apply H; exists k; lra]).
destruct (completeness (fun x => exists k, x = - T k)) as (s & Ub & Le); [exists (-M); intros x (k & ->); specialize (H' k); lra|exists (- T 0%Z), 0%Z; reflexivity|]. destruct (Is (-s)) as (d & dp & Hd).
destruct (classic (exists k, s - d < - T k)) as [(k & Hk)|N].
- assert (a1 : - T (k-1)%Z <= s) by (apply Ub; now exists (k-1)%Z). assert (a2 := seq_lt (k-1) k ltac:(lia)). apply (Nz k), Hd. rewrite Rabs_right; lra.
- assert (s <= s - d); [|lra]. apply Le. intros x (k & ->). destruct (Rle_dec (- T k) (s-d)) as [L|L]; [exact L|exfalso; apply N; exists k; lra].
Qed.
Lemma seq_in t : exists k, T k <= t < T (k+1)%Z. Proof. apply seq_in'; [apply seq_up|apply seq_dn]. Qed.
End Seq.

Definition back_again (f : R -> R) := forall t, (exists t', t < t' /\ f t' = 0) /\ (exists t', t' < t /\ f t' = 0).
Section Hits.
Variables (A B E : R) (c : Z -> bool) (R1 R2 : R -> R) (T : Z -> R).
Hypothesis Mo : motion A B E R1 R2. Hypothesis Hi : hits c R1 R2 T.
Lemma T_zero k : ~ (0 < R1 (T k) /\ 0 < R2 (T k)). Proof. intros (a & b). destruct Hi as (_ & _ & H). specialize (H k). destruct (c k); lra. Qed.
Lemma T_le j k : (j <= k)%Z -> T j <= T k. Proof. exact (seq_le T (proj1 Hi) j k). Qed.
Lemma T_up M : exists k, M < T k. Proof. exact (seq_up R1 R2 T (proj1 Hi) T_zero (proj2 (proj2 (proj2 (proj2 (proj2 Mo))))) M). Qed.
Lemma T_dn M : exists k, T k < M. Proof. exact (seq_dn R1 R2 T (proj1 Hi) T_zero (proj2 (proj2 (proj2 (proj2 (proj2 Mo))))) M). Qed.
Lemma T_in t : exists k, T k <= t < T (k+1)%Z. Proof. exact (seq_in R1 R2 T (proj1 Hi) T_zero (proj2 (proj2 (proj2 (proj2 (proj2 Mo))))) t). Qed.
Lemma T_free k t : T k < t < T (k+1)%Z -> 0 < R1 t /\ 0 < R2 t.
Proof.
intros Ht. destruct Mo as (_ & P & _). destruct (P t) as (a & b & _). assert (N : ~ (R1 t = 0 \/ R2 t = 0)). { intros Z0. destruct Hi as (Inc & Hz & _). apply Hz in Z0. destruct Z0 as (j & ->). destruct Ht as (L1 & L2). apply (seq_inj T Inc) in L1. apply (seq_inj T Inc) in L2. lia. }
split; [destruct a as [a|a]; [exact a|exfalso; apply N; left; now symmetry]|destruct b as [b|b]; [exact b|exfalso; apply N; right; now symmetry]].
Qed.
Hypothesis Bo : both c.
Lemma again1 : back_again R1.
Proof.
intros t. destruct (T_up t) as (k & Hk). destruct (T_dn t) as (j & Hj). destruct (Bo k true) as ((k' & Lk & Ck) & _). destruct (Bo j true) as (_ & (j' & Lj & Cj)).
destruct Hi as (_ & _ & H3). split; [exists (T k')|exists (T j')]; (split; [|assert (Q := H3 k'); assert (Q' := H3 j'); rewrite Ck in Q; rewrite Cj in Q'; assumption]).
- assert (K := T_le k k' Lk). lra. - assert (K := T_le j' j Lj). lra.
Qed.
Lemma again2 : back_again R2.
Proof.
intros t. destruct (T_up t) as (k & Hk). destruct (T_dn t) as (j & Hj). destruct (Bo k false) as ((k' & Lk & Ck) & _). destruct (Bo j false) as (_ & (j' & Lj & Cj)).
destruct Hi as (_ & _ & H3). split; [exists (T k')|exists (T j')]; (split; [|assert (Q := H3 k'); assert (Q' := H3 j'); rewrite Ck in Q; rewrite Cj in Q'; assumption]).
- assert (K := T_le k k' Lk). lra. - assert (K := T_le j' j Lj). lra.
Qed.
End Hits.

Section Atom.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Fo := (Motion.Fo e).
Notation mot := (motion 1 e (-1)).
Notation D := (D e). Notation arc := (arc e). Notation fl := (fl e). Notation newt := (newt e). Notation path := (path e).

(* an electron with a nonnegative energy which goes away never comes back *)
Lemma escape (f f1 g : R -> R) a b : a < b -> (forall t, a <= t < b -> 0 < f t /\ is_derive f t (f1 t) /\ is_derive f1 t (Fo (f t) (g t)) /\ 0 <= g t) -> continuous f b -> 0 < f1 a -> 0 <= f1 a^2/2 - /f a -> 0 < f b.
Proof.
intros ab H Cb P0 E0. assert (P : forall t, a <= t < b -> 0 < f1 t).
{ intros t Ht. destruct (Req_dec t a) as [->|N]; [exact P0|]. assert (Dt : forall u, a <= u < b -> is_derive (fun u => f1 u^2/2 - /f u) u (e*f1 u/(f u+g u)^2)).
  { intros u Hu. destruct (H u Hu) as (F & D1 & D2 & G). assert (K1 := is_derive_pow f1 2 u _ D2). assert (K2 := is_derive_inv f u _ D1 (Rgt_not_eq _ _ F)).
    assert (K3 : is_derive (fun u => f1 u^2/2) u (f1 u*Fo (f u) (g u))) by (apply (is_derive_ext (fun u => /2*f1 u^2)); [intros w; apply Rmult_comm|]; evar_last; [exact (is_derive_scal _ u (/2) _ K1)|simpl; field]).
    evar_last; [exact (is_derive_minus (fun u => f1 u^2/2) (fun u => /f u) u _ _ K3 K2)|].
    unfold minus, plus, opp, scal, Motion.Fo; simpl; unfold mult; simpl. field. lra. }
  destruct (first_fail (fun u => 0 < f1 (a+u)) (t-a)) as [Q|(U & HU & Q & NQ)].
  - lra.
  - destruct (cont_pos f1 a (der_cont _ _ _ (proj1 (proj2 (proj2 (H a ltac:(lra)))))) P0) as (d & dp & Hd). exists d. split; [exact dp|]. intros u Hu. apply Hd. rewrite Rabs_right; lra.
  - intros u Hu Qu. destruct (cont_pos f1 (a+u) (der_cont _ _ _ (proj1 (proj2 (proj2 (H (a+u) ltac:(lra)))))) Qu) as (d & dp & Hd). exists d. split; [exact dp|]. intros v Hv. apply Hd. rewrite Rabs_right; lra.
  - replace t with (a+(t-a)) by ring. apply Q. lra.
  - exfalso. destruct (H (a+U) ltac:(lra)) as (F & D1 & D2 & G).
    assert (In : f1 a^2/2 - /f a <= f1 (a+U)^2/2 - /f (a+U)).
    { apply (incr (fun u => f1 u^2/2 - /f u) (fun u => e*f1 u/(f u+g u)^2) a (a+U)); [lra|intros u Hu; apply Dt; lra|intros u Hu; apply (der_cont _ _ _ (Dt u ltac:(lra)))|].
      intros u Hu. destruct (H u ltac:(lra)) as (Fu & _ & _ & Gu). assert (Qu := Q (u-a) ltac:(lra)). cbv beta in Qu. replace (a+(u-a)) with u in Qu by ring. apply Rmult_le_pos; [nra|]. left. apply Rinv_0_lt_compat, pow_lt. lra. }
    assert (Z1 : 0 <= f1 (a+U)). { apply (cont_ge f1 a (a+U)); [lra|exact (der_cont _ _ _ D2)|]. intros u Hu. assert (Qu := Q (u-a) ltac:(lra)). cbv beta in Qu. replace (a+(u-a)) with u in Qu by ring. lra. }
    assert (Z2 : f1 (a+U) = 0) by lra. rewrite Z2 in In. assert (0 < /f (a+U)) by (now apply Rinv_0_lt_compat). lra. }
apply Rlt_le_trans with (f a); [apply (H a); lra|]. apply (incr f f1 a b); [lra|intros u Hu; apply (H u); lra| |intros u Hu; left; apply P; lra].
intros u Hu. destruct (Req_dec u b) as [->|N]; [exact Cb|]. exact (der_cont _ _ _ (proj1 (proj2 (H u ltac:(lra))))).
Qed.
(* the first zero after t *)
Lemma first_zero (f : R -> R) t t' : (forall u, continuous f u) -> (forall u, 0 <= f u) -> 0 < f t -> t < t' -> f t' = 0 -> exists b, t < b <= t' /\ f b = 0 /\ forall u, t <= u < b -> 0 < f u.
Proof.
intros C P H L Z. destruct (first_fail (fun u => 0 < f (t+u)) (t'-t)) as [Q|(U & HU & Q & NQ)].
- lra.
- destruct (cont_pos f t (C t) H) as (d & dp & Hd). exists d. split; [exact dp|]. intros u Hu. apply Hd. rewrite Rabs_right; lra.
- intros u Hu Qu. destruct (cont_pos f (t+u) (C _) Qu) as (d & dp & Hd). exists d. split; [exact dp|]. intros v Hv. apply Hd. rewrite Rabs_right; lra.
- exfalso. assert (K := Q (t'-t) ltac:(lra)). cbv beta in K. replace (t+(t'-t)) with t' in K by ring. lra.
- exists (t+U). split; [lra|]. split; [specialize (P (t+U)); lra|]. intros u Hu. destruct (Req_dec u t) as [->|N]; [exact H|]. replace u with (t+(u-t)) by ring. apply Q. lra.
Qed.
Lemma Fo_1 x y : - (1/x^2) + e/(x+y)^2 = Fo x y. Proof. unfold Motion.Fo, Rdiv. now rewrite Rmult_1_l. Qed.
Lemma mot_d1 R1 R2 t : mot R1 R2 -> 0 < R1 t -> is_derive R1 t (Derive R1 t) /\ is_derive (Derive R1) t (Fo (R1 t) (R2 t)).
Proof. intros (_ & _ & N1 & _) H. destruct (N1 t H) as (Ex & N). split; [now apply Derive_correct|]. now rewrite <- Fo_1. Qed.
Lemma neg1 R1 R2 t : mot R1 R2 -> back_again R1 -> 0 < R1 t -> Derive R1 t^2/2 - /R1 t < 0.
Proof.
intros Mo Re H. destruct (Rlt_le_dec (Derive R1 t^2/2 - /R1 t) 0) as [L|L]; [exact L|exfalso]. assert (Q : 0 < /R1 t) by (now apply Rinv_0_lt_compat).
assert (C1 : forall u, continuous R1 u) by (intros u; apply (proj1 Mo)). assert (P1 : forall u, 0 <= R1 u) by (intros u; apply (proj1 (proj2 Mo))). assert (P2 : forall u, 0 <= R2 u) by (intros u; apply (proj1 (proj2 Mo))).
destruct (Re t) as ((t' & Lt & Zt) & (t'' & Lt' & Zt')). destruct (Rtotal_order (Derive R1 t) 0) as [S|[S|S]].
- destruct (first_zero (bk R1) (-t) (-t'')) as (b & Hb & Zb & Pb); [intros u; apply cbk, C1|intros u; apply P1|unfold bk; now rewrite Ropp_involutive|lra|unfold bk; now rewrite Ropp_involutive|].
  assert (K : 0 < bk R1 b). { apply (escape (bk R1) (mbk (Derive R1)) (bk R2) (-t) b); [lra| |apply cbk, C1|unfold mbk; rewrite Ropp_involutive; lra|unfold mbk, bk; rewrite Ropp_involutive; replace ((- Derive R1 t)^2) with (Derive R1 t^2) by ring; exact L].
    intros u Hu. assert (Pu := Pb u ltac:(lra)). destruct (mot_d1 R1 R2 (-u) Mo Pu) as (D1 & D2). split; [exact Pu|]. split; [exact (dbk R1 u _ D1)|]. split; [exact (dmbk (Derive R1) u _ D2)|apply P2]. }
  lra.
- rewrite S in L. replace (0^2/2) with 0 in L by field. lra.
- destruct (first_zero R1 t t' C1 P1 H Lt Zt) as (b & Hb & Zb & Pb).
  assert (K : 0 < R1 b). { apply (escape R1 (Derive R1) R2 t b); [lra| |apply C1|exact S|exact L]. intros u Hu. assert (Pu := Pb u Hu). destruct (mot_d1 R1 R2 u Mo Pu) as (D1 & D2). split; [exact Pu|]. split; [exact D1|]. split; [exact D2|apply P2]. }
  lra.
Qed.
Lemma mot_newt R1 R2 t : mot R1 R2 -> back_again R1 -> back_again R2 -> 0 < R1 t -> 0 < R2 t -> newt R1 (Derive R1) R2 (Derive R2) t.
Proof.
intros Mo B1 B2 H1 H2. destruct (mot_d1 R1 R2 t Mo H1) as (a1 & a2). destruct (mot_d1 R2 R1 t (motion_swap _ _ _ _ _ Mo) H2) as (b1 & b2). assert (E1 := neg1 R1 R2 t Mo B1 H1). assert (E2 := neg1 R2 R1 t (motion_swap _ _ _ _ _ Mo) B2 H2).
repeat (split; [assumption|]). destruct Mo as (_ & _ & _ & _ & En & _). rewrite <- (En t H1 H2). unfold Rdiv. rewrite !Rmult_1_l. ring.
Qed.
Lemma hop R1 R2 a b : mot R1 R2 -> back_again R1 -> back_again R2 -> a < b -> (forall t, a < t < b -> 0 < R1 t /\ 0 < R2 t) -> R1 a = 0 -> R1 b = 0 \/ R2 b = 0 ->
  D (sta (R2 a) (Derive R2 a)) /\ exists z U, arc (sta (R2 a) (Derive R2 a)) z U /\ z U 7%nat = b - a /\ (forall u, 0 <= u <= U -> rr1 z u = R1 (a + z u 7%nat) /\ rr2 z u = R2 (a + z u 7%nat)) /\
  ~ ok (z U) /\ (R1 b = 0 -> fS e (sta (R2 a) (Derive R2 a)) (sta (R2 b) (Derive R2 b))) /\ (R2 b = 0 -> fX e (sta (R2 a) (Derive R2 a)) (sta (R1 b) (Derive R1 b))).
Proof.
intros Mo B1 B2 ab Free Za Zb. assert (Mo' := motion_swap _ _ _ _ _ Mo). destruct Mo as (C & P & Mo1). assert (Mo : mot R1 R2) by (split; [exact C|split; [exact P|exact Mo1]]). destruct (P a) as (p1 & p2 & p3). assert (Ga : 0 < R2 a) by lra.
destruct (flight_arc e He R1 (Derive R1) R2 (Derive R2) a b ab) as (Dx & z & U & A & T & Sm & e4 & e5 & H1 & H2); try apply C; try assumption.
- intros t Ht. destruct (Free t Ht). now apply mot_newt.
- exact (der_cont _ _ _ (proj2 (mot_d1 R2 R1 a Mo' Ga))).
- exact (neg1 R2 R1 a Mo' B2 Ga).
- destruct (P b) as (q1 & q2 & q3). auto.
- intros H. split; [exact (der_cont _ _ _ (proj2 (mot_d1 R1 R2 b Mo H)))|exact (neg1 R1 R2 b Mo B1 H)].
- intros H. split; [exact (der_cont _ _ _ (proj2 (mot_d1 R2 R1 b Mo' H)))|exact (neg1 R2 R1 b Mo' B2 H)].
- split; [exact Dx|]. exists z, U. split; [exact A|]. split; [exact T|]. split; [exact Sm|]. split; [|split].
  + intros (o1 & o2 & _). destruct Zb as [Zb|Zb]; [destruct (H1 Zb)|destruct (H2 Zb)]; lra.
  + intros Z1. destruct (H1 Z1) as (x0 & Es). exists z, U. split; [exact A|]. auto.
  + intros Z2. destruct (H2 Z2) as (x1 & Es). exists z, U. split; [exact A|]. auto.
Qed.

Section Orbit.
Variables (c : Z -> bool) (R1 R2 : R -> R) (T : Z -> R).
Hypothesis Mo : mot R1 R2. Hypothesis Hi : hits c R1 R2 T. Hypothesis Bo : both c.
Definition XX (k : Z) : state := if c k then sta (R2 (T k)) (Derive R2 (T k)) else sta (R1 (T k)) (Derive R1 (T k)).
Lemma hopk k : D (XX k) /\ exists z U, arc (XX k) z U /\ z U 7%nat = T (k+1)%Z - T k /\ ~ ok (z U) /\ (forall u, 0 <= u <= U -> rr1 z u = (if c k then R1 else R2) (T k + z u 7%nat) /\ rr2 z u = (if c k then R2 else R1) (T k + z u 7%nat)) /\ fl (Bool.eqb (c k) (c (k+1)%Z)) (XX k) (XX (k+1)%Z).
Proof.
assert (L := proj1 Hi k). assert (Free := T_free _ _ _ c R1 R2 T Mo Hi k). destruct Hi as (_ & _ & H3). assert (Zk := H3 k). assert (Zk' := H3 (k+1)%Z). assert (A1 := again1 _ _ _ c R1 R2 T Mo Hi Bo). assert (A2 := again2 _ _ _ c R1 R2 T Mo Hi Bo). unfold XX. destruct (c k) eqn:Ck.
- destruct (hop R1 R2 (T k) (T (k+1)%Z) Mo A1 A2 L Free Zk) as (Dx & z & U & A & Tu & Sm & No & H1 & H2); [destruct (c (k+1)%Z); auto|]. split; [exact Dx|]. exists z, U. repeat (split; [assumption|]). destruct (c (k+1)%Z); cbn [Bool.eqb Curve.fl]; auto.
- destruct (hop R2 R1 (T k) (T (k+1)%Z) (motion_swap _ _ _ _ _ Mo) A2 A1 L (fun t Ht => let (a,b) := Free t Ht in conj b a) Zk) as (Dx & z & U & A & Tu & Sm & No & H1 & H2); [destruct (c (k+1)%Z); auto|]. split; [exact Dx|]. exists z, U. repeat (split; [assumption|]). destruct (c (k+1)%Z); cbn [Bool.eqb Curve.fl]; auto.
Qed.
End Orbit.
End Atom.
