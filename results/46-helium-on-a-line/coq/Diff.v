(* The solutions of a polynomial differential equation are differentiable with respect to the start :
   the quotient (z'-z)/eta of two solutions is itself a solution of a polynomial equation, which has a limit when eta = 0. *)
From Coq Require Import Reals ZArith Lra Lia List Bool. From Coquelicot Require Import Coquelicot.
Require Import Ode. Open Scope R_scope.

Section Diff.
Variables (d : nat) (F : nat -> pol).
Hypothesis OF : forall i, (i < d)%nat -> okv d (F i).
(* pR p (z + eta q) = pR p z + eta * pR (du p) (z, q, eta) *)
Fixpoint du (p : pol) : pol := match p with
  | Va i => Va (i+d) | Co _ => Co 0 | Pl a b => Pl (du a) (du b) | Mi a b => Mi (du a) (du b)
  | Ti a b => Pl (Pl (Ti a (du b)) (Ti (du a) b)) (Ti (Va (d+d)) (Ti (du a) (du b))) end.
Definition G (i : nat) : pol := if Nat.ltb i d then F i else if Nat.ltb i (d+d) then du (F (i-d)%nat) else Co 0.
Definition jn (z q : nat -> R) (eta : R) (i : nat) : R := if Nat.ltb i d then z i else if Nat.ltb i (d+d) then q (i-d)%nat else eta.
Lemma jn1 z q eta i : (i < d)%nat -> jn z q eta i = z i. Proof. intros H. unfold jn. apply Nat.ltb_lt in H. now rewrite H. Qed.
Lemma jn2 z q eta i : (i < d)%nat -> jn z q eta (i+d) = q i.
Proof. intros H. unfold jn. replace (Nat.ltb (i+d) d) with false by (symmetry; apply Nat.ltb_ge; lia). replace (Nat.ltb (i+d) (d+d)) with true by (symmetry; apply Nat.ltb_lt; lia). f_equal. lia. Qed.
Lemma jn3 z q eta : jn z q eta (d+d) = eta.
Proof. unfold jn. replace (Nat.ltb (d+d) d) with false by (symmetry; apply Nat.ltb_ge; lia). replace (Nat.ltb (d+d) (d+d)) with false by (symmetry; apply Nat.ltb_ge; lia). reflexivity. Qed.
Lemma G1 i : (i < d)%nat -> G i = F i. Proof. intros H. unfold G. apply Nat.ltb_lt in H. now rewrite H. Qed.
Lemma G2 i : (i < d)%nat -> G (i+d) = du (F i).
Proof. intros H. unfold G. replace (Nat.ltb (i+d) d) with false by (symmetry; apply Nat.ltb_ge; lia). replace (Nat.ltb (i+d) (d+d)) with true by (symmetry; apply Nat.ltb_lt; lia). do 2 f_equal. lia. Qed.
Lemma G3 : G (d+d) = Co 0.
Proof. unfold G. replace (Nat.ltb (d+d) d) with false by (symmetry; apply Nat.ltb_ge; lia). replace (Nat.ltb (d+d) (d+d)) with false by (symmetry; apply Nat.ltb_ge; lia). reflexivity. Qed.
Lemma okv_mono n m p : (n <= m)%nat -> okv n p -> okv m p. Proof. intros H. induction p; cbn; try tauto; lia. Qed.
Lemma du_ok p : okv d p -> okv (S (d+d)) (du p).
Proof. induction p; cbn [okv du]; intros H; try tauto; [lia|]. destruct H as [H1 H2]. assert (K1 := okv_mono d (S (d+d)) p1 ltac:(lia) H1). assert (K2 := okv_mono d (S (d+d)) p2 ltac:(lia) H2). repeat split; auto; lia. Qed.
Lemma OG i : (i < S (d+d))%nat -> okv (S (d+d)) (G i).
Proof.
intros H. unfold G. destruct (Nat.ltb_spec i d) as [L|L]; [apply (okv_mono d); [lia|now apply OF]|]. destruct (Nat.ltb_spec i (d+d)) as [L'|L']; [|exact I]. apply du_ok, OF. lia.
Qed.
Lemma du_spec p z q eta Z : okv d p -> (forall i, (i < d)%nat -> Z i = z i) -> (forall i, (i < d)%nat -> Z (i+d)%nat = q i) -> Z (d+d)%nat = eta -> pR p (fun i => z i + eta*q i) = pR p z + eta*pR (du p) Z.
Proof.
intros O H1 H2 H3. induction p as [i|c|a IHa b IHb|a IHa b IHb|a IHa b IHb]; cbn [okv du pR] in *.
- rewrite H2 by exact O. reflexivity. - ring.
- destruct O as [Oa Ob]. rewrite (IHa Oa), (IHb Ob). ring. - destruct O as [Oa Ob]. rewrite (IHa Oa), (IHb Ob). ring.
- destruct O as [Oa Ob]. rewrite (IHa Oa), (IHb Ob), H3. assert (Ea : pR a Z = pR a z) by (apply (pR_ext d); auto). assert (Eb : pR b Z = pR b z) by (apply (pR_ext d); auto). rewrite Ea, Eb. ring.
Qed.
(* for eta = 0 the second half is linear *)
Lemma du_lin p M : okv d p -> 0 <= M -> exists A K, 0 <= A /\ 0 <= K /\ forall Z D, 0 <= D -> Z (d+d)%nat = 0 -> (forall i, (i < d)%nat -> Rabs (Z i) <= M) -> (forall i, (i < d)%nat -> Rabs (Z (i+d)%nat) <= D) -> Rabs (pR p Z) <= A /\ Rabs (pR (du p) Z) <= K*D.
Proof.
intros O M0. induction p as [i|c|a IHa b IHb|a IHa b IHb|a IHa b IHb]; cbn [okv du pR] in *.
- exists M, 1. split; [exact M0|]. split; [lra|]. intros Z D D0 Z0 H1 H2. split; [now apply H1|]. rewrite Rmult_1_l. now apply H2.
- exists (Rabs c), 0. split; [apply Rabs_pos|]. split; [lra|]. intros Z D D0 Z0 H1 H2. split; [lra|]. rewrite Rabs_R0. lra.
- destruct O as [Oa Ob]. destruct (IHa Oa) as (A & K & Ap & Kp & HA). destruct (IHb Ob) as (B & L & Bp & Lp & HB). exists (A+B), (K+L). split; [lra|]. split; [lra|]. intros Z D D0 Z0 H1 H2.
  destruct (HA Z D D0 Z0 H1 H2) as [A1 A2]. destruct (HB Z D D0 Z0 H1 H2) as [B1 B2]. split; eapply Rle_trans; [apply Rabs_triang|lra|apply Rabs_triang|lra].
- destruct O as [Oa Ob]. destruct (IHa Oa) as (A & K & Ap & Kp & HA). destruct (IHb Ob) as (B & L & Bp & Lp & HB). exists (A+B), (K+L). split; [lra|]. split; [lra|]. intros Z D D0 Z0 H1 H2.
  destruct (HA Z D D0 Z0 H1 H2) as [A1 A2]. destruct (HB Z D D0 Z0 H1 H2) as [B1 B2]. unfold Rminus. split; (eapply Rle_trans; [apply Rabs_triang|]; rewrite Rabs_Ropp; lra).
- destruct O as [Oa Ob]. destruct (IHa Oa) as (A & K & Ap & Kp & HA). destruct (IHb Ob) as (B & L & Bp & Lp & HB). exists (A*B), (A*L+K*B). split; [now apply Rmult_le_pos|].
  assert (J1 := Rmult_le_pos _ _ Ap Lp). assert (J2 := Rmult_le_pos _ _ Kp Bp). split; [lra|]. intros Z D D0 Z0 H1 H2.
  destruct (HA Z D D0 Z0 H1 H2) as [A1 A2]. destruct (HB Z D D0 Z0 H1 H2) as [B1 B2]. split; [rewrite Rabs_mult; apply Rmult_le_compat; auto using Rabs_pos|].
  rewrite Z0, Rmult_0_l, Rplus_0_r. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult. rewrite Rmult_plus_distr_r.
  apply Rplus_le_compat; [rewrite Rmult_assoc; apply Rmult_le_compat; auto using Rabs_pos|]. replace (K*B*D) with (K*D*B) by ring. apply Rmult_le_compat; auto using Rabs_pos.
Qed.
Lemma du_lin_all M : 0 <= M -> exists K, 0 <= K /\ forall Z D, 0 <= D -> Z (d+d)%nat = 0 -> (forall i, (i < d)%nat -> Rabs (Z i) <= M) -> (forall i, (i < d)%nat -> Rabs (Z (i+d)%nat) <= D) -> forall i, (i < d)%nat -> Rabs (pR (du (F i)) Z) <= K*D.
Proof.
intros M0. assert (H : forall n, (n <= d)%nat -> exists K, 0 <= K /\ forall Z D, 0 <= D -> Z (d+d)%nat = 0 -> (forall i, (i < d)%nat -> Rabs (Z i) <= M) -> (forall i, (i < d)%nat -> Rabs (Z (i+d)%nat) <= D) -> forall i, (i < n)%nat -> Rabs (pR (du (F i)) Z) <= K*D); [|exact (H d (le_n d))].
induction n as [|n IH]; intros Hn; [exists 0; split; [lra|]; intros; lia|]. destruct (IH ltac:(lia)) as (K & Kp & HK). destruct (du_lin (F n) M (OF n ltac:(lia)) M0) as (A & L & _ & Lp & HL).
exists (K+L). split; [lra|]. intros Z D D0 Z0 H1 H2 i Hi. assert (J1 := Rmult_le_pos _ _ Kp D0). assert (J2 := Rmult_le_pos _ _ Lp D0). rewrite Rmult_plus_distr_r.
destruct (Nat.eq_dec i n) as [->|Ne]; [destruct (HL Z D D0 Z0 H1 H2); lra|]. specialize (HK Z D D0 Z0 H1 H2 i ltac:(lia)). lra.
Qed.

Notation D2 := (S (d+d)).
(* in a solution of the large equation, eta is constant and the first half is a solution of the first equation *)
Lemma big_eta Z A B : sol D2 G Z A B -> forall s t, A < s < B -> A < t < B -> Z s (d+d)%nat = Z t (d+d)%nat.
Proof.
intros S. assert (H : forall s t, A < s < B -> A < t < B -> s < t -> Z s (d+d)%nat = Z t (d+d)%nat).
{ intros s t Hs Ht L. destruct (MVT_gen (fun t => Z t (d+d)%nat) s t (fun _ => 0)) as (c & _ & E).
  - intros x Hx. rewrite Rmin_left, Rmax_right in Hx by lra. assert (Q := S x ltac:(lra) (d+d)%nat ltac:(lia)). rewrite G3 in Q. exact Q.
  - intros x Hx. rewrite Rmin_left, Rmax_right in Hx by lra. apply continuity_pt_filterlim. apply (sol_cont D2 G Z A B); [exact S|lra|lia].
  - lra. }
intros s t Hs Ht. destruct (Rtotal_order s t) as [L|[->|L]]; [now apply H|reflexivity|symmetry; now apply H].
Qed.
Lemma big_fst Z A B : sol D2 G Z A B -> sol d F Z A B.
Proof. intros S t Ht i Hi. assert (Q := S t Ht i ltac:(lia)). rewrite G1 in Q by exact Hi. exact Q. Qed.
Lemma big_sum Z A B eta : sol D2 G Z A B -> (forall t, A < t < B -> Z t (d+d)%nat = eta) -> sol d F (fun t i => Z t i + eta*Z t (i+d)%nat) A B.
Proof.
intros S E t Ht i Hi. rewrite (du_spec (F i) (Z t) (fun i => Z t (i+d)%nat) eta (Z t)); auto.
assert (Q1 := S t Ht i ltac:(lia)). rewrite G1 in Q1 by exact Hi. assert (Q2 := S t Ht (i+d)%nat ltac:(lia)). rewrite G2 in Q2 by exact Hi.
apply (is_derive_plus (fun t => Z t i) (fun t => eta*Z t (i+d)%nat)); [exact Q1|]. apply (is_derive_scal (fun t => Z t (i+d)%nat)). exact Q2.
Qed.

(* growth of a positive quantity *)
Lemma growth_exp (En dE : R -> R) C a b : a <= b -> (forall t, a <= t <= b -> is_derive En t (dE t)) -> (forall t, a <= t <= b -> dE t <= C*En t) -> En b <= En a*exp (C*(b-a)).
Proof.
intros ab D H. set (f := fun t => En t*exp (-C*(t-a))).
assert (Df : forall t, a <= t <= b -> is_derive f t ((dE t - C*En t)*exp (-C*(t-a)))).
{ intros t Ht. unfold f. evar_last; [apply (is_derive_mult En (fun t => exp (-C*(t-a))) t (dE t) (-C*exp (-C*(t-a)))); [now apply D|auto_derive; [exact I|unfold Rminus; ring]|intros; apply Rmult_comm]|]. unfold plus, mult; simpl. ring. }
destruct (MVT_gen f a b (fun t => (dE t - C*En t)*exp (-C*(t-a)))) as (c & Hc & E).
- intros x Hx. rewrite Rmin_left, Rmax_right in Hx by lra. apply Df. lra.
- intros x Hx. rewrite Rmin_left, Rmax_right in Hx by lra. apply continuity_pt_filterlim. apply (ex_derive_continuous f). eexists. apply Df. lra.
- rewrite Rmin_left, Rmax_right in Hc by lra. assert (P := exp_pos (-C*(c-a))). specialize (H c Hc).
  assert (L : f b <= f a). { assert ((dE c - C*En c)*exp (-C*(c-a))*(b-a) <= 0); [|lra]. assert (0 <= (C*En c - dE c)*exp (-C*(c-a))*(b-a)) by (repeat apply Rmult_le_pos; lra). lra. }
  unfold f in L. replace (-C*(a-a)) with 0 in L by ring. rewrite exp_0, Rmult_1_r in L.
  apply (Rmult_le_compat_r (exp (C*(b-a)))) in L; [|left; apply exp_pos]. rewrite Rmult_assoc, <- exp_plus in L. replace (-C*(b-a) + C*(b-a)) with 0 in L by ring. rewrite exp_0, Rmult_1_r in L. exact L.
Qed.
Lemma som_der n (f : R -> nat -> R) df t : (forall i, (i < n)%nat -> is_derive (fun t => f t i) t (df i)) -> is_derive (fun t => som n (f t)) t (som n df).
Proof. induction n as [|n IH]; intro H; simpl; [apply @is_derive_const|]. apply (is_derive_plus (fun t => som n (f t)) (fun t => f t n)); [apply IH; intros; apply H; lia|apply H; lia]. Qed.
Lemma som_cst n c : som n (fun _ => c) = INR n*c. Proof. induction n as [|n IH]; [simpl; ring|]. rewrite S_INR. simpl. rewrite IH. ring. Qed.

(* the solution of the linear equation exists as long as z exists *)
Theorem linear z T e0 xi0 : 0 <= T -> 0 < e0 -> sol d F z (-e0) (T+e0) -> exists Z e, 0 < e /\ sol D2 G Z (-e) (T+e) /\ forall i, (i < D2)%nat -> Z 0 i = jn (z 0) xi0 0 i.
Proof.
intros T0 h0 Sz. destruct (majn d z 0 T) as (M0 & M0p & HM0); [lra| |]. { intros t i Ht Hi. apply (sol_cont d F z (-e0) (T+e0)); [exact Sz|lra|exact Hi]. }
destruct (du_lin_all M0 M0p) as (K & Kp & HK). set (E0 := som d (fun i => xi0 i^2)). assert (E0p : 0 <= E0) by (apply som_pos; intros; apply pow2_ge_0).
set (C := 2*INR d*(K+1)). assert (Cp : 0 <= C) by (unfold C; repeat apply Rmult_le_pos; [lra|apply pos_INR|lra]). set (Em := E0*exp (C*T)). assert (Emp : 0 <= Em) by (apply Rmult_le_pos; [exact E0p|left; apply exp_pos]).
assert (A : forall S Z e, 0 <= S <= T -> 0 < e -> sol D2 G Z (-e) (S+e) -> (forall i, (i < D2)%nat -> Z 0 i = jn (z 0) xi0 0 i) -> (forall i, (i < d)%nat -> Z S i = z S i) /\ (forall i, (i < d)%nat -> Z S (i+d)%nat^2 <= Em) /\ Z S (d+d)%nat = 0).
{ intros S Z e HS ep SZ Z0. assert (Zeta : forall t, -e < t < S+e -> Z t (d+d)%nat = 0). { intros t Ht. rewrite (big_eta Z _ _ SZ t 0 Ht ltac:(lra)). rewrite Z0 by lia. apply jn3. }
  assert (Zz : forall t, 0 <= t <= S -> forall i, (i < d)%nat -> Z t i = z t i).
  { set (k := Rmin e e0). assert (k1 := Rmin_l e e0). assert (k2 := Rmin_r e e0). assert (kp : 0 < k) by (apply Rmin_pos; lra). fold k in k1, k2.
    apply (unique d F OF Z z S k); try lra; [eapply sol_inc; [| |exact (big_fst Z _ _ SZ)]; lra|eapply sol_inc; [| |exact Sz]; lra|]. intros i Hi. rewrite Z0 by lia. now apply jn1. }
  split; [intros i Hi; apply Zz; [lra|exact Hi]|]. split; [|apply Zeta; lra].
  set (En := fun t => som d (fun i => Z t (i+d)%nat^2)). set (dE := fun t => som d (fun i => 2*Z t (i+d)%nat*pR (du (F i)) (Z t))).
  assert (L : En S <= En 0*exp (C*(S-0))).
  { apply (growth_exp En dE); [lra| |].
    - intros t Ht. apply (som_der d (fun t i => Z t (i+d)%nat^2)). intros i Hi. assert (Q := SZ t ltac:(lra) (i+d)%nat ltac:(lia)). rewrite G2 in Q by exact Hi.
      evar_last; [apply (is_derive_pow (fun t => Z t (i+d)%nat) 2 t _ Q)|simpl; ring].
    - intros t Ht. assert (P : 0 <= En t) by (apply som_pos; intros; apply pow2_ge_0). set (D := sqrt (En t)). assert (D0 : 0 <= D) by apply sqrt_pos. assert (DD : D*D = En t) by (apply sqrt_sqrt; exact P).
      assert (Bd : forall i, (i < d)%nat -> Rabs (Z t (i+d)%nat) <= D). { intros i Hi. unfold D. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. assert (Q := som_one d (fun i => Z t (i+d)%nat^2) i ltac:(intros; apply pow2_ge_0) Hi). fold (En t) in Q. simpl in Q. lra. }
      assert (Q := HK (Z t) D D0 (Zeta t ltac:(lra)) ltac:(intros i Hi; rewrite Zz by (auto; lra); apply HM0; [lra|exact Hi]) Bd).
      unfold dE. apply Rle_trans with (som d (fun _ => 2*(K+1)*En t)); [|rewrite som_cst; unfold C; right; ring]. apply som_le. intros i Hi. specialize (Q i Hi). specialize (Bd i Hi).
      apply Rle_trans with (Rabs (2*Z t (i+d)%nat*pR (du (F i)) (Z t))); [apply Rle_abs|]. rewrite !Rabs_mult, (Rabs_right 2) by lra. rewrite <- DD.
      apply Rle_trans with (2*D*(K*D)); [apply Rmult_le_compat; [apply Rmult_le_pos; [lra|apply Rabs_pos]|apply Rabs_pos|lra|exact Q]|]. assert (0 <= D*D) by (rewrite DD; exact P). nra. }
  intros i Hi. apply Rle_trans with (En S); [exact (som_one d (fun i => Z S (i+d)%nat^2) i ltac:(intros; apply pow2_ge_0) Hi)|]. eapply Rle_trans; [exact L|].
  assert (E0' : En 0 = E0). { unfold En, E0. apply Rle_antisym; apply som_le; intros j Hj; rewrite Z0 by lia; rewrite jn2 by exact Hj; lra. } rewrite E0'. unfold Em. apply Rmult_le_compat_l; [exact E0p|]. rewrite Rminus_0_r.
  destruct HS as [_ [HS| ->]]; [|lra]. destruct Cp as [Cp|<-]; [left; apply exp_increasing; now apply Rmult_lt_compat_l|rewrite !Rmult_0_l; lra]. }
destruct (brn_ex D2 (jn (z 0) xi0 0)) as (B0 & B0p & HB0). set (M := B0 + M0 + sqrt Em). assert (sp := sqrt_pos Em).
apply (continuation D2 G OG (jn (z 0) xi0 0) M T T0); [unfold M; lra|eapply brn_le; [|exact HB0]; unfold M; lra|].
intros S Z e HS ep SZ Z0 i Hi. destruct (A S Z e HS ep SZ Z0) as (A1 & A2 & A3).
destruct (Nat.lt_ge_cases i d) as [L|L]; [rewrite A1 by exact L; specialize (HM0 S HS i L); unfold M; lra|].
destruct (Nat.lt_ge_cases i (d+d)) as [L'|L'].
- replace i with (i-d+d)%nat by lia. specialize (A2 (i-d)%nat ltac:(lia)). rewrite <- sqrt_Rsqr_abs. assert (sqrt (Rsqr (Z S (i-d+d)%nat)) <= sqrt Em) by (apply sqrt_le_1_alt; unfold Rsqr; simpl in A2; lra). unfold M. lra.
- replace i with (d+d)%nat by lia. rewrite A3, Rabs_R0. unfold M. lra.
Qed.

(* the theorem : the quotients tend to the solution of the linear equation, uniformly on [0, T] *)
Theorem quotient z T e0 xi0 : 0 <= T -> 0 < e0 -> sol d F z (-e0) (T+e0) -> exists Z e1, 0 < e1 < e0 /\ sol D2 G Z (-e1) (T+e1) /\ (forall i, (i < D2)%nat -> Z 0 i = jn (z 0) xi0 0 i) /\
  forall eps, 0 < eps -> exists de, 0 < de /\ forall eta q0, Rabs eta <= de -> prn d q0 xi0 de -> exists z', sol d F z' (-e1) (T+e1) /\ (forall i, (i < d)%nat -> z' 0 i = z 0 i + eta*q0 i) /\
    exists q : R -> nat -> R, (forall t i, 0 <= t <= T -> (i < d)%nat -> z' t i = z t i + eta*q t i) /\ forall t, 0 <= t <= T -> prn d (q t) (fun i => Z t (i+d)%nat) eps.
Proof.
intros T0 h0 Sz. destruct (linear z T e0 xi0 T0 h0 Sz) as (Z & e & ep & SZ & Z0).
set (k := Rmin e e0). assert (k1 := Rmin_l e e0). assert (k2 := Rmin_r e e0). assert (kp : 0 < k) by (apply Rmin_pos; lra). fold k in k1, k2.
destruct (dep D2 G OG Z T k T0 kp ltac:(eapply sol_inc; [| |exact SZ]; lra)) as (e1 & He1 & Dp).
exists Z, e1. split; [lra|]. split; [eapply sol_inc; [| |exact SZ]; lra|]. split; [exact Z0|].
intros eps Heps. destruct (Dp eps Heps) as (de & dep & P). exists de. split; [exact dep|]. intros eta q0 He Hq.
destruct (P (jn (z 0) q0 eta)) as (Y & SY & Y0 & CY).
{ intros i Hi. rewrite Z0 by exact Hi. destruct (Nat.lt_ge_cases i d) as [L|L]; [rewrite !jn1 by exact L; replace (z 0 i - z 0 i) with 0 by ring; rewrite Rabs_R0; lra|].
  destruct (Nat.lt_ge_cases i (d+d)) as [L'|L']; [replace i with (i-d+d)%nat by lia; rewrite !jn2 by lia; apply Hq; lia|]. replace i with (d+d)%nat by lia. rewrite !jn3. rewrite Rminus_0_r. exact He. }
assert (Ye : forall t, -e1 < t < T+e1 -> Y t (d+d)%nat = eta). { intros t Ht. rewrite (big_eta Y _ _ SY t 0 Ht ltac:(lra)). rewrite Y0 by lia. apply jn3. }
assert (Yz : forall t, 0 <= t <= T -> forall i, (i < d)%nat -> Y t i = z t i).
{ apply (unique d F OF Y z T e1); try lra; [exact (big_fst Y _ _ SY)|eapply sol_inc; [| |exact Sz]; lra|]. intros i Hi. rewrite Y0 by lia. now apply jn1. }
exists (fun t i => Y t i + eta*Y t (i+d)%nat). split; [now apply big_sum|]. split; [intros i Hi; rewrite !Y0 by lia; now rewrite jn1, jn2 by exact Hi|].
exists (fun t i => Y t (i+d)%nat). split; [intros t i Ht Hi; now rewrite Yz|]. intros t Ht i Hi. apply CY; [lra|lia].
Qed.
End Diff.
