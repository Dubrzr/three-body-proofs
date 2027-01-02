(* Polynomial differential equations z_i' = F_i(z), i < d : local existence during a time which depends only on the size of the start, uniqueness,
   continuous dependence on the start, continuation. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Open Scope R_scope.

(* ---------- 1. polynomials ---------- *)
Inductive pol := Va (i : nat) | Co (c : R) | Pl (a b : pol) | Mi (a b : pol) | Ti (a b : pol).
Fixpoint pR (p : pol) (z : nat -> R) : R := match p with Va i => z i | Co c => c | Pl a b => pR a z + pR b z | Mi a b => pR a z - pR b z | Ti a b => pR a z*pR b z end.
Definition cst (c : R) (k : nat) : R := match k with O => c | _ => 0 end.
Fixpoint pS (p : pol) (z : nat -> nat -> R) : nat -> R := match p with Va i => z i | Co c => cst c | Pl a b => fun k => pS a z k + pS b z k | Mi a b => fun k => pS a z k - pS b z k | Ti a b => PS_mult (pS a z) (pS b z) end.
Fixpoint okv (d : nat) (p : pol) : Prop := match p with Va i => (i < d)%nat | Co _ => True | Pl a b | Mi a b | Ti a b => okv d a /\ okv d b end.

(* ---------- 2. sums of absolute values ---------- *)
Definition Nf (f : nat -> R) n := sum_f_R0 (fun k => Rabs (f k)) n.
Lemma sum_pos (f : nat -> R) n : (forall k, 0 <= f k) -> 0 <= sum_f_R0 f n.
Proof. intros H. induction n; simpl; [apply H|]. specialize (H (S n)). lra. Qed.
Lemma Nf_pos f n : 0 <= Nf f n. Proof. apply sum_pos. intros. apply Rabs_pos. Qed.
Lemma Nf_term f n : Rabs (f n) <= Nf f n. Proof. unfold Nf. destruct n; [simpl; lra|]. rewrite tech5. assert (H := Nf_pos f n). unfold Nf in H. lra. Qed.
Lemma Nf_plus a b n : Nf (fun k => a k + b k) n <= Nf a n + Nf b n. Proof. unfold Nf. rewrite <- plus_sum. apply sum_Rle. intros k _. apply Rabs_triang. Qed.
Lemma Nf_minus a b n : Nf (fun k => a k - b k) n <= Nf a n + Nf b n. Proof. unfold Nf. rewrite <- plus_sum. apply sum_Rle. intros k _. unfold Rminus. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. Qed.
Lemma Nf_cst c n : Nf (cst c) n = Rabs c.
Proof. unfold Nf. induction n; [reflexivity|]. rewrite tech5, IHn. simpl. rewrite Rabs_R0. ring. Qed.
Lemma Nf_mult a b n : Nf (PS_mult a b) n <= Nf a n*Nf b n.
Proof.
assert (T : forall k, Rabs (PS_mult a b k) <= sum_f_R0 (fun p => Rabs (a p)*Rabs (b (k-p)%nat)) k). { intro k. unfold PS_mult. eapply Rle_trans; [apply Rsum_abs|]. apply Req_le, sum_eq. intros i Hi. apply Rabs_mult. }
destruct n as [|n]; [unfold Nf; simpl; specialize (T 0%nat); simpl in T; lra|].
unfold Nf at 2 3. rewrite cauchy_finite by lia. match goal with |- _ <= ?X + ?Y => assert (Y0 : 0 <= Y); [|assert (X0 : Nf (PS_mult a b) (S n) <= X); [|lra]] end.
- apply sum_pos. intros k. apply sum_pos. intros l. apply Rmult_le_pos; apply Rabs_pos.
- unfold Nf. apply sum_Rle. intros k _. apply T.
Qed.
Lemma PSm_ext a a' b b' n : (forall k, (k <= n)%nat -> a k = a' k) -> (forall k, (k <= n)%nat -> b k = b' k) -> PS_mult a b n = PS_mult a' b' n.
Proof. intros H K. unfold PS_mult. apply sum_eq. intros i Hi. rewrite H, K; auto; lia. Qed.
Lemma pS_ext n p : forall z z', (forall i k, (k <= n)%nat -> z i k = z' i k) -> forall k, (k <= n)%nat -> pS p z k = pS p z' k.
Proof.
induction p as [i|c|a IHa b IHb|a IHa b IHb|a IHa b IHb]; intros z z' H k Hk; cbn [pS]; [now apply H|reflexivity|rewrite (IHa z z' H), (IHb z z' H) by exact Hk; reflexivity..|].
apply PSm_ext; intros l Hl; [apply IHa|apply IHb]; auto; lia.
Qed.
Definition bd (f : nat -> R) := exists B, forall M, Nf f M <= B.
Lemma bd_ray f u : bd f -> Rabs u < 1 -> Rbar_lt (Rabs u) (CV_radius f).
Proof. intros [B H] U. destruct (CV_radius_bounded f) as [K _]. apply Rbar_lt_le_trans with (Finite 1); [exact U|]. apply K. exists B. intro n. rewrite pow1, Rmult_1_r. eapply Rle_trans; [apply Nf_term|apply H]. Qed.
Lemma bd_cv f u : bd f -> Rabs u < 1 -> ex_pseries f u. Proof. intros. apply CV_radius_inside. now apply bd_ray. Qed.
Lemma lim_bound (u : nat -> R) (l K : R) : is_lim_seq u (Finite l) -> (forall m, Rabs (u m) <= K) -> Rabs l <= K.
Proof.
intros L H. apply Rnot_lt_le. intro A. apply is_lim_seq_spec in L. destruct (L (mkposreal (Rabs l-K) ltac:(lra))) as [m Hm]. simpl in Hm. specialize (Hm m (le_n m)). specialize (H m).
assert (T : Rabs l <= Rabs (u m) + Rabs (u m - l)); [|lra]. replace l with (u m + - (u m - l)) at 1 by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra.
Qed.

Lemma half_pow (x B : R) : 0 <= B -> (forall n, x <= B/2^n) -> x <= 0.
Proof.
intros HB H. apply Rnot_lt_le. intros Hx. destruct (Pow_x_infinity 2 ltac:(rewrite Rabs_right; lra) ((B+1)/x)) as [n Hn]. specialize (Hn n (le_n n)). rewrite Rabs_right in Hn by (apply Rle_ge, pow_le; lra).
specialize (H n). assert (P : 0 < 2^n) by (apply pow_lt; lra). apply (Rmult_le_compat_r (2^n)) in H; [|lra]. unfold Rdiv in H. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in H by lra.
apply Rge_le in Hn. apply (Rmult_le_compat_r x) in Hn; [|lra]. unfold Rdiv in Hn. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Hn by lra. lra.
Qed.
Lemma prod_lip a b a' b' M D : 0 <= M -> 0 <= D -> Rabs a <= M -> Rabs b' <= M -> Rabs (a-a') <= D -> Rabs (b-b') <= D -> Rabs (a*b-a'*b') <= 2*M*D.
Proof.
intros. replace (a*b-a'*b') with (a*(b-b')+b'*(a-a')) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult.
assert (Rabs a*Rabs (b-b') <= M*D) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs b'*Rabs (a-a') <= M*D) by (apply Rmult_le_compat; auto using Rabs_pos). lra.
Qed.

(* sums, maxima *)
Fixpoint som (n : nat) (f : nat -> R) := match n with O => 0 | S n => som n f + f n end.
Lemma som_le n f g : (forall i, (i < n)%nat -> f i <= g i) -> som n f <= som n g.
Proof. induction n as [|n IH]; intro H; simpl; [lra|]. assert (K := H n ltac:(lia)). assert (som n f <= som n g) by (apply IH; intros; apply H; lia). lra. Qed.
Lemma som_pos n f : (forall i, 0 <= f i) -> 0 <= som n f. Proof. intros H. induction n as [|n IH]; simpl; [lra|]. specialize (H n). lra. Qed.
Lemma som_one n f i : (forall i, 0 <= f i) -> (i < n)%nat -> f i <= som n f.
Proof. intros H. induction n as [|n IH]; intros Hi; simpl; [lia|]. assert (P := som_pos n f H). destruct (Nat.eq_dec i n) as [->|N]; [lra|]. assert (f i <= som n f) by (apply IH; lia). specialize (H n). lra. Qed.

Definition brn n (e : nat -> R) M := forall i, (i < n)%nat -> Rabs (e i) <= M.
Definition prn n (e e' : nat -> R) D := forall i, (i < n)%nat -> Rabs (e i - e' i) <= D.
Lemma prn_le n e e' D D' : D <= D' -> prn n e e' D -> prn n e e' D'. Proof. intros L H i Hi. eapply Rle_trans; [now apply H|exact L]. Qed.
Lemma brn_le n e D D' : D <= D' -> brn n e D -> brn n e D'. Proof. intros L H i Hi. eapply Rle_trans; [now apply H|exact L]. Qed.
Lemma brn_ex n e : exists M, 0 <= M /\ brn n e M.
Proof. exists (som n (fun i => Rabs (e i))). split; [apply som_pos; intros; apply Rabs_pos|]. intros i Hi. apply (som_one n (fun i => Rabs (e i))); [intros; apply Rabs_pos|exact Hi]. Qed.

Lemma maj1 (g : R -> R) a b : a <= b -> (forall t, a <= t <= b -> continuous g t) -> exists M, 0 <= M /\ forall t, a <= t <= b -> Rabs (g t) <= M.
Proof.
intros ab H. destruct (continuity_ab_maj (fun t => Rabs (g t)) a b ab) as [m [Hm Im]]; [|exists (Rabs (g m)); split; [apply Rabs_pos|exact Hm]].
intros c Hc. apply continuity_pt_filterlim. apply (continuous_comp g Rabs); [now apply H|apply continuous_Rabs].
Qed.
Lemma majn n (z : R -> nat -> R) a b : a <= b -> (forall t i, a <= t <= b -> (i < n)%nat -> continuous (fun t => z t i) t) -> exists M, 0 <= M /\ forall t, a <= t <= b -> brn n (z t) M.
Proof.
intros ab. induction n as [|n IH]; intro H; [exists 0; split; [lra|]; intros t _ i Hi; lia|].
destruct IH as (M & Mp & HM); [intros; apply H; auto; lia|]. destruct (maj1 (fun t => z t n) a b ab) as (A & Ap & HA); [intros; apply H; auto; lia|].
exists (M+A). split; [lra|]. intros t Ht i Hi. destruct (Nat.eq_dec i n) as [->|N]; [specialize (HA t Ht); lra|]. specialize (HM t Ht i ltac:(lia)). lra.
Qed.

(* ---------- 3. the equation ---------- *)
Section Equation.
Variables (d : nat) (F : nat -> pol).
Hypothesis OF : forall i, (i < d)%nat -> okv d (F i).
Definition sol (z : R -> nat -> R) (A B : R) := forall t, A < t < B -> forall i, (i < d)%nat -> is_derive (fun t => z t i) t (pR (F i) (z t)).

Lemma pR_ext p z z' : okv d p -> (forall i, (i < d)%nat -> z i = z' i) -> pR p z = pR p z'.
Proof. intros O H. induction p; cbn in O |- *; [now apply H|reflexivity|destruct O; rewrite IHp1, IHp2; auto..]. Qed.

(* the coefficients of the power series *)
Section Coef.
Variables (h : R) (x0 : nat -> R).
Fixpoint JJ (n : nat) : nat -> nat -> R := match n with O => fun i k => if Nat.eqb k 0 then x0 i else 0
 | S n => fun i k => if Nat.leb k n then JJ n i k else if Nat.ltb i d then if Nat.eqb k (S n) then h*pS (F i) (JJ n) n/INR (S n) else 0 else 0 end.
Definition coef (i k : nat) : R := JJ k i k.
Lemma JJ_stab n : forall i k, (k <= n)%nat -> JJ n i k = coef i k.
Proof.
induction n; intros i k H; [replace k with 0%nat by lia; reflexivity|]. destruct (Nat.eq_dec k (S n)) as [->|N]; [reflexivity|].
cbn [JJ]. replace (Nat.leb k n) with true by (symmetry; apply Nat.leb_le; lia). apply IHn; lia.
Qed.
Lemma coef_0 i : coef i 0%nat = x0 i. Proof. reflexivity. Qed.
Lemma coef_S i n : (i < d)%nat -> coef i (S n) = h*pS (F i) coef n/INR (S n).
Proof.
intro H. unfold coef at 1. cbn [JJ]. replace (Nat.leb (S n) n) with false by (symmetry; apply Nat.leb_gt; lia). replace (Nat.ltb i d) with true by (symmetry; now apply Nat.ltb_lt). rewrite Nat.eqb_refl.
do 2 f_equal. apply (pS_ext n); auto. intros. now apply JJ_stab.
Qed.
End Coef.

Lemma pS_b p M : okv d p -> 0 <= M -> exists M', 0 <= M' /\ forall (e : nat -> nat -> R) N, (forall i, (i < d)%nat -> Nf (e i) N <= M) -> Nf (pS p e) N <= M'.
Proof.
intros O M0. induction p as [i|c|a IHa b IHb|a IHa b IHb|a IHa b IHb]; cbn [okv pS] in *.
- exists M. split; [exact M0|]. intros e N H. now apply H.
- exists (Rabs c). split; [apply Rabs_pos|]. intros e N _. rewrite Nf_cst. lra.
- destruct O as [Oa Ob]. destruct (IHa Oa) as (A & Ap & HA). destruct (IHb Ob) as (B & Bp & HB). exists (A+B). split; [lra|]. intros e N H. eapply Rle_trans; [apply Nf_plus|]. specialize (HA e N H). specialize (HB e N H). lra.
- destruct O as [Oa Ob]. destruct (IHa Oa) as (A & Ap & HA). destruct (IHb Ob) as (B & Bp & HB). exists (A+B). split; [lra|]. intros e N H. eapply Rle_trans; [apply Nf_minus|]. specialize (HA e N H). specialize (HB e N H). lra.
- destruct O as [Oa Ob]. destruct (IHa Oa) as (A & Ap & HA). destruct (IHb Ob) as (B & Bp & HB). exists (A*B). split; [now apply Rmult_le_pos|]. intros e N H. eapply Rle_trans; [apply Nf_mult|]. apply Rmult_le_compat; try apply Nf_pos; auto.
Qed.
Lemma pS_all (G : nat -> pol) n M : (forall i, (i < n)%nat -> okv d (G i)) -> 0 <= M -> exists M', 0 <= M' /\ forall (e : nat -> nat -> R) N, (forall i, (i < d)%nat -> Nf (e i) N <= M) -> forall i, (i < n)%nat -> Nf (pS (G i) e) N <= M'.
Proof.
intros O M0. induction n as [|n IH]; [exists 0; split; [lra|]; intros; lia|]. destruct IH as (A & Ap & HA); [intros; apply O; lia|]. destruct (pS_b (G n) M (O n ltac:(lia)) M0) as (B & Bp & HB).
exists (A+B). split; [lra|]. intros e N H i Hi. destruct (Nat.eq_dec i n) as [->|Ne]; [specialize (HB e N H); lra|]. specialize (HA e N H i ltac:(lia)). lra.
Qed.

Lemma pS_sum u p e : okv d p -> (forall i, (i < d)%nat -> bd (e i)) -> Rabs u < 1 -> bd (pS p e) /\ PSeries (pS p e) u = pR p (fun i => PSeries (e i) u).
Proof.
intros O H U. induction p as [i|c|a IHa b IHb|a IHa b IHb|a IHa b IHb]; cbn [okv pS pR] in *.
- split; [now apply H|reflexivity].
- assert (Bc : bd (cst c)) by (exists (Rabs c); intros; rewrite Nf_cst; lra). split; [exact Bc|]. rewrite PSeries_decr_1 by (now apply bd_cv).
  rewrite (PSeries_ext (PS_decr_1 (cst c)) (fun _ => 0)) by reflexivity. rewrite PSeries_const_0. simpl. ring.
- destruct O as [Oa Ob]. destruct (IHa Oa) as [[A HA] Ea]. destruct (IHb Ob) as [[B HB] Eb]. split.
  + exists (A+B). intro M. eapply Rle_trans; [apply Nf_plus|]. specialize (HA M). specialize (HB M). lra.
  + rewrite <- Ea, <- Eb, <- PSeries_plus by (apply bd_cv; [eexists; eassumption|exact U]). apply PSeries_ext. reflexivity.
- destruct O as [Oa Ob]. destruct (IHa Oa) as [[A HA] Ea]. destruct (IHb Ob) as [[B HB] Eb]. split.
  + exists (A+B). intro M. eapply Rle_trans; [apply Nf_minus|]. specialize (HA M). specialize (HB M). lra.
  + rewrite <- Ea, <- Eb, <- PSeries_minus by (apply bd_cv; [eexists; eassumption|exact U]). apply PSeries_ext. intro n. unfold PS_minus, PS_plus, PS_opp, plus, opp; simpl. ring.
- destruct O as [Oa Ob]. destruct (IHa Oa) as [[A HA] Ea]. destruct (IHb Ob) as [[B HB] Eb]. split.
  + exists (A*B). intro M. eapply Rle_trans; [apply Nf_mult|]. apply Rmult_le_compat; auto; apply Nf_pos.
  + rewrite <- Ea, <- Eb. apply PSeries_mult; (apply bd_ray; [eexists; eassumption|exact U]).
Qed.

(* local existence : the time depends only on the size of the start ; the solution stays in a slightly larger box *)
Theorem local_b M : 0 <= M -> exists h, 0 < h /\ forall x0 : nat -> R, brn d x0 M -> exists z, sol z (-h) h /\ (forall i, z 0 i = x0 i) /\ forall t, -h < t < h -> brn d (z t) (M+1).
Proof.
intro M0. destruct (pS_all F d (M+1) OF ltac:(lra)) as (M' & M1 & H). set (h := /(M'+1)). assert (h0 : 0 < h) by (unfold h; apply Rinv_0_lt_compat; lra).
assert (hM : h*M' <= 1) by (assert (h*(M'+1) = 1) by (unfold h; field; lra); lra).
exists h. split; [exact h0|]. intros x0 X0. set (c := coef h x0).
assert (B : forall N i, (i < d)%nat -> Nf (c i) N <= M+1).
{ induction N as [|N IH]; intros i Hi; [unfold Nf; simpl; unfold c; rewrite coef_0; specialize (X0 i Hi); lra|].
  unfold Nf. rewrite decomp_sum by lia. simpl pred. unfold c at 1. rewrite coef_0.
  assert (K : sum_f_R0 (fun k => Rabs (c i (S k))) N <= h*Nf (pS (F i) c) N).
  { unfold Nf. rewrite scal_sum. apply sum_Rle. intros k _. unfold c at 1. rewrite coef_S by auto. fold c. set (y := pS (F i) c k). assert (Pk := pos_INR k). rewrite S_INR.
    unfold Rdiv. rewrite !Rabs_mult, (Rabs_right h) by lra. rewrite (Rabs_right (/(INR k+1))) by (apply Rle_ge, Rlt_le, Rinv_0_lt_compat; lra).
    assert (I1 : /(INR k+1) <= 1) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra). assert (Q : 0 <= h*Rabs y) by (apply Rmult_le_pos; [lra|apply Rabs_pos]).
    rewrite (Rmult_comm (Rabs y) h). rewrite <- (Rmult_1_r (h*Rabs y)) at 2. now apply Rmult_le_compat_l. }
  assert (L := H c N IH i Hi). assert (L' := Rmult_le_compat_l h _ _ ltac:(lra) L). specialize (X0 i Hi). lra. }
assert (Bc : forall i, (i < d)%nat -> bd (c i)) by (intros i Hi; exists (M+1); intro N; now apply B).
assert (U : forall t, -h < t < h -> Rabs (t/h) < 1). { intros t Ht. apply Rabs_def1; apply Rmult_lt_reg_r with h; auto; unfold Rdiv; rewrite ?Rmult_assoc, ?Rinv_l, ?Rmult_1_r; lra. }
exists (fun t i => PSeries (c i) (t/h)). split; [|split].
- intros t Ht i Hi. specialize (U t Ht).
  assert (D : is_derive (fun u => PSeries (c i) u) (t/h) (h*pR (F i) (fun i => PSeries (c i) (t/h)))).
  { destruct (pS_sum (t/h) (F i) c (OF i Hi) Bc U) as [_ E]. rewrite <- E, <- PSeries_scal. replace (PSeries (PS_scal h (pS (F i) c)) (t/h)) with (PSeries (PS_derive (c i)) (t/h)); [apply is_derive_PSeries, bd_ray; auto|].
    apply PSeries_ext. intro n. change (INR (S n)*c i (S n) = h*pS (F i) c n). unfold c at 1. rewrite coef_S by auto. fold c. field. apply not_0_INR. lia. }
  evar_last; [apply (is_derive_comp (fun u => PSeries (c i) u) (fun t => t/h)); [exact D|auto_derive; [exact I|reflexivity]]|]. match goal with |- scal ?a (h*?C) = ?D => change (a*(h*C) = C) end. field. lra.
- intros i. replace (0/h) with 0 by (unfold Rdiv; ring). rewrite PSeries_0. apply coef_0.
- intros t Ht i Hi. assert (E : ex_series (fun k => c i k*(t/h)^k)) by (apply ex_pseries_R; apply bd_cv; [now apply Bc|now apply U]). apply Series_correct in E.
  apply (lim_bound (sum_f_R0 (fun k => c i k*(t/h)^k))).
  + unfold PSeries. eapply is_lim_seq_ext; [|exact E]. intro n. apply sum_n_Reals.
  + intros m. eapply Rle_trans; [apply Rsum_abs|]. eapply Rle_trans; [|apply (B m i Hi)]. apply sum_Rle. intros k _. rewrite Rabs_mult. rewrite <- (Rmult_1_r (Rabs (c i k))) at 2.
    apply Rmult_le_compat_l; [apply Rabs_pos|]. rewrite <- RPow_abs. rewrite <- (pow1 k). apply pow_incr. split; [apply Rabs_pos|]. specialize (U t Ht). lra.
Qed.

(* the field is Lipschitz on each box *)
Lemma pR_lip p M : okv d p -> 0 <= M -> exists M' K, 0 <= M' /\ 0 <= K /\ forall e e' D, 0 <= D -> brn d e M -> brn d e' M -> prn d e e' D -> Rabs (pR p e) <= M' /\ Rabs (pR p e - pR p e') <= K*D.
Proof.
intros O M0. induction p as [i|c|a IHa b IHb|a IHa b IHb|a IHa b IHb]; cbn [okv pR] in *.
- exists M, 1. split; [exact M0|]. split; [lra|]. intros e e' D D0 H H' P. split; [now apply H|]. rewrite Rmult_1_l. now apply P.
- exists (Rabs c), 0. split; [apply Rabs_pos|]. split; [lra|]. intros e e' D D0 H H' P. split; [lra|]. replace (c-c) with 0 by ring. rewrite Rabs_R0. lra.
- destruct O as [Oa Ob]. destruct (IHa Oa) as (A & Ka & Ap & Kap & HA). destruct (IHb Ob) as (B & Kb & Bp & Kbp & HB). exists (A+B), (Ka+Kb). split; [lra|]. split; [lra|]. intros e e' D D0 H H' P.
  destruct (HA e e' D D0 H H' P) as [A1 A2]. destruct (HB e e' D D0 H H' P) as [B1 B2]. split; [eapply Rle_trans; [apply Rabs_triang|]; lra|].
  replace (pR a e + pR b e - (pR a e' + pR b e')) with ((pR a e - pR a e') + (pR b e - pR b e')) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra.
- destruct O as [Oa Ob]. destruct (IHa Oa) as (A & Ka & Ap & Kap & HA). destruct (IHb Ob) as (B & Kb & Bp & Kbp & HB). exists (A+B), (Ka+Kb). split; [lra|]. split; [lra|]. intros e e' D D0 H H' P.
  destruct (HA e e' D D0 H H' P) as [A1 A2]. destruct (HB e e' D D0 H H' P) as [B1 B2]. split; [unfold Rminus; eapply Rle_trans; [apply Rabs_triang|]; rewrite Rabs_Ropp; lra|].
  replace (pR a e - pR b e - (pR a e' - pR b e')) with ((pR a e - pR a e') + -(pR b e - pR b e')) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra.
- destruct O as [Oa Ob]. destruct (IHa Oa) as (A & Ka & Ap & Kap & HA). destruct (IHb Ob) as (B & Kb & Bp & Kbp & HB). exists (A*B), (2*(A+B)*(Ka+Kb)). split; [now apply Rmult_le_pos|]. split; [apply Rmult_le_pos; lra|]. intros e e' D D0 H H' P.
  destruct (HA e e' D D0 H H' P) as [A1 A2]. destruct (HB e e' D D0 H H' P) as [B1 B2].
  assert (P' : prn d e' e D) by (intros i Hi; rewrite Rabs_minus_sym; now apply P). destruct (HB e' e D D0 H' H P') as [B3 _].
  split; [rewrite Rabs_mult; apply Rmult_le_compat; auto using Rabs_pos|]. rewrite Rmult_assoc. assert (J1 := Rmult_le_pos _ _ Kap D0). assert (J2 := Rmult_le_pos _ _ Kbp D0). rewrite Rmult_plus_distr_r. apply prod_lip; lra.
Qed.
Lemma lip M : 0 <= M -> exists K, 0 <= K /\ forall e e' D, 0 <= D -> brn d e M -> brn d e' M -> prn d e e' D -> forall i, (i < d)%nat -> Rabs (pR (F i) e - pR (F i) e') <= K*D.
Proof.
intros M0. assert (G : forall n, (n <= d)%nat -> exists K, 0 <= K /\ forall e e' D, 0 <= D -> brn d e M -> brn d e' M -> prn d e e' D -> forall i, (i < n)%nat -> Rabs (pR (F i) e - pR (F i) e') <= K*D); [|exact (G d (le_n d))].
induction n as [|n IH]; intros Hn; [exists 0; split; [lra|]; intros; lia|]. destruct (IH ltac:(lia)) as (K & Kp & HK). destruct (pR_lip (F n) M (OF n ltac:(lia)) M0) as (M1 & K' & M1p & Kp' & HK').
exists (K+K'). split; [lra|]. intros e e' D D0 H H' P i Hi. assert (J1 := Rmult_le_pos _ _ Kp D0). assert (J2 := Rmult_le_pos _ _ Kp' D0). rewrite Rmult_plus_distr_r.
destruct (Nat.eq_dec i n) as [->|Ne]; [destruct (HK' e e' D D0 H H' P); lra|]. specialize (HK e e' D D0 H H' P i ltac:(lia)). lra.
Qed.

(* ---------- 4. gluing, uniqueness ---------- *)
Lemma sol_cont z A B i t : sol z A B -> A < t < B -> (i < d)%nat -> continuous (fun t => z t i) t.
Proof. intros H Ht Hi. apply (ex_derive_continuous (fun t => z t i)). eexists. now apply H. Qed.
Lemma sol_inc z A B A' B' : A <= A' -> B' <= B -> sol z A B -> sol z A' B'. Proof. intros ? ? H t Ht. apply H. lra. Qed.
Lemma sol_ext z z' A B : (forall t, A < t < B -> forall i, (i < d)%nat -> z t i = z' t i) -> sol z A B -> sol z' A B.
Proof.
intros E H t Ht i Hi. rewrite <- (pR_ext (F i) (z t) (z' t) (OF i Hi) (E t Ht)). apply is_derive_ext_loc with (fun t => z t i); [|apply H; auto].
assert (P0 : 0 < Rmin (t-A) (B-t)) by (apply Rmin_pos; lra). exists (mkposreal _ P0). intros y Hy. apply Rabs_lt_between' in Hy. simpl in Hy. assert (Q1 := Rmin_l (t-A) (B-t)). assert (Q2 := Rmin_r (t-A) (B-t)). apply E; auto. lra.
Qed.
Lemma sol_shift z A B T : sol z A B -> sol (fun t => z (t+T)) (A-T) (B-T).
Proof.
intros H t Ht i Hi. evar_last; [apply (is_derive_comp (fun t => z t i) (fun t => t+T)); [apply H; auto; lra|auto_derive; [exact I|reflexivity]]|]. match goal with |- scal ?a ?b = ?c => change (a*b = c) end. ring.
Qed.
Lemma glue1 (f g : R -> R) b l : f b = g b -> is_derive f b l -> is_derive g b l -> is_derive (fun t => if Rle_dec t b then f t else g t) b l.
Proof.
intros E H K. apply is_derive_Reals in H. apply is_derive_Reals in K. apply is_derive_Reals. intros eps He. destruct (H eps He) as [d1 H1]. destruct (K eps He) as [d2 K1].
assert (Hd : 0 < Rmin d1 d2) by (apply Rmin_pos; [apply d1|apply d2]). exists (mkposreal _ Hd). intros x Hx Hx2. simpl in Hx2. assert (Q1 := Rmin_l d1 d2). assert (Q2 := Rmin_r d1 d2).
destruct (Rle_dec b b) as [_|n]; [|lra]. destruct (Rle_dec (b+x) b); [apply H1; lra|]. rewrite E. apply K1; lra.
Qed.
Definition glue (f g : R -> nat -> R) (T t : R) : nat -> R := if Rle_dec t T then f t else g t.
Lemma glue_sol f g T A B e : 0 < e -> A < T < B -> sol f A (T+e) -> sol g (T-e) B -> (forall i, (i < d)%nat -> f T i = g T i) -> sol (glue f g T) A B.
Proof.
intros D H Sf Sg E t Ht i Hi. unfold glue. destruct (Rtotal_order t T) as [L|[L|L]].
- destruct (Rle_dec t T) as [_|n]; [|lra]. apply is_derive_ext_loc with (fun t => f t i); [|apply Sf; auto; lra]. exists (mkposreal (T-t) ltac:(lra)). intros y Hy. apply Rabs_lt_between' in Hy. simpl in Hy. destruct (Rle_dec y T); auto. lra.
- subst t. destruct (Rle_dec T T) as [_|n]; [|lra]. apply (is_derive_ext (fun t => if Rle_dec t T then f t i else g t i)); [intro y; destruct (Rle_dec y T); reflexivity|].
  apply glue1; auto; [apply Sf; auto; lra|]. rewrite (pR_ext _ _ _ (OF i Hi) E). apply Sg; auto; lra.
- destruct (Rle_dec t T) as [n|_]; [lra|]. apply is_derive_ext_loc with (fun t => g t i); [|apply Sg; auto; lra]. exists (mkposreal (t-T) ltac:(lra)). intros y Hy. apply Rabs_lt_between' in Hy. simpl in Hy. destruct (Rle_dec y T); auto. lra.
Qed.

(* two solutions which start near each other stay near each other during a short time *)
Lemma short B K h f g D : 0 <= B -> 0 <= K -> 0 < h -> K*h <= 1/2 -> (forall e e' D, 0 <= D -> brn d e B -> brn d e' B -> prn d e e' D -> forall i, (i < d)%nat -> Rabs (pR (F i) e - pR (F i) e') <= K*D) ->
  sol f (-h) h -> sol g (-h) h -> (forall t, -h < t < h -> brn d (f t) B) -> (forall t, -h < t < h -> brn d (g t) B) -> 0 <= D -> prn d (f 0) (g 0) D -> forall t, -h < t < h -> prn d (f t) (g t) (2*D).
Proof.
intros B0 K0 h0 Kh L Sf Sg Bf Bg D0 Z.
assert (Step : forall b, 0 <= b -> (forall t, -h < t < h -> prn d (f t) (g t) b) -> forall t, -h < t < h -> prn d (f t) (g t) (D+b/2)).
{ intros b b0 Hb t Ht i Hi. destruct (MVT_gen (fun t => f t i - g t i) 0 t (fun t => pR (F i) (f t) - pR (F i) (g t))) as (c & Hc & E).
  - intros x Hx. apply (is_derive_minus (fun t => f t i) (fun t => g t i)); [apply Sf|apply Sg]; auto; unfold Rmin, Rmax in Hx; destruct (Rle_dec 0 t); lra.
  - intros x Hx. apply continuity_pt_filterlim. apply (ex_derive_continuous (fun t => f t i - g t i)). eexists. apply (is_derive_minus (fun t => f t i) (fun t => g t i)); [apply Sf|apply Sg]; auto; unfold Rmin, Rmax in Hx; destruct (Rle_dec 0 t); lra.
  - assert (Hc' : -h < c < h) by (unfold Rmin, Rmax in Hc; destruct (Rle_dec 0 t); lra).
    assert (Q := L (f c) (g c) b b0 (Bf c Hc') (Bg c Hc') (Hb c Hc') i Hi). assert (A : Rabs t <= h) by (apply Rabs_le; lra). specialize (Z i Hi).
    replace (f t i - g t i) with ((f 0 i - g 0 i) + (pR (F i) (f c) - pR (F i) (g c))*(t-0)) by (rewrite <- E; ring).
    eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; [exact Z|]. rewrite Rabs_mult, Rminus_0_r.
    apply Rle_trans with (K*b*h); [apply Rmult_le_compat; auto using Rabs_pos|]. replace (K*b*h) with (K*h*b) by ring. replace (b/2) with (1/2*b) by field. now apply Rmult_le_compat_r. }
assert (All : forall n t, -h < t < h -> prn d (f t) (g t) (2*D + 2*B/2^n)).
{ induction n as [|n IH]; intros t Ht.
  - intros i Hi. simpl. unfold Rminus. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. assert (Q1 := Bf t Ht i Hi). assert (Q2 := Bg t Ht i Hi). unfold Rdiv. rewrite Rinv_1. lra.
  - assert (P : 0 < 2^n) by (apply pow_lt; lra). eapply prn_le; [|apply (Step (2*D + 2*B/2^n)); [|exact IH|exact Ht]].
    + simpl. right. field. lra. + assert (0 <= 2*B/2^n) by (apply Rmult_le_pos; [lra|apply Rlt_le, Rinv_0_lt_compat, P]). lra. }
intros t Ht i Hi. apply Rminus_le. apply (half_pow _ (2*B)); [lra|]. intros n. specialize (All n t Ht i Hi). lra.
Qed.

(* continuous dependence on the start, on a given interval of time *)
Theorem dep z T e0 : 0 <= T -> 0 < e0 -> sol z (-e0) (T+e0) -> exists e1, 0 < e1 < e0 /\ forall eta, 0 < eta -> exists de, 0 < de /\
  forall x, prn d x (z 0) de -> exists z', sol z' (-e1) (T+e1) /\ (forall i, (i < d)%nat -> z' 0 i = x i) /\ forall t, -e1 < t < T+e1 -> prn d (z' t) (z t) eta.
Proof.
intros T0 h0 Sz. set (e := e0/2).
destruct (majn d z (-e) (T+e)) as (M0 & M0p & HM0); [unfold e; lra| |]. { intros t i Ht Hi. apply (sol_cont z (-e0) (T+e0)); [exact Sz|unfold e in Ht; lra|exact Hi]. }
set (M := M0+1). destruct (local_b M ltac:(unfold M; lra)) as (h & hp & Loc). set (B := M+1).
destruct (lip B ltac:(unfold B, M; lra)) as (K & Kp & Lip).
set (h1 := Rmin (Rmin h (e/2)) (/(2*(K+1)))).
assert (h1p : 0 < h1). { unfold h1. apply Rmin_pos; [apply Rmin_pos; unfold e; lra|apply Rinv_0_lt_compat; lra]. }
assert (h1h : h1 <= h) by (unfold h1; eapply Rle_trans; [apply Rmin_l|apply Rmin_l]). assert (h1e : h1 <= e/2) by (unfold h1; eapply Rle_trans; [apply Rmin_l|apply Rmin_r]).
assert (Kh : K*h1 <= 1/2). { assert (h1 <= /(2*(K+1))) by apply Rmin_r. apply Rle_trans with (K*/(2*(K+1))); [now apply Rmult_le_compat_l|]. apply (Rmult_le_reg_r (2*(K+1))); [lra|]. rewrite Rmult_assoc, Rinv_l by lra. lra. }
exists h1. split; [unfold e in h1e; lra|]. intros eta Eta.
set (q := h1/2). assert (qp : 0 < q) by (unfold q; lra).
destruct (archimed (T/q)) as [A1 A2]. assert (Tq : 0 <= T/q) by (apply Rmult_le_pos; [exact T0|apply Rlt_le, Rinv_0_lt_compat, qp]).
assert (Hup : (0 <= up (T/q))%Z) by (apply le_IZR; lra). set (N := Z.to_nat (up (T/q))).
assert (NE : INR N = IZR (up (T/q))) by (unfold N; rewrite INR_IZR_INZ, Z2Nat.id by exact Hup; reflexivity).
assert (N1 : T <= INR N*q). { rewrite NE. apply (Rmult_le_reg_r (/q)); [now apply Rinv_0_lt_compat|]. rewrite Rmult_assoc, Rinv_r, Rmult_1_r by lra. unfold Rdiv in A1. lra. }
assert (N2 : INR N*q <= T+q). { rewrite NE. apply (Rmult_le_reg_r (/q)); [now apply Rinv_0_lt_compat|]. rewrite Rmult_assoc, Rinv_r, Rmult_1_r by lra. replace ((T+q)*/q) with (T/q+1) by (field; lra). lra. }
set (ta := Rmin eta 1). assert (tap : 0 < ta) by (unfold ta; apply Rmin_pos; lra). set (de := ta/2^(S N)).
assert (Pw : forall n, 0 < 2^n) by (intros; apply pow_lt; lra). assert (dp : 0 < de) by (unfold de; apply Rmult_lt_0_compat; [exact tap|apply Rinv_0_lt_compat, Pw]).
assert (Gr : forall n, (n <= S N)%nat -> 2^n*de <= ta).
{ intros n Hn. unfold de. apply (Rmult_le_reg_r (2^(S N))); [apply Pw|]. replace (2^n*(ta/2^S N)*2^S N) with (2^n*ta) by (field; apply Rgt_not_eq, Pw). rewrite (Rmult_comm ta). apply Rmult_le_compat_r; [lra|]. apply Rle_pow; [lra|exact Hn]. }
assert (Bz : forall t, -e <= t <= T+e -> brn d (z t) B) by (intros t Ht; eapply brn_le; [|now apply HM0]; unfold B, M; lra).
(* one more step *)
assert (One : forall n y, (n <= N)%nat -> prn d y (z (INR n*q)) (2^n*de) -> exists g, sol g (-h1) h1 /\ (forall i, g 0 i = y i) /\ forall t, -h1 < t < h1 -> prn d (g t) (z (t+INR n*q)) (2^(S n)*de)).
{ intros n y Hn Hy. assert (Tn0 : 0 <= INR n*q) by (apply Rmult_le_pos; [apply pos_INR|lra]). assert (Tn : INR n*q <= T+q). { eapply Rle_trans; [|exact N2]. apply Rmult_le_compat_r; [lra|]. now apply le_INR. }
  assert (By : brn d y M). { intros i Hi. assert (Q1 := Hy i Hi). assert (Q2 := HM0 (INR n*q) ltac:(unfold q in *; lra) i Hi). assert (Q3 := Gr n ltac:(lia)). assert (ta <= 1) by apply Rmin_r.
    replace (y i) with ((y i - z (INR n*q) i) + z (INR n*q) i) by ring. eapply Rle_trans; [apply Rabs_triang|]. unfold M. lra. }
  destruct (Loc y By) as (g & Sg & g0 & Bg). exists g. assert (Sg' : sol g (-h1) h1) by (eapply sol_inc; [| |exact Sg]; lra). split; [exact Sg'|]. split; [exact g0|].
  intros t Ht. replace (2^(S n)*de) with (2*(2^n*de)) by (simpl; ring).
  apply (short B K h1 g (fun t => z (t+INR n*q))); auto.
  - unfold B, M; lra.
  - eapply sol_inc; [| |apply (sol_shift z (-e0) (T+e0) (INR n*q) Sz)]; unfold q, e in *; lra.
  - intros u Hu. apply Bg. lra.
  - intros u Hu. apply Bz. unfold q in *. lra.
  - apply Rmult_le_pos; [apply Rlt_le, Pw|lra].
  - intros i Hi. rewrite g0, Rplus_0_l. now apply Hy. }
exists de. split; [exact dp|]. intros x Hx.
assert (P : forall n, (n <= N)%nat -> exists f, sol f (-h1) (INR n*q+h1) /\ (forall i, (i < d)%nat -> f 0 i = x i) /\ forall t, -h1 < t < INR n*q+h1 -> prn d (f t) (z t) (2^(S n)*de)).
{ induction n as [|n IH]; intros Hn.
  - destruct (One 0%nat x ltac:(lia)) as (g & Sg & g0 & Cg). { simpl. rewrite Rmult_0_l, Rmult_1_l. exact Hx. }
    exists g. simpl INR. rewrite Rmult_0_l, Rplus_0_l. split; [exact Sg|]. split; [intros; apply g0|]. intros t Ht. specialize (Cg t Ht). simpl INR in Cg. rewrite Rmult_0_l, Rplus_0_r in Cg. exact Cg.
  - destruct (IH ltac:(lia)) as (f & Sf & f0 & Cf). set (Tn := INR (S n)*q). assert (ET : Tn = INR n*q + q) by (unfold Tn; rewrite S_INR; ring).
    assert (Tp : 0 <= INR n*q) by (apply Rmult_le_pos; [apply pos_INR|lra]). assert (Eq : h1 = 2*q) by (unfold q; field).
    destruct (One (S n) (f Tn) Hn) as (g & Sg & g0 & Cg). { assert (J : -h1 < Tn < INR n*q+h1) by lra. exact (Cf Tn J). } fold Tn in Cg.
    exists (glue f (fun t => g (t+-Tn)) Tn). split; [|split].
    + apply (glue_sol f (fun t => g (t+-Tn)) Tn _ _ q); auto; try lra.
      * eapply sol_inc; [| |exact Sf]; lra.
      * eapply sol_inc; [| |apply (sol_shift g (-h1) h1 (-Tn) Sg)]; lra.
      * intros i Hi. replace (Tn+-Tn) with 0 by ring. symmetry. apply g0.
    + intros i Hi. unfold glue. destruct (Rle_dec 0 Tn); [now apply f0|lra].
    + intros t Ht. unfold glue. destruct (Rle_dec t Tn) as [L|L].
      * eapply prn_le; [|apply Cf; lra]. simpl. assert (0 <= 2^n*de) by (apply Rmult_le_pos; [apply Rlt_le, Pw|lra]). lra.
      * assert (Q := Cg (t+-Tn) ltac:(lra)). replace (t+-Tn+Tn) with t in Q by ring. exact Q. }
destruct (P N (le_n N)) as (f & Sf & f0 & Cf). exists f. split; [eapply sol_inc; [| |exact Sf]; lra|]. split; [exact f0|].
intros t Ht. eapply prn_le; [|apply Cf; lra]. eapply Rle_trans; [apply Gr; lia|]. apply Rmin_l.
Qed.

(* uniqueness *)
Theorem unique z z' T e : 0 <= T -> 0 < e -> sol z (-e) (T+e) -> sol z' (-e) (T+e) -> (forall i, (i < d)%nat -> z 0 i = z' 0 i) -> forall t, 0 <= t <= T -> forall i, (i < d)%nat -> z t i = z' t i.
Proof.
intros T0 e0 S S' E. set (k := e/2).
destruct (majn d z (-k) (T+k)) as (M1 & M1p & HM1); [unfold k; lra| |]. { intros t i Ht Hi. apply (sol_cont z (-e) (T+e)); [exact S|unfold k in Ht; lra|exact Hi]. }
destruct (majn d z' (-k) (T+k)) as (M2 & M2p & HM2); [unfold k; lra| |]. { intros t i Ht Hi. apply (sol_cont z' (-e) (T+e)); [exact S'|unfold k in Ht; lra|exact Hi]. }
set (B := M1+M2). destruct (lip B ltac:(unfold B; lra)) as (K & Kp & Lip). set (h := Rmin k (/(2*(K+1)))).
assert (hp : 0 < h) by (unfold h; apply Rmin_pos; [unfold k; lra|apply Rinv_0_lt_compat; lra]). assert (hk : h <= k) by apply Rmin_l.
assert (Kh : K*h <= 1/2). { assert (h <= /(2*(K+1))) by apply Rmin_r. apply Rle_trans with (K*/(2*(K+1))); [now apply Rmult_le_compat_l|]. apply (Rmult_le_reg_r (2*(K+1))); [lra|]. rewrite Rmult_assoc, Rinv_l by lra. lra. }
assert (Loc : forall u, 0 <= u <= T -> (forall i, (i < d)%nat -> z u i = z' u i) -> forall t, u-h < t < u+h -> forall i, (i < d)%nat -> z t i = z' t i).
{ intros u Hu Eu t Ht i Hi. assert (Q : prn d (z (t-u+u)) (z' (t-u+u)) (2*0)).
  { apply (short B K h (fun t => z (t+u)) (fun t => z' (t+u)) 0); auto; try lra; try (unfold B; lra).
    - eapply sol_inc; [| |apply (sol_shift z (-e) (T+e) u S)]; unfold k in *; lra.
    - eapply sol_inc; [| |apply (sol_shift z' (-e) (T+e) u S')]; unfold k in *; lra.
    - intros v Hv. eapply brn_le; [|apply HM1; unfold k in *; lra]. unfold B; lra.
    - intros v Hv. eapply brn_le; [|apply HM2; unfold k in *; lra]. unfold B; lra.
    - intros j Hj. rewrite Rplus_0_l, (Eu j Hj). replace (z' u j - z' u j) with 0 by ring. rewrite Rabs_R0. lra. }
  specialize (Q i Hi). replace (t-u+u) with t in Q by ring. rewrite Rmult_0_r in Q. assert (A := Rabs_pos (z t i - z' t i)). assert (Rabs (z t i - z' t i) = 0) by lra. apply Rabs_eq_0 in H. lra. }
assert (P : forall n t, 0 <= t <= T -> t <= INR n*(h/2) -> forall i, (i < d)%nat -> z t i = z' t i).
{ induction n as [|n IH]; intros t Ht Hn i Hi.
  - simpl in Hn. replace t with 0 by lra. now apply E.
  - rewrite S_INR in Hn. destruct (Rle_dec t (INR n*(h/2))) as [L|L]; [now apply IH|]. assert (0 <= INR n*(h/2)) by (apply Rmult_le_pos; [apply pos_INR|lra]).
    apply (Loc (INR n*(h/2))); [lra| |lra|exact Hi]. intros j Hj. apply IH; auto; lra. }
intros t Ht i Hi. destruct (archimed (t/(h/2))) as [A _]. assert (t0 : 0 <= t/(h/2)) by (apply Rmult_le_pos; [lra|apply Rlt_le, Rinv_0_lt_compat; lra]).
apply (P (Z.to_nat (up (t/(h/2))))); auto. rewrite INR_IZR_INZ, Z2Nat.id by (apply le_IZR; lra).
apply (Rmult_le_reg_r (/(h/2))); [apply Rinv_0_lt_compat; lra|]. rewrite Rmult_assoc, Rinv_r, Rmult_1_r by lra. unfold Rdiv in A at 1. unfold Rdiv in *. lra.
Qed.

(* continuation : a solution which stays in the box of size M during all the intervals where it exists can be continued *)
Theorem continuation x M T : 0 <= T -> 0 <= M -> brn d x M -> (forall S z e, 0 <= S <= T -> 0 < e -> sol z (-e) (S+e) -> (forall i, (i < d)%nat -> z 0 i = x i) -> brn d (z S) M) ->
  exists z e, 0 < e /\ sol z (-e) (T+e) /\ forall i, (i < d)%nat -> z 0 i = x i.
Proof.
intros T0 M0 Bx HM. destruct (local_b M M0) as (h & hp & Loc). set (q := h/2). assert (qp : 0 < q) by (unfold q; lra). assert (Eq : h = 2*q) by (unfold q; field).
assert (P : forall n, exists z e, 0 < e /\ sol z (-e) (Rmin (INR n*q) T+e) /\ forall i, (i < d)%nat -> z 0 i = x i).
{ induction n as [|n (z & e & ep & Sz & z0)].
  - simpl. rewrite Rmult_0_l, Rmin_left by lra. destruct (Loc x Bx) as (z & Sz & z0 & _). exists z, h. rewrite Rplus_0_l. auto.
  - assert (Tp : 0 <= INR n*q) by (apply Rmult_le_pos; [apply pos_INR|lra]). set (Tn := Rmin (INR n*q) T) in *. assert (Tn0 : 0 <= Tn) by (unfold Tn; apply Rmin_glb; lra). assert (TnT : Tn <= T) by apply Rmin_r.
    destruct (Loc (z Tn) (HM Tn z e ltac:(lra) ep Sz z0)) as (g & Sg & g0 & _).
    set (T' := Rmin (INR (S n)*q) T). assert (HT' : Tn <= T' <= Tn + q). { unfold T', Tn. rewrite S_INR. unfold Rmin. repeat destruct (Rle_dec _ _); lra. }
    exists (glue z (fun t => g (t+-Tn)) Tn), (Rmin e q). assert (E1 := Rmin_l e q). assert (E2 := Rmin_r e q). assert (E3 : 0 < Rmin e q) by (apply Rmin_pos; lra). split; [exact E3|]. split.
    + apply (glue_sol z (fun t => g (t+-Tn)) Tn _ _ (Rmin e q)); auto; try lra.
      * eapply sol_inc; [| |exact Sz]; lra.
      * eapply sol_inc; [| |apply (sol_shift g (-h) h (-Tn) Sg)]; lra.
      * intros i Hi. replace (Tn+-Tn) with 0 by ring. symmetry. apply g0.
    + intros i Hi. unfold glue. destruct (Rle_dec 0 Tn); [now apply z0|lra]. }
destruct (archimed (T/q)) as [A1 _]. assert (Tq : 0 <= T/q) by (apply Rmult_le_pos; [exact T0|apply Rlt_le, Rinv_0_lt_compat, qp]).
assert (Hup : (0 <= up (T/q))%Z) by (apply le_IZR; lra). destruct (P (Z.to_nat (up (T/q)))) as (z & e & ep & Sz & z0).
assert (NE : INR (Z.to_nat (up (T/q))) = IZR (up (T/q))) by (rewrite INR_IZR_INZ, Z2Nat.id by exact Hup; reflexivity). rewrite NE in Sz.
assert (T <= IZR (up (T/q))*q). { apply (Rmult_le_reg_r (/q)); [now apply Rinv_0_lt_compat|]. rewrite Rmult_assoc, Rinv_r, Rmult_1_r by lra. unfold Rdiv in A1. lra. }
rewrite Rmin_right in Sz by lra. exists z, e. auto.
Qed.
End Equation.
