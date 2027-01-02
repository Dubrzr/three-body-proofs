(* Finite sums ; n points of the plane ; sums over triples of distinct points. *)
From Coq Require Import Reals Lra Lia Arith Bool List.
Import ListNotations.
Open Scope R_scope.

Fixpoint sm (n : nat) (f : nat -> R) : R := match n with O => 0 | S m => sm m f + f m end.
Lemma sm_ext n f g : (forall i, (i < n)%nat -> f i = g i) -> sm n f = sm n g.
Proof. induction n; intros H; simpl; [reflexivity|]. rewrite IHn, H by (intros; try apply H; lia). reflexivity. Qed.
Lemma sm_add n f g : sm n (fun i => f i + g i) = sm n f + sm n g.
Proof. induction n; simpl; [ring|rewrite IHn; ring]. Qed.
Lemma sm_sub n f g : sm n (fun i => f i - g i) = sm n f - sm n g.
Proof. induction n; simpl; [ring|rewrite IHn; ring]. Qed.
Lemma sm_scl n k f : sm n (fun i => k * f i) = k * sm n f.
Proof. induction n; simpl; [ring|rewrite IHn; ring]. Qed.
Lemma sm_sclr n k f : sm n (fun i => f i * k) = sm n f * k.
Proof. induction n; simpl; [ring|rewrite IHn; ring]. Qed.
Lemma sm_0 n : sm n (fun _ => 0) = 0.
Proof. induction n; simpl; [ring|rewrite IHn; ring]. Qed.
Lemma sm_cst n k : sm n (fun _ => k) = INR n * k.
Proof. induction n; [simpl; ring|]. rewrite S_INR. simpl sm. rewrite IHn. ring. Qed.
Lemma sm_swap n m f : sm n (fun i => sm m (fun j => f i j)) = sm m (fun j => sm n (fun i => f i j)).
Proof. induction n; simpl; [now rewrite sm_0|]. rewrite IHn, <- sm_add. reflexivity. Qed.
Lemma sm_le n f g : (forall i, (i < n)%nat -> f i <= g i) -> sm n f <= sm n g.
Proof. induction n; intros H; simpl; [lra|]. assert (sm n f <= sm n g) by (apply IHn; intros; apply H; lia). assert (f n <= g n) by (apply H; lia). lra. Qed.
Lemma sm_ge0 n f : (forall i, (i < n)%nat -> 0 <= f i) -> 0 <= sm n f.
Proof. intros H. rewrite <- (sm_0 n). now apply sm_le. Qed.
Lemma sm_mul n f g : sm n f * sm n g = sm n (fun i => sm n (fun j => f i * g j)).
Proof. rewrite <- sm_sclr. apply sm_ext. intros. now rewrite sm_scl. Qed.
Lemma sm_one n a : (a < n)%nat -> sm n (fun i => if (i =? a)%nat then 1 else 0) = 1.
Proof.
induction n; intros H; [lia|]. simpl. destruct (Nat.eq_dec a n) as [->|N].
- rewrite Nat.eqb_refl. rewrite (sm_ext n _ (fun _ => 0)); [rewrite sm_0; ring|]. intros i Hi. destruct (Nat.eqb_spec i n); [lia|reflexivity].
- rewrite IHn by lia. destruct (Nat.eqb_spec n a); [lia|ring].
Qed.
Lemma sm_pick n f a : (a < n)%nat -> (forall i, (i < n)%nat -> 0 <= f i) -> f a <= sm n f.
Proof.
induction n; intros H K; [lia|]. simpl. assert (0 <= f n) by (apply K; lia). destruct (Nat.eq_dec a n) as [->|N].
- assert (0 <= sm n f) by (apply sm_ge0; intros; apply K; lia). lra.
- assert (f a <= sm n f) by (apply IHn; [lia|intros; apply K; lia]). lra.
Qed.
Lemma sm_lt n f g : (0 < n)%nat -> (forall i, (i < n)%nat -> f i < g i) -> sm n f < sm n g.
Proof. induction n; intros H K; [lia|]. simpl. assert (f n < g n) by (apply K; lia). destruct n; [simpl; lra|]. assert (sm (S n) f < sm (S n) g) by (apply IHn; [lia|intros; apply K; lia]). lra. Qed.

(* off the diagonal *)
Definition od (i j : nat) (x : R) : R := if (i =? j)%nat then 0 else x.
Definition s2 (n : nat) (f : nat -> nat -> R) : R := sm n (fun i => sm n (fun j => od i j (f i j))).
Definition s3 (n : nat) (f : nat -> nat -> nat -> R) : R := sm n (fun i => sm n (fun j => od i j (sm n (fun l => od i l (od j l (f i j l)))))).
Lemma od_ne i j x : i <> j -> od i j x = x. Proof. intros H. unfold od. now destruct (Nat.eqb_spec i j). Qed.
Lemma od_add i j x y : od i j (x+y) = od i j x + od i j y. Proof. unfold od. destruct (i =? j)%nat; ring. Qed.
Lemma od_scl i j k x : od i j (k*x) = k * od i j x. Proof. unfold od. destruct (i =? j)%nat; ring. Qed.
Lemma od_sym i j x : od i j x = od j i x. Proof. unfold od. now rewrite Nat.eqb_sym. Qed.
Lemma od_ext i j x y : (i <> j -> x = y) -> od i j x = od i j y. Proof. unfold od. destruct (Nat.eqb_spec i j); auto. Qed.
Lemma od_le i j x y : (i <> j -> x <= y) -> od i j x <= od i j y. Proof. unfold od. destruct (Nat.eqb_spec i j); [lra|auto]. Qed.

Lemma s2_ext n f g : (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> f i j = g i j) -> s2 n f = s2 n g.
Proof. intros H. apply sm_ext; intros i Hi. apply sm_ext; intros j Hj. apply od_ext. auto. Qed.
Lemma s2_add n f g : s2 n (fun i j => f i j + g i j) = s2 n f + s2 n g.
Proof. unfold s2. rewrite <- sm_add. apply sm_ext; intros i _. rewrite <- sm_add. apply sm_ext; intros j _. apply od_add. Qed.
Lemma s2_scl n k f : s2 n (fun i j => k * f i j) = k * s2 n f.
Proof. unfold s2. rewrite <- sm_scl. apply sm_ext; intros i _. rewrite <- sm_scl. apply sm_ext; intros j _. apply od_scl. Qed.
Lemma s2_le n f g : (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> f i j <= g i j) -> s2 n f <= s2 n g.
Proof. intros H. apply sm_le; intros i Hi. apply sm_le; intros j Hj. apply od_le. auto. Qed.
Lemma s2_sym n f : s2 n f = s2 n (fun i j => f j i).
Proof. unfold s2. rewrite sm_swap. apply sm_ext; intros i _. apply sm_ext; intros j _. apply od_sym. Qed.
Lemma s2_all n f : (forall i, (i < n)%nat -> f i i = 0) -> sm n (fun i => sm n (fun j => f i j)) = s2 n f.
Proof. intros H. apply sm_ext; intros i Hi. apply sm_ext; intros j Hj. unfold od. destruct (Nat.eqb_spec i j); [subst; now apply H|reflexivity]. Qed.
Lemma s2_diag n f : sm n (fun i => sm n (fun j => f i j)) = s2 n f + sm n (fun i => f i i).
Proof.
unfold s2. rewrite <- sm_add. apply sm_ext; intros i Hi.
assert (E : sm n (fun j => f i j) = sm n (fun j => od i j (f i j) + (if (j =? i)%nat then 1 else 0) * f i i)).
{ apply sm_ext; intros j Hj. unfold od. rewrite (Nat.eqb_sym j i). destruct (Nat.eqb_spec i j); [subst; ring|ring]. }
rewrite E, sm_add, sm_sclr, sm_one by assumption. ring.
Qed.
Lemma s2_cst n k : s2 n (fun _ _ => k) = INR n*(INR n-1)*k.
Proof. assert (E := s2_diag n (fun _ _ => k)). cbv beta in E. rewrite (sm_ext n (fun _ => sm n (fun _ => k)) (fun _ => INR n*k)) in E by (intros; apply sm_cst). rewrite !sm_cst in E. lra. Qed.

Lemma s3_ext n f g : (forall i j l, (i < n)%nat -> (j < n)%nat -> (l < n)%nat -> i <> j -> i <> l -> j <> l -> f i j l = g i j l) -> s3 n f = s3 n g.
Proof. intros H. apply sm_ext; intros i Hi. apply sm_ext; intros j Hj. apply od_ext; intros N. apply sm_ext; intros l Hl. apply od_ext; intros N1. apply od_ext; intros N2. auto. Qed.
Lemma s3_le n f g : (forall i j l, (i < n)%nat -> (j < n)%nat -> (l < n)%nat -> i <> j -> i <> l -> j <> l -> f i j l <= g i j l) -> s3 n f <= s3 n g.
Proof. intros H. apply sm_le; intros i Hi. apply sm_le; intros j Hj. apply od_le; intros N. apply sm_le; intros l Hl. apply od_le; intros N1. apply od_le; intros N2. auto. Qed.
Lemma s3_add n f g : s3 n (fun i j l => f i j l + g i j l) = s3 n f + s3 n g.
Proof. unfold s3. rewrite <- sm_add. apply sm_ext; intros i _. rewrite <- sm_add. apply sm_ext; intros j _. rewrite <- od_add. apply od_ext; intros _. rewrite <- sm_add. apply sm_ext; intros l _. now rewrite !od_add. Qed.
Lemma s3_scl n k f : s3 n (fun i j l => k * f i j l) = k * s3 n f.
Proof. unfold s3. rewrite <- sm_scl. apply sm_ext; intros i _. rewrite <- sm_scl. apply sm_ext; intros j _. rewrite <- od_scl. apply od_ext; intros _. rewrite <- sm_scl. apply sm_ext; intros l _. now rewrite !od_scl. Qed.
Lemma s3_12 n f : s3 n f = s3 n (fun i j l => f j i l).
Proof.
unfold s3. rewrite sm_swap. apply sm_ext; intros i _. apply sm_ext; intros j _. rewrite od_sym. apply od_ext; intros _. apply sm_ext; intros l _. unfold od. destruct (i =? l)%nat, (j =? l)%nat; reflexivity.
Qed.
Lemma od_sm i j n f : od i j (sm n f) = sm n (fun l => od i j (f l)).
Proof. unfold od. destruct (i =? j)%nat; [now rewrite sm_0|reflexivity]. Qed.
Lemma s3_23 n f : s3 n f = s3 n (fun i j l => f i l j).
Proof.
unfold s3. apply sm_ext; intros i _.
rewrite (sm_ext n (fun j => od i j (sm n (fun l => od i l (od j l (f i j l))))) (fun j => sm n (fun l => od i j (od i l (od j l (f i j l)))))) by (intros; apply od_sm).
rewrite (sm_ext n (fun j => od i j (sm n (fun l => od i l (od j l (f i l j))))) (fun j => sm n (fun l => od i j (od i l (od j l (f i l j)))))) by (intros; apply od_sm).
rewrite sm_swap. apply sm_ext; intros j _. apply sm_ext; intros l _. unfold od. rewrite (Nat.eqb_sym l j). destruct (i =? l)%nat, (i =? j)%nat, (j =? l)%nat; reflexivity.
Qed.
(* a function of two of the points *)
Lemma s3_two n f : s3 n (fun i j _ => f i j) = (INR n - 2) * s2 n f.
Proof.
unfold s3, s2. rewrite <- sm_scl. apply sm_ext; intros i Hi. rewrite <- sm_scl. apply sm_ext; intros j Hj. rewrite <- od_scl. apply od_ext; intros N.
rewrite (sm_ext n _ (fun l => (1 - (if (l =? i)%nat then 1 else 0) - (if (l =? j)%nat then 1 else 0)) * f i j)).
- rewrite sm_sclr, !sm_sub, sm_cst, !sm_one by assumption. ring.
- intros l Hl. unfold od. rewrite (Nat.eqb_sym l i), (Nat.eqb_sym l j). destruct (Nat.eqb_spec i l), (Nat.eqb_spec j l); subst; try ring; exfalso; now apply N.
Qed.
Lemma s3_cst n k : s3 n (fun _ _ _ => k) = INR n*(INR n-1)*(INR n-2)*k.
Proof. rewrite (s3_two n (fun _ _ => k)), s2_cst. ring. Qed.
(* product of two sums around the point i *)
Lemma s3_prod n f g : s3 n (fun i j l => f i j * g i l) = sm n (fun i => sm n (fun j => od i j (f i j)) * sm n (fun l => od i l (g i l))) - s2 n (fun i j => f i j * g i j).
Proof.
unfold s3, s2. rewrite <- sm_sub. apply sm_ext; intros i Hi.
rewrite sm_mul, <- sm_sub. apply sm_ext; intros j Hj. rewrite od_sm.
assert (E : sm n (fun l => od i j (f i j) * od i l (g i l)) = sm n (fun l => od i j (od i l (od j l (f i j * g i l))) + (if (l =? j)%nat then 1 else 0) * od i j (f i j * g i j))).
{ apply sm_ext; intros l Hl. unfold od. rewrite (Nat.eqb_sym l j). destruct (Nat.eqb_spec i j), (Nat.eqb_spec i l), (Nat.eqb_spec j l); subst; try ring; exfalso; auto. }
rewrite E, sm_add, sm_sclr, sm_one by assumption. ring.
Qed.
