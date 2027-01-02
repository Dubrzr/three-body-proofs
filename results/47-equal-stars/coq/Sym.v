(* Any relative equilibrium of n equal masses can be turned, and its bodies numbered, so that the conditions of order of the search are true ;
   then it is in the first box. *)
From Coq Require Import PrimFloat Uint63 List Bool Arith ZArith Permutation.
From Interval Require Import Interval.Float_full_primfloat Interval.Interval Real.Xreal Float.Basic.
Require Import Lp Heur Low Prog Sums Sound.
Require Cell Plane.
Import ListNotations.
From Coq Require Import Reals Lra Lia.
Open Scope R_scope.

(* ---------- 1. lists ---------- *)
Lemma ls_perm (f : nat -> R) l l' : Permutation l l' -> ls f l = ls f l'.
Proof. induction 1; simpl; lra. Qed.
Lemma max_exists (g : nat -> R) l : l <> nil -> exists m, In m l /\ forall k, In k l -> g k <= g m.
Proof.
induction l as [|a l IH]; intros H; [contradiction|]. destruct l as [|b l]; [exists a; split; [now left|intros k [->|[]]; lra]|].
destruct (IH ltac:(discriminate)) as (m & I & M). destruct (Rle_dec (g a) (g m)) as [L|L].
- exists m. split; [now right|]. intros k [->|K]; [exact L|now apply M].
- exists a. split; [now left|]. intros k [->|K]; [lra|]. assert (Q := M k K). lra.
Qed.
Lemma sorted_exists (g : nat -> R) m : forall l, length l = m -> exists l', Permutation l l' /\ forall i, (S i < m)%nat -> g (nth (S i) l' 0%nat) <= g (nth i l' 0%nat).
Proof.
induction m as [|m IH]; intros l L; [exists l; split; [apply Permutation_refl|lia]|].
destruct (max_exists g l ltac:(intros E; rewrite E in L; discriminate)) as (a & I & M). destruct (in_split _ _ I) as (l1 & l2 & ->).
destruct (IH (l1 ++ l2)) as (l' & Q & S); [rewrite app_length in *; simpl in L; lia|]. exists (a :: l'). split; [apply Permutation_sym, Permutation_cons_app, Permutation_sym, Q|].
intros [|i] Hi; [|apply S; lia]. cbn [nth]. apply M. assert (J : In (nth 0 l' 0%nat) l') by (apply nth_In; rewrite <- (Permutation_length Q), app_length; rewrite app_length in L; simpl in L; lia).
apply (Permutation_in _ (Permutation_sym Q)) in J. apply in_app_iff in J. apply in_app_iff. simpl. tauto.
Qed.
Lemma map_nth_seq (l : list nat) : map (fun k => nth k l 0%nat) (seq 0 (length l)) = l.
Proof.
apply (nth_ext _ _ 0%nat 0%nat); [now rewrite map_length, seq_length|]. intros i Hi. rewrite map_length, seq_length in Hi.
rewrite (nth_indep _ 0%nat (nth 0 l 0%nat)) by (now rewrite map_length, seq_length). rewrite (map_nth (fun k => nth k l 0%nat)). now rewrite seq_nth.
Qed.

Section Turn.
Variable n : nat.
Variables X Y : nat -> R.
Variable l : list nat.
Hypothesis Pl : Permutation l (seq 0 n).
Variables c s e : R.
Hypothesis cs : c*c + s*s = 1.
Hypothesis ee : e*e = 1.
Let t (k : nat) := nth k l 0%nat.
Definition X' (k : nat) := c*X (nth k l 0%nat) + s*Y (nth k l 0%nat). Definition Y' (k : nat) := e*(c*Y (nth k l 0%nat) - s*X (nth k l 0%nat)).
Lemma len : length l = n. Proof. rewrite (Permutation_length Pl). apply seq_length. Qed.
Lemma t_lt k : (k < n)%nat -> (t k < n)%nat.
Proof. intros H. assert (I : In (t k) l) by (apply nth_In; now rewrite len). apply (Permutation_in _ Pl) in I. apply in_seq in I. lia. Qed.
Lemma t_inj i j : (i < n)%nat -> (j < n)%nat -> t i = t j -> i = j.
Proof. intros Hi Hj E. assert (N : NoDup l) by (apply (Permutation_NoDup (Permutation_sym Pl)), seq_NoDup). apply (proj1 (NoDup_nth l 0%nat) N); rewrite ?len; assumption. Qed.
Lemma sm_t f : sm n (fun k => f (t k)) = sm n f.
Proof. rewrite <- !ls_seq. rewrite <- (ls_map t f). unfold t. rewrite <- len at 1. rewrite map_nth_seq. rewrite (ls_perm f _ _ Pl). reflexivity. Qed.
Lemma od_t i j x : (i < n)%nat -> (j < n)%nat -> od i j x = od (t i) (t j) x.
Proof. intros Hi Hj. unfold od. destruct (Nat.eqb_spec i j) as [->|N]; [now rewrite Nat.eqb_refl|]. destruct (Nat.eqb_spec (t i) (t j)) as [E|E]; [|reflexivity]. exfalso. apply N. now apply t_inj. Qed.
Lemma sm_od i (f : nat -> R) : (i < n)%nat -> sm n (fun j => od i j (f (t j))) = sm n (fun j => od (t i) j (f j)).
Proof. intros Hi. rewrite <- (sm_t (fun j => od (t i) j (f j))). apply sm_ext; intros j Hj. now apply od_t. Qed.
Lemma r2_t i j : Plane.r2 X' Y' i j = Plane.r2 X Y (t i) (t j).
Proof.
unfold Plane.r2, X', Y', t. set (a := nth i l 0%nat). set (b := nth j l 0%nat).
transitivity ((c*(X b - X a) + s*(Y b - Y a))*(c*(X b - X a) + s*(Y b - Y a)) + (e*e)*((c*(Y b - Y a) - s*(X b - X a))*(c*(Y b - Y a) - s*(X b - X a)))); [ring|]. rewrite ee.
transitivity ((c*c + s*s)*((X b - X a)*(X b - X a) + (Y b - Y a)*(Y b - Y a))); [ring|rewrite cs; ring].
Qed.
Lemma w_t i j : Plane.w X' Y' i j = Plane.w X Y (t i) (t j). Proof. unfold Plane.w, Plane.r. now rewrite r2_t. Qed.
Hypothesis D : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 X Y i j.
Hypothesis CX : forall i, (i < n)%nat -> sm n (fun j => od i j ((X j - X i)*Plane.w X Y i j)) = - X i.
Hypothesis CY : forall i, (i < n)%nat -> sm n (fun j => od i j ((Y j - Y i)*Plane.w X Y i j)) = - Y i.
Lemma D' i j : (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 X' Y' i j.
Proof. intros Hi Hj N. rewrite r2_t. apply D; try now apply t_lt. intros E. apply N. now apply t_inj. Qed.
Lemma CX' i : (i < n)%nat -> sm n (fun j => od i j ((X' j - X' i)*Plane.w X' Y' i j)) = - X' i.
Proof.
intros Hi. set (F := fun k => (c*(X k - X (t i)) + s*(Y k - Y (t i)))*Plane.w X Y (t i) k). rewrite (sm_ext n _ (fun j => od i j (F (t j)))) by (intros j _; apply od_ext; intros _; rewrite w_t; unfold F, X', t; ring).
rewrite (sm_od i F Hi). unfold F. rewrite (sm_ext n _ (fun j => c*od (t i) j ((X j - X (t i))*Plane.w X Y (t i) j) + s*od (t i) j ((Y j - Y (t i))*Plane.w X Y (t i) j))) by (intros j _; rewrite <- !od_scl, <- od_add; apply od_ext; intros _; ring).
rewrite sm_add, !sm_scl, CX, CY by (now apply t_lt). unfold X', t. ring.
Qed.
Lemma CY' i : (i < n)%nat -> sm n (fun j => od i j ((Y' j - Y' i)*Plane.w X' Y' i j)) = - Y' i.
Proof.
intros Hi. set (F := fun k => (e*(c*(Y k - Y (t i)) - s*(X k - X (t i))))*Plane.w X Y (t i) k). rewrite (sm_ext n _ (fun j => od i j (F (t j)))) by (intros j _; apply od_ext; intros _; rewrite w_t; unfold F, Y', t; ring).
rewrite (sm_od i F Hi). unfold F. rewrite (sm_ext n _ (fun j => (e*c)*od (t i) j ((Y j - Y (t i))*Plane.w X Y (t i) j) + (- (e*s))*od (t i) j ((X j - X (t i))*Plane.w X Y (t i) j))) by (intros j _; rewrite <- !od_scl, <- od_add; apply od_ext; intros _; ring).
rewrite sm_add, !sm_scl, CX, CY by (now apply t_lt). unfold Y', t. ring.
Qed.
Lemma sw_t i : (i < n)%nat -> sm n (fun j => od i j (Plane.w X' Y' i j)) = sm n (fun j => od (t i) j (Plane.w X Y (t i) j)).
Proof. intros Hi. rewrite <- (sm_od i (fun j => Plane.w X Y (t i) j) Hi). apply sm_ext; intros j _. now rewrite w_t. Qed.
Lemma s2w_t : s2 n (Plane.w X' Y') = s2 n (Plane.w X Y).
Proof. unfold s2. rewrite <- (sm_t (fun i => sm n (fun j => od i j (Plane.w X Y i j)))). apply sm_ext; intros i Hi. now apply sw_t. Qed.
Lemma p1_t : Plane.p1 n X' Y' = Plane.p1 n X Y. Proof. unfold Plane.p1. now rewrite s2w_t. Qed.
Lemma p2_t : Plane.p2 n X' Y' = Plane.p2 n X Y.
Proof.
unfold Plane.p2. rewrite s2w_t. f_equal. unfold Plane.trS2. f_equal.
- f_equal. unfold s2. rewrite <- (sm_t (fun i => sm n (fun j => od i j (Plane.w X Y i j*Plane.w X Y i j)))). apply sm_ext; intros i Hi. rewrite <- (sm_od i (fun j => Plane.w X Y (t i) j*Plane.w X Y (t i) j) Hi). apply sm_ext; intros j _. now rewrite w_t.
- rewrite <- (sm_t (fun i => 1/2*(sm n (fun j => od i j (Plane.w X Y i j))*sm n (fun j => od i j (Plane.w X Y i j))) + 9/2*(sm n (fun j => od i j (Plane.w X Y i j*Plane.c2_ X Y i j))*sm n (fun j => od i j (Plane.w X Y i j*Plane.c2_ X Y i j)) + sm n (fun j => od i j (Plane.w X Y i j*Plane.s2_ X Y i j))*sm n (fun j => od i j (Plane.w X Y i j*Plane.s2_ X Y i j))))).
  apply sm_ext; intros i Hi. rewrite (sw_t i Hi). f_equal. f_equal. set (C := c*c - s*s). set (S := 2*(c*s)).
  set (A := sm n (fun j => od (t i) j (Plane.w X Y (t i) j*Plane.c2_ X Y (t i) j))). set (B := sm n (fun j => od (t i) j (Plane.w X Y (t i) j*Plane.s2_ X Y (t i) j))).
  assert (E1 : sm n (fun j => od i j (Plane.w X' Y' i j*Plane.c2_ X' Y' i j)) = C*A + S*B).
  { set (F := fun k => C*(Plane.w X Y (t i) k*Plane.c2_ X Y (t i) k) + S*(Plane.w X Y (t i) k*Plane.s2_ X Y (t i) k)). rewrite (sm_ext n _ (fun j => od i j (F (t j)))).
    - rewrite (sm_od i F Hi). unfold F, A, B. rewrite <- !sm_scl, <- sm_add. apply sm_ext; intros j _. now rewrite <- !od_scl, <- od_add.
    - intros j _. apply od_ext; intros _. rewrite w_t. unfold F. unfold Plane.c2_ at 1. rewrite r2_t. unfold Plane.c2_, Plane.s2_, X', Y', C, S, t. set (a := nth i l 0%nat). set (b := nth j l 0%nat). set (q := /Plane.r2 X Y a b).
      transitivity (Plane.w X Y a b*(((c*(X b - X a) + s*(Y b - Y a))*(c*(X b - X a) + s*(Y b - Y a)) - (e*e)*((c*(Y b - Y a) - s*(X b - X a))*(c*(Y b - Y a) - s*(X b - X a))))*q)); [ring|rewrite ee; ring]. }
  assert (E2 : sm n (fun j => od i j (Plane.w X' Y' i j*Plane.s2_ X' Y' i j)) = e*(C*B - S*A)).
  { set (F := fun k => (e*C)*(Plane.w X Y (t i) k*Plane.s2_ X Y (t i) k) + (- (e*S))*(Plane.w X Y (t i) k*Plane.c2_ X Y (t i) k)). rewrite (sm_ext n _ (fun j => od i j (F (t j)))).
    - rewrite (sm_od i F Hi). unfold F, A, B. rewrite Rmult_minus_distr_l, <- !Rmult_assoc, <- !sm_scl, <- sm_sub. apply sm_ext; intros j _. unfold od. destruct (_ =? _)%nat; ring.
    - intros j _. apply od_ext; intros _. rewrite w_t. unfold F. unfold Plane.s2_ at 1. rewrite r2_t. unfold Plane.c2_, Plane.s2_, X', Y', C, S, t. ring. }
  rewrite E1, E2. assert (CS : C*C + S*S = 1) by (unfold C, S; transitivity ((c*c + s*s)*(c*c + s*s)); [ring|rewrite cs; ring]).
  transitivity ((C*A + S*B)*(C*A + S*B) + (e*e)*((C*B - S*A)*(C*B - S*A))); [ring|]. rewrite ee. transitivity ((C*C + S*S)*(A*A + B*B)); [ring|rewrite CS; ring].
Qed.
End Turn.

(* ---------- 2. the size ---------- *)
Section Size.
Variable n : nat.
Variables X Y : nat -> R.
Hypothesis n2 : (2 <= n)%nat.
Hypothesis D : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 X Y i j.
Hypothesis CX : forall i, (i < n)%nat -> sm n (fun j => od i j ((X j - X i)*Plane.w X Y i j)) = - X i.
Hypothesis S1 : s2 n (Plane.w X Y) <= 2*INR n - 3.
Lemma size : X 0%nat <= INR n - 1.
Proof.
set (g := fun i => sm n (fun j => od i j (Plane.w X Y i j))).
assert (wp : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.w X Y i j) by (intros i j Hi Hj N; assert (P := Plane.r_pos n X Y D i j Hi Hj N); unfold Plane.w; repeat apply Rmult_lt_0_compat; now apply Rinv_0_lt_compat).
assert (wo : forall i j, (i < n)%nat -> (j < n)%nat -> 0 <= od i j (Plane.w X Y i j)) by (intros i j Hi Hj; unfold od; destruct (Nat.eqb_spec i j); [lra|left; now apply wp]).
assert (G : 2*g 0%nat <= 2*INR n - 3).
{ apply Rle_trans with (2 := S1). unfold s2. fold g. replace (2*g 0%nat) with (sm n (fun i => dl 0 (g 0%nat) i*1 + od 0 i (Plane.w X Y 0 i))) by (rewrite sm_add, (sm_dl n 0 (g 0%nat) (fun _ => 1)) by lia; unfold g; ring).
  apply sm_le. intros i Hi. unfold dl. destruct (Nat.eqb_spec i 0) as [->|N]; [rewrite od_diag; unfold g; lra|]. rewrite Rmult_0_l, Rplus_0_l, od_ne by lia. rewrite (Plane.w_sym X Y 0 i).
  assert (Q := sm_pick n (fun j => od i j (Plane.w X Y i j)) 0 ltac:(lia) ltac:(intros j Hj; now apply wo)). cbv beta in Q. rewrite od_ne in Q by exact N. exact Q. }
assert (E := CX 0%nat ltac:(lia)).
assert (B : - sm n (fun j => od 0 j ((X j - X 0%nat)*Plane.w X Y 0 j)) <= sm n (fun j => od 0 j ((2*Plane.w X Y 0 j + 1)/3))).
{ replace (- sm n _) with (sm n (fun j => (-1)*od 0 j ((X j - X 0%nat)*Plane.w X Y 0 j))) by (rewrite sm_scl; ring). apply sm_le. intros j Hj. rewrite <- od_scl. apply od_le. intros N.
  assert (P := Plane.r_pos n X Y D 0 j ltac:(lia) Hj N). assert (Q := Plane.r_sq X Y 0 j). set (p := /Plane.r X Y 0 j). assert (P0 : 0 < p) by (now apply Rinv_0_lt_compat). assert (Pr : p*Plane.r X Y 0 j = 1) by (apply Rinv_l; lra).
  assert (A : - Plane.r X Y 0 j <= X j - X 0%nat).
  { apply (Cell.abs_sq (X j - X 0%nat) (Plane.r X Y 0 j)); [lra|]. rewrite Q. unfold Plane.r2. assert (Z := Rle_0_sqr (Y j - Y 0%nat)). unfold Rsqr in Z. lra. }
  replace (Plane.w X Y 0 j) with (p*p*p) by reflexivity. assert (p3 : 0 < p*p*p) by (repeat apply Rmult_lt_0_compat; exact P0).
  apply Rle_trans with (p*p).
  - assert (PP : p*p = Plane.r X Y 0 j*(p*p*p)) by (transitivity (p*Plane.r X Y 0 j*(p*p)); [rewrite Pr; ring|ring]). assert (- Plane.r X Y 0 j*(p*p*p) <= (X j - X 0%nat)*(p*p*p)) by (apply Rmult_le_compat_r; lra). lra.
  - assert (0 <= (p - 1)*(p - 1)*(2*p + 1)) by (apply Rmult_le_pos; [exact (Rle_0_sqr (p - 1))|lra]). lra. }
assert (F : sm n (fun j => od 0 j ((2*Plane.w X Y 0 j + 1)/3)) = (2*g 0%nat + (INR n - 1))/3).
{ rewrite (sm_ext n _ (fun j => 2/3*od 0 j (Plane.w X Y 0 j) + (/3*1 + (- /3)*(if (j =? 0)%nat then 1 else 0)))) by (intros j _; unfold od; rewrite (Nat.eqb_sym 0 j); destruct (j =? 0)%nat; field).
  rewrite sm_add, sm_add, !sm_scl, sm_cst, sm_one by lia. unfold g. field. }
rewrite F in B. rewrite E in B. lra.
Qed.
End Size.

(* ---------- 3. from the search to all the relative equilibria ---------- *)
Lemma P_ok n : has (Pn n) ((2*INR n - 3)/2).
Proof. unfold Pn. apply has_mul; [|exact hh]. rewrite INR_IZR_INZ. replace (2*IZR (Z.of_nat n) - 3) with (IZR (2*Z.of_nat n - 3)) by (rewrite minus_IZR, mult_IZR; reflexivity). apply has_Z. Qed.
Lemma inn_ok n : (0 < n)%nat -> has (inn_ n) (/INR n).
Proof. intros H. unfold inn_. apply has_inv; [apply not_0_INR; lia|]. rewrite INR_IZR_INZ. apply has_Z. Qed.

(* what the search has to prove *)
Definition target (n : nat) : Prop := forall X Y, (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 X Y i j) ->
  (forall i, (i < n)%nat -> sm n (fun j => od i j ((X j - X i)*Plane.w X Y i j)) = - X i) -> (forall i, (i < n)%nat -> sm n (fun j => od i j ((Y j - Y i)*Plane.w X Y i j)) = - Y i) ->
  s2 n (Plane.w X Y) <= 2*INR n - 3 -> 0 <= X 0%nat -> (forall i, (1 <= i < n)%nat -> X i*X i + Y i*Y i <= X 0%nat*X 0%nat) -> (forall i, (1 <= i)%nat -> (S i < n)%nat -> Y (S i) <= Y i) ->
  0 <= Y 1%nat + Y (Nat.pred n) -> inb n X Y (big0 n) -> concl n X Y.
Theorem reduce n : (2 <= n)%nat -> target n -> forall X Y, (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 X Y i j) ->
  (forall i, (i < n)%nat -> sm n (fun j => od i j ((X j - X i)*Plane.w X Y i j)) = - X i) -> (forall i, (i < n)%nat -> sm n (fun j => od i j ((Y j - Y i)*Plane.w X Y i j)) = - Y i) ->
  Plane.p1 n X Y < 0 \/ Plane.p2 n X Y < 0 \/ 2*(Plane.p1 n X Y*Plane.p1 n X Y) < Plane.p2 n X Y.
Proof.
intros n2 HS X Y D CX CY. destruct (Rlt_dec (Plane.p1 n X Y) 0) as [L|L]; [now left|]. assert (S1 : s2 n (Plane.w X Y) <= 2*INR n - 3) by (unfold Plane.p1 in L; lra).
(* the farthest body *)
destruct (max_exists (fun i => X i*X i + Y i*Y i) (seq 0 n)) as (a & Ia & Ma); [destruct n; [lia|discriminate]|]. apply in_seq in Ia.
set (N2 := X a*X a + Y a*Y a) in *. assert (N0 : 0 < N2).
{ destruct (Rlt_dec 0 N2) as [H|H]; [exact H|exfalso]. assert (Z : forall i, (i < n)%nat -> X i = 0 /\ Y i = 0).
  { intros i Hi. assert (Q := Ma i ltac:(apply in_seq; lia)). cbv beta in Q. fold N2 in Q. assert (A1 := Rle_0_sqr (X i)). assert (A2 := Rle_0_sqr (Y i)). unfold Rsqr in *. split; apply Rsqr_0_uniq; unfold Rsqr; lra. }
  assert (Q := D 0%nat 1%nat ltac:(lia) ltac:(lia) ltac:(lia)). unfold Plane.r2 in Q. destruct (Z 0%nat ltac:(lia)) as [z1 z2]. destruct (Z 1%nat ltac:(lia)) as [z3 z4]. rewrite z1, z2, z3, z4 in Q. lra. }
set (rr := sqrt N2). assert (R0 : 0 < rr) by (now apply sqrt_lt_R0). assert (RR : rr*rr = N2) by (apply sqrt_sqrt; lra).
set (c := X a*/rr). set (s := Y a*/rr). assert (cs : c*c + s*s = 1) by (unfold c, s; transitivity (N2*/(rr*rr)); [unfold N2; field; lra|rewrite RR; field; lra]).
assert (Xa : c*X a + s*Y a = rr) by (unfold c, s; transitivity (N2*/rr); [unfold N2; field; lra|rewrite <- RR; field; lra]). assert (Ya : c*Y a - s*X a = 0) by (unfold c, s; field; lra).
set (g := fun i => c*Y i - s*X i).
(* the others, sorted *)
destruct (in_split a (seq 0 n) ltac:(apply in_seq; lia)) as (l1 & l2 & El). assert (Ln : length (l1 ++ l2) = Nat.pred n) by (assert (Q := f_equal (@length nat) El); rewrite seq_length, app_length in Q; simpl in Q; rewrite app_length; lia).
destruct (sorted_exists g (Nat.pred n) (l1 ++ l2) Ln) as (l' & Pl' & So). assert (Ll : length l' = Nat.pred n) by (now rewrite <- (Permutation_length Pl')).
assert (H : exists (l : list nat) (e : R), Permutation l (seq 0 n) /\ e*e = 1 /\ nth 0 l 0%nat = a /\ (forall i, (1 <= i)%nat -> (S i < n)%nat -> e*g (nth (S i) l 0%nat) <= e*g (nth i l 0%nat)) /\ 0 <= e*g (nth 1 l 0%nat) + e*g (nth (Nat.pred n) l 0%nat)).
{ assert (Pa : Permutation (a :: l') (seq 0 n)) by (rewrite El; apply Permutation_cons_app, Permutation_sym; exact Pl').
  destruct (Rle_dec 0 (g (nth 0 l' 0%nat) + g (nth (Nat.pred (Nat.pred n)) l' 0%nat))) as [Q|Q].
  - exists (a :: l'), 1. split; [exact Pa|]. split; [ring|]. split; [reflexivity|]. split.
    + intros [|i] H1 H2; [lia|]. cbn [nth]. rewrite !Rmult_1_l. apply So. lia.
    + rewrite !Rmult_1_l. cbn [nth]. replace (Nat.pred n) with (S (Nat.pred (Nat.pred n))) by lia. cbn [nth Nat.pred]. exact Q.
  - exists (a :: rev l'), (-1). split; [apply Permutation_trans with (2 := Pa); apply perm_skip, Permutation_sym, Permutation_rev|]. split; [ring|]. split; [reflexivity|].
    assert (Rn : forall k, (k < Nat.pred n)%nat -> nth k (rev l') 0%nat = nth (Nat.pred n - S k) l' 0%nat) by (intros k Hk; rewrite rev_nth by lia; now rewrite Ll).
    split.
    + intros [|i] H1 H2; [lia|]. cbn [nth]. rewrite !Rn by lia. assert (K := So (Nat.pred n - S (S i))%nat ltac:(lia)). replace (S (Nat.pred n - S (S i)))%nat with (Nat.pred n - S i)%nat in K by lia. lra.
    + cbn [nth]. replace (Nat.pred n) with (S (Nat.pred (Nat.pred n))) at 1 by lia. cbn [nth]. rewrite !Rn by lia. replace (Nat.pred n - 1)%nat with (Nat.pred (Nat.pred n)) by lia. replace (Nat.pred n - S (Nat.pred (Nat.pred n)))%nat with 0%nat by lia. lra. }
destruct H as (l & e & Pl & ee & l0 & So' & Up).
assert (D1 := D' n X Y l Pl c s e cs ee D). assert (CX1 := CX' n X Y l Pl c s e cs ee CX CY). assert (CY1 := CY' n X Y l Pl c s e cs ee CX CY).
set (X1 := X' X Y l c s) in *. set (Y1 := Y' X Y l c s e) in *.
assert (E1 : Plane.p1 n X1 Y1 = Plane.p1 n X Y) by (exact (p1_t n X Y l Pl c s e cs ee)). assert (E2 : Plane.p2 n X1 Y1 = Plane.p2 n X Y) by (exact (p2_t n X Y l Pl c s e cs ee)).
assert (S2 : s2 n (Plane.w X1 Y1) <= 2*INR n - 3) by (unfold X1, Y1; rewrite (s2w_t n X Y l Pl c s e cs ee); exact S1).
assert (X10 : X1 0%nat = rr) by (unfold X1, X'; rewrite l0; exact Xa). assert (Y10 : Y1 0%nat = 0) by (unfold Y1, Y'; rewrite l0, Ya; ring).
assert (far : forall i, (i < n)%nat -> X1 i*X1 i + Y1 i*Y1 i <= rr*rr).
{ intros i Hi. rewrite RR. set (k := nth i l 0%nat). assert (Hk : (k < n)%nat) by (exact (t_lt n l Pl i Hi)). assert (Q := Ma k ltac:(apply in_seq; lia)). cbv beta in Q. fold N2 in Q.
  replace (X1 i*X1 i + Y1 i*Y1 i) with (X k*X k + Y k*Y k); [exact Q|]. unfold X1, Y1, X', Y'. fold k. transitivity ((c*c + s*s)*(X k*X k + Y k*Y k)); [rewrite cs; ring|]. transitivity ((c*X k + s*Y k)*(c*X k + s*Y k) + 1*((c*Y k - s*X k)*(c*Y k - s*X k))); [ring|rewrite <- ee; ring]. }
assert (Sz := size n X1 Y1 n2 D1 CX1 S2). rewrite X10 in Sz.
rewrite <- E1, <- E2. apply (HS X1 Y1 D1 CX1 CY1 S2).
- rewrite X10. lra.
- intros i Hi. rewrite X10. apply far. lia.
- intros i H1 H2. exact (So' i H1 H2).
- exact Up.
- assert (HR : has (I.fromZ pr (Z.of_nat (Nat.pred n))) (INR n - 1)) by (replace (INR n - 1) with (IZR (Z.of_nat (Nat.pred n))); [apply has_Z|]; rewrite <- INR_IZR_INZ; destruct n; [lia|]; rewrite S_INR; simpl Nat.pred; ring).
  assert (HR' : has (I.fromZ pr (- Z.of_nat (Nat.pred n))) (- (INR n - 1))) by (replace (- (INR n - 1)) with (IZR (- Z.of_nat (Nat.pred n))); [apply has_Z|]; rewrite opp_IZR, <- INR_IZR_INZ; destruct n; [lia|]; rewrite S_INR; simpl Nat.pred; ring).
  assert (Hs : forall v, v*v <= rr*rr -> has (sym (Z.of_nat (Nat.pred n))) v).
  { intros v Hv. destruct (Cell.abs_sq v rr ltac:(lra) Hv) as [V1 V2]. apply (has_bet _ (- (INR n - 1)) (INR n - 1)); [now apply has_joinl|now apply has_joinr|lra]. }
  split; [unfold big0; cbn [length]; rewrite repeat_length; lia|]. intros i Hi. unfold big0, body. destruct i as [|i]; cbn [nth fst snd].
  + rewrite X10, Y10. split; [|exact h0]. apply (has_bet _ 0 (INR n - 1)); [apply has_joinl; exact h0|now apply has_joinr|lra].
  + assert (F := far (S i) Hi). assert (A1 := Rle_0_sqr (X1 (S i))). assert (A2 := Rle_0_sqr (Y1 (S i))). unfold Rsqr in *. rewrite (nth_indep _ (I.zero, I.zero) (sym (Z.of_nat (Nat.pred n)), sym (Z.of_nat (Nat.pred n)))) by (rewrite repeat_length; lia). rewrite nth_repeat. cbn [fst snd]. split; apply Hs; lra.
Qed.
Lemma search_target n fuel : (2 <= n)%nat -> search fuel (Pn n) (inn_ n) (big0 n) = true -> target n.
Proof. intros n2 H X Y D CX CY S1 X0 far dec upp Hb. exact (search_ok n X Y n2 D CX CY S1 X0 far dec upp (Pn n) (inn_ n) (P_ok n) (inn_ok n ltac:(lia)) fuel _ Hb H). Qed.
Print Assumptions reduce.
