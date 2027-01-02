(* Result XLVII. The matrix S of the small motions of a relative equilibrium, for n positive masses m i = (h i)^2 : blocks Sxx, Sxy, Syy, as functions of two indices,
   after the change of variables which makes S symmetric (the deviation of the body i is multiplied by h i) ;
   its action on the translations, on the figure and on the figure turned by a right angle ; its trace and the trace of its square. *)
From Coq Require Import Reals Lra Lia Arith.
Require Import Sums Plane.
Open Scope R_scope.

(* the two traces of Lemma 1, for any masses, when the angular velocity is 1 *)
Definition P1 (m : nat -> R) (n : nat) (X Y : nat -> R) : R := 2*INR n - 3 - s2 n (fun i j => m j*w X Y i j).
Definition Tr2 (m : nat -> R) (n : nat) (X Y : nat -> R) : R := 5*s2 n (fun i j => m i*m j*(w X Y i j*w X Y i j)) + sm n (fun i => 1/2*(sm n (fun j => od i j (m j*w X Y i j))*sm n (fun j => od i j (m j*w X Y i j)))
  + 9/2*(sm n (fun j => od i j (m j*(w X Y i j*c2_ X Y i j)))*sm n (fun j => od i j (m j*(w X Y i j*c2_ X Y i j))) + sm n (fun j => od i j (m j*(w X Y i j*s2_ X Y i j)))*sm n (fun j => od i j (m j*(w X Y i j*s2_ X Y i j))))).
Definition P2 (m : nat -> R) (n : nat) (X Y : nat -> R) : R := 2*INR n - 3 - 6*s2 n (fun i j => m j*w X Y i j) + Tr2 m n X Y.
(* three signs of instability *)
Definition unst (m : nat -> R) (n : nat) (X Y : nat -> R) : Prop := P1 m n X Y < 0 \/ P2 m n X Y < 0 \/ P1 m n X Y*P1 m n X Y + P1 m n X Y*P1 m n X Y < P2 m n X Y.

Section B.
Variable n : nat.
Variables X Y h m : nat -> R.
Hypothesis hm : forall i, (i < n)%nat -> h i*h i = m i.
Hypothesis h0 : forall i, (i < n)%nat -> 0 < h i.
Hypothesis distinct : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < r2 X Y i j.
Hypothesis centralX : forall i, (i < n)%nat -> sm n (fun j => od i j (m j*((X j - X i)*w X Y i j))) = - X i.
Hypothesis centralY : forall i, (i < n)%nat -> sm n (fun j => od i j (m j*((Y j - Y i)*w X Y i j))) = - Y i.
Notation w := (w X Y). Notation r2 := (r2 X Y).
(* the three coefficients of B_ij = w (3 e e^T - 1), where e is the direction from i to j *)
Definition bxx (i j : nat) : R := w i j*(3*((X j - X i)*(X j - X i))*/r2 i j - 1).
Definition bxy (i j : nat) : R := w i j*(3*((X j - X i)*(Y j - Y i))*/r2 i j).
Definition byy (i j : nat) : R := w i j*(3*((Y j - Y i)*(Y j - Y i))*/r2 i j - 1).
(* S_ij = - h_i h_j B_ij, S_ii = sum of the m_j B_ij *)
Definition bl (b : nat -> nat -> R) (i j : nat) : R := if (i =? j)%nat then sm n (fun k => od i k (m k*b i k)) else - (h i*h j)*b i j.

Lemma bxx_sym i j : bxx i j = bxx j i. Proof. unfold bxx. rewrite (w_sym X Y i j), (r2_sym X Y i j). ring. Qed.
Lemma bxy_sym i j : bxy i j = bxy j i. Proof. unfold bxy. rewrite (w_sym X Y i j), (r2_sym X Y i j). ring. Qed.
Lemma byy_sym i j : byy i j = byy j i. Proof. unfold byy. rewrite (w_sym X Y i j), (r2_sym X Y i j). ring. Qed.
Lemma bl_sym b : (forall i j, b i j = b j i) -> forall i j, bl b i j = bl b j i.
Proof. intros H i j. unfold bl. rewrite (Nat.eqb_sym j i). destruct (Nat.eqb_spec i j) as [->|N]; [reflexivity|rewrite H; ring]. Qed.

Lemma sm_split j A B : (j < n)%nat -> sm n (fun i => if (i =? j)%nat then A i else B i) = A j + sm n (fun i => od i j (B i)).
Proof.
intros Hj. rewrite (sm_ext n _ (fun i => (if (i =? j)%nat then 1 else 0)*A j + od i j (B i))).
- rewrite sm_add, sm_sclr, sm_one by exact Hj. ring.
- intros i _. unfold od. destruct (Nat.eqb_spec i j) as [->|N]; ring.
Qed.

(* a column of S against any function g of the index *)
Lemma col b g j : (forall i j, b i j = b j i) -> (j < n)%nat -> sm n (fun i => h i*g i*bl b i j) = - (h j*sm n (fun i => od j i (m i*(b j i*(g i - g j))))).
Proof.
intros Hs Hj. rewrite (sm_ext n _ (fun i => if (i =? j)%nat then h i*g i*sm n (fun k => od i k (m k*b i k)) else - (h j*(m i*(g i*b i j))))).
2:{ intros i Hi. unfold bl. destruct (Nat.eqb_spec i j) as [->|N]; [reflexivity|]. rewrite <- (hm i Hi). ring. }
rewrite sm_split by exact Hj. rewrite <- sm_scl, <- sm_add.
transitivity (sm n (fun i => - h j*od j i (m i*(b j i*(g i - g j))))); [|rewrite sm_scl; ring].
apply sm_ext. intros i _. rewrite (od_sym i j), <- od_scl, <- od_add, <- od_scl. apply od_ext. intros _. rewrite (Hs i j). ring.
Qed.

Lemma col0 b j : (forall i j, b i j = b j i) -> (j < n)%nat -> sm n (fun i => h i*1*bl b i j) = 0.
Proof.
intros Hs Hj. rewrite (col b (fun _ => 1) j Hs Hj).
rewrite (sm_ext n _ (fun _ => 0)); [rewrite sm_0; ring|]. intros i _. unfold od. destruct (j =? i)%nat; ring.
Qed.

Lemma r2n i j : (i < n)%nat -> (j < n)%nat -> i <> j -> r2 i j <> 0. Proof. intros H1 H2 N. assert (Q := distinct i j H1 H2 N). lra. Qed.

Lemma uni j i : (j < n)%nat -> (i < n)%nat -> j <> i -> (X i - X j)*(X i - X j)*/r2 j i + (Y i - Y j)*(Y i - Y j)*/r2 j i = 1.
Proof. intros Hj Hi N. rewrite <- Rmult_plus_distr_r. apply Rinv_r. now apply r2n. Qed.

(* two columns together *)
Lemma col2 b b' g g' H j : (forall i j, b i j = b j i) -> (forall i j, b' i j = b' j i) -> (j < n)%nat ->
  (forall i, (i < n)%nat -> j <> i -> b j i*(g i - g j) + b' j i*(g' i - g' j) = H i) ->
  sm n (fun i => h i*g i*bl b i j) + sm n (fun i => h i*g' i*bl b' i j) = - (h j*sm n (fun i => od j i (m i*H i))).
Proof.
intros Hs Hs' Hj K. rewrite (col b g j Hs Hj), (col b' g' j Hs' Hj). rewrite <- Ropp_plus_distr, <- Rmult_plus_distr_l. f_equal. f_equal.
rewrite <- sm_add. apply sm_ext. intros i Hi. rewrite <- od_add. apply od_ext. intros N. rewrite <- (K i Hi N). ring.
Qed.

Lemma Sx1 j : (j < n)%nat -> sm n (fun i => h i*X i*bl bxx i j) + sm n (fun i => h i*Y i*bl bxy i j) = 2*(h j*X j).
Proof.
intros Hj. rewrite (col2 bxx bxy X Y (fun i => 2*((X i - X j)*w j i)) j bxx_sym bxy_sym Hj).
- rewrite (sm_ext n _ (fun i => 2*od j i (m i*((X i - X j)*w j i)))) by (intros; rewrite <- od_scl; apply od_ext; intros; ring). rewrite sm_scl, (centralX j Hj). ring.
- intros i Hi N. assert (U := uni j i Hj Hi N). unfold bxx, bxy.
  replace (w j i*(3*((X i - X j)*(X i - X j))*/r2 j i - 1)*(X i - X j) + w j i*(3*((X i - X j)*(Y i - Y j))*/r2 j i)*(Y i - Y j)) with (w j i*(X i - X j)*(3*((X i - X j)*(X i - X j)*/r2 j i + (Y i - Y j)*(Y i - Y j)*/r2 j i) - 1)) by ring. rewrite U. ring.
Qed.
Lemma Sx2 j : (j < n)%nat -> sm n (fun i => h i*X i*bl bxy i j) + sm n (fun i => h i*Y i*bl byy i j) = 2*(h j*Y j).
Proof.
intros Hj. rewrite (col2 bxy byy X Y (fun i => 2*((Y i - Y j)*w j i)) j bxy_sym byy_sym Hj).
- rewrite (sm_ext n _ (fun i => 2*od j i (m i*((Y i - Y j)*w j i)))) by (intros; rewrite <- od_scl; apply od_ext; intros; ring). rewrite sm_scl, (centralY j Hj). ring.
- intros i Hi N. assert (U := uni j i Hj Hi N). unfold byy, bxy.
  replace (w j i*(3*((X i - X j)*(Y i - Y j))*/r2 j i)*(X i - X j) + w j i*(3*((Y i - Y j)*(Y i - Y j))*/r2 j i - 1)*(Y i - Y j)) with (w j i*(Y i - Y j)*(3*((X i - X j)*(X i - X j)*/r2 j i + (Y i - Y j)*(Y i - Y j)*/r2 j i) - 1)) by ring. rewrite U. ring.
Qed.
Lemma SJ1 j : (j < n)%nat -> sm n (fun i => h i*(- Y i)*bl bxx i j) + sm n (fun i => h i*X i*bl bxy i j) = h j*Y j.
Proof.
intros Hj. rewrite (col2 bxx bxy (fun i => - Y i) X (fun i => (Y i - Y j)*w j i) j bxx_sym bxy_sym Hj).
- rewrite (centralY j Hj). ring.
- intros i Hi N. unfold bxx, bxy. ring.
Qed.
Lemma SJ2 j : (j < n)%nat -> sm n (fun i => h i*(- Y i)*bl bxy i j) + sm n (fun i => h i*X i*bl byy i j) = h j*(- X j).
Proof.
intros Hj. rewrite (col2 bxy byy (fun i => - Y i) X (fun i => -1*((X i - X j)*w j i)) j bxy_sym byy_sym Hj).
- rewrite (sm_ext n _ (fun i => -1*od j i (m i*((X i - X j)*w j i)))) by (intros; rewrite <- od_scl; apply od_ext; intros; ring). rewrite sm_scl, (centralX j Hj). ring.
- intros i Hi N. unfold byy, bxy. ring.
Qed.

(* the traces *)
Lemma tr1 : sm n (fun i => bl bxx i i) + sm n (fun i => bl byy i i) = s2 n (fun i j => m j*w i j).
Proof.
rewrite <- sm_add. unfold s2. apply sm_ext. intros i Hi. unfold bl. rewrite Nat.eqb_refl, <- sm_add. apply sm_ext. intros j Hj. rewrite <- od_add. apply od_ext. intros N.
assert (U := uni i j Hi Hj N). unfold bxx, byy.
replace (m j*(w i j*(3*((X j - X i)*(X j - X i))*/r2 i j - 1)) + m j*(w i j*(3*((Y j - Y i)*(Y j - Y i))*/r2 i j - 1))) with (m j*w i j*(3*((X j - X i)*(X j - X i)*/r2 i j + (Y j - Y i)*(Y j - Y i)*/r2 i j) - 2)) by ring. rewrite U. ring.
Qed.

Lemma sq_bl b : (forall i j, b i j = b j i) -> sm n (fun i => sm n (fun j => bl b i j*bl b j i)) =
  sm n (fun i => sm n (fun k => od i k (m k*b i k))*sm n (fun k => od i k (m k*b i k))) + s2 n (fun i j => m i*m j*(b i j*b i j)).
Proof.
intros Hs. unfold s2. rewrite <- sm_add. apply sm_ext. intros i Hi.
rewrite (sm_ext n _ (fun j => if (j =? i)%nat then sm n (fun k => od i k (m k*b i k))*sm n (fun k => od i k (m k*b i k)) else m i*m j*(b i j*b i j))).
- rewrite (sm_split i (fun _ => sm n (fun k => od i k (m k*b i k))*sm n (fun k => od i k (m k*b i k))) (fun j => m i*m j*(b i j*b i j)) Hi). f_equal. apply sm_ext. intros j _. apply od_sym.
- intros j Hj. unfold bl. rewrite (Nat.eqb_sym i j). destruct (Nat.eqb_spec j i) as [->|N]; [ring|]. rewrite (Hs j i), <- (hm i Hi), <- (hm j Hj). ring.
Qed.

Lemma half i j : (i < n)%nat -> (j < n)%nat -> i <> j ->
  bxx i j = 1/2*w i j + 3/2*(w i j*c2_ X Y i j) /\ byy i j = 1/2*w i j + -(3/2)*(w i j*c2_ X Y i j) /\ bxy i j = 3/2*(w i j*s2_ X Y i j) /\ c2_ X Y i j*c2_ X Y i j + s2_ X Y i j*s2_ X Y i j = 1.
Proof.
intros Hi Hj N. assert (U := uni i j Hi Hj N). unfold bxx, byy, bxy, c2_, s2_.
set (p := (X j - X i)*(X j - X i)*/r2 i j) in *. set (q := (Y j - Y i)*(Y j - Y i)*/r2 i j) in *.
assert (Ep : 3*((X j - X i)*(X j - X i))*/r2 i j = 3*p) by (unfold p; ring). assert (Eq : 3*((Y j - Y i)*(Y j - Y i))*/r2 i j = 3*q) by (unfold q; ring).
assert (Ec : ((X j - X i)*(X j - X i) - (Y j - Y i)*(Y j - Y i))*/r2 i j = p - q) by (unfold p, q; ring).
repeat split.
- rewrite Ep, Ec. replace q with (1 - p) by lra. field.
- rewrite Eq, Ec. replace p with (1 - q) by lra. field.
- generalize (/r2 i j). intros z. field.
- rewrite Ec. replace (2*(X j - X i)*(Y j - Y i)*/r2 i j*(2*(X j - X i)*(Y j - Y i)*/r2 i j)) with (4*p*q) by (unfold p, q; ring). replace q with (1 - p) by lra. ring.
Qed.

Lemma od_lin i a b f g H : (forall k, (k < n)%nat -> i <> k -> H k = a*f k + b*g k) ->
  sm n (fun k => od i k (H k)) = a*sm n (fun k => od i k (f k)) + b*sm n (fun k => od i k (g k)).
Proof. intros K. rewrite <- !sm_scl, <- sm_add. apply sm_ext. intros k Hk. rewrite <- !od_scl, <- od_add. apply od_ext. intros N. now apply K. Qed.

Lemma tr2 : sm n (fun i => sm n (fun j => bl bxx i j*bl bxx j i)) + 2*sm n (fun i => sm n (fun j => bl bxy i j*bl bxy j i)) + sm n (fun i => sm n (fun j => bl byy i j*bl byy j i)) = Tr2 m n X Y.
Proof.
rewrite (sq_bl bxx bxx_sym), (sq_bl bxy bxy_sym), (sq_bl byy byy_sym). unfold Tr2.
assert (E1 : s2 n (fun i j => m i*m j*(bxx i j*bxx i j)) + 2*s2 n (fun i j => m i*m j*(bxy i j*bxy i j)) + s2 n (fun i j => m i*m j*(byy i j*byy i j)) = 5*s2 n (fun i j => m i*m j*(w i j*w i j))).
{ rewrite <- !s2_scl, <- !s2_add. apply s2_ext. intros i j Hi Hj N. destruct (half i j Hi Hj N) as [-> [-> [-> E]]].
  transitivity (m i*m j*(w i j*w i j*(1/2 + 9/2*(c2_ X Y i j*c2_ X Y i j + s2_ X Y i j*s2_ X Y i j)))); [field|rewrite E; field]. }
rewrite <- E1. clear E1.
assert (E2 : sm n (fun i => sm n (fun k => od i k (m k*bxx i k))*sm n (fun k => od i k (m k*bxx i k))) + 2*sm n (fun i => sm n (fun k => od i k (m k*bxy i k))*sm n (fun k => od i k (m k*bxy i k))) + sm n (fun i => sm n (fun k => od i k (m k*byy i k))*sm n (fun k => od i k (m k*byy i k)))
  = sm n (fun i => 1/2*(sm n (fun j => od i j (m j*w i j))*sm n (fun j => od i j (m j*w i j)))
  + 9/2*(sm n (fun j => od i j (m j*(w i j*c2_ X Y i j)))*sm n (fun j => od i j (m j*(w i j*c2_ X Y i j))) + sm n (fun j => od i j (m j*(w i j*s2_ X Y i j)))*sm n (fun j => od i j (m j*(w i j*s2_ X Y i j)))))).
{ rewrite <- sm_scl, <- !sm_add. apply sm_ext. intros i Hi.
  rewrite (od_lin i (1/2) (3/2) (fun k => m k*w i k) (fun k => m k*(w i k*c2_ X Y i k)) (fun k => m k*bxx i k)) by (intros k Hk N; destruct (half i k Hi Hk N) as [-> _]; field).
  rewrite (od_lin i (1/2) (-(3/2)) (fun k => m k*w i k) (fun k => m k*(w i k*c2_ X Y i k)) (fun k => m k*byy i k)) by (intros k Hk N; destruct (half i k Hi Hk N) as [_ [-> _]]; field).
  rewrite (od_lin i (3/2) 0 (fun k => m k*(w i k*s2_ X Y i k)) (fun k => 0) (fun k => m k*bxy i k)) by (intros k Hk N; destruct (half i k Hi Hk N) as [_ [_ [-> _]]]; field).
  field. }
rewrite <- E2. ring.
Qed.

(* the centre of mass is at 0 *)
Lemma sum_m Z : (forall i, (i < n)%nat -> sm n (fun j => od i j (m j*((Z j - Z i)*w i j))) = - Z i) -> sm n (fun i => h i*1*(h i*Z i)) = 0.
Proof.
intros H. rewrite (sm_ext n _ (fun i => m i*Z i)) by (intros i Hi; rewrite <- (hm i Hi); ring).
assert (A : s2 n (fun i j => m i*(m j*((Z j - Z i)*w i j))) = - sm n (fun i => m i*Z i)).
{ unfold s2. rewrite (sm_ext n _ (fun i => (-1)*(m i*Z i))); [rewrite sm_scl; ring|]. intros i Hi. rewrite (sm_ext n _ (fun j => m i*od i j (m j*((Z j - Z i)*w i j)))) by (intros; apply od_scl). rewrite sm_scl, H by exact Hi. ring. }
assert (B : s2 n (fun i j => m i*(m j*((Z j - Z i)*w i j))) = (-1)*s2 n (fun i j => m i*(m j*((Z j - Z i)*w i j)))).
{ rewrite s2_sym at 1. rewrite <- s2_scl. apply s2_ext; intros i j _ _ _. rewrite (w_sym X Y j i). ring. }
lra.
Qed.
Lemma sumX : sm n (fun i => h i*1*(h i*X i)) = 0. Proof. exact (sum_m X centralX). Qed.
Lemma sumY : sm n (fun i => h i*1*(h i*Y i)) = 0. Proof. exact (sum_m Y centralY). Qed.

Lemma total : (2 <= n)%nat -> 0 < sm n (fun i => h i*1*(h i*1)).
Proof. intros Hn. rewrite <- (sm_0 n). apply sm_lt; [lia|]. intros i Hi. rewrite !Rmult_1_r. now apply Rmult_lt_0_compat; apply h0. Qed.

Lemma inertia : (2 <= n)%nat -> 0 < sm n (fun i => h i*X i*(h i*X i) + h i*Y i*(h i*Y i)).
Proof.
intros Hn. assert (D := distinct 0 1 ltac:(lia) ltac:(lia) ltac:(lia)).
assert (P : forall i, (i < n)%nat -> 0 <= h i*X i*(h i*X i) + h i*Y i*(h i*Y i)) by (intros i _; assert (A := Rle_0_sqr (h i*X i)); assert (B := Rle_0_sqr (h i*Y i)); unfold Rsqr in *; lra).
assert (Z : 0 < X 0%nat*X 0%nat + Y 0%nat*Y 0%nat \/ 0 < X 1%nat*X 1%nat + Y 1%nat*Y 1%nat).
{ unfold Plane.r2 in D. assert (A1 := Rle_0_sqr (X 1%nat + X 0%nat)). assert (A2 := Rle_0_sqr (Y 1%nat + Y 0%nat)). unfold Rsqr in *.
  destruct (Rlt_dec 0 (X 0%nat*X 0%nat + Y 0%nat*Y 0%nat)) as [L|L]; [now left|right]. nra. }
assert (K : exists i, (i < n)%nat /\ 0 < X i*X i + Y i*Y i) by (destruct Z as [Z|Z]; [exists 0%nat|exists 1%nat]; split; try exact Z; lia).
destruct K as (i & Hi & K). apply Rlt_le_trans with (h i*X i*(h i*X i) + h i*Y i*(h i*Y i)).
- replace (h i*X i*(h i*X i) + h i*Y i*(h i*Y i)) with (h i*h i*(X i*X i + Y i*Y i)) by ring. assert (Q := h0 i Hi). apply Rmult_lt_0_compat; [now apply Rmult_lt_0_compat|exact K].
- exact (sm_pick n (fun i => h i*X i*(h i*X i) + h i*Y i*(h i*Y i)) i Hi P).
Qed.
End B.
