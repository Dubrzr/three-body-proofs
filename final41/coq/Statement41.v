(* EQUAL MASSES, OR NOTHING (Chenciner's question, for every number of bodies).

   n masses attract one another by Newton's law, in a plane. They form a central configuration when the attraction felt by each of them points
   to the centre of mass and is proportional to the distance to it: put in rotation at the right speed, the whole figure turns as a rigid body.
   Suppose that all the bodies are on one circle, and that the centre of this circle is their centre of mass. Then the configuration is central
   if and only if the masses are equal and the bodies are at the vertices of a regular polygon.

   For Newton's law and n >= 3 this was first proved by Chih-Yao Wu, Rigidity of Newtonian Centered Co-Circular Central Configurations,
   26 October 2026, https://hexagonmath.org/2610.00526v1. The proof here is a different one.
   Everything is defined in this file, from the real numbers; the work is done in the other files. *)
From Coq Require Import Reals Arith Lia Lra.
Require Ecarts41 Tri41 Chenciner41 Reciproque41.
Open Scope R_scope.

(* sum u n = u 0 + u 1 + ... + u (n-1) *)
Fixpoint sum (u : nat -> R) (n : nat) : R := match n with O => 0 | S k => sum u k + u k end.
(* the bodies are numbered 0, ..., n-1; body k has the mass m k > 0 and is at the point (x k, y k) *)
Definition distance (x y : nat -> R) (i k : nat) := sqrt ((x k - x i) ^ 2 + (y k - y i) ^ 2).
(* the attraction felt by body i, along one axis (c is x or y): the sum of m k (c k - c i) / distance^3 over the other bodies k *)
Definition attraction (n : nat) (m x y c : nat -> R) (i : nat) :=
  sum (fun k => if Nat.eq_dec k i then 0 else m k * ((c k - c i) / distance x y i k ^ 3)) n.
Definition centre (n : nat) (m c : nat -> R) := sum (fun k => m k * c k) n / sum m n.

Definition positive_masses (n : nat) (m : nat -> R) := forall i, (i < n)%nat -> 0 < m i.
Definition distinct_points (n : nat) (x y : nat -> R) := forall i k, (i < n)%nat -> (k < n)%nat -> i <> k -> (x i, y i) <> (x k, y k).
(* all the bodies are on the circle of radius r whose centre is the centre of mass *)
Definition on_a_centred_circle (n : nat) (m x y : nat -> R) (r : R) :=
  0 <= r /\ forall i, (i < n)%nat -> (x i - centre n m x) ^ 2 + (y i - centre n m y) ^ 2 = r ^ 2.
Definition central_configuration (n : nat) (m x y : nat -> R) := exists la : R, forall i, (i < n)%nat ->
  attraction n m x y x i = - la * (x i - centre n m x) /\ attraction n m x y y i = - la * (y i - centre n m y).
Definition equal_masses (n : nat) (m : nat -> R) := forall i k, (i < n)%nat -> (k < n)%nat -> m i = m k.
(* read in a suitable order s, the bodies are at the angles a, a + 2 pi/n, a + 4 pi/n, ... of the circle *)
Definition regular_polygon (n : nat) (m x y : nat -> R) (r : R) := exists (a : R) (s : nat -> nat),
  (forall k, (k < n)%nat -> (s k < n)%nat) /\ (forall k q, (k < n)%nat -> (q < n)%nat -> s k = s q -> k = q) /\
  forall k, (k < n)%nat -> x (s k) = centre n m x + r * cos (a + 2 * PI * INR k / INR n) /\ y (s k) = centre n m y + r * sin (a + 2 * PI * INR k / INR n).

Definition only_the_regular_polygon := forall (n : nat) (m x y : nat -> R) (r : R),
  (2 <= n)%nat -> positive_masses n m -> distinct_points n x y -> on_a_centred_circle n m x y r ->
  (central_configuration n m x y <-> equal_masses n m /\ regular_polygon n m x y r).
(* such configurations exist, for every n, every radius and every mass *)
Definition regular_polygons_exist := forall (n : nat) (m0 r : R), (2 <= n)%nat -> 0 < m0 -> 0 < r ->
  exists x y : nat -> R, let m := fun _ : nat => m0 in distinct_points n x y /\ on_a_centred_circle n m x y r /\ central_configuration n m x y.

(* ---- proofs: from Chenciner41.v and Reciproque41.v ---- *)
Lemma sum_som u n : sum u n = Ecarts41.som u n. Proof. induction n as [|n IH]; [reflexivity|]. cbn [sum Ecarts41.som]. now rewrite IH. Qed.
Lemma onto (n : nat) (s : nat -> nat) : (forall k, (k < n)%nat -> (s k < n)%nat) -> (forall k q, (k < n)%nat -> (q < n)%nat -> s k = s q -> k = q) ->
  forall j, (j < n)%nat -> exists k, (k < n)%nat /\ s k = j.
Proof.
  intros s1 s2 j Hj. set (u := fun k => if Nat.eq_dec k j then 1 else 0). pose proof (Tri41.som_perm u s n s1 s2) as P.
  assert (Z : forall (f : nat -> R) p, (forall k, (k < p)%nat -> f k = 0) -> Ecarts41.som f p = 0). { induction p as [|p IH]; intro H; cbn [Ecarts41.som]; [reflexivity|]. rewrite IH, H by (auto with arith); lra. }
  assert (Q : forall p, (j < p)%nat -> Ecarts41.som u p = 1).
  { induction p as [|p IH]; intro H; [lia|]. cbn [Ecarts41.som]. destruct (Nat.eq_dec p j) as [e|e]. rewrite Z. unfold u. destruct (Nat.eq_dec p j); [lra|contradiction]. intros k Hk. unfold u. destruct (Nat.eq_dec k j); [lia|reflexivity]. rewrite IH by lia. unfold u. destruct (Nat.eq_dec p j); [contradiction|lra]. }
  rewrite (Q n Hj) in P. assert (D : (exists k, (k < n)%nat /\ s k = j) \/ forall k, (k < n)%nat -> s k <> j).
  { clear P s1 s2 Hj Q. induction n as [|p IH]. right. intros. lia. destruct IH as [[k [a b]]|H]. left. exists k. split; [lia|exact b]. destruct (Nat.eq_dec (s p) j) as [e|e]. left. exists p. split; [lia|exact e]. right. intros k Hk. destruct (Nat.eq_dec k p) as [->|N]; [exact e|]. apply H. lia. }
  destruct D as [D|D]; [exact D|]. exfalso. rewrite Z in P. lra. intros k Hk. unfold u. destruct (Nat.eq_dec (s k) j); [now apply D in e|reflexivity].
Qed.
Theorem centred_circle_rigidity : only_the_regular_polygon.
Proof.
  intros n m x y r n2 mp D [r0 C]. split.
  - intros [la E]. destruct (Chenciner41.chenciner n m x y r la n2 r0 mp D C E) as [M [a [s [s1 [s2 P]]]]]. split; [exact M|]. exists a, s. auto.
  - intros [M [a [s [s1 [s2 P]]]]]. set (m0 := m 0%nat). assert (m0p : 0 < m0) by (apply mp; lia). set (cx := centre n m x) in *. set (cy := centre n m y) in *.
    assert (rp : 0 < r). { destruct r0 as [h|h]; [exact h|]. exfalso. destruct (P 0%nat ltac:(lia)) as [a1 a2]. destruct (P 1%nat ltac:(lia)) as [b1 b2]. rewrite <- h, !Rmult_0_l in *. apply (D (s 0%nat) (s 1%nat)); [apply s1; lia|apply s1; lia|intro q; apply s2 in q; lia|congruence]. }
    destruct (Reciproque41.reciproque n m0 r a cx cy n2 m0p rp) as [_ [_ [_ [_ [la [_ L]]]]]]. exists la. intros j Hj. destruct (onto n s s1 s2 j Hj) as [i [Hi <-]]. destruct (L i Hi) as [Lx Ly]. fold cx cy. rewrite <- (proj1 (P i Hi)) in Lx. rewrite <- (proj2 (P i Hi)) in Ly.
    assert (T : forall c p : nat -> R, (forall k, (k < n)%nat -> c (s k) = p k) -> attraction n m x y c (s i) = Ecarts41.som (fun k => if Nat.eq_dec k i then 0 else m0 * ((p k - p i) / Chenciner41.distance (fun k => cx + r * cos (a + 2 * PI * INR k / INR n)) (fun k => cy + r * sin (a + 2 * PI * INR k / INR n)) i k ^ 3)) n).
    { intros c p H. unfold attraction. rewrite sum_som, <- (Tri41.som_perm (fun k => if Nat.eq_dec k (s i) then 0 else m k * ((c k - c (s i)) / distance x y (s i) k ^ 3)) s n s1 s2). apply Ecarts41.som_ext. intros k Hk.
      destruct (Nat.eq_dec (s k) (s i)) as [e|e]; destruct (Nat.eq_dec k i) as [f|f]; auto. exfalso. apply f, s2; auto. exfalso. apply e. now rewrite f.
      rewrite (M (s k) 0%nat (s1 k Hk) ltac:(lia)), !H by auto. unfold distance, Chenciner41.distance. destruct (P i Hi) as [-> ->]. destruct (P k Hk) as [-> ->]. reflexivity. }
    split. rewrite (T x _ (fun k Hk => proj1 (P k Hk))). exact Lx. rewrite (T y _ (fun k Hk => proj2 (P k Hk))). exact Ly.
Qed.
Theorem they_exist : regular_polygons_exist.
Proof.
  intros n m0 r n2 m0p rp. exists (fun k => 0 + r * cos (0 + 2 * PI * INR k / INR n)), (fun k => 0 + r * sin (0 + 2 * PI * INR k / INR n)). destruct (Reciproque41.reciproque n m0 r 0 0 0 n2 m0p rp) as [D [X [Y [C [la [_ L]]]]]]. cbv zeta in *.
  change (centre n (fun _ => m0) (fun k => 0 + r * cos (0 + 2 * PI * INR k / INR n)) = 0) in X. change (centre n (fun _ => m0) (fun k => 0 + r * sin (0 + 2 * PI * INR k / INR n)) = 0) in Y.
  unfold on_a_centred_circle, central_configuration. rewrite X, Y. split; [exact D|]. split; [split; [lra|exact C]|]. exists la. exact L.
Qed.
Print Assumptions centred_circle_rigidity.
Print Assumptions they_exist.
