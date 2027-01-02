(* Result XLVII : the words of the statements. The theorems are in Statement47.v. *)
From Coq Require Import Reals Arith.
From Coquelicot Require Import Coquelicot.
Open Scope R_scope.

(* the distance between two stars i and j, at the places (x i, y i) and (x j, y j) *)
Definition dist (x y : nat -> R) (i j : nat) : R := sqrt ((x j - x i)^2 + (y j - y i)^2).
(* the sum of the numbers f 0, ..., f (n-1), without f i *)
Fixpoint sum_but (i n : nat) (f : nat -> R) : R := match n with O => 0 | S m => sum_but i m f + (if (m =? i)%nat then 0 else f m) end.
(* Newton's law : the acceleration of the star i, pulled by the n-1 others. k is the constant of gravitation, m j the mass of the star j. *)
Definition pull_x (k : R) (m : nat -> R) (n : nat) (x y : nat -> R) (i : nat) : R := k * sum_but i n (fun j => m j*((x j - x i)/(dist x y i j)^3)).
Definition pull_y (k : R) (m : nat -> R) (n : nat) (x y : nat -> R) (i : nat) : R := k * sum_but i n (fun j => m j*((y j - y i)/(dist x y i j)^3)).
(* a motion of n stars ; x i t and y i t are the coordinates of the star i at the time t *)
Definition obeys_newton (k : R) (m : nat -> R) (n : nat) (x y : nat -> R -> R) : Prop := forall i t, (i < n)%nat ->
  is_derive_n (x i) 2 t (pull_x k m n (fun j => x j t) (fun j => y j t) i) /\
  is_derive_n (y i) 2 t (pull_y k m n (fun j => x j t) (fun j => y j t) i).
(* the small deviations (dx, dy) from a motion (x, y) : Newton's law, linearized along this motion *)
Definition small_deviation (k : R) (m : nat -> R) (n : nat) (x y dx dy : nat -> R -> R) : Prop := forall i t, (i < n)%nat -> exists ax ay : R,
  is_derive_n (dx i) 2 t ax /\ is_derive_n (dy i) 2 t ay /\
  is_derive (fun e => pull_x k m n (fun j => x j t + e*dx j t) (fun j => y j t + e*dy j t) i) 0 ax /\
  is_derive (fun e => pull_y k m n (fun j => x j t + e*dx j t) (fun j => y j t + e*dy j t) i) 0 ay.
(* a figure (X, Y) which turns as one block, with the angular velocity w *)
Definition block_x (X Y : nat -> R) (w : R) (i : nat) (t : R) : R := cos (w*t)*X i - sin (w*t)*Y i.
Definition block_y (X Y : nat -> R) (w : R) (i : nat) (t : R) : R := sin (w*t)*X i + cos (w*t)*Y i.
(* the figure (X, Y), which turns as one block, does not hold : one of its small deviations is not zero, and is an exponential exp(s t), with s > 0,
   times a function which only turns. In the axes which turn with the figure, the star i has moved by exp(s t) (cos(o t) a_i - sin(o t) b_i), where a_i and b_i are two vectors. *)
Definition breaks (k : R) (m : nat -> R) (n : nat) (X Y : nat -> R) (w : R) : Prop :=
  exists (s o : R) (a1 b1 a2 b2 : nat -> R), 0 < s /\
  (exists j, (j < n)%nat /\ (a1 j <> 0 \/ b1 j <> 0 \/ a2 j <> 0 \/ b2 j <> 0)) /\
  small_deviation k m n (block_x X Y w) (block_y X Y w)
    (fun i t => exp (s*t)*(cos (w*t)*(cos (o*t)*a1 i - sin (o*t)*b1 i) - sin (w*t)*(cos (o*t)*a2 i - sin (o*t)*b2 i)))
    (fun i t => exp (s*t)*(sin (w*t)*(cos (o*t)*a1 i - sin (o*t)*b1 i) + cos (w*t)*(cos (o*t)*a2 i - sin (o*t)*b2 i))).
