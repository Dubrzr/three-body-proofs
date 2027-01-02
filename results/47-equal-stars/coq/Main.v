(* Result XLVII. Relative equilibria of n >= 8 equal masses : the two traces cannot both be non negative.

   Notation (files Sums.v and Plane.v) :  sm n f = f 0 + ... + f (n-1) ;  od i j x = 0 if i = j, x otherwise ;
   r2 X Y i j = (X j - X i)^2 + (Y j - Y i)^2 ;  r = its square root ;  w = 1/r^3 ;
   s2 n f = the sum of f i j over i <> j ;
   p1 = 2n - 3 - (sum of w),   p2 = 2n - 3 - 6 (sum of w) + tr S^2, with the formula (2) of the paper for tr S^2. *)
From Coq Require Import Reals Lra Lia Arith.
Require Import Sums Plane Ten Nine Close Eight.
Open Scope R_scope.

Lemma p1_is n X Y : p1 n X Y = 2*INR n - 3 - sm n (fun i => sm n (fun j => od i j (/r X Y i j*/r X Y i j*/r X Y i j))).
Proof. reflexivity. Qed.

Theorem carousel (n : nat) (X Y : nat -> R) : (8 <= n)%nat ->
  (* n distinct points, which satisfy equation (1) of the paper, with masses 1 and angular velocity 1 *)
  (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < r2 X Y i j) ->
  (forall i, (i < n)%nat -> sm n (fun j => od i j ((X j - X i)*(/r X Y i j*/r X Y i j*/r X Y i j))) = - X i) ->
  (forall i, (i < n)%nat -> sm n (fun j => od i j ((Y j - Y i)*(/r X Y i j*/r X Y i j*/r X Y i j))) = - Y i) ->
  p1 n X Y < 0 \/ p2 n X Y < 0.
Proof.
intros Hn D CX CY. destruct (Rlt_dec (p1 n X Y) 0) as [L|L]; [now left|right]. assert (P : 0 <= p1 n X Y) by lra.
destruct (Nat.eq_dec n 8) as [->|N8]; [now apply eight|]. destruct (Nat.eq_dec n 9) as [->|N9]; [now apply nine|].
exfalso. assert (Q := ten_p1 n X Y ltac:(lia) D CX CY). lra.
Qed.
Print Assumptions carousel.
Print Assumptions ten.
