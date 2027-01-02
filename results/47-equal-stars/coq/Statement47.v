(* RESULT XLVII. A carousel of n >= 3 stars of the same mass never holds ; the same is true for masses which are almost equal (theorem 1).
   For any masses, a carousel which holds has a star which is much heavier than the average (theorem 2).
   All the words (obeys_newton, block_x, block_y, breaks) are defined in Words.v ; sm n m is the sum of the masses m 0, ..., m (n-1). *)
From Coq Require Import Reals Arith.
Require Import Sums Words.
Require Newton Six Seven.
Open Scope R_scope.

(* THEOREM 1. Masses which are almost equal : a figure of n >= 3 stars which turns as one block never holds. *)
Theorem almost_equal_carousel (n : nat) : (3 <= n)%nat -> exists d : R, 0 < d /\
  forall (k u w : R) (m X Y : nat -> R), 0 < k -> 0 < u -> (forall i, (i < n)%nat -> Rabs (m i - u) <= d*u) -> w <> 0 ->
  (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> X i <> X j \/ Y i <> Y j) ->
  obeys_newton k m n (block_x X Y w) (block_y X Y w) ->
  breaks k m n X Y w.
Proof. exact (Newton.almost_equal_carousel n (fun _ => Six.six) (fun _ => Seven.seven)). Qed.

(* in particular, for equal masses *)
Theorem equal_carousel (n : nat) (k u w : R) (X Y : nat -> R) : (3 <= n)%nat -> 0 < k -> 0 < u -> w <> 0 ->
  (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> X i <> X j \/ Y i <> Y j) ->
  obeys_newton k (fun _ => u) n (block_x X Y w) (block_y X Y w) ->
  breaks k (fun _ => u) n X Y w.
Proof. exact (Newton.equal_carousel n (fun _ => Six.six) (fun _ => Seven.seven) k u w X Y). Qed.

(* THEOREM 2, for any masses : if no star is heavier than K times the average, with 6 K <= n^(1/3), the figure does not hold.
   In other words, if it holds, its heaviest star weighs more than n^(1/3)/6 times the average. *)
Theorem a_heavy_star_is_needed (n : nat) (k w K : R) (m X Y : nat -> R) : (2 <= n)%nat -> 0 < k -> (forall i, (i < n)%nat -> 0 < m i) -> w <> 0 ->
  (forall i, (i < n)%nat -> m i <= K*(sm n m/INR n)) -> (6*K)^3 <= INR n ->
  (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> X i <> X j \/ Y i <> Y j) ->
  obeys_newton k m n (block_x X Y w) (block_y X Y w) ->
  breaks k m n X Y w.
Proof. exact (Newton.a_heavy_star_is_needed n k w K m X Y). Qed.

Print Assumptions almost_equal_carousel.
Print Assumptions equal_carousel.
Print Assumptions a_heavy_star_is_needed.
