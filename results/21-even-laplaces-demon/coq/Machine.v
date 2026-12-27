(* The statement, with every definition. Three bodies of mass 1 in space (their motions are defined in Fates.v), and an ideal machine. *)
From Coq Require Import Reals Arith List. From Coquelicot Require Import Coquelicot. Require Import Fates. Open Scope R_scope.
(* The functions that the machine can use: near each point, except perhaps a finite number of points, the function is the sum of a power series.
   The exponential, the logarithm, the sine, the square root, the absolute value... are of this kind. *)
Definition analytic_at (f:R->R) (y:R) := exists (c:nat->R) (r:R), 0<r /\ forall h, Rabs h<r -> is_series (fun n => c n*h^n) (f (y+h)).
Definition usual (f:R->R) := exists exceptions:list R, forall y, ~In y exceptions -> analytic_at f y.
(* The machine computes with real numbers, each one with all its digits. It has a register for each number 0, 1, 2, ...
   In each of its states, it does one thing and goes to another state. It may have infinitely many states.
   It also has a perfect simulator: it can ask for the exact position and the exact velocity of each body, at any time. *)
Inductive operation := Plus | Minus | Times | Divide.
Inductive instruction (S:Type) :=
 | Answer (yes:bool)                                    (* it stops, and its answer is yes or no *)
 | Constant (a:nat) (c:R) (next:S)                      (* puts the real number c in the register a *)
 | Compute (a:nat) (o:operation) (b c:nat) (next:S)     (* puts in the register a the result of an operation on the registers b and c *)
 | Apply (a:nat) (f:R->R) (ok:usual f) (b:nat) (next:S) (* puts in the register a the value of f at the number in the register b *)
 | Position (a i j b:nat) (next:S)                      (* puts in the register a the coordinate j of the position of the body i, at the time given by the register b *)
 | Velocity (a i j b:nat) (next:S)                      (* the same for the velocity *)
 | Compare (b c:nat) (smaller not_smaller:S).           (* is the number in the register b smaller than the one in the register c? *)
Arguments Answer {S} yes. Arguments Constant {S} a c next. Arguments Compute {S} a o b c next. Arguments Apply {S} a f ok b next. Arguments Position {S} a i j b next. Arguments Velocity {S} a i j b next. Arguments Compare {S} b c smaller not_smaller.
Record machine := Machine { state : Type ; first : state ; program : state -> instruction state }.
Definition write (g:nat->R) (a:nat) (v:R) : nat -> R := fun b => if Nat.eqb b a then v else g b.
Definition compute (o:operation) (u v:R) := match o with Plus => u+v | Minus => u-v | Times => u*v | Divide => u/v end.
(* one step of the machine M, which watches the motion m *)
Definition step (M:machine) (m:motion) (c:state M*(nat->R)) : state M*(nat->R) := let (s,g) := c in match program M s with
 | Answer _ => (s,g)
 | Constant a c next => (next,write g a c)
 | Compute a o b c next => (next,write g a (compute o (g b) (g c)))
 | Apply a f _ b next => (next,write g a (f (g b)))
 | Position a i j b next => (next,write g a (pos m i (g b) j))
 | Velocity a i j b next => (next,write g a (vel m i (g b) j))
 | Compare b c smaller not_smaller => (if Rlt_dec (g b) (g c) then smaller else not_smaller,g) end.
(* the state and the registers after n steps, when the machine is given the numbers x *)
Definition after (M:machine) (m:motion) (x:nat->R) (n:nat) := Nat.iter n (step M m) (first M,x).
Definition answers (M:machine) (m:motion) (x:nat->R) (yes:bool) := exists n, program M (fst (after M m x n)) = Answer yes.
(* The machine is given the start: the registers 0 to 17 hold the positions and the velocities of the three bodies at the time 0, the others hold 0. *)
Definition starts (x:nat->R) (m:motion) := newton m /\ no_collision m /\
 (forall i j, (i<3)%nat -> (j<3)%nat -> x (3*i+j)%nat = pos m i 0 j /\ x (9+3*i+j)%nat = vel m i 0 j) /\ forall k, (18<=k)%nat -> x k = 0.
(* A star leaves for ever: its distances to the two others tend to infinity. *)
Definition leaves (m:motion) := exists i, (i<3)%nat /\ forall D, exists T, forall t, T<=t -> forall j, (j<3)%nat -> j<>i -> D<=dist (pos m i t) (pos m j t).
(* The three stars stay together: their distances are bounded, for ever. *)
Definition stay (m:motion) := exists D, forall t, 0<=t -> forall i j, (i<3)%nat -> (j<3)%nat -> dist (pos m i t) (pos m j t)<=D.
(* The machine is asked whether a star will leave. It is never wrong if each of its answers is right; it may also give no answer. *)
Definition never_wrong (M:machine) := forall x m, starts x m -> (answers M m x true -> leaves m) /\ (answers M m x false -> ~leaves m).
(* Then there is a start from which the three stars stay together for ever, and the machine never answers. *)
Definition no_method_statement := forall M, never_wrong M -> exists x m, starts x m /\ stay m /\ forall yes, ~answers M m x yes.
(* A stronger form.
   The machine is only asked about starts which have the same three positions, the energy -1/16 and the angular momentum 1: only the velocities change.
   The question may be any property of the motion which holds when a star leaves and keeps some speed, and which does not hold when the three stars stay together.
   And there are uncountably many starts without answer: no list contains them all. *)
Definition asked (place x:nat->R) (m:motion) := starts x m /\ (forall k, (k<9)%nat -> x k = place k) /\ (forall t, energy m t = -1/16) /\ (forall t, momentum m 0 1 t = 1).
Definition no_method_strong := exists place : nat -> R, forall question : motion -> Prop,
 (forall m, has_fate m 1 Hyperbolic -> question m) -> (forall m, has_fate m 1 Bounded -> ~question m) ->
 forall M, (forall x m, asked place x m -> (answers M m x true -> question m) /\ (answers M m x false -> ~question m)) ->
 forall list : nat -> nat -> R, exists x m, asked place x m /\ stay m /\ (forall n, exists k, x k<>list n k) /\ forall yes, ~answers M m x yes.
