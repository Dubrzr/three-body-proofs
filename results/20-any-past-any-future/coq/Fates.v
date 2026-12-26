(* The statement, with every definition. Three bodies of mass 1 in space, with G = 1.
   A point is a function on the three axes 0, 1, 2; a motion gives, for each body 0, 1, 2 and each time, a position and a velocity. *)
From Coq Require Import Reals. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Definition point := nat -> R.
Definition dist (a b:point) := sqrt ((a 0%nat-b 0%nat)^2+(a 1%nat-b 1%nat)^2+(a 2%nat-b 2%nat)^2).
(* what the attraction of a body placed at b adds to the acceleration of a body placed at a, along the axis j *)
Definition pull (a b:point) (j:nat) := (b j-a j)/dist a b^3.
Record motion := Motion { pos : nat -> R -> point ; vel : nat -> R -> point }.
Definition no_collision (m:motion) := forall t, 0<dist (pos m 0 t) (pos m 1 t) /\ 0<dist (pos m 0 t) (pos m 2 t) /\ 0<dist (pos m 1 t) (pos m 2 t).
(* Newton's equations, at every time, past and future *)
Definition newton (m:motion) := forall t j, (j<3)%nat ->
 is_derive (fun t => pos m 0 t j) t (vel m 0 t j) /\ is_derive (fun t => vel m 0 t j) t (pull (pos m 0 t) (pos m 1 t) j+pull (pos m 0 t) (pos m 2 t) j) /\
 is_derive (fun t => pos m 1 t j) t (vel m 1 t j) /\ is_derive (fun t => vel m 1 t j) t (pull (pos m 1 t) (pos m 0 t) j+pull (pos m 1 t) (pos m 2 t) j) /\
 is_derive (fun t => pos m 2 t j) t (vel m 2 t j) /\ is_derive (fun t => vel m 2 t j) t (pull (pos m 2 t) (pos m 0 t) j+pull (pos m 2 t) (pos m 1 t) j).
(* angular momentum in the plane of the axes a, b *)
Definition momentum (m:motion) (a b:nat) t := (pos m 0 t a*vel m 0 t b-pos m 0 t b*vel m 0 t a)+(pos m 1 t a*vel m 1 t b-pos m 1 t b*vel m 1 t a)+(pos m 2 t a*vel m 2 t b-pos m 2 t b*vel m 2 t a).
Definition speed2 (m:motion) (i:nat) t := vel m i t 0%nat^2+vel m i t 1%nat^2+vel m i t 2%nat^2.
Definition energy (m:motion) t := (speed2 m 0 t+speed2 m 1 t+speed2 m 2 t)/2-/dist (pos m 0 t) (pos m 1 t)-/dist (pos m 0 t) (pos m 2 t)-/dist (pos m 1 t) (pos m 2 t).
(* Chazy's four final motions when the energy is negative. The future is s = 1, the past is s = -1. *)
Inductive fate := Bounded | Parabolic | Hyperbolic | Oscillating.
Definition has_fate (m:motion) (s:R) (f:fate) : Prop :=
 let d01 t := dist (pos m 0 (s*t)) (pos m 1 (s*t)) in let d02 t := dist (pos m 0 (s*t)) (pos m 2 (s*t)) in let d12 t := dist (pos m 1 (s*t)) (pos m 2 (s*t)) in
 let pair_bounded := exists M, forall t, 0<=t -> d01 t<=M in
 let third_escapes := forall M, exists T, forall t, T<=t -> M<=d02 t /\ M<=d12 t in
 match f with
 | Bounded => exists M, forall t, 0<=t -> d01 t<=M /\ d02 t<=M /\ d12 t<=M
 | Parabolic => pair_bounded /\ third_escapes /\ forall e, 0<e -> exists T, forall t, T<=t -> forall j, (j<3)%nat -> Rabs (vel m 2 (s*t) j)<=e
 | Hyperbolic => pair_bounded /\ third_escapes /\ exists V:point, V 2%nat<>0 /\ forall e, 0<e -> exists T, forall t, T<=t -> forall j, (j<3)%nat -> Rabs (vel m 2 (s*t) j-V j)<=e
 | Oscillating => (forall M T, exists t, T<=t /\ M<=d02 t /\ M<=d12 t) /\ exists M, forall T, exists t, T<=t /\ d01 t<=M /\ d02 t<=M /\ d12 t<=M end.
Definition every_fate_statement := forall before after : fate, exists m : motion, newton m /\ no_collision m /\ (forall t, momentum m 0 1 t = 1) /\ (forall t, energy m t = -1/16) /\ has_fate m (-1) before /\ has_fate m 1 after.
