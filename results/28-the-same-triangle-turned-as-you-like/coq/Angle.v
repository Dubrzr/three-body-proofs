(* THE STATEMENT. Every definition (point, motion, newton, no_collision, energy, draws, triangle, turned, close) is in Triangles.v.
   Three stars in a plane, any three masses. A triangle is given by the velocities of the three stars. Take any triangle A and any angle phi. The three stars can arrive from infinity
   with the velocities A, and leave for ever with the same velocities, turned by the angle phi: as closely as you like, without any collision, and with exactly the energy h of the triangle A. *)
From Coq Require Import Reals. Require Import Triangles. Open Scope R_scope.
(* there is a motion without collision, of energy h, which comes from infinity with the velocities A and goes back to infinity with the velocities B *)
Definition flies (m0 m1 m2 h:R) (A B:nat->point) := exists q:motion, newton m0 m1 m2 q /\ no_collision q /\ (forall t, energy m0 m1 m2 q t = h) /\ draws q (-1) A /\ draws q 1 B.
Definition any_angle_statement := forall m0 m1 m2 h, 0<m0 -> 0<m1 -> 0<m2 -> 0<h -> forall A, triangle m0 m1 m2 h A -> forall phi eta, 0<eta ->
 exists A' B', triangle m0 m1 m2 h A' /\ triangle m0 m1 m2 h B' /\ close eta A' A /\ close eta B' (turned phi A) /\ flies m0 m1 m2 h A' B'.
