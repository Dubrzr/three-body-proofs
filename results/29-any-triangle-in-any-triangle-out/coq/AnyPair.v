(* THE STATEMENT. Every definition (point, motion, newton, no_collision, energy, draws, triangle, close) is in Triangles.v, and "flies" is in Angle.v.
   Three stars of the same mass, in a plane. A triangle is given by the velocities of the three stars. Take any two triangles A and B which have the same energy. *)
From Coq Require Import Reals. Require Import Triangles Angle. Open Scope R_scope.
(* twice the area of the triangle, with a sign: positive if one meets the corners 0, 1, 2 counterclockwise, negative if one meets them clockwise, zero if the triangle is flat *)
Definition area2 (v:nat->point) := (v 1%nat 0%nat-v 0%nat 0%nat)*(v 2%nat 1%nat-v 0%nat 1%nat)-(v 1%nat 1%nat-v 0%nat 1%nat)*(v 2%nat 0%nat-v 0%nat 0%nat).
(* A and B go round in the same sense (a flat triangle goes with every triangle) *)
Definition same_sense (A B:nat->point) := 0<=area2 A*area2 B.
(* 1. If A and B go round in the same sense, then the three stars can arrive from infinity with the velocities A, and leave for ever with the velocities B:
   as closely as you like, without any collision, and with exactly the energy of A and B. *)
Definition any_pair_statement := forall M h, 0<M -> 0<h -> forall A B, triangle M M M h A -> triangle M M M h B -> same_sense A B -> forall eta, 0<eta ->
 exists A' B', triangle M M M h A' /\ triangle M M M h B' /\ close eta A' A /\ close eta B' B /\ flies M M M h A' B'.
(* 2. If nobody can tell the three stars apart, then the sense does not matter: from any triangle to any triangle. The renaming s says which star goes to which corner of B. It is the identity or it exchanges
   the stars 1 and 2, and it does not depend on eta. *)
Definition swap12 (i:nat) := match i with 1%nat => 2%nat | 2%nat => 1%nat | _ => i end.
Definition identical_stars_statement := forall M h, 0<M -> 0<h -> forall A B, triangle M M M h A -> triangle M M M h B -> exists s, (s = (fun i => i) \/ s = swap12) /\ forall eta, 0<eta ->
 exists A' B', triangle M M M h A' /\ triangle M M M h B' /\ close eta A' A /\ close eta B' (fun i => B (s i)) /\ flies M M M h A' B'.
