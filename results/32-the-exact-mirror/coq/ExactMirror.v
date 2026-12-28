(* THE STATEMENT. Every definition (point, motion, newton, no_collision, energy, square, draws, triangle, close) is in Triangles.v.
   Three stars in a plane, with any three masses. A triangle is given by the velocities of the three stars. *)
From Coq Require Import Reals. Require Import Triangles. Open Scope R_scope.
(* A mirror is a straight line through the centre of mass; it makes the angle phi with the first axis. This is the image of the point a in this mirror. *)
Definition image (phi:R) (a:point) : point := fun j => match j with 0%nat => cos (2*phi)*a 0%nat+sin (2*phi)*a 1%nat | _ => sin (2*phi)*a 0%nat-cos (2*phi)*a 1%nat end.
(* THE EXACT MIRROR, for any three masses. Take any triangle A, any mirror, and any tolerance eta. Then there is a triangle A' which looks like A within eta, with the same energy, and a motion
   without any collision in which the three stars arrive from infinity with the velocities A', and leave for ever with the velocities of the image of A' in the mirror: this image is exact.
   The whole motion is symmetric: at the time -t, each star is at the image of its own place at the time t, in the mirror which is perpendicular to the first one. In particular, at the time 0,
   the three stars are in line, on this second mirror. *)
Definition exact_mirror_statement := forall m0 m1 m2 h, 0<m0 -> 0<m1 -> 0<m2 -> 0<h -> forall A, triangle m0 m1 m2 h A -> forall phi eta, 0<eta ->
 exists A' q, triangle m0 m1 m2 h A' /\ close eta A' A /\ newton m0 m1 m2 q /\ no_collision q /\ (forall t, energy m0 m1 m2 q t = h) /\
 draws q (-1) A' /\ draws q 1 (fun i => image phi (A' i)) /\
 forall i t j, (i<3)%nat -> (j<2)%nat -> pos q i (-t) j = image (phi+PI/2) (pos q i t) j.
