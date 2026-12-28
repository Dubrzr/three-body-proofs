(* THE STATEMENTS. Every definition (point, motion, newton, no_collision, energy, square, draws, triangle, turned, close) is in Triangles.v, and "flies" is in Angle.v.
   Three stars of the same mass, in a plane. Each star has a name: 0, 1 or 2. A triangle is given by the velocities of the three stars. *)
From Coq Require Import Reals. Require Import Triangles Angle. Open Scope R_scope.
(* the image of a triangle in a mirror placed along the first axis: each star keeps its name, but the triangle now goes round in the other sense *)
Definition mirror (v:nat->point) : nat->point := fun i j => match j with 0%nat => v i 0%nat | _ => -v i 1%nat end.
(* 1. THE MIRROR. Take any triangle A and any angle phi. The three stars can arrive from infinity with the velocities A, and leave for ever with the velocities of the image of A in the mirror,
   turned by the angle phi: as closely as you like, without any collision, and with exactly the energy of A. *)
Definition mirror_image_statement := forall M h, 0<M -> 0<h -> forall A, triangle M M M h A -> forall phi eta, 0<eta ->
 exists A' B', triangle M M M h A' /\ triangle M M M h B' /\ close eta A' A /\ close eta B' (turned phi (mirror A)) /\ flies M M M h A' B'.
(* the kinetic energy of three stars of mass M, if two of them have the velocities u and v, and if the centre of mass is at rest *)
Definition crossed (M:R) (u v:point) := M*(square u+square v+square (fun j => u j+v j))/2.
(* 2. CROSSED TRIANGLES. Take two triangles A and B with the same energy h. Suppose that there are two stars i and j such that these two "crossed" triangles have less energy than h:
   the one with the corner i of A and the corner j of B, and the one with the corner j of A and the corner i of B. Then the three stars can come from A and leave to B, as closely as you like. *)
Definition crossed_statement := forall M h, 0<M -> 0<h -> forall A B, triangle M M M h A -> triangle M M M h B -> forall i j, (i<3)%nat -> (j<3)%nat -> i<>j ->
 crossed M (A i) (B j)<h -> crossed M (A j) (B i)<h -> forall eta, 0<eta ->
 exists A' B', triangle M M M h A' /\ triangle M M M h B' /\ close eta A' A /\ close eta B' B /\ flies M M M h A' B'.
(* 3. MOST PAIRS. Here is a weaker condition, which most pairs of triangles satisfy. A computer has only to compare a few numbers to check it.
   The change of the velocity of the star x is B x - A x. *)
Definition minus (u v:point) : point := fun j => u j-v j.
Definition det (u v:point) := u 0%nat*v 1%nat-u 1%nat*v 0%nat.
(* "closed2 x y": the crossed triangle with the corner x of A and the corner y of B has less energy than A and B *)
Definition closed2 (M h:R) (A B:nat->point) (x y:nat) := crossed M (A x) (B y)<h.
(* "closed3 x y z": there is a velocity w for the star y such that the triangle with the corners A x and w, and the triangle with the corners B z and w, have less energy than A and B;
   and when one goes from A to the first triangle, then to the second one, then to B, each change of velocity goes in the right sense. The star z may be the star x. *)
Definition closed3 (M h:R) (A B:nat->point) (x y z:nat) := exists w:point, crossed M (A x) w<h /\ crossed M (B z) w<h /\
 0<det (minus (B x) (A x)) (minus (A y) w)*det (minus (B x) (A x)) (minus (A y) (B y)) /\
 0<det (minus (B z) (A z)) (minus w (B y))*det (minus (B z) (A z)) (minus (A y) (B y)) /\
 (x = z \/ 0<det (minus (B y) (A y)) (fun j => -A x j-w j-B z j)*det (minus (B y) (A y)) (minus (A z) (B z))).
(* one of these three things must be true *)
Definition good_pair (M h:R) (A B:nat->point) :=
 (exists x y, (x<3)%nat /\ (y<3)%nat /\ x<>y /\ closed2 M h A B x y /\ closed2 M h A B y x) \/
 (forall x y, (x<3)%nat -> (y<3)%nat -> x<>y -> closed3 M h A B x y x) \/
 (forall x y z, (x<3)%nat -> (y<3)%nat -> (z<3)%nat -> x<>y -> y<>z -> x<>z -> closed2 M h A B x y \/ closed2 M h A B y z \/ closed2 M h A B x z \/ closed3 M h A B x y z).
Definition good_pair_statement := forall M h, 0<M -> 0<h -> forall A B, triangle M M M h A -> triangle M M M h B -> good_pair M h A B -> forall eta, 0<eta ->
 exists A' B', triangle M M M h A' /\ triangle M M M h B' /\ close eta A' A /\ close eta B' B /\ flies M M M h A' B'.
