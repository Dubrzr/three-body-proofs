(* The statement, with every definition. Three stars in a plane, with G = 1.
   A point is a function on the two axes 0 and 1; a motion gives, for each star (0, 1, 2) and each time, a position and a velocity. *)
From Coq Require Import Reals. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Definition point := nat -> R.
Definition dist (a b:point) := sqrt ((a 0%nat-b 0%nat)^2+(a 1%nat-b 1%nat)^2).
(* what the attraction of a star of mass m placed at b adds to the acceleration of a star placed at a, along the axis j *)
Definition pull (m:R) (a b:point) (j:nat) := m*(b j-a j)/dist a b^3.
Record motion := Motion { pos : nat -> R -> point ; vel : nat -> R -> point }.
Definition no_collision (q:motion) := forall t, 0<dist (pos q 0 t) (pos q 1 t) /\ 0<dist (pos q 0 t) (pos q 2 t) /\ 0<dist (pos q 1 t) (pos q 2 t).
(* Newton's equations for the masses m0, m1, m2, at every time, past and future *)
Definition newton (m0 m1 m2:R) (q:motion) := forall t j, (j<2)%nat ->
 is_derive (fun t => pos q 0 t j) t (vel q 0 t j) /\ is_derive (fun t => vel q 0 t j) t (pull m1 (pos q 0 t) (pos q 1 t) j+pull m2 (pos q 0 t) (pos q 2 t) j) /\
 is_derive (fun t => pos q 1 t j) t (vel q 1 t j) /\ is_derive (fun t => vel q 1 t j) t (pull m0 (pos q 1 t) (pos q 0 t) j+pull m2 (pos q 1 t) (pos q 2 t) j) /\
 is_derive (fun t => pos q 2 t j) t (vel q 2 t j) /\ is_derive (fun t => vel q 2 t j) t (pull m0 (pos q 2 t) (pos q 0 t) j+pull m1 (pos q 2 t) (pos q 1 t) j).
Definition square (v:point) := v 0%nat^2+v 1%nat^2.
Definition energy (m0 m1 m2:R) (q:motion) t := (m0*square (vel q 0 t)+m1*square (vel q 1 t)+m2*square (vel q 2 t))/2
 -m0*m1/dist (pos q 0 t) (pos q 1 t)-m0*m2/dist (pos q 0 t) (pos q 2 t)-m1*m2/dist (pos q 1 t) (pos q 2 t).
(* In the far past (s = -1) or in the far future (s = 1), the velocities of the three stars tend to the velocities v 0, v 1, v 2, and so do their positions divided by the time:
   seen from farther and farther away, the three stars draw the triangle v 0, v 1, v 2, bigger and bigger. *)
Definition draws (q:motion) (s:R) (v:nat->point) := forall i j, (i<3)%nat -> (j<2)%nat -> forall eps, 0<eps -> exists T, forall t, T<=t ->
 Rabs (vel q i (s*t) j-v i j)<=eps /\ Rabs (pos q i (s*t) j/(s*t)-v i j)<=eps.
(* A triangle of energy h, given by the velocities of its three corners: the centre of mass is at rest, the kinetic energy is h, and the three velocities are different.
   The triangle may be flat: three different points on a line are allowed. *)
Definition triangle (m0 m1 m2 h:R) (v:nat->point) := (forall j, (j<2)%nat -> m0*v 0%nat j+m1*v 1%nat j+m2*v 2%nat j = 0) /\
 (m0*square (v 0%nat)+m1*square (v 1%nat)+m2*square (v 2%nat))/2 = h /\ 0<dist (v 0%nat) (v 1%nat) /\ 0<dist (v 0%nat) (v 2%nat) /\ 0<dist (v 1%nat) (v 2%nat).
(* the same triangle, turned by the angle phi *)
Definition turned (phi:R) (v:nat->point) : nat->point := fun i j => match j with 0%nat => cos phi*v i 0%nat-sin phi*v i 1%nat | _ => sin phi*v i 0%nat+cos phi*v i 1%nat end.
(* There is a motion without collision, of energy h, in which the three stars come from infinity drawing the triangle A and go back to infinity drawing the triangle B, turned by some angle. *)
Definition joined (m0 m1 m2 h:R) (A B:nat->point) := exists (q:motion) (phi:R), newton m0 m1 m2 q /\ no_collision q /\ (forall t, energy m0 m1 m2 q t = h) /\
 draws q (-1) A /\ draws q 1 (turned phi B).
(* two triangles are d-close if each corner of the first one is close to the corner of the second one which has the same number *)
Definition close (d:R) (A B:nat->point) := forall i j, (i<3)%nat -> (j<2)%nat -> Rabs (A i j-B i j)<=d.
(* COMPARABLE MASSES: the product of two of the masses is never greater than the third mass multiplied by the sum of the three. This is true for three equal masses, and more generally
   as soon as none of the three stars is lighter than 42 % of another one. It is also true for two equal stars and a third one which is as heavy as one likes. (The two statements below say so.) *)
Definition comparable (m0 m1 m2:R) := m0*m1<=m2*(m0+m1+m2) /\ m0*m2<=m1*(m0+m1+m2) /\ m1*m2<=m0*(m0+m1+m2).
Definition comparable_42_statement := forall m0 m1 m2, 0<m0 -> 0<m1 -> 0<m2 -> 42/100*m1<=m0 -> 42/100*m2<=m0 -> 42/100*m0<=m1 -> 42/100*m2<=m1 -> 42/100*m0<=m2 -> 42/100*m1<=m2 -> comparable m0 m1 m2.
Definition comparable_twins_statement := forall m M, 0<m -> m<=M -> comparable M m m.
(* FROM ANY TRIANGLE TO ALMOST ANY TRIANGLE, for three stars of comparable masses in a plane. Take any triangle A for the arrival, any triangle B for the departure, and any tolerance eta.
   Then there is a triangle B' which looks like B within eta, and a whole neighbourhood of B' such that the three stars can come from A exactly and leave exactly with any triangle C of
   this neighbourhood. In other words: the set of the triangles that can be reached from A contains an open and dense set. *)
Definition any_triangle_statement := forall m0 m1 m2 h, 0<m0 -> 0<m1 -> 0<m2 -> comparable m0 m1 m2 -> 0<h ->
 forall A B, triangle m0 m1 m2 h A -> triangle m0 m1 m2 h B -> forall eta, 0<eta ->
 exists B' d, triangle m0 m1 m2 h B' /\ close eta B' B /\ 0<d /\ forall C, triangle m0 m1 m2 h C -> close d C B' -> joined m0 m1 m2 h A C.
(* FROM EVERY EQUILATERAL TRIANGLE TO EVERY STRAIGHT LINE WITH A STAR IN THE MIDDLE, exactly, for three equal stars in a plane. *)
Definition equilateral (v:nat->point) := dist (v 0%nat) (v 2%nat) = dist (v 0%nat) (v 1%nat) /\ dist (v 1%nat) (v 2%nat) = dist (v 0%nat) (v 1%nat).
Definition middle (a b c:point) := forall j, (j<2)%nat -> b j = (a j+c j)/2.
Definition in_line (v:nat->point) := middle (v 1%nat) (v 0%nat) (v 2%nat) \/ middle (v 0%nat) (v 1%nat) (v 2%nat) \/ middle (v 0%nat) (v 2%nat) (v 1%nat).
Definition equilateral_to_line_statement := forall M h, 0<M -> 0<h -> forall A B, triangle M M M h A -> triangle M M M h B -> equilateral A -> in_line B -> joined M M M h A B.
(* THE MECHANISM, for any three masses: two successive near-collisions. The stars 0 and 1 graze each other first, while the star 2 is far away, then the stars 1 and 2 graze each other, while the star 0
   is far away. Between the two encounters the three stars have the velocities U 0, U 1, U 2. The first encounter only turns the velocity of 0 with respect to 1, the second one only turns the velocity
   of 2 with respect to 1. If no two of the directions below are parallel, the three stars can go exactly from A to B. *)
Definition parallel (a b c d:point) := (b 0%nat-a 0%nat)*(d 1%nat-c 1%nat) = (b 1%nat-a 1%nat)*(d 0%nat-c 0%nat).
Definition two_encounters_statement := forall m0 m1 m2 h, 0<m0 -> 0<m1 -> 0<m2 -> 0<h -> forall A U B, triangle m0 m1 m2 h A -> triangle m0 m1 m2 h U -> triangle m0 m1 m2 h B ->
 (forall j, (j<2)%nat -> U 2%nat j = A 2%nat j) -> (forall j, (j<2)%nat -> U 0%nat j = B 0%nat j) ->
 ~ parallel (U 1%nat) (U 0%nat) (U 1%nat) (U 2%nat) ->
 ~ parallel (U 1%nat) (U 0%nat) (A 1%nat) (A 0%nat) -> ~ parallel (U 1%nat) (U 2%nat) (A 1%nat) (A 2%nat) -> ~ parallel (U 1%nat) (U 2%nat) (A 0%nat) (A 2%nat) ->
 ~ parallel (U 1%nat) (U 2%nat) (B 1%nat) (B 2%nat) -> ~ parallel (U 1%nat) (U 0%nat) (B 1%nat) (B 0%nat) -> ~ parallel (U 1%nat) (U 0%nat) (B 2%nat) (B 0%nat) ->
 joined m0 m1 m2 h A B.
