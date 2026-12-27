(* The statement, with every definition. Three bodies in space, with G = 1: two twins of the same mass M (bodies 0 and 1) and a third body of mass mu (body 2).
   A point is a function on the three axes 0, 1, 2 (the axis 2 is vertical); a motion gives, for each body and each time, a position and a velocity. *)
From Coq Require Import Reals. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Definition point := nat -> R.
Definition dist (a b:point) := sqrt ((a 0%nat-b 0%nat)^2+(a 1%nat-b 1%nat)^2+(a 2%nat-b 2%nat)^2).
(* what the attraction of a body of mass m placed at b adds to the acceleration of a body placed at a, along the axis j *)
Definition pull (m:R) (a b:point) (j:nat) := m*(b j-a j)/dist a b^3.
Record motion := Motion { pos : nat -> R -> point ; vel : nat -> R -> point }.
Definition no_collision (q:motion) := forall t, 0<dist (pos q 0 t) (pos q 1 t) /\ 0<dist (pos q 0 t) (pos q 2 t) /\ 0<dist (pos q 1 t) (pos q 2 t).
(* Newton's equations for the masses m0, m1, m2, at every time, past and future *)
Definition newton (m0 m1 m2:R) (q:motion) := forall t j, (j<3)%nat ->
 is_derive (fun t => pos q 0 t j) t (vel q 0 t j) /\ is_derive (fun t => vel q 0 t j) t (pull m1 (pos q 0 t) (pos q 1 t) j+pull m2 (pos q 0 t) (pos q 2 t) j) /\
 is_derive (fun t => pos q 1 t j) t (vel q 1 t j) /\ is_derive (fun t => vel q 1 t j) t (pull m0 (pos q 1 t) (pos q 0 t) j+pull m2 (pos q 1 t) (pos q 2 t) j) /\
 is_derive (fun t => pos q 2 t j) t (vel q 2 t j) /\ is_derive (fun t => vel q 2 t j) t (pull m0 (pos q 2 t) (pos q 0 t) j+pull m1 (pos q 2 t) (pos q 1 t) j).
Definition speed2 (q:motion) (i:nat) t := vel q i t 0%nat^2+vel q i t 1%nat^2+vel q i t 2%nat^2.
Definition energy (m0 m1 m2:R) (q:motion) t := (m0*speed2 q 0 t+m1*speed2 q 1 t+m2*speed2 q 2 t)/2
 -m0*m1/dist (pos q 0 t) (pos q 1 t)-m0*m2/dist (pos q 0 t) (pos q 2 t)-m1*m2/dist (pos q 1 t) (pos q 2 t).
(* angular momentum of the three bodies about the vertical axis *)
Definition swirl (q:motion) (i:nat) t := pos q i t 0%nat*vel q i t 1%nat-pos q i t 1%nat*vel q i t 0%nat.
Definition spin (m0 m1 m2:R) (q:motion) t := m0*swirl q 0 t+m1*swirl q 1 t+m2*swirl q 2 t.
(* the third body stays on the vertical axis, and the twins stay symmetric to each other with respect to this axis: the three bodies always draw an isosceles triangle *)
Definition isosceles (q:motion) := forall t, pos q 1 t 0%nat = -pos q 0 t 0%nat /\ pos q 1 t 1%nat = -pos q 0 t 1%nat /\ pos q 1 t 2%nat = pos q 0 t 2%nat /\ pos q 2 t 0%nat = 0 /\ pos q 2 t 1%nat = 0.
(* An isosceles triangle, given by three velocities: the twins go away from the axis in two opposite horizontal directions (angle phi) at the speed V, and the third body climbs
   with respect to the twins at the speed C (it goes down if C is negative, it stays level with them if C is zero). The centre of mass is at rest. *)
Definition triangle (M mu V phi C:R) (i:nat) : point := fun j => match i,j with
 | 0%nat,0%nat => V*cos phi | 0%nat,1%nat => V*sin phi | 0%nat,2%nat => -(mu/(2*M+mu))*C
 | 1%nat,0%nat => -(V*cos phi) | 1%nat,1%nat => -(V*sin phi) | 1%nat,2%nat => -(mu/(2*M+mu))*C
 | 2%nat,2%nat => 2*M/(2*M+mu)*C | _,_ => 0 end.
(* the kinetic energy of three bodies which have these velocities *)
Definition kinetic (M mu V C:R) := M*V^2+M*mu/(2*M+mu)*C^2.
(* In the far past (s = -1) or in the far future (s = 1), the velocities of the three bodies tend to the velocities v 0, v 1, v 2, and so do their positions divided by the time:
   seen from farther and farther away, the three bodies draw the triangle v 0, v 1, v 2, bigger and bigger. *)
Definition draws (q:motion) (s:R) (v:nat->point) := forall i j, (i<3)%nat -> (j<3)%nat -> forall eps, 0<eps -> exists T, forall t, T<=t ->
 Rabs (vel q i (s*t) j-v i j)<=eps /\ Rabs (pos q i (s*t) j/(s*t)-v i j)<=eps.
(* ANY SHAPE IN, ANY SHAPE OUT. The third body is not heavier than the twins. The energy h is any positive number, and the angular momentum J is any number which is not zero
   and not too big. Take any two isosceles triangles of that energy, whatever they are: (V, phi, C) for the arrival and (V', C') for the departure. Then there is a motion without
   collision in which the three bodies come from infinity drawing the first triangle and go back to infinity drawing the second one. *)
Definition any_shape_statement := forall M mu h J, 0<M -> 0<mu<=M -> 0<h -> J<>0 -> h*J^2<=M^4*mu/512 ->
 forall V phi C V' C', 0<V -> 0<V' -> kinetic M mu V C = h -> kinetic M mu V' C' = h -> exists (q:motion) (phi':R),
 newton M M mu q /\ no_collision q /\ isosceles q /\ (forall t, energy M M mu q t = h) /\ (forall t, spin M M mu q t = J) /\
 draws q (-1) (triangle M mu V phi C) /\ draws q 1 (triangle M mu V' phi' C').
(* A particular case, for three equal masses: FROM AN EQUILATERAL TRIANGLE TO A STRAIGHT LINE. *)
Definition equilateral (v:nat->point) := 0<dist (v 0%nat) (v 1%nat) /\ dist (v 0%nat) (v 2%nat) = dist (v 0%nat) (v 1%nat) /\ dist (v 1%nat) (v 2%nat) = dist (v 0%nat) (v 1%nat).
(* the third body is exactly in the middle of the twins *)
Definition in_line (v:nat->point) := 0<dist (v 0%nat) (v 1%nat) /\ forall j, (j<3)%nat -> v 2%nat j = (v 0%nat j+v 1%nat j)/2.
Definition equilateral_to_line_statement := forall M h J, 0<M -> 0<h -> J<>0 -> h*J^2<=M^5/512 -> exists (q:motion) (v v':nat->point),
 newton M M M q /\ no_collision q /\ (forall t, energy M M M q t = h) /\ (forall t, spin M M M q t = J) /\ draws q (-1) v /\ equilateral v /\ draws q 1 v' /\ in_line v'.
