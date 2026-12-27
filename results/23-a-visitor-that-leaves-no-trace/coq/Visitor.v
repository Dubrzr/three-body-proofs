(* The statement, with every definition. Three bodies in space, with G = 1: a pair of bodies of the same mass M (bodies 0 and 1) and a visitor of mass mu (body 2).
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
(* the visitor stays on the vertical axis, and the bodies of the pair stay symmetric to each other with respect to this axis *)
Definition isosceles (q:motion) := forall t, pos q 1 t 0%nat = -pos q 0 t 0%nat /\ pos q 1 t 1%nat = -pos q 0 t 1%nat /\ pos q 1 t 2%nat = pos q 0 t 2%nat /\ pos q 2 t 0%nat = 0 /\ pos q 2 t 1%nat = 0.
(* In the future (s = 1) or in the past (s = -1), the pair joins the uniform motion on the circle of radius a: same positions and same velocities in the limit.
   The angular speed of the circular motion of radius a of two bodies of mass M is sqrt (M/(4 a^3)). *)
Definition joins_circle (M a:R) (q:motion) (s:R) := exists phase, forall eps, 0<eps -> exists T, forall t, T<=t -> let w := sqrt (M/(4*a^3)) in let A := w*(s*t)+phase in
 Rabs (pos q 0 (s*t) 0%nat-a*cos A)<=eps /\ Rabs (pos q 0 (s*t) 1%nat-a*sin A)<=eps /\ Rabs (vel q 0 (s*t) 0%nat+a*w*sin A)<=eps /\ Rabs (vel q 0 (s*t) 1%nat-a*w*cos A)<=eps.
(* height of the visitor above the pair (negative when it is below), and rate at which this height changes *)
Definition height (q:motion) t := pos q 2 t 2%nat-pos q 0 t 2%nat.
Definition climb (q:motion) t := vel q 2 t 2%nat-vel q 0 t 2%nat.
(* in that direction of time, the visitor is finally as far below the pair, or as far above the pair, as we want *)
Definition far_below (q:motion) (s:R) := forall K, exists T, forall t, T<=t -> height q (s*t)<=-K.
Definition far_above (q:motion) (s:R) := forall K, exists T, forall t, T<=t -> K<=height q (s*t).
(* in that direction of time, some speed is left to the visitor: its speed with respect to the pair has a limit which is not zero *)
Definition keeps_speed (q:motion) (s:R) := exists V, 0<V /\ forall eps, 0<eps -> exists T, forall t, T<=t -> Rabs (Rabs (climb q (s*t))-V)<=eps.
(* TWO PASSAGES ARE ENOUGH. The radius a is any positive number, and the energy -h is any energy which leaves some speed to the visitor at infinity: the energy of the circular
   pair alone is -M^2/(4a). There is a critical mass mu0, and masses of the visitor as close to mu0 as we want (hence infinitely many), for which the visitor comes from below,
   passes through the pair, stops above it at the time 0, falls back through the pair and goes away below, while the pair starts from the circle of radius a in the infinite past
   and joins the circle of radius a again in the infinite future. The height never stops increasing before the time 0 and decreasing after it: there are exactly two passages. *)
Definition visitor_statement := forall M a h, 0<M -> 0<a -> 0<h<M^2/(4*a) -> exists mu0, 0<mu0<2*M /\ forall eps, 0<eps -> exists mu, mu0<mu<mu0+eps /\ exists q:motion,
 newton M M mu q /\ no_collision q /\ isosceles q /\ (forall t, energy M M mu q t = -h) /\ joins_circle M a q (-1) /\ joins_circle M a q 1 /\
 far_below q (-1) /\ far_below q 1 /\ keeps_speed q (-1) /\ keeps_speed q 1 /\
 0<height q 0 /\ (forall t, height q (-t) = height q t) /\ (forall s t, 0<=s<t -> height q t<height q s) /\
 (forall t i j, (i<3)%nat -> (j<3)%nat -> dist (pos q i (-t)) (pos q j (-t)) = dist (pos q i t) (pos q j t)).
(* ONE PASSAGE IS NEVER ENOUGH, whatever the masses, the radii (before and after) and the energy: a visitor which comes from below, passes through the pair only once
   and goes away above cannot find the pair on a circle and leave it on a circle. *)
Definition once_statement := forall M mu a b q, 0<M -> 0<mu -> 0<a -> 0<b -> newton M M mu q -> no_collision q -> isosceles q ->
 joins_circle M a q (-1) -> joins_circle M b q 1 -> far_below q (-1) -> far_above q 1 ->
 ~ exists t0, (forall t, t<t0 -> height q t<0) /\ (forall t, t0<t -> 0<height q t).
(* The reason. When the pair comes from a circle, whatever the masses and the energy, the two bodies of the pair are always approaching each other
   at the instant t0 of the first passage: the distance between them has a negative derivative. *)
Definition first_passage_statement := forall M mu a q t0, 0<M -> 0<mu -> 0<a -> newton M M mu q -> no_collision q -> isosceles q ->
 joins_circle M a q (-1) -> far_below q (-1) -> (forall t, t<t0 -> height q t<0) -> height q t0 = 0 ->
 exists l, l<0 /\ is_derive (fun t => dist (pos q 0 t) (pos q 1 t)) t0 l.
