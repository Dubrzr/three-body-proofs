(* The statements, with the definitions which are not in Visitor.v (folder of result XXIII). Three bodies in space, with G = 1: a pair of bodies of the same mass M (bodies 0 and 1)
   and a visitor of mass mu (body 2) which stays on the axis of symmetry of the pair.
   Visitor.v contains: motion, pos, vel, dist, no_collision, newton, energy, isosceles, joins_circle, far_below, far_above, keeps_speed. *)
From Coq Require Import Reals. From Coquelicot Require Import Coquelicot. Require Import Visitor. Open Scope R_scope.
(* the potential U of the three bodies: the larger it is, the more tightly they are packed. The circular pair alone has the potential M^2/(2a), since its two bodies are at the distance 2a *)
Definition potential (m0 m1 m2:R) (q:motion) t := m0*m1/dist (pos q 0 t) (pos q 1 t)+m0*m2/dist (pos q 0 t) (pos q 2 t)+m1*m2/dist (pos q 1 t) (pos q 2 t).
(* in the past (s = -1) or in the future (s = 1), the visitor is finally as far from the pair as we want, below or above *)
Definition far_away (q:motion) (s:R) := far_below q s \/ far_above q s.
(* THE GRIP MUST LOOSEN, whatever the masses, the radii (before and after) and the energy. If the visitor comes from infinity and goes back to infinity, on either side, and if the pair
   comes from a circle of radius a and joins a circle again, then at some instant the potential of the three bodies is strictly smaller than the potential of the circular pair alone. *)
Definition grip_statement := forall M mu a b q, 0<M -> 0<mu -> 0<a -> 0<b -> newton M M mu q -> no_collision q -> isosceles q ->
 joins_circle M a q (-1) -> joins_circle M b q 1 -> far_away q (-1) -> far_away q 1 -> exists t, potential M M mu q t<M^2/(2*a).
(* BUT AS LITTLE AS WE WANT. For all the energies -h which leave little speed to the visitor at infinity (h close to M^2/(4a) from below), there is a light visitor for which the pair comes from the circle
   of radius a and joins it again, while the potential never loses more than the fraction eps of its value for the circular pair alone. *)
Definition slightly_statement := forall M a eps, 0<M -> 0<a -> 0<eps<1 -> exists h0, 0<h0<M^2/(4*a) /\ forall h, h0<h<M^2/(4*a) -> exists mu, 0<mu<eps*M /\ exists q:motion,
 newton M M mu q /\ no_collision q /\ isosceles q /\ (forall t, energy M M mu q t = -h) /\ joins_circle M a q (-1) /\ joins_circle M a q 1 /\
 far_below q (-1) /\ far_below q 1 /\ keeps_speed q (-1) /\ keeps_speed q 1 /\ forall t, (1-eps)*(M^2/(2*a))<=potential M M mu q t.
(* THE EXACT THRESHOLD. A visitor which leaves no trace can keep the potential above c times the potential of the pair alone, at every instant, if and only if c < 1. *)
Definition no_trace (M mu a:R) (q:motion) := newton M M mu q /\ no_collision q /\ isosceles q /\ joins_circle M a q (-1) /\ joins_circle M a q 1 /\ far_away q (-1) /\ far_away q 1.
Definition threshold_statement := forall M a c, 0<M -> 0<a -> ((exists mu q, 0<mu /\ no_trace M mu a q /\ forall t, c*(M^2/(2*a))<=potential M M mu q t) <-> c<1).
