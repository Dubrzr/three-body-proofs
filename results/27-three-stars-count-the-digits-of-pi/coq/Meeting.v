(* The statements, with every definition. The general definitions (any number N of bodies, in a space of any dimension d, with any masses, and G = 1) are those of result XXIV, file Bodies.v:
   sum, point, dist, motion, newton, no_collision, kinetic, potential, size. *)
From Coq Require Import Reals Arith. From Coquelicot Require Import Coquelicot. Require Import Bodies. Open Scope R_scope.
Section Meeting.
Variables (N d:nat) (m:nat->R) (q:motion) (h:R).
(* Let r = sqrt (size) be the size of the group. Then r * dr/dt is the following sum. *)
Definition swelling (t:R) := sum N (fun i => m i*sum d (fun j => pos q i t j*vel q i t j)).
(* The meeting: the times when r changes more slowly than the cruising speed sqrt (2h), which is the speed of the whole group when it is very spread out: |dr/dt| < sqrt (2h). *)
Definition meeting (t:R) := swelling t^2<2*h*size N d m q t.
(* The angle between the shapes of the group at the times s and t. All the positions of all the bodies, weighted by the square roots of the masses, make one vector in a space of dimension N*d;
   the angle is the angle between the two vectors: 0 when the second group is an enlargement of the first one. *)
Definition together (s t:R) := sum N (fun i => m i*sum d (fun j => pos q i s j*pos q i t j)).
Definition angle (s t:R) := acos (together s t/(sqrt (size N d m q s)*sqrt (size N d m q t))).
(* the centre of mass stays at the origin *)
Definition centred := forall t j, (j<d)%nat -> sum N (fun i => m i*pos q i t j) = 0.
End Meeting.
(* HALF A TURN. In every motion of N bodies with a positive energy h, without collision, the meeting begins once, at a time b, and ends once, at a time e; and, during the meeting, the shape changes by
   less than half a turn in all: whatever the times t(0) <= t(1) <= ... <= t(n) in the meeting, the sum of the angles between the successive shapes is less than PI. *)
Definition half_turn_statement := forall N d m q h, (2<=N)%nat -> (forall i, (i<N)%nat -> 0<m i) -> newton N d m q -> no_collision N d q -> 0<h -> (forall t, kinetic N d m q t-potential N d m q t = h) ->
 (exists b e, b<e /\ forall t, meeting N d m q h t <-> b<t<e) /\
 forall n (t:nat->R), (forall k, (k<n)%nat -> t k<=t (S k)) -> (forall k, (k<=n)%nat -> meeting N d m q h (t k)) -> sum n (fun k => angle N d m q (t k) (t (S k)))<PI.
(* Half a turn is the right number: no smaller angle would do, even for three stars in a plane. *)
Definition sharp_statement := forall e, 0<e -> exists m q h n (t:nat->R), (forall i, (i<3)%nat -> 0<m i) /\ newton 3 2 m q /\ no_collision 3 2 q /\ 0<h /\ (forall t, kinetic 3 2 m q t-potential 3 2 m q t = h) /\
 (forall k, (k<n)%nat -> t k<=t (S k)) /\ (forall k, (k<=n)%nat -> meeting 3 2 m q h (t k)) /\ PI-e<sum n (fun k => angle 3 2 m q (t k) (t (S k))).
(* THREE STARS, numbered 0, 1, 2. The star 1 is next to the star i, with the precision eta, if the distance between them is at most eta times the distance between the stars 0 and 2. *)
Definition next_to d (q:motion) eta i t := dist d (pos q 1%nat t) (pos q i t)<=eta*dist d (pos q 0%nat t) (pos q 2%nat t).
(* During the meeting, the star 1 crosses n times: at the times t(0) < t(1) < ... < t(n) it is next to the star 0 or to the star 2, and never next to the same one twice in a row. *)
Definition crosses d m q h eta n := exists (t:nat->R) (side:nat->nat), (forall k, (k<n)%nat -> t k<t (S k)) /\
 (forall k, (k<=n)%nat -> meeting 3 d m q h (t k) /\ (side k = 0%nat \/ side k = 2%nat) /\ next_to d q eta (side k) (t k)) /\ (forall k, (k<n)%nat -> side (S k)<>side k).
(* the angle between « 0 and 1 are at the same place » and « 1 and 2 are at the same place » *)
Definition gap (m:nat->R) := acos (sqrt (m 0%nat*m 2%nat/((m 0%nat+m 1%nat)*(m 1%nat+m 2%nat)))).
(* NEVER MORE. If n angles make more than half a turn, the star 1 never crosses n times: the same precision eta works for all the motions with a positive energy, in a space of any dimension d. *)
Definition never_more_statement := forall m, (forall i, (i<3)%nat -> 0<m i) -> forall n, PI<INR n*gap m -> exists eta, 0<eta /\
 forall d q h, newton 3 d m q -> no_collision 3 d q -> centred 3 d m q -> 0<h -> (forall t, kinetic 3 d m q t-potential 3 d m q t = h) -> ~ crosses d m q h eta n.
(* ALWAYS REACHED. If n angles make less than half a turn, there are motions in a plane in which the star 1 crosses n times: for every energy and every precision. *)
Definition reached_statement := forall m, (forall i, (i<3)%nat -> 0<m i) -> forall n, INR n*gap m<PI -> forall h eta, 0<h -> 0<eta -> exists q,
 newton 3 2 m q /\ no_collision 3 2 q /\ centred 3 2 m q /\ (forall t, kinetic 3 2 m q t-potential 3 2 m q t = h) /\ crosses 2 m q h eta n.
(* THE DIGITS OF PI. Two equal stars of mass 1, and a light one of mass 1/cos(1/10^k)-1, which is about 1/2 divided by 100^k. *)
Definition light (k:nat) := /cos (/10^k)-1.
Definition masses (k:nat) : nat->R := fun i => match i with 1%nat => light k | _ => 1 end.
(* digits k n means: n is the number written with the first k+1 digits of pi: 3, 31, 314, 3141, 31415... *)
Definition digits (k n:nat) := INR n<10^k*PI<INR n+1.
(* For every k: the light star can cross n times, where n is written with the first k+1 digits of pi, for every energy and every precision; and it never crosses once more. *)
Definition digits_statement := forall k, 0<light k /\ exists n, digits k n /\
 (forall h eta, 0<h -> 0<eta -> exists q, newton 3 2 (masses k) q /\ no_collision 3 2 q /\ centred 3 2 (masses k) q /\ (forall t, kinetic 3 2 (masses k) q t-potential 3 2 (masses k) q t = h) /\ crosses 2 (masses k) q h eta n) /\
 (exists eta, 0<eta /\ forall d q h, newton 3 d (masses k) q -> no_collision 3 d q -> centred 3 d (masses k) q -> 0<h -> (forall t, kinetic 3 d (masses k) q t-potential 3 d (masses k) q t = h) -> ~ crosses d (masses k) q h eta (S n)).
