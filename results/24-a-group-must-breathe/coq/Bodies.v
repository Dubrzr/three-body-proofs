(* The definitions: any number N of bodies, in a space of any dimension d, with any masses, and G = 1. *)
From Coq Require Import Reals Arith. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Fixpoint sum (n:nat) (f:nat->R) : R := match n with O => 0 | S n => sum n f+f n end.   (* f 0 + ... + f (n-1) *)
Definition point := nat -> R.
Definition dist (d:nat) (a b:point) := sqrt (sum d (fun j => (a j-b j)^2)).
(* a motion gives, for each body and each time, a position and a velocity *)
Record motion := Motion { pos : nat -> R -> point ; vel : nat -> R -> point }.
Section Bodies.
Variables (N d:nat) (m:nat->R).
(* Newton's equations, at every time, past and future *)
Definition newton (q:motion) := forall t i j, (i<N)%nat -> (j<d)%nat -> is_derive (fun t => pos q i t j) t (vel q i t j) /\
 is_derive (fun t => vel q i t j) t (sum N (fun k => if Nat.eqb k i then 0 else m k*(pos q k t j-pos q i t j)/dist d (pos q i t) (pos q k t)^3)).
Definition no_collision (q:motion) := forall t i k, (i<N)%nat -> (k<N)%nat -> i<>k -> 0<dist d (pos q i t) (pos q k t).
Definition kinetic (q:motion) t := sum N (fun i => m i*sum d (fun j => vel q i t j^2))/2.
(* the potential: the sum over the pairs i<k of m_i m_k / r_ik *)
Definition potential (q:motion) t := sum N (fun k => sum k (fun i => m i*m k/dist d (pos q i t) (pos q k t))).
(* the size of the group (its moment of inertia): the sum of the masses times the squares of the distances to the origin *)
Definition size (q:motion) t := sum N (fun i => m i*sum d (fun j => pos q i t j^2)).
(* the bodies stay for ever in one ball, or, which is the same, in one box *)
Definition bounded (q:motion) := exists B, forall t i j, (i<N)%nat -> (j<d)%nat -> Rabs (pos q i t j)<=B.
End Bodies.
(* Question 2 of R. Montgomery, "Halfway between heaven and hell" (2026): with the energy -h, does every bounded solution cross the surface U = 2h? Yes. Either the potential is always
   equal to 2h, or it takes values above 2h and values below 2h. *)
Definition crossing_statement := forall N d m q h, (forall i, (i<N)%nat -> 0<m i) -> newton N d m q -> no_collision N d q -> (forall t, kinetic N d m q t-potential N d m q t = -h) ->
 bounded N d q -> (forall t, potential N d m q t = 2*h) \/ ((exists t, 2*h<potential N d m q t) /\ (exists t, potential N d m q t<2*h)).
(* Even without "bounded", a motion without collision, defined for all time, cannot stay below: either U is always equal to 2h, or it is above 2h at some time. *)
Definition never_below_statement := forall N d m q h, (forall i, (i<N)%nat -> 0<m i) -> newton N d m q -> no_collision N d q -> (forall t, kinetic N d m q t-potential N d m q t = -h) ->
 (forall t, potential N d m q t = 2*h) \/ (exists t, 2*h<potential N d m q t).
(* In each direction of time (s = 1: the future, s = -1: the past), a bounded motion crosses the surface again and again, for ever, or else its size tends to a limit. *)
Definition settles (f:R->R) := exists L, forall eps, 0<eps -> exists T, forall t, T<=t -> Rabs (f t-L)<=eps.
Definition breathing_statement := forall N d m q h s, (forall i, (i<N)%nat -> 0<m i) -> newton N d m q -> no_collision N d q -> (forall t, kinetic N d m q t-potential N d m q t = -h) ->
 bounded N d q -> s = 1 \/ s = -1 ->
 ((forall T, exists t, T<=t /\ 2*h<potential N d m q (s*t)) /\ (forall T, exists t, T<=t /\ potential N d m q (s*t)<2*h)) \/ settles (fun t => size N d m q (s*t)).
