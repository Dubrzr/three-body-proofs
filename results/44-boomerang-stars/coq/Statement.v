(* The statement, which can be read without the other files. Units: G = 1, the two suns have the mass 1/2, and their period is 2 pi. *)
From Coq Require Import Reals. From Coquelicot Require Import Coquelicot.
Open Scope R_scope.

(* ---- Newton's law for three bodies in space ---- *)
Definition motion3 := nat -> nat -> R -> R.    (* body 0, 1, 2 ; coordinate 0, 1, 2 ; time *)
Definition dist (q : motion3) (i j : nat) (t : R) := sqrt ((q i 0%nat t-q j 0%nat t)^2+(q i 1%nat t-q j 1%nat t)^2+(q i 2%nat t-q j 2%nat t)^2).
(* attraction of the body i by the body j, along the coordinate c *)
Definition pull (m : nat -> R) (q : motion3) (i j c : nat) (t : R) := if Nat.eqb i j then 0 else m j*(q j c t-q i c t)/dist q i j t^3.
(* q: positions, v: velocities. No collision. *)
Definition newton (m : nat -> R) (q v : motion3) : Prop := forall t i c, (i < 3)%nat -> (c < 3)%nat ->
  is_derive (q i c) t (v i c t) /\ is_derive (v i c) t (pull m q i 0 c t+pull m q i 1 c t+pull m q i 2 c t) /\ forall j, (j < 3)%nat -> i <> j -> 0 < dist q i j t.

(* ---- Sitnikov's problem ---- *)
(* Two suns of mass 1/2 on a Kepler ellipse of eccentricity e, in the plane of the coordinates 0 and 1. A star without mass on the line which is perpendicular to this plane. *)
Definition masses (i : nat) : R := match i with 2%nat => 0 | _ => /2 end.
Definition sitnikov (e : R) (q v : motion3) : Prop := newton masses q v /\
  exists U : R -> R, (forall t, U t-e*sin (U t) = t) /\ forall t,
   (q 0%nat 0%nat t = (cos (U t)-e)/2 /\ q 0%nat 1%nat t = sqrt (1-e^2)*sin (U t)/2 /\ q 0%nat 2%nat t = 0) /\
   (q 1%nat 0%nat t = - q 0%nat 0%nat t /\ q 1%nat 1%nat t = - q 0%nat 1%nat t /\ q 1%nat 2%nat t = 0) /\ q 2%nat 0%nat t = 0 /\ q 2%nat 1%nat t = 0.
(* height and speed of the star *)
Definition height (q : motion3) : R -> R := q 2%nat 2%nat.
Definition speed (v : motion3) : R -> R := v 2%nat 2%nat.

(* ---- the possible fates of the star, in the future ---- *)
Definition unbounded (z : R -> R) : Prop := forall Z T, exists t, T <= t /\ Z < Rabs (z t).
Definition escapes (z : R -> R) : Prop := forall Z, exists T, forall t, T <= t -> Z < Rabs (z t).
(* farther and farther, without any limit, and yet always coming back: a boomerang star *)
Definition oscillatory (z : R -> R) : Prop := unbounded z /\ ~ escapes z.

(* ---- sets of starts (height, speed) ---- *)
Definition starts := R -> R -> Prop.
Definition open_set (U : starts) := forall x y, U x y -> exists d, 0 < d /\ forall x' y', Rabs (x'-x) < d -> Rabs (y'-y) < d -> U x' y'.
(* in one piece: a part of U which is open and closed in U, and not empty, is U *)
Definition connected_set (U : starts) := forall P : starts, (exists x y, U x y /\ P x y) ->
  (forall x y, U x y -> P x y -> exists d, 0 < d /\ forall x' y', U x' y' -> Rabs (x'-x) < d -> Rabs (y'-y) < d -> P x' y') ->
  (forall x y, U x y -> ~ P x y -> exists d, 0 < d /\ forall x' y', U x' y' -> Rabs (x'-x) < d -> Rabs (y'-y) < d -> ~ P x' y') -> forall x y, U x y -> P x y.
(* no set of starts, however small, is filled by S: each square contains a smaller square without any point of S *)
Definition nowhere_dense (S : starts) := forall x y r, 0 < r -> exists x' y' r', 0 < r' /\ forall a b, Rabs (a-x') < r' -> Rabs (b-y') < r' -> Rabs (a-x) < r /\ Rabs (b-y) < r /\ ~ S a b.

(* ---- the theorem ---- *)
Definition boomerang_theorem : Prop := forall e, 0 < e < 1 ->
  (* every start gives a motion, and only one *)
  (forall t0 z0 w0, exists q v, sitnikov e q v /\ height q t0 = z0 /\ speed v t0 = w0) /\
  (forall t0 q v q' v', sitnikov e q v -> sitnikov e q' v' -> height q t0 = height q' t0 -> speed v t0 = speed v' t0 -> forall t, height q t = height q' t) /\
  (* as close as you like to a boomerang star, another start, and all its neighbours, send the star away for ever *)
  (forall q v, sitnikov e q v -> oscillatory (height q) -> forall t0 a, 0 < a -> exists z1 w1 d, Rabs (z1-height q t0) < a /\ Rabs (w1-speed v t0) < a /\ 0 < d /\
     forall q' v', sitnikov e q' v' -> Rabs (height q' t0-z1) < d -> Rabs (speed v' t0-w1) < d -> escapes (height q')) /\
  (* the starts of the boomerang stars form a nowhere dense set *)
  (forall t0, nowhere_dense (fun z0 w0 => exists q v, sitnikov e q v /\ height q t0 = z0 /\ speed v t0 = w0 /\ oscillatory (height q))) /\
  (* a connected open set of starts which never escape: all these motions are bounded by the same number, in the future and in the past *)
  (forall t0 U, open_set U -> connected_set U -> (forall q v, sitnikov e q v -> U (height q t0) (speed v t0) -> ~ escapes (height q)) ->
     exists Z, forall q v, sitnikov e q v -> U (height q t0) (speed v t0) -> forall t, Rabs (height q t) <= Z).
