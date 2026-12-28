(* RESULT XXXIV. ONLY EQUALS CAN FOLLOW ONE ANOTHER.

   This is the file to read first. It holds the definitions and the statements, and nothing else. The proofs are in Equals.v.

   Three stars attract one another. Suppose that they follow the same closed road with the same timetable, like three trains on a line: each one
   passes everywhere exactly as the first one did, only later. The delays are arbitrary. Then the three stars have the same mass, and each one is
   exactly a third of a lap behind the next.

   is_derive is Coquelicot's "f has derivative l at t". *)
From Coq Require Import Reals. From Coquelicot Require Import Coquelicot. Open Scope R_scope.

(* Points of space: three coordinates. A motion in a plane is the case where the third one is always 0. *)
Inductive axis := Ax | Ay | Az.
Definition point := axis -> R.
Definition distance (A B : point) := sqrt ((A Ax - B Ax)^2 + (A Ay - B Ay)^2 + (A Az - B Az)^2).

(* Three bodies, numbered 1, 2, 3: pos i c t is the coordinate c of the body i at the time t, and vel i c t is its velocity. *)
Record motion := Motion { pos : nat -> axis -> R -> R; vel : nat -> axis -> R -> R }.
Definition body (i : nat) := i = 1%nat \/ i = 2%nat \/ i = 3%nat.
Definition next (i : nat) : nat := match i with 1%nat => 2%nat | 2%nat => 3%nat | _ => 1%nat end.
Definition place (q : motion) (i : nat) (t : R) : point := fun c => pos q i c t.
Definition apart (q : motion) (i j : nat) (t : R) := distance (place q i t) (place q j t).
Definition no_collision (q : motion) := forall i t, body i -> 0 < apart q i (next i) t.

(* The law of attraction. A body of mass M at distance r gives the acceleration M * law r * (the vector which goes to it).
   For Newton's law, law r = 1 / r^3: the vector has length r, so the acceleration is M / r^2. *)
Definition pull (law : R -> R) (m : nat -> R) (q : motion) (i j : nat) (c : axis) (t : R) := m j * law (apart q i j t) * (pos q j c t - pos q i c t).
Definition attracted (law : R -> R) (m : nat -> R) (q : motion) := forall i c t, body i ->
  is_derive (pos q i c) t (vel q i c t) /\
  is_derive (vel q i c) t (pull law m q i (next i) c t + pull law m q i (next (next i)) c t).
Definition newton (r : R) := 1 / r ^ 3.

(* The three bodies follow the same closed road with the same timetable: road is a periodic function of time, and at the time t the body i is
   where the road is at the time t + ahead i. The numbers ahead 1, ahead 2, ahead 3 are arbitrary. *)
Definition same_road (q : motion) (road : axis -> R -> R) (T : R) (ahead : nat -> R) :=
  0 < T /\ (forall c t, road c (t + T) = road c t) /\ (forall i c t, body i -> pos q i c t = road c (t + ahead i)).

(* The masses are equal. *)
Definition equal_masses (m : nat -> R) := m 1%nat = m 2%nat /\ m 2%nat = m 3%nat.
(* The passages are evenly spaced: the second body is ahead of the first one by s, the third one by 2 s, and after 3 s the road starts again. *)
Definition evenly_spaced (q : motion) := exists s, forall c t,
  pos q 2%nat c t = pos q 1%nat c (t + s) /\ pos q 3%nat c t = pos q 1%nat c (t + 2 * s) /\ pos q 1%nat c (t + 3 * s) = pos q 1%nat c t.

Definition masses_positive (m : nat -> R) := forall i, body i -> 0 < m i.

(* ------------------------------------------------------- the statements ------------------------------------------------------- *)

(* 1. Under Newton's law, only equals can follow one another, and they are evenly spaced. *)
Definition only_equals_follow_one_another := forall (m : nat -> R) (q : motion) (road : axis -> R -> R) (T : R) (ahead : nat -> R),
  masses_positive m -> attracted newton m q -> no_collision q -> same_road q road T ahead -> equal_masses m /\ evenly_spaced q.

(* 2. The same is true for every law which attracts, and which is not the same at two different distances. *)
Definition for_every_attraction := forall law : R -> R, (forall r, 0 < r -> 0 < law r) -> (forall r s, 0 < r -> 0 < s -> law r = law s -> r = s) ->
  forall (m : nat -> R) (q : motion) (road : axis -> R -> R) (T : R) (ahead : nat -> R),
  masses_positive m -> attracted law m q -> no_collision q -> same_road q road T ahead -> equal_masses m /\ evenly_spaced q.

(* 3. This condition is needed. If the bodies were linked by springs (law r = 1 at all distances), then three bodies of masses 3, 4 and 5 could
   follow one another on a circle. *)
Definition springs_are_different := exists (q : motion) (road : axis -> R -> R) (T : R) (ahead : nat -> R),
  let m := fun i => match i with 1%nat => 3 | 2%nat => 4 | _ => 5 end in
  attracted (fun _ => 1) m q /\ no_collision q /\ same_road q road T ahead.

(* 4. The first statement does not speak of nothing: three equal masses do follow one another, for instance on a circle (Lagrange, 1772). *)
Definition equals_do_follow := forall mass : R, 0 < mass -> exists (q : motion) (road : axis -> R -> R) (T : R) (ahead : nat -> R),
  attracted newton (fun _ => mass) q /\ no_collision q /\ same_road q road T ahead.
