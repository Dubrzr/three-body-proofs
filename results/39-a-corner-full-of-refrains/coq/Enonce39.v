(* What the theorem says. Three bodies in a plane, masses 8, 12 and 15, attracted by each other according to Newton's law (Statement15.v).
   Bodies 1 and 2 are held at (0,0) and (1,0), body 3 at (x,y), and all three are released from rest. *)
From Coq Require Import Reals. From Coquelicot Require Import Coquelicot. Require Import Statement15 Enonce. Open Scope R_scope.
(* the motion released from rest at (x,y) exists for all times, past and future, without collision, and it repeats itself exactly after some time T *)
Definition periodic_start (x y:R) := exists (q:motion)(T:R), 0<T /\ (forall t, newton 8 12 15 q t) /\ at_rest q 0 /\
 (x1 q 0 = 0 /\ y1 q 0 = 0) /\ (x2 q 0 = 1 /\ y2 q 0 = 0) /\ (x3 q 0 = x /\ y3 q 0 = y) /\ forall t, same_state q (t+T) t.
(* the closure of a set of points of the plane: the points which have points of the set as close as one likes *)
Definition closure (A:R->R->Prop) (x y:R) := forall e, 0<e -> exists x' y', A x' y' /\ Rabs (x'-x)<e /\ Rabs (y'-y)<e.
(* Question 5: the closure of the periodic starts does not have area zero (area_at_least is defined in Enonce.v) *)
Definition question_5 := exists c, 0<c /\ area_at_least c (closure periodic_start).
