(* What the theorem says. Three bodies in a plane, masses 8, 12 and 15, attracted by each other according to Newton's law (Statement15.v).
   Bodies 1 and 2 are held at (0,0) and (a,0), body 3 at (x,y), and all three are released from rest. *)
From Coq Require Import Reals. From Coquelicot Require Import Coquelicot. Require Import Statement15. Open Scope R_scope.
(* the starting point (x,y) of body 3 is good (for a and Rm) when the motion released from rest there exists for all times, past and future,
   and the three mutual distances always stay between 1/Rm and Rm: no collision, and nobody ever leaves *)
Definition stays_together (a Rm x y:R) := exists q:motion, (forall t, newton 8 12 15 q t) /\ at_rest q 0 /\
 (x1 q 0 = 0 /\ y1 q 0 = 0) /\ (x2 q 0 = a /\ y2 q 0 = 0) /\ (x3 q 0 = x /\ y3 q 0 = y) /\
 forall t, /Rm<=D12 q t<=Rm /\ /Rm<=D13 q t<=Rm /\ /Rm<=D23 q t<=Rm.
(* a sequence of open squares (lower left corner (cx n, cy n), side h n) covers a set of the plane *)
Definition covers (cx cy h:nat->R) (A:R->R->Prop) := (forall n, 0<=h n) /\ forall x y, A x y -> exists n, cx n<x<cx n+h n /\ cy n<y<cy n+h n.
(* the set does not have area zero: the total area of the squares of a covering is never smaller than c *)
Definition area_at_least (c:R) (A:R->R->Prop) := forall cx cy h t, covers cx cy h A -> is_series (fun n => h n*h n) t -> c<=t.
Definition the_statement := exists a Rm c, 0<c /\ 0<Rm /\ area_at_least c (stays_together a Rm).
