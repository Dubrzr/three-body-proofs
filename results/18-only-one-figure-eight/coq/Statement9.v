(* What the theorems talk about: three equal masses, Newton's equations, the figure eight and one twelfth of it. Nothing here depends on the proofs. *)
From Coq Require Import Reals. From Coquelicot Require Import Coquelicot.
Open Scope R_scope.
(* positions (x,y) and velocities (vx,vy) of the bodies 1, 2, 3, as functions of time *)
Record motion := Motion { x : nat->R->R; y : nat->R->R; vx : nat->R->R; vy : nat->R->R }.
Definition body (i:nat) := i = 1%nat \/ i = 2%nat \/ i = 3%nat.
Definition dist (m:motion) (i j:nat) (t:R) := sqrt ((x m j t-x m i t)^2+(y m j t-y m i t)^2).
(* one coordinate c (either x m or y m) of the attraction of the body i by the body j *)
Definition pull (m:motion) (c:nat->R->R) (i j:nat) (t:R) := (c j t-c i t)/dist m i j t^3.
Definition force (m:motion) (c:nat->R->R) (i:nat) (t:R) := match i with
 | 1%nat => pull m c 1 2 t+pull m c 1 3 t
 | 2%nat => pull m c 2 1 t+pull m c 2 3 t
 | _ => pull m c 3 1 t+pull m c 3 2 t end.
(* Newton's law (G = 1, masses 1), without collision, for all the times between A and B *)
Definition newton (m:motion) (A B:R) := forall t, A<t<B ->
 (forall i j, body i -> body j -> i<>j -> dist m i j t<>0) /\
 (forall i, body i -> is_derive (x m i) t (vx m i t) /\ is_derive (y m i) t (vy m i t) /\ is_derive (vx m i) t (force m (x m) i t) /\ is_derive (vy m i) t (force m (y m) i t)).
(* the three bodies are on a line *)
Definition aligned (m:motion) (t:R) := (x m 2%nat t-x m 1%nat t)*(y m 3%nat t-y m 1%nat t)-(y m 2%nat t-y m 1%nat t)*(x m 3%nat t-x m 1%nat t) = 0.
(* the body 3 is the midpoint of the bodies 1 and 2, which have the same velocity, and the centre of mass does not move *)
Definition crossing (m:motion) (t:R) := 2*x m 3%nat t = x m 1%nat t+x m 2%nat t /\ 2*y m 3%nat t = y m 1%nat t+y m 2%nat t /\ vx m 1%nat t = vx m 2%nat t /\ vy m 1%nat t = vy m 2%nat t /\ vx m 1%nat t+vx m 2%nat t+vx m 3%nat t = 0 /\ vy m 1%nat t+vy m 2%nat t+vy m 3%nat t = 0.
(* the triangle is isosceles with apex i; the apex moves at right angles to the axis, and the relative velocity of the two other bodies is at right angles to the base *)
Definition symmetric_apex (m:motion) (i j k:nat) (t:R) := dist m i j t = dist m i k t /\
 (2*x m i t-x m j t-x m k t)*vx m i t+(2*y m i t-y m j t-y m k t)*vy m i t = 0 /\ (x m j t-x m k t)*(vx m j t-vx m k t)+(y m j t-y m k t)*(vy m j t-vy m k t) = 0.
(* one twelfth of an eight, from the time 0 to the time T: it starts with a crossing, ends with an isosceles triangle, and the bodies are never aligned in between.
   Newton's law is asked on a slightly longer interval (A,B), so that the two ends make sense. *)
Definition eight_arc (m:motion) (A B T:R) := A<0 /\ 0<T /\ T<B /\ newton m A B /\ crossing m 0 /\
 (symmetric_apex m 1 2 3 T \/ symmetric_apex m 2 1 3 T \/ symmetric_apex m 3 1 2 T) /\ (forall t, 0<t<=T -> ~aligned m t).
(* the motion m', from 0 to T', is the motion m, from 0 to T, seen through a similarity: lengths are multiplied by c^2 and times by c^3 (this is the scaling of Newton's law),
   the plane is turned by the rotation (a,b), reflected if e = -1, and moved by (dx,dy). The body i of m is the body (s i) of m'. *)
Definition same_arc (m m':motion) (T T':R) (s:nat->nat) := exists c a b e dx dy, 0<c /\ a*a+b*b = 1 /\ (e = 1 \/ e = -1) /\ T' = c^3*T /\ forall t i, 0<=t<=T -> body i ->
 x m' (s i) (c^3*t) = c^2*(a*x m i t-b*y m i t)+dx /\ y m' (s i) (c^3*t) = c^2*(e*(b*x m i t+a*y m i t))+dy /\ vx m' (s i) (c^3*t) = /c*(a*vx m i t-b*vy m i t) /\ vy m' (s i) (c^3*t) = /c*(e*(b*vx m i t+a*vy m i t)).
Definition same_names (i:nat) : nat := i.
Definition swap_1_and_2 (i:nat) : nat := match i with 1%nat => 2%nat | 2%nat => 1%nat | _ => i end.
(* a whole figure eight, with exactly the properties (i), (ii), (iii) of the theorem of Chenciner and Montgomery (Annals of Mathematics 152, 2000):
   the three bodies follow the same curve (X,Y), one third of the period P apart; the curve is symmetric about the two axes, as they say; the centre of mass stays at the origin;
   and one more: between two crossings, which come every P/6, the bodies are not aligned. *)
Definition figure_eight (m:motion) (X Y:R->R) (P:R) := 0<P /\ (forall A B, newton m A B) /\
 (forall t, X (t+P/2) = -X t /\ Y (t+P/2) = Y t) /\ (forall t, X (-t+P/2) = X t /\ Y (-t+P/2) = -Y t) /\
 (forall t, X t+X (t+P/3)+X (t+2*P/3) = 0 /\ Y t+Y (t+P/3)+Y (t+2*P/3) = 0) /\
 (forall t, x m 3 t = X t /\ y m 3 t = Y t /\ x m 2 t = X (t+P/3) /\ y m 2 t = Y (t+P/3) /\ x m 1 t = X (t+2*P/3) /\ y m 1 t = Y (t+2*P/3)) /\
 (forall t, 0<t<P/6 -> ~aligned m t).
