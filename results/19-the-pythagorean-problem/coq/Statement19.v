(* What the theorem talks about: three bodies in the plane, Newton's equations, and the start chosen by Carl Burrau in 1913. Nothing here depends on the proof. *)
From Coq Require Import Reals. From Coquelicot Require Import Coquelicot.
Open Scope R_scope.
(* the three bodies have the masses 3, 4 and 5, and these are also their names *)
Inductive body := Three | Four | Five.
Definition mass (a:body) : R := match a with Three => 3 | Four => 4 | Five => 5 end.
(* positions (x,y) and velocities (vx,vy), as functions of time *)
Record motion := Motion { x : body->R->R; y : body->R->R; vx : body->R->R; vy : body->R->R }.
Definition dist (m:motion) (a b:body) (t:R) := sqrt ((x m b t-x m a t)^2+(y m b t-y m a t)^2).
(* one coordinate c (either x m or y m) of the attraction of the body a by the body b *)
Definition pull (m:motion) (c:body->R->R) (a b:body) (t:R) := mass b*(c b t-c a t)/dist m a b t^3.
Definition force (m:motion) (c:body->R->R) (a:body) (t:R) := match a with
 | Three => pull m c Three Four t+pull m c Three Five t
 | Four => pull m c Four Three t+pull m c Four Five t
 | Five => pull m c Five Three t+pull m c Five Four t end.
(* Newton's law (G = 1), without collision, at the time t *)
Definition newton (m:motion) (t:R) :=
 (forall a b, a<>b -> dist m a b t<>0) /\
 (forall a, is_derive (x m a) t (vx m a t) /\ is_derive (y m a) t (vy m a t) /\ is_derive (vx m a) t (force m (x m) a t) /\ is_derive (vy m a) t (force m (y m) a t)).
(* at the time 0 the bodies are at rest, at the corners of the right triangle with sides 3, 4, 5; each mass is opposite to the side of the same length *)
Definition burrau (m:motion) := (forall a, vx m a 0 = 0 /\ vy m a 0 = 0) /\
 (x m Three 0 = 1 /\ y m Three 0 = 3) /\ (x m Four 0 = -2 /\ y m Four 0 = -1) /\ (x m Five 0 = 1 /\ y m Five 0 = -1).
(* distance from the body 3 to the centre of mass of the two others *)
Definition apart (m:motion) (t:R) := sqrt ((x m Three t-(4*x m Four t+5*x m Five t)/9)^2+(y m Three t-(4*y m Four t+5*y m Five t)/9)^2).
Definition same_state (m m':motion) (t:R) := forall a, x m a t = x m' a t /\ y m a t = y m' a t /\ vx m a t = vx m' a t /\ vy m a t = vy m' a t.
