(* What the theorem talks about: Newton's equations, rest, the linearized equation, multipliers. Nothing here depends on the computation. *)
From Coq Require Import Reals Lra. From Coquelicot Require Import Coquelicot.
Open Scope R_scope.
(* positions and velocities of the three bodies, as functions of time *)
Record motion := Mv { x1:R->R; y1:R->R; x2:R->R; y2:R->R; x3:R->R; y3:R->R; vx1:R->R; vy1:R->R; vx2:R->R; vy2:R->R; vx3:R->R; vy3:R->R }.
Definition dist (x y x' y':R) := sqrt ((x-x')^2+(y-y')^2).
Definition D12 q t := dist (x1 q t) (y1 q t) (x2 q t) (y2 q t).
Definition D13 q t := dist (x1 q t) (y1 q t) (x3 q t) (y3 q t).
Definition D23 q t := dist (x2 q t) (y2 q t) (x3 q t) (y3 q t).
(* one coordinate of the acceleration of a body: attraction of m' at distance d' and of m'' at distance d'' *)
Definition acc m' m'' (x x' x'' d' d'':R) := -m'*(x-x')/d'^3-m''*(x-x'')/d''^3.
(* Newton's law (G = 1), without collision, at time t *)
Record newton (m1 m2 m3:R) (q:motion) (t:R) : Prop := Nw {
 nc12 : 0 < D12 q t; nc13 : 0 < D13 q t; nc23 : 0 < D23 q t;
 n1x : is_derive (x1 q) t (vx1 q t); n1y : is_derive (y1 q) t (vy1 q t);
 n2x : is_derive (x2 q) t (vx2 q t); n2y : is_derive (y2 q) t (vy2 q t);
 n3x : is_derive (x3 q) t (vx3 q t); n3y : is_derive (y3 q) t (vy3 q t);
 a1x : is_derive (vx1 q) t (acc m2 m3 (x1 q t) (x2 q t) (x3 q t) (D12 q t) (D13 q t));
 a1y : is_derive (vy1 q) t (acc m2 m3 (y1 q t) (y2 q t) (y3 q t) (D12 q t) (D13 q t));
 a2x : is_derive (vx2 q) t (acc m1 m3 (x2 q t) (x1 q t) (x3 q t) (D12 q t) (D23 q t));
 a2y : is_derive (vy2 q) t (acc m1 m3 (y2 q t) (y1 q t) (y3 q t) (D12 q t) (D23 q t));
 a3x : is_derive (vx3 q) t (acc m1 m2 (x3 q t) (x1 q t) (x2 q t) (D13 q t) (D23 q t));
 a3y : is_derive (vy3 q) t (acc m1 m2 (y3 q t) (y1 q t) (y2 q t) (D13 q t) (D23 q t)) }.
Definition at_rest (q:motion) (t:R) := (vx1 q t = 0 /\ vy1 q t = 0) /\ (vx2 q t = 0 /\ vy2 q t = 0) /\ (vx3 q t = 0 /\ vy3 q t = 0).
Definition aligned (q:motion) (t:R) := (x2 q t-x1 q t)*(y3 q t-y1 q t)-(y2 q t-y1 q t)*(x3 q t-x1 q t) = 0.
Definition same_state (q:motion) (t t':R) := (x1 q t = x1 q t' /\ y1 q t = y1 q t' /\ x2 q t = x2 q t' /\ y2 q t = y2 q t' /\ x3 q t = x3 q t' /\ y3 q t = y3 q t') /\
 (vx1 q t = vx1 q t' /\ vy1 q t = vy1 q t' /\ vx2 q t = vx2 q t' /\ vy2 q t = vy2 q t' /\ vx3 q t = vx3 q t' /\ vy3 q t = vy3 q t').
(* ---- the linearized equation ---- *)
(* variation of X/d^3, where d is the length of (X,Y), when (X,Y) varies by (dX,dY); see dtir_sens below *)
Definition dtir (X Y dX dY d:R) := dX/d^3-3*X*(X*dX+Y*dY)/d^5.
(* variation of the acceleration of a body along one axis; the y's are the other axis *)
Definition dacc m' m'' (x x' x'' y y' y'' dx dx' dx'' dy dy' dy'' d' d'':R) := -m'*dtir (x-x') (y-y') (dx-dx') (dy-dy') d'-m''*dtir (x-x'') (y-y'') (dx-dx'') (dy-dy'') d''.
(* u solves, along the motion q, the linearized Newton equation (variational equation) *)
Record variation (m1 m2 m3:R) (q u:motion) (t:R) : Prop := Va {
 v1x : is_derive (x1 u) t (vx1 u t); v1y : is_derive (y1 u) t (vy1 u t);
 v2x : is_derive (x2 u) t (vx2 u t); v2y : is_derive (y2 u) t (vy2 u t);
 v3x : is_derive (x3 u) t (vx3 u t); v3y : is_derive (y3 u) t (vy3 u t);
 w1x : is_derive (vx1 u) t (dacc m2 m3 (x1 q t) (x2 q t) (x3 q t) (y1 q t) (y2 q t) (y3 q t) (x1 u t) (x2 u t) (x3 u t) (y1 u t) (y2 u t) (y3 u t) (D12 q t) (D13 q t));
 w1y : is_derive (vy1 u) t (dacc m2 m3 (y1 q t) (y2 q t) (y3 q t) (x1 q t) (x2 q t) (x3 q t) (y1 u t) (y2 u t) (y3 u t) (x1 u t) (x2 u t) (x3 u t) (D12 q t) (D13 q t));
 w2x : is_derive (vx2 u) t (dacc m1 m3 (x2 q t) (x1 q t) (x3 q t) (y2 q t) (y1 q t) (y3 q t) (x2 u t) (x1 u t) (x3 u t) (y2 u t) (y1 u t) (y3 u t) (D12 q t) (D23 q t));
 w2y : is_derive (vy2 u) t (dacc m1 m3 (y2 q t) (y1 q t) (y3 q t) (x2 q t) (x1 q t) (x3 q t) (y2 u t) (y1 u t) (y3 u t) (x2 u t) (x1 u t) (x3 u t) (D12 q t) (D23 q t));
 w3x : is_derive (vx3 u) t (dacc m1 m2 (x3 q t) (x1 q t) (x2 q t) (y3 q t) (y1 q t) (y2 q t) (x3 u t) (x1 u t) (x2 u t) (y3 u t) (y1 u t) (y2 u t) (D13 q t) (D23 q t));
 w3y : is_derive (vy3 u) t (dacc m1 m2 (y3 q t) (y1 q t) (y2 q t) (x3 q t) (x1 q t) (x2 q t) (y3 u t) (y1 u t) (y2 u t) (x3 u t) (x1 u t) (x2 u t) (D13 q t) (D23 q t)) }.
(* a check of dtir: it is the derivative of X/d^3 in the direction (dX,dY) *)
Lemma dtir_sens X Y dX dY : 0<X^2+Y^2 -> is_derive (fun e => (X+e*dX)/(sqrt ((X+e*dX)^2+(Y+e*dY)^2))^3) 0 (dtir X Y dX dY (sqrt (X^2+Y^2))).
Proof. intro H. pose proof (sqrt_lt_R0 _ H) as S. pose proof (sqrt_sqrt _ (Rlt_le _ _ H)) as Q. auto_derive.
 - replace (X+0*dX) with X by ring. replace (Y+0*dY) with Y by ring. replace (X*(X*1)+Y*(Y*1)) with (X^2+Y^2) by ring. split; auto. split; auto. apply Rgt_not_eq. assert (0<sqrt (X^2+Y^2)*sqrt (X^2+Y^2)) by nra. nra.
 - replace (X+0*dX) with X by ring. replace (Y+0*dY) with Y by ring. replace (X*(X*1)+Y*(Y*1)) with (X^2+Y^2) by ring. set (d := sqrt (X^2+Y^2)) in *. unfold dtir. field. lra. Qed.
(* the complex number a+ib is a (Floquet) multiplier of the motion q of period T: the linearized equation has a complex solution u+iv, not zero, which is multiplied by a+ib after each period *)
Definition times_per_period (T a b:R) (u v:motion) (f:motion->R->R) := forall t, f u (t+T) = a*f u t-b*f v t /\ f v (t+T) = b*f u t+a*f v t.
Definition zero_state (u:motion) (t:R) := (x1 u t = 0 /\ y1 u t = 0 /\ x2 u t = 0 /\ y2 u t = 0 /\ x3 u t = 0 /\ y3 u t = 0) /\ (vx1 u t = 0 /\ vy1 u t = 0 /\ vx2 u t = 0 /\ vy2 u t = 0 /\ vx3 u t = 0 /\ vy3 u t = 0).
Definition multiplier (m1 m2 m3:R) (q:motion) (T a b:R) := exists u v, (forall t, variation m1 m2 m3 q u t) /\ (forall t, variation m1 m2 m3 q v t) /\ (exists t, ~(zero_state u t /\ zero_state v t)) /\
 (times_per_period T a b u v x1 /\ times_per_period T a b u v y1 /\ times_per_period T a b u v x2 /\ times_per_period T a b u v y2 /\ times_per_period T a b u v x3 /\ times_per_period T a b u v y3) /\
 (times_per_period T a b u v vx1 /\ times_per_period T a b u v vy1 /\ times_per_period T a b u v vx2 /\ times_per_period T a b u v vy2 /\ times_per_period T a b u v vx3 /\ times_per_period T a b u v vy3).
