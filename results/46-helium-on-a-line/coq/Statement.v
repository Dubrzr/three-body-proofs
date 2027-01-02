(* The classical helium atom on a line : what is proved. Only the real numbers and Coquelicot are needed to read this file. *)
From Coq Require Import Reals ZArith. From Coquelicot Require Import Coquelicot. Open Scope R_scope.

(* Two electrons on the two sides of a nucleus, at the distances R1 t and R2 t from it at time t.
   A : attraction by the nucleus. B : repulsion between the electrons. E : energy. In atomic units A = Z and B = 1. *)
Definition motion (A B E : R) (R1 R2 : R -> R) : Prop :=
  (* the distances are continuous, never negative, and never both zero : no triple collision, at any time *)
  (forall t, continuous R1 t /\ continuous R2 t) /\
  (forall t, 0 <= R1 t /\ 0 <= R2 t /\ 0 < R1 t + R2 t) /\
  (* Newton's equation for an electron, whenever this electron is not at the nucleus *)
  (forall t, 0 < R1 t -> ex_derive R1 t /\ is_derive (Derive R1) t (- (A/R1 t^2) + B/(R1 t+R2 t)^2)) /\
  (forall t, 0 < R2 t -> ex_derive R2 t /\ is_derive (Derive R2) t (- (A/R2 t^2) + B/(R1 t+R2 t)^2)) /\
  (* the energy, also after the hits : an electron which hits the nucleus bounces with the same energy *)
  (forall t, 0 < R1 t -> 0 < R2 t -> Derive R1 t^2/2 + Derive R2 t^2/2 - A/R1 t - A/R2 t + B/(R1 t+R2 t) = E) /\
  (* an electron does not stay at the nucleus *)
  (forall t, exists d, 0 < d /\ forall u, 0 < Rabs (u-t) < d -> 0 < R1 u /\ 0 < R2 u).
Definition helium (Z E : R) (R1 R2 : R -> R) : Prop := motion Z 1 E R1 R2.

(* No electron leaves, neither in the future nor in the past. *)
Definition bound (R1 R2 : R -> R) : Prop := (~ is_lim R1 p_infty p_infty /\ ~ is_lim R2 p_infty p_infty) /\ (~ is_lim R1 m_infty p_infty /\ ~ is_lim R2 m_infty p_infty).

(* All the hits are made at the times T k, in this order ; the hit number k is made by the electron 1 if c k = true, by the electron 2 if c k = false. *)
Definition hits (c : Z -> bool) (R1 R2 : R -> R) (T : Z -> R) : Prop :=
  (forall k, T k < T (k+1)%Z) /\ (forall t, R1 t = 0 \/ R2 t = 0 <-> exists k, t = T k) /\ (forall k, if c k then R1 (T k) = 0 else R2 (T k) = 0).
(* Both electrons appear infinitely many times on each side. *)
Definition both (c : Z -> bool) : Prop := forall (n : Z) (b : bool), (exists k, (n <= k)%Z /\ c k = b) /\ (exists k, (k <= n)%Z /\ c k = b).

Definition theorem1 : Prop := forall Z E : R, 2 <= Z -> E < 0 ->
  (* every bound motion follows a list in which both electrons appear infinitely many times on each side *)
  (forall R1 R2, helium Z E R1 R2 -> bound R1 R2 -> exists c T, both c /\ hits c R1 R2 T) /\
  (* every such list is followed by a bound motion *)
  (forall c, both c -> exists R1 R2 T, helium Z E R1 R2 /\ bound R1 R2 /\ hits c R1 R2 T) /\
  (* and by only one, up to the origin of time *)
  (forall c R1 R2 T S1 S2 T', both c -> helium Z E R1 R2 -> hits c R1 R2 T -> helium Z E S1 S2 -> hits c S1 S2 T' ->
     exists tau, (forall t, S1 (t+tau) = R1 t /\ S2 (t+tau) = R2 t) /\ forall k, T' k = T k + tau).

(* ---------- from one hit to the next ---------- *)
(* The electron at the distance g, with the speed g1, is at time t in the state x = (distance, speed), with a negative energy in the field of the nucleus. *)
Definition in_state (A : R) (g g1 : R -> R) (t : R) (x : R*R) : Prop := 0 < g t /\ continuous g1 t /\ g1 t^2/2 - A/g t < 0 /\ x = (g t, g1 t).
(* A flight : at time 0 an electron (distance f, speed f1) leaves the nucleus and the other one (distance g, speed g1) is in the state x.
   The next hit is at time tau. If s = true the first electron comes back ; if s = false the other one arrives. Then x' is the state of the electron which is not at the nucleus. *)
Definition flight (A B E : R) (s : bool) (x x' : R*R) : Prop := exists (tau : R) (f g f1 g1 : R -> R), 0 < tau /\
  (forall t, 0 <= t <= tau -> continuous f t /\ continuous g t) /\
  (forall t, 0 < t < tau -> 0 < f t /\ 0 < g t /\
     is_derive f t (f1 t) /\ is_derive f1 t (- (A/f t^2) + B/(f t+g t)^2) /\ is_derive g t (g1 t) /\ is_derive g1 t (- (A/g t^2) + B/(f t+g t)^2) /\
     f1 t^2/2 - A/f t < 0 /\ g1 t^2/2 - A/g t < 0 /\ f1 t^2/2 + g1 t^2/2 - A/f t - A/g t + B/(f t+g t) = E) /\
  f 0 = 0 /\ in_state A g g1 0 x /\ (if s then f tau = 0 /\ in_state A g g1 tau x' else g tau = 0 /\ in_state A f f1 tau x').
Fixpoint chain (A B E : R) (l : list bool) (x y : R*R) : Prop := match l with nil => x = y | cons s l => exists x', flight A B E s x x' /\ chain A B E l x' y end.
(* number of changes of electron *)
Fixpoint changes (l : list bool) : nat := match l with nil => O | cons s l => if s then changes l else S (changes l) end.
(* the state at the hit number k : distance and speed of the electron which is not at the nucleus *)
Definition at_hit (c : Z -> bool) (R1 R2 : R -> R) (T : Z -> R) (k : Z) : R*R := if c k then (R2 (T k), Derive R2 (T k)) else (R1 (T k), Derive R1 (T k)).
(* a curve of states through x, with the speed (a,b) *)
Definition curve (g : R -> R*R) (x : R*R) (a b : R) : Prop := g 0 = x /\ is_derive (fun t => fst (g t)) 0 a /\ is_derive (fun t => snd (g t)) 0 b.
(* the quadratic form, on the perturbations (a,b) of the state (r,v) *)
Definition qf (Z : R) (x : R*R) (a b : R) : R := ((Z-3/10)*a + fst x^2*snd x*b)*b.

Definition theorem2 : Prop := forall Z E : R, 2 <= Z -> E < 0 ->
  (* a bound motion is a chain of flights *)
  (forall c R1 R2 T, both c -> helium Z E R1 R2 -> hits c R1 R2 T -> forall k, flight Z 1 E (Bool.eqb (c k) (c (k+1)%Z)) (at_hit c R1 R2 T k) (at_hit c R1 R2 T (k+1)%Z)) /\
  (* the end of a chain depends only on its start *)
  (forall l x y y', chain Z 1 E l x y -> chain Z 1 E l x y' -> y = y') /\
  (* it is differentiable, its derivative is a matrix of determinant 1, and the quadratic form grows at each change of electron ;
     if the chain is closed, for instance along a periodic motion, the eigenvalues L and 1/L are real and far from 1 *)
  (forall l x y, chain Z 1 E l x y -> exists m11 m12 m21 m22, m11*m22 - m12*m21 = 1 /\
     (forall g a b, curve g x a b -> exists G, (exists d, 0 < d /\ forall t, Rabs t < d -> chain Z 1 E l (g t) (G t)) /\ curve G y (m11*a+m12*b) (m21*a+m22*b)) /\
     (forall a b, 0 <= (Z-3/10)*a + fst x^2*snd x*b -> 0 <= b -> (1+1/(10*Z))^(changes l)*qf Z x a b <= qf Z y (m11*a+m12*b) (m21*a+m22*b)) /\
     (l <> nil -> x = y -> exists L, L <> 0 /\ L + /L = m11 + m22 /\ (1+1/(10*Z))^(changes l) <= L^2)).
