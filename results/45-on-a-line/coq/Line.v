(* Three bodies on a line : the algebra used in the proof that almost every motion ends with an escape.
   Masses : m1 = 1-al, m2 = al, m3 = be. rho1 = x2-x1, rho2 = x3-x2, R = rho2 + m1 rho1. *)
Require Import Reals Lra Lia Psatz.
Open Scope R_scope.

(* ---------- 1. attraction of two bodies seen from a third one : convexity ---------- *)
(* a/r^2 + b/s^2 >= 1/(a r + b s)^2, a+b=1 *)
Lemma attraction_convex : forall a b r s, 0 <= a -> 0 <= b -> a + b = 1 -> 0 < r -> 0 < s ->
  1 / (a*r+b*s)^2 <= a / r^2 + b / s^2.
Proof.
intros a b r s Ha Hb Hab Hr Hs. assert (Hz : 0 < a*r+b*s). { destruct (Rle_lt_or_eq_dec 0 a Ha) as [H|H]. assert (0 < a*r) by (apply Rmult_lt_0_compat; lra). assert (0 <= b*s) by (apply Rmult_le_pos; lra). lra. rewrite <- H. replace b with 1 by lra. lra. }
assert (T : forall x y, 0 < x -> 0 < y -> 1/x^2 >= 1/y^2 - 2*(x-y)/y^3).
{ intros x y Hx Hy. assert (E : 1/x^2 - (1/y^2 - 2*(x-y)/y^3) = (x-y)^2*(2*x+y)/(x^2*y^3)) by (field; lra).
  assert (0 <= (x-y)^2*(2*x+y)/(x^2*y^3)). { apply Rmult_le_pos. apply Rmult_le_pos. apply pow2_ge_0. lra. left. apply Rinv_0_lt_compat. apply Rmult_lt_0_compat; apply pow_lt; lra. } lra. }
set (z := a*r+b*s) in *. pose proof (T r z Hr Hz) as T1. pose proof (T s z Hs Hz) as T2.
assert (E : a/r^2+b/s^2 = a*(1/r^2)+b*(1/s^2)) by (field; lra). rewrite E.
assert (F : 1/z^2 = a*(1/z^2 - 2*(r-z)/z^3)+b*(1/z^2 - 2*(s-z)/z^3)).
{ assert (a*(r-z)+b*(s-z) = 0) by (unfold z; replace b with (1-a) by lra; ring).
  transitivity ((a+b)*(1/z^2) - 2*(a*(r-z)+b*(s-z))/z^3). rewrite H, Hab. field. lra. field. lra. }
rewrite F. apply Rplus_le_compat; apply Rmult_le_compat_l; lra.
Qed.

(* ---------- 2. the passage : signs ---------- *)
(* At a collision 2-3, (E,u). State x : derivatives (Ey,Ev,uy,uv) in the two directions ; reversed exit x* : (Ey',...) at (E,-u).
   th = u/2 (any number). The cones are complementary, so the derivative of the passage has four entries of the sign of 1/det*. *)
Section Passage.
Variables th a b c d a' b' c' d' : R.   (* a=Ey b=Ev c=uy d=uv ; primes : reversed exit *)
Hypothesis X1 : a - th*c < 0. Hypothesis X2 : b - th*d < 0.
Hypothesis X3 : c + th*a < 0. Hypothesis X4 : d + th*b < 0.
Hypothesis Y1 : a' + th*c' < 0. Hypothesis Y2 : b' + th*d' < 0.
Hypothesis Y3 : c' - th*a' < 0. Hypothesis Y4 : d' - th*b' < 0.
(* entries of R (DH')^{-1} J DH times det' *)
Lemma num11 : 0 < d'*a + b'*c.
Proof.
assert (I : (1+th^2)*(d'*a+b'*c) = (-(d'-th*b'))*(-(a-th*c)) + (-(b'+th*d'))*(-(c+th*a))) by ring.
assert (0 < (-(d'-th*b'))*(-(a-th*c)) + (-(b'+th*d'))*(-(c+th*a))) by nra.
apply Rmult_lt_reg_l with (1+th^2). nra. rewrite I. lra.
Qed.
Lemma num12 : 0 < d'*b + b'*d.
Proof.
assert (I : (1+th^2)*(d'*b+b'*d) = (-(d'-th*b'))*(-(b-th*d)) + (-(b'+th*d'))*(-(d+th*b))) by ring.
assert (0 < (-(d'-th*b'))*(-(b-th*d)) + (-(b'+th*d'))*(-(d+th*b))) by nra.
apply Rmult_lt_reg_l with (1+th^2). nra. rewrite I. lra.
Qed.
Lemma num21 : 0 < c'*a + a'*c.
Proof.
assert (I : (1+th^2)*(c'*a+a'*c) = (-(c'-th*a'))*(-(a-th*c)) + (-(a'+th*c'))*(-(c+th*a))) by ring.
assert (0 < (-(c'-th*a'))*(-(a-th*c)) + (-(a'+th*c'))*(-(c+th*a))) by nra.
apply Rmult_lt_reg_l with (1+th^2). nra. rewrite I. lra.
Qed.
Lemma num22 : 0 < c'*b + a'*d.
Proof.
assert (I : (1+th^2)*(c'*b+a'*d) = (-(c'-th*a'))*(-(b-th*d)) + (-(a'+th*c'))*(-(d+th*b))) by ring.
assert (0 < (-(c'-th*a'))*(-(b-th*d)) + (-(a'+th*c'))*(-(d+th*b))) by nra.
apply Rmult_lt_reg_l with (1+th^2). nra. rewrite I. lra.
Qed.
(* the passage : (dy',dv') with DH'(dy',-dv') = (dE,-du), i.e. a' y' - b' v' = dE , c' y' - d' v' = -du *)
Theorem passage_signs : forall y v y' v', a'*d'-b'*c' < 0 -> 0 <= y -> 0 <= v -> 0 < y+v ->
  a'*y' - b'*v' = a*y+b*v -> c'*y' - d'*v' = -(c*y+d*v) -> y' < 0 /\ v' < 0.
Proof.
intros y v y' v' D Hy Hv Hp E1 E2.
assert (Y : (a'*d'-b'*c')*y' = (d'*a+b'*c)*y+(d'*b+b'*d)*v).
{ transitivity (d'*(a'*y'-b'*v') - b'*(c'*y'-d'*v')). ring. rewrite E1, E2. ring. }
assert (V : (a'*d'-b'*c')*v' = (c'*a+a'*c)*y+(c'*b+a'*d)*v).
{ transitivity (c'*(a'*y'-b'*v') - a'*(c'*y'-d'*v')). ring. rewrite E1, E2. ring. }
pose proof num11; pose proof num12; pose proof num21; pose proof num22.
assert (P1 : 0 < (d'*a+b'*c)*y+(d'*b+b'*d)*v) by (destruct (Rle_lt_or_eq_dec 0 y Hy); nra).
assert (P2 : 0 < (c'*a+a'*c)*y+(c'*b+a'*d)*v) by (destruct (Rle_lt_or_eq_dec 0 y Hy); nra).
split; nra.
Qed.
End Passage.

(* ---------- 3. matrices with entries of one sign stretch dy.dv ---------- *)
Theorem stretch : forall a b c d p q, 0 <= a -> 0 <= b -> 0 <= c -> 0 <= d -> a*d-b*c = 1 -> 0 <= p -> 0 <= q ->
  (1+2*(b*c))*(p*q) <= (a*p+b*q)*(c*p+d*q).
Proof.
intros. replace ((a*p+b*q)*(c*p+d*q)) with (a*c*p^2+b*d*q^2+(a*d+b*c)*(p*q)) by ring.
replace (a*d+b*c) with (1+2*(b*c)) by lra.
assert (0 <= a*c*p^2) by (repeat apply Rmult_le_pos; try lra; apply pow2_ge_0).
assert (0 <= b*d*q^2) by (repeat apply Rmult_le_pos; try lra; apply pow2_ge_0). lra.
Qed.
Theorem stretch_neg : forall a b c d p q, a <= 0 -> b <= 0 -> c <= 0 -> d <= 0 -> a*d-b*c = 1 -> 0 <= p -> 0 <= q ->
  (1+2*(b*c))*(p*q) <= (a*p+b*q)*(c*p+d*q).
Proof.
intros. pose proof (stretch (-a) (-b) (-c) (-d) p q) as S. replace (-b*-c) with (b*c) in S by ring.
replace ((-a*p+-b*q)*(-c*p+-d*q)) with ((a*p+b*q)*(c*p+d*q)) in S by ring. apply S; try lra.
Qed.

(* ---------- 4. escape, first criterion ---------- *)
(* potential felt by body 3, as a function of rho1=r : m1/(R+al r)+al/(R-m1 r), and the attraction, grow with r *)
Lemma potential_grows : forall al r l R, 0 <= al <= 1 -> 0 <= r <= l -> (1-al)*l < R ->
  (1-al)/(R+al*r)+al/(R-(1-al)*r) <= (1-al)/(R+al*l)+al/(R-(1-al)*l).
Proof.
intros al r l R Ha Hr HR. assert (A : 0 < R) by nra. assert (B : 0 < R-(1-al)*l) by lra.
assert (C : 0 < R-(1-al)*r) by nra. assert (D : 0 < R+al*r) by nra. assert (E : 0 < R+al*l) by nra.
assert (I : (1-al)/(R+al*l)+al/(R-(1-al)*l) - ((1-al)/(R+al*r)+al/(R-(1-al)*r)) =
  al*(1-al)*(l-r)*(1/((R-(1-al)*l)*(R-(1-al)*r)) - 1/((R+al*l)*(R+al*r)))) by (field; lra).
assert (J : 1/((R+al*l)*(R+al*r)) <= 1/((R-(1-al)*l)*(R-(1-al)*r))).
{ unfold Rdiv. rewrite !Rmult_1_l. apply Rinv_le_contravar. apply Rmult_lt_0_compat; lra. apply Rmult_le_compat; nra. }
assert (0 <= al*(1-al)*(l-r)) by (repeat apply Rmult_le_pos; lra).
assert (0 <= al*(1-al)*(l-r)*(1/((R-(1-al)*l)*(R-(1-al)*r)) - 1/((R+al*l)*(R+al*r)))) by (apply Rmult_le_pos; lra). lra.
Qed.
Lemma attraction_grows : forall al r l R, 0 <= al <= 1 -> 0 <= r <= l -> (1-al)*l < R ->
  (1-al)/(R+al*r)^2+al/(R-(1-al)*r)^2 <= (1-al)/(R+al*l)^2+al/(R-(1-al)*l)^2.
Proof.
intros al r l R Ha Hr HR. assert (A : 0 < R) by nra. assert (B : 0 < R-(1-al)*l) by lra.
assert (C : 0 < R-(1-al)*r) by nra. assert (D : 0 < R+al*r) by nra. assert (E : 0 < R+al*l) by nra.
set (p := R-(1-al)*l) in *. set (q := R-(1-al)*r) in *. set (s := R+al*r) in *. set (t := R+al*l) in *.
assert (Q : q-p = (1-al)*(l-r)) by (unfold q, p; ring). assert (S : t-s = al*(l-r)) by (unfold t, s; ring).
assert (pq : p <= q) by nra. assert (qs : q <= s) by (unfold q, s; nra). assert (st : s <= t) by nra.
assert (I : (1-al)/t^2+al/p^2 - ((1-al)/s^2+al/q^2) = al*((q-p)*(q+p)/(p^2*q^2)) - (1-al)*((t-s)*(t+s)/(s^2*t^2))) by (field; repeat split; lra).
rewrite Q, S in I.
assert (J : (t+s)/(s^2*t^2) <= (q+p)/(p^2*q^2)).
{ assert (K1 : (t+s)/(s^2*t^2) = /(s^2*t) + /(s*t^2)) by (field; split; lra).
  assert (K2 : (q+p)/(p^2*q^2) = /(p^2*q) + /(p*q^2)) by (field; split; lra). rewrite K1, K2.
  assert (0 < p^2*q) by (apply Rmult_lt_0_compat; [apply pow_lt|]; lra). assert (0 < p*q^2) by (apply Rmult_lt_0_compat; [|apply pow_lt]; lra).
  apply Rplus_le_compat; apply Rinv_le_contravar; try assumption.
  apply Rmult_le_compat; try lra. apply pow2_ge_0. apply pow_incr; lra.
  apply Rmult_le_compat; try lra. apply pow2_ge_0. apply pow_incr; lra. }
assert (M : 0 <= al*(1-al)*(l-r)) by (repeat apply Rmult_le_pos; lra).
assert (T : al*((1-al)*(l-r)*(q+p)/(p^2*q^2)) - (1-al)*(al*(l-r)*(t+s)/(s^2*t^2)) = al*(1-al)*(l-r)*((q+p)/(p^2*q^2)-(t+s)/(s^2*t^2))) by (field; repeat split; lra).
assert (0 <= al*(1-al)*(l-r)*((q+p)/(p^2*q^2)-(t+s)/(s^2*t^2))) by (apply Rmult_le_pos; lra). lra.
Qed.

(* ---------- 5. escape, second criterion ---------- *)
(* rho1^(3/2) grows at most at the speed 3/sqrt2 ; written with cubes : a = rho1^(3/2) at the start, t the time, R >= r + c t *)
Lemma criterion2 : forall th r c a t, 0 < th -> 0 < r -> 0 < c -> 0 <= a -> a^2 <= th^3*r^3 -> 2 < c^2*th^3*r -> 0 <= t ->
  (a+3/sqrt 2*t)^2 <= th^3*(r+c*t)^3.
Proof.
intros th r c a t Hth HR Hc Ha Ha2 H Ht.
assert (S2 : 0 < sqrt 2) by (apply sqrt_lt_R0; lra). assert (Sq : sqrt 2*sqrt 2 = 2) by (apply sqrt_sqrt; lra).
set (k := 3/sqrt 2). assert (K : k^2 = 9/2). { unfold k. field_simplify. replace (sqrt 2^2) with 2 by (rewrite <- Sq at 1; ring). lra. lra. }
assert (K0 : 0 < k) by (unfold k; apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]).
set (T := th^3) in *. assert (HT : 0 < T) by (unfold T; apply pow_lt; lra).
(* a k <= (3/2) T r^2 c : compare the squares *)
assert (P1 : 0 <= a*k) by (apply Rmult_le_pos; lra).
assert (P2 : 0 <= 3/2*(T*r^2*c)). { assert (0 <= T*r^2) by (apply Rmult_le_pos; [lra|apply pow2_ge_0]). assert (0 <= T*r^2*c) by (apply Rmult_le_pos; lra). lra. }
assert (P : 0 < T*r^3) by (apply Rmult_lt_0_compat; [lra|apply pow_lt; lra]).
assert (A : a*k <= 3/2*(T*r^2*c)).
{ apply Rsqr_incr_0; try assumption. unfold Rsqr. replace (a*k*(a*k)) with (a^2*k^2) by ring. rewrite K.
  replace (3/2*(T*r^2*c)*(3/2*(T*r^2*c))) with (9/4*((T*r^3)*(c^2*T*r))) by field.
  assert (2*(T*r^3) <= (T*r^3)*(c^2*T*r)) by (rewrite Rmult_comm; apply Rmult_le_compat_l; lra). lra. }
assert (B : 9/2 <= 3*(T*r*c^2)) by nra.
replace ((a+k*t)^2) with (a^2+2*(a*k)*t+k^2*t^2) by ring. rewrite K.
replace (T*(r+c*t)^3) with (T*r^3+3*(T*r^2*c)*t+3*(T*r*c^2)*t^2+T*(c*t)^3) by ring.
assert (0 <= T*(c*t)^3) by (apply Rmult_le_pos; [lra|apply pow_le; apply Rmult_le_pos; lra]).
assert (2*(a*k)*t <= 3*(T*r^2*c)*t) by (apply Rmult_le_compat_r; lra).
assert (9/2*t^2 <= 3*(T*r*c^2)*t^2) by (apply Rmult_le_compat_r; [apply pow2_ge_0|lra]). lra.
Qed.
(* a body 3 which starts at the distance 1 (collision of 1 and 2) with a speed >= 3.5 leaves : criterion 2 with theta = 0.6 *)
Lemma fast_body_leaves : forall al be v, 0 <= al <= 1/11 -> 0 <= be <= al/10 -> 7/2 <= v ->
  1 < (v^2/2-(1+be)*((1-al)+al/(1-(1-al)*(6/10))^2))*(6/10)^3.
Proof.
intros al be v Ha Hb Hv. assert (D : 4/10 <= 1-(1-al)*(6/10)) by lra.
assert (D2 : (1-(1-al)*(6/10)) = 4/10+6/10*al) by field. rewrite D2.
assert (I : al/(4/10+6/10*al)^2 <= 11/25).
{ apply Rmult_le_reg_r with ((4/10+6/10*al)^2). apply pow_lt; lra. unfold Rdiv at 1. rewrite Rmult_assoc, Rinv_l. nra. apply pow_nonzero; lra. }
assert (I0 : 0 <= al/(4/10+6/10*al)^2) by (apply Rmult_le_pos; [lra|left; apply Rinv_0_lt_compat; apply pow_lt; lra]).
assert (0 <= (1-al)+al/(4/10+6/10*al)^2 <= 1+11/25) by lra.
assert ((1+be)*((1-al)+al/(4/10+6/10*al)^2) <= (1+1/110)*(1+11/25)) by (apply Rmult_le_compat; lra).
assert (49/4 <= v^2) by nra. lra.
Qed.

(* ---------- 6. one meeting at a time ---------- *)
(* k meetings (E i,u i), i<k, before the next collision of 1 and 2 ; u decreases. Statement (B) for the state and for the reversed exit. *)
Theorem one_meeting : forall (S : R -> R) (E u : nat -> R) (k : nat), (forall e, 0 <= S e) -> (0 < k)%nat ->
  (forall i, (Datatypes.S i < k)%nat -> u (Datatypes.S i) < u i) ->
  u 0%nat <= S (E 0%nat) -> (u 0%nat < - S (E 0%nat) \/ k = 1%nat) ->
  - u (k-1)%nat <= S (E (k-1)%nat) -> (- u (k-1)%nat < - S (E (k-1)%nat) \/ k = 1%nat) ->
  k = 1%nat /\ - S (E 0%nat) <= u 0%nat <= S (E 0%nat).
Proof.
intros S E u k HS Hk Hd B1 B2 B3 B4.
assert (M : forall i, (i < k)%nat -> u i <= u 0%nat).
{ induction i; intros Hi. lra. pose proof (Hd i Hi). assert (u i <= u 0%nat) by (apply IHi; lia). lra. }
assert (K1 : k = 1%nat).
{ destruct B2 as [B2|B2]; [|exact B2]. destruct B4 as [B4|B4]; [|exact B4].
  pose proof (M (k-1)%nat ltac:(lia)). pose proof (HS (E 0%nat)). pose proof (HS (E (k-1)%nat)). lra. }
split. exact K1. subst k. replace (1-1)%nat with 0%nat in B3 by lia. lra.
Qed.

(* ---------- 7. length of an increasing curve : sum of sqrt(dy dv) <= sqrt(Dy Dv) ---------- *)
Lemma length2 : forall a b c d, 0 <= a -> 0 <= b -> 0 <= c -> 0 <= d -> sqrt (a*b)+sqrt (c*d) <= sqrt ((a+c)*(b+d)).
Proof.
intros a b c d Ha Hb Hc Hd. assert (P : 0 <= a*b) by (apply Rmult_le_pos; lra). assert (Q : 0 <= c*d) by (apply Rmult_le_pos; lra).
apply Rsqr_incr_0. 2: apply Rplus_le_le_0_compat; apply sqrt_pos. 2: apply sqrt_pos.
rewrite Rsqr_sqrt by (apply Rmult_le_pos; lra). unfold Rsqr.
replace ((sqrt (a*b)+sqrt (c*d))*(sqrt (a*b)+sqrt (c*d))) with (sqrt (a*b)*sqrt (a*b)+sqrt (c*d)*sqrt (c*d)+2*(sqrt (a*b)*sqrt (c*d))) by ring.
rewrite !sqrt_sqrt by assumption. rewrite <- sqrt_mult by assumption.
replace (a*b*(c*d)) with ((a*d)*(b*c)) by ring. rewrite sqrt_mult by (apply Rmult_le_pos; lra).
pose proof (sqrt_sqrt (a*d) ltac:(apply Rmult_le_pos; lra)). pose proof (sqrt_sqrt (b*c) ltac:(apply Rmult_le_pos; lra)).
pose proof (pow2_ge_0 (sqrt (a*d)-sqrt (b*c))). nra.
Qed.
Fixpoint somme (l : list (R*R)) : R := match l with nil => 0 | cons p q => sqrt (fst p*snd p) + somme q end.
Fixpoint sy (l : list (R*R)) : R := match l with nil => 0 | cons p q => fst p + sy q end.
Fixpoint sv (l : list (R*R)) : R := match l with nil => 0 | cons p q => snd p + sv q end.
Theorem length_bound : forall l, (forall p, List.In p l -> 0 <= fst p /\ 0 <= snd p) -> 0 <= sy l /\ 0 <= sv l /\ somme l <= sqrt (sy l*sv l).
Proof.
induction l as [|p q IH]; intros H; simpl. rewrite Rmult_0_l, sqrt_0. lra.
destruct (H p (or_introl eq_refl)) as [H1 H2]. destruct IH as (I1 & I2 & I3). intros r Hr. apply H. right. exact Hr.
repeat split; try lra. eapply Rle_trans. apply Rplus_le_compat_l. exact I3. apply length2; assumption.
Qed.
Print Assumptions passage_signs. Print Assumptions one_meeting. Print Assumptions criterion2. Print Assumptions fast_body_leaves. Print Assumptions length_bound. Print Assumptions attraction_convex.
