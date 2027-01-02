(* The function of a pair of stars, T(d) = (a.d + mu)/|d|^3 + nu/|d| - e |d|^2/2, near a point c :
   second order Taylor formula, with an explicit bound of the remainder. *)
From Coq Require Import Reals Lra Lia.
From Coquelicot Require Import Coquelicot.
Open Scope R_scope.

(* ---------- 1. comparison : a function whose third derivative is >= 0 ---------- *)
Lemma incr (f f' : R -> R) : (forall t, 0 <= t <= 1 -> is_derive f t (f' t)) -> (forall t, 0 <= t <= 1 -> 0 <= f' t) -> forall t, 0 <= t <= 1 -> f 0 <= f t.
Proof.
intros D P t Ht. destruct (Req_dec t 0) as [->|N]; [lra|].
destruct (MVT_gen f 0 t f') as (c & Hc & E).
- intros x Hx. rewrite Rmin_left, Rmax_right in Hx by lra. apply D. lra.
- intros x Hx. rewrite Rmin_left, Rmax_right in Hx by lra. apply continuity_pt_filterlim, (ex_derive_continuous f). exists (f' x). apply D. lra.
- rewrite Rmin_left, Rmax_right in Hc by lra. assert (0 <= f' c) by (apply P; lra). assert (0 <= f' c*(t - 0)) by (apply Rmult_le_pos; lra). lra.
Qed.
Lemma third (f f1 f2 f3 : R -> R) : (forall t, 0 <= t <= 1 -> is_derive f t (f1 t) /\ is_derive f1 t (f2 t) /\ is_derive f2 t (f3 t)) -> (forall t, 0 <= t <= 1 -> 0 <= f3 t) ->
  f 0 + f1 0 + f2 0/2 <= f 1.
Proof.
intros D P.
assert (H2 : forall t, 0 <= t <= 1 -> f2 0 <= f2 t) by (apply (incr f2 f3); [intros; now apply D|exact P]).
assert (H1 : forall t, 0 <= t <= 1 -> f1 0 + t*f2 0 <= f1 t).
{ intros t Ht. assert (Q := incr (fun t => f1 t - t*f2 0) (fun t => f2 t - f2 0)). cbv beta in Q. enough (f1 0 - 0*f2 0 <= f1 t - t*f2 0) by lra. apply Q; [|intros u Hu; assert (K := H2 u Hu); lra|exact Ht].
  intros u Hu. destruct (D u Hu) as (_ & D1 & _). apply (is_derive_minus f1 (fun t => t*f2 0) u (f2 u) (f2 0)); [exact D1|]. auto_derive; [exact I|ring]. }
assert (Q := incr (fun t => f t - t*f1 0 - t*t/2*f2 0) (fun t => f1 t - f1 0 - t*f2 0)). cbv beta in Q. enough (f 0 - 0*f1 0 - 0*0/2*f2 0 <= f 1 - 1*f1 0 - 1*1/2*f2 0) by lra.
apply Q; [|intros u Hu; assert (K := H1 u Hu); lra|lra].
intros u Hu. destruct (D u Hu) as (D0 & _ & _).
apply (is_derive_minus (fun t => f t - t*f1 0) (fun t => t*t/2*f2 0) u (f1 u - f1 0) (u*f2 0)); [|auto_derive; [exact I|field]].
apply (is_derive_minus f (fun t => t*f1 0) u (f1 u) (f1 0)); [exact D0|auto_derive; [exact I|ring]].
Qed.

Lemma abs_sq E M : 0 <= M -> E*E <= M*M -> - M <= E <= M.
Proof. intros H K. split; nra. Qed.

(* ---------- 2. the three bounds on the third derivative, for a unit vector (x, y) ---------- *)
Section Bounds.
Variables x y xi et a1 a2 q c : R.
Hypothesis un : x*x + y*y = 1.
Hypothesis Q : q = xi*xi + et*et.
Hypothesis Cc : c = x*xi + y*et.
Let g := x*et - y*xi.
Lemma q_cg : q = c*c + g*g.
Proof. unfold g. rewrite Cc, Q. transitivity ((x*x + y*y)*(xi*xi + et*et)); [rewrite un; ring|ring]. Qed.
Lemma q0 : 0 <= q. Proof. rewrite Q. nra. Qed.
Lemma bound_nu : (9*q*c - 15*c*c*c)*(9*q*c - 15*c*c*c) <= 36*(q*q*q).
Proof. assert (E := q_cg). assert (P := q0). apply Rminus_le. replace (_ - _) with (- (g*g*(225*(c*c*c*c) - 45*(c*c)*q + 36*(q*q)))) by (rewrite E; ring).
enough (0 <= g*g*(225*(c*c*c*c) - 45*(c*c)*q + 36*(q*q))) by lra. apply Rmult_le_pos; [nra|]. replace (225*(c*c*c*c) - 45*(c*c)*q + 36*(q*q)) with ((15*(c*c) - 3/2*q)*(15*(c*c) - 3/2*q) + 135/4*(q*q)) by field. nra. Qed.
Lemma bound_mu : (45*q*c - 105*c*c*c)*(45*q*c - 105*c*c*c) <= 3600*(q*q*q).
Proof. assert (E := q_cg). assert (P := q0). apply Rminus_le. replace (_ - _) with (- (g*g*(11025*(c*c*c*c) + 1575*(c*c)*q + 3600*(q*q)))) by (rewrite E; ring).
enough (0 <= g*g*(11025*(c*c*c*c) + 1575*(c*c)*q + 3600*(q*q))) by lra. apply Rmult_le_pos; [nra|]. assert (0 <= (c*c)*q) by (apply Rmult_le_pos; [nra|exact P]). assert (0 <= (c*c)*(c*c)) by nra. assert (0 <= q*q) by nra. lra. Qed.
Let b := a1*xi + a2*et. Let aa := a1*x + a2*y.
Lemma bound_a : let e := - 9*b*q + 45*b*(c*c) + 45*aa*q*c - 105*aa*(c*c*c) in e*e <= 576*((a1*a1 + a2*a2)*(q*q*q)).
Proof.
intros e. set (ap := a2*x - a1*y). assert (E := q_cg). assert (P := q0).
assert (Eb : b = aa*c + ap*g) by (unfold b, aa, ap, g; rewrite Cc; transitivity ((x*x + y*y)*(a1*xi + a2*et)); [rewrite un; ring|ring]).
assert (Ea : a1*a1 + a2*a2 = aa*aa + ap*ap) by (unfold aa, ap; transitivity ((x*x + y*y)*(a1*a1 + a2*a2)); [rewrite un; ring|ring]).
set (M := 36*c*q - 60*(c*c*c)). set (N := g*(45*(c*c) - 9*q)).
assert (Ee : e = aa*M + ap*N) by (unfold e, M, N; rewrite Eb; ring).
assert (MN : M*M + N*N <= 576*(q*q*q)).
{ apply Rminus_le. replace (_ - _) with (- (g*g*(1575*(c*c*c*c) + 90*(c*c)*q + 495*(q*q)))) by (unfold M, N; rewrite E; ring).
  enough (0 <= g*g*(1575*(c*c*c*c) + 90*(c*c)*q + 495*(q*q))) by lra. apply Rmult_le_pos; [nra|]. assert (0 <= (c*c)*q) by (apply Rmult_le_pos; [nra|exact P]). assert (0 <= (c*c)*(c*c)) by nra. assert (0 <= q*q) by nra. lra. }
rewrite Ee, Ea. apply Rle_trans with ((aa*aa + ap*ap)*(M*M + N*N)).
- assert (0 <= (aa*N - ap*M)*(aa*N - ap*M)) by (assert (Z := Rle_0_sqr (aa*N - ap*M)); exact Z). replace ((aa*aa + ap*ap)*(M*M + N*N)) with ((aa*M + ap*N)*(aa*M + ap*N) + (aa*N - ap*M)*(aa*N - ap*M)) by ring. lra.
- replace (576*((aa*aa + ap*ap)*(q*q*q))) with ((aa*aa + ap*ap)*(576*(q*q*q))) by ring. apply Rmult_le_compat_l; [nra|exact MN].
Qed.
End Bounds.

(* ---------- 3. the derivatives, for any function u with u' = - (d.delta) u^3 ---------- *)
Section Ders.
Variables a1 a2 mu nu e cx cy dx dy : R.
Variable u : R -> R.
Definition mm t := (cx + t*dx)*dx + (cy + t*dy)*dy. Definition AA t := a1*(cx + t*dx) + a2*(cy + t*dy) + mu.
Definition F0 t := AA t*(u t*u t*u t) + nu*u t - e/2*((cx + t*dx)*(cx + t*dx) + (cy + t*dy)*(cy + t*dy)).
Definition F1 t := (a1*dx + a2*dy)*(u t*u t*u t) - 3*AA t*mm t*(u t*u t*u t*u t*u t) - nu*(mm t*(u t*u t*u t)) - e*mm t.
Definition F2 t := - 6*(a1*dx + a2*dy)*mm t*(u t*u t*u t*u t*u t) - 3*AA t*(dx*dx + dy*dy)*(u t*u t*u t*u t*u t) + 15*AA t*(mm t*mm t)*(u t*u t*u t*u t*u t*u t*u t) + nu*(- (dx*dx + dy*dy)*(u t*u t*u t) + 3*(mm t*mm t)*(u t*u t*u t*u t*u t)) - e*(dx*dx + dy*dy).
Definition F3 t := - 9*(a1*dx + a2*dy)*(dx*dx + dy*dy)*(u t*u t*u t*u t*u t) + 45*(a1*dx + a2*dy)*(mm t*mm t)*(u t*u t*u t*u t*u t*u t*u t) + 45*AA t*(dx*dx + dy*dy)*mm t*(u t*u t*u t*u t*u t*u t*u t) - 105*AA t*(mm t*mm t*mm t)*(u t*u t*u t*u t*u t*u t*u t*u t*u t)
  + nu*(9*(dx*dx + dy*dy)*mm t*(u t*u t*u t*u t*u t) - 15*(mm t*mm t*mm t)*(u t*u t*u t*u t*u t*u t*u t)).
Lemma ders0 t : is_derive u t (- (mm t*(u t*u t*u t))) -> is_derive F0 t (F1 t) /\ is_derive F1 t (F2 t) /\ is_derive F2 t (F3 t).
Proof.
intros D. assert (E : Derive (fun x : R => u x) t = - (mm t*(u t*u t*u t))) by (apply is_derive_unique; exact D). assert (Ex : ex_derive u t) by (eexists; exact D).
unfold F0, F1, F2, F3, AA, mm in *. split; [|split]; auto_derive; try (repeat split; exact Ex); rewrite E; field.
Qed.
End Ders.
Section Dersv.
Variables an nu mu k : R. Variable v : R -> R.
Definition G t := an*(v t*v t) + Rabs nu*v t + Rabs mu*(v t*v t*v t).
Definition G1 t := 2*an*k*(v t*v t*v t) + Rabs nu*k*(v t*v t) + 3*Rabs mu*k*(v t*v t*v t*v t).
Definition G2 t := 6*an*(k*k)*(v t*v t*v t*v t) + 2*Rabs nu*(k*k)*(v t*v t*v t) + 12*Rabs mu*(k*k)*(v t*v t*v t*v t*v t).
Definition G3 t := 24*an*(k*k*k)*(v t*v t*v t*v t*v t) + 6*Rabs nu*(k*k*k)*(v t*v t*v t*v t) + 60*Rabs mu*(k*k*k)*(v t*v t*v t*v t*v t*v t).
Lemma dG0 t : is_derive v t (k*(v t*v t)) -> is_derive G t (G1 t) /\ is_derive G1 t (G2 t) /\ is_derive G2 t (G3 t).
Proof.
intros D. assert (E : Derive (fun x : R => v x) t = k*(v t*v t)) by (apply is_derive_unique; exact D). assert (Ex : ex_derive v t) by (eexists; exact D).
unfold G, G1, G2, G3. split; [|split]; auto_derive; try (repeat split; exact Ex); rewrite E; ring.
Qed.
End Dersv.

(* ---------- 4. the formula ---------- *)
Definition T (a1 a2 mu nu e x y : R) : R := let p := /sqrt (x*x + y*y) in (a1*x + a2*y + mu)*(p*p*p) + nu*p - e/2*(x*x + y*y).

Section Taylor.
Variables a1 a2 mu nu e cx cy dx dy an k : R.
Let s0 := cx*cx + cy*cy. Let r0 := sqrt s0. Let p := /r0. Let q := dx*dx + dy*dy.
Hypothesis s0_pos : 0 < s0.
Hypothesis k0 : 0 <= k.
Hypothesis qk : q <= k*k.
Hypothesis kr : k < r0.
Hypothesis an0 : 0 <= an.
Hypothesis anl : a1*a1 + a2*a2 <= an*an.
Let X t := cx + t*dx. Let Y t := cy + t*dy. Let s t := X t*X t + Y t*Y t. Let u t := /sqrt (s t).
Let b := a1*dx + a2*dy. Let A t := a1*X t + a2*Y t + mu. Let m t := X t*dx + Y t*dy.
Let w := sqrt q.
Lemma r0_pos : 0 < r0. Proof. now apply sqrt_lt_R0. Qed.
Lemma q_pos : 0 <= q. Proof. unfold q. nra. Qed.
Lemma ww : w*w = q. Proof. apply sqrt_sqrt, q_pos. Qed.
Lemma w0 : 0 <= w. Proof. apply sqrt_pos. Qed.
Lemma wk : w <= k. Proof. assert (A1 := ww). assert (A2 := w0). nra. Qed.
Lemma low_s t : 0 <= t <= 1 -> (r0 - t*k)*(r0 - t*k) <= s t /\ 0 < r0 - t*k.
Proof.
intros Ht. assert (R := r0_pos). assert (W := ww). assert (W0 := w0). assert (WK := wk). assert (RR : r0*r0 = s0) by (apply sqrt_sqrt; lra).
assert (K1 : 0 < r0 - t*k) by (assert (t*k <= 1*k) by (apply Rmult_le_compat_r; lra); lra). split; [|exact K1].
assert (C : - (r0*w) <= cx*dx + cy*dy).
{ apply (abs_sq (cx*dx + cy*dy) (r0*w)); [apply Rmult_le_pos; lra|]. replace (r0*w*(r0*w)) with (s0*q) by (rewrite <- RR, <- W; ring). assert (Z := Rle_0_sqr (cx*dy - cy*dx)). unfold Rsqr in Z. unfold s0, q. lra. }
assert (K2 : t*w <= t*k) by (apply Rmult_le_compat_l; lra).
apply Rle_trans with ((r0 - t*w)*(r0 - t*w)); [apply Rmult_le_compat; lra|]. unfold s, X, Y. replace ((cx + t*dx)*(cx + t*dx) + (cy + t*dy)*(cy + t*dy)) with (s0 + 2*(t*(cx*dx + cy*dy)) + t*t*q) by (unfold s0, q; ring). rewrite <- RR, <- W.
assert (K3 : 0 <= t*(cx*dx + cy*dy + r0*w)) by (apply Rmult_le_pos; lra). lra.
Qed.
Lemma s_pos t : 0 <= t <= 1 -> 0 < s t. Proof. intros H. destruct (low_s t H). nra. Qed.
Lemma u_pos t : 0 <= t <= 1 -> 0 < u t. Proof. intros H. apply Rinv_0_lt_compat, sqrt_lt_R0, s_pos, H. Qed.
Lemma uus t : 0 <= t <= 1 -> u t*u t*s t = 1.
Proof. intros H. assert (S := s_pos t H). assert (Q := sqrt_lt_R0 _ S). unfold u. rewrite <- (sqrt_sqrt (s t)) at 3 by lra. field. lra. Qed.
Lemma u_le t : 0 <= t <= 1 -> u t <= /(r0 - t*k).
Proof. intros H. destruct (low_s t H) as [L P]. apply Rinv_le_contravar; [exact P|]. rewrite <- (sqrt_square (r0 - t*k)) by lra. now apply sqrt_le_1_alt. Qed.
Lemma du t : 0 <= t <= 1 -> is_derive u t (- (m t*(u t*u t*u t))).
Proof.
intros H. assert (S := s_pos t H). assert (Q := sqrt_lt_R0 _ S). assert (E := sqrt_sqrt (s t) (Rlt_le _ _ S)).
unfold u, s, X, Y. auto_derive; [repeat split; [exact S|apply Rgt_not_eq; exact Q]|].
fold (X t) (Y t). change (X t*X t + Y t*Y t) with (s t). unfold m. field_simplify_eq; [|lra]. ring.
Qed.
Notation f1 := (F1 a1 a2 mu nu e cx cy dx dy u). Notation f2 := (F2 a1 a2 mu nu e cx cy dx dy u). Notation f3 := (F3 a1 a2 mu nu cx cy dx dy u).
Lemma ders t : 0 <= t <= 1 -> is_derive (fun t => T a1 a2 mu nu e (X t) (Y t)) t (f1 t) /\ is_derive f1 t (f2 t) /\ is_derive f2 t (f3 t).
Proof. intros H. exact (ders0 a1 a2 mu nu e cx cy dx dy u t (du t H)). Qed.
Let v t := /(r0 - t*k).
Notation g0 := (G an nu mu v). Notation g1 := (G1 an nu mu k v). Notation g2 := (G2 an nu mu k v). Notation g3 := (G3 an nu mu k v).
Lemma dv t : 0 <= t <= 1 -> is_derive v t (k*(v t*v t)).
Proof. intros H. destruct (low_s t H) as [_ P]. unfold v. auto_derive; [lra|]. field. lra. Qed.
Lemma dG t : 0 <= t <= 1 -> is_derive g0 t (g1 t) /\ is_derive g1 t (g2 t) /\ is_derive g2 t (g3 t).
Proof. intros H. exact (dG0 an nu mu k v t (dv t H)). Qed.
Lemma f3G t : 0 <= t <= 1 -> - g3 t <= f3 t.
Proof.
intros H. assert (U := u_pos t H). assert (UV := u_le t H). fold (v t) in UV. assert (S := uus t H). assert (W := ww). assert (W0 := w0). assert (WK := wk).
set (x := X t*u t). set (y := Y t*u t). set (c := x*dx + y*dy).
assert (un : x*x + y*y = 1) by (rewrite <- S; unfold x, y, s; ring).
assert (Ec : m t*u t = c) by (unfold c, x, y, m; ring).
assert (W3 : q*q*q = (w*w*w)*(w*w*w)) by (rewrite <- W; ring).
assert (Bn := bound_nu x y dx dy q c un eq_refl eq_refl). assert (Bm := bound_mu x y dx dy q c un eq_refl eq_refl). assert (Ba := bound_a x y dx dy a1 a2 q c un eq_refl eq_refl). cbv zeta in Ba.
assert (w3 : 0 <= w*w*w) by (repeat apply Rmult_le_pos; assumption). assert (k3 : w*w*w <= k*k*k) by (repeat apply Rmult_le_compat; try assumption; repeat apply Rmult_le_pos; assumption).
set (ea := - 9*(a1*dx + a2*dy)*q + 45*(a1*dx + a2*dy)*(c*c) + 45*(a1*x + a2*y)*q*c - 105*(a1*x + a2*y)*(c*c*c)) in *.
assert (Ca : - (24*an*(w*w*w)) <= ea <= 24*an*(w*w*w)).
{ apply abs_sq; [apply Rmult_le_pos; [lra|exact w3]|]. apply Rle_trans with (1 := Ba). rewrite W3. replace (24*an*(w*w*w)*(24*an*(w*w*w))) with (576*((an*an)*(w*w*w*(w*w*w)))) by ring. apply Rmult_le_compat_l; [lra|]. apply Rmult_le_compat_r; [nra|exact anl]. }
assert (Cn : - (6*(w*w*w)) <= 9*q*c - 15*c*c*c <= 6*(w*w*w)) by (apply abs_sq; [lra|]; apply Rle_trans with (1 := Bn); rewrite W3; lra).
assert (Cm : - (60*(w*w*w)) <= 45*q*c - 105*c*c*c <= 60*(w*w*w)) by (apply abs_sq; [lra|]; apply Rle_trans with (1 := Bm); rewrite W3; lra).
set (u5 := u t*u t*u t*u t*u t). set (u4 := u t*u t*u t*u t). set (u6 := u t*u t*u t*u t*u t*u t).
assert (Ef : f3 t = ea*u5 + nu*(9*q*c - 15*c*c*c)*u4 + mu*(45*q*c - 105*c*c*c)*u6).
{ unfold ea, u5, u4, u6. rewrite <- Ec. unfold x, y, F3, AA, mm, m, X, Y, q. ring. }
assert (P4 : 0 < u4) by (unfold u4; repeat apply Rmult_lt_0_compat; exact U). assert (P5 : 0 < u5) by (unfold u5; repeat apply Rmult_lt_0_compat; exact U). assert (P6 : 0 < u6) by (unfold u6; repeat apply Rmult_lt_0_compat; exact U).
set (V := v t) in *. assert (Hu : 0 <= u t) by lra.
assert (L4 : u4 <= V*V*V*V) by (unfold u4; repeat apply Rmult_le_compat; try assumption; repeat apply Rmult_le_pos; assumption).
assert (L5 : u5 <= V*V*V*V*V) by (unfold u5; repeat apply Rmult_le_compat; try assumption; repeat apply Rmult_le_pos; assumption).
assert (L6 : u6 <= V*V*V*V*V*V) by (unfold u6; repeat apply Rmult_le_compat; try assumption; repeat apply Rmult_le_pos; assumption).
assert (Ra := Rabs_pos nu). assert (Rm := Rabs_pos mu).
assert (T1 : - (24*an*(k*k*k)*(V*V*V*V*V)) <= ea*u5).
{ apply Rle_trans with (- (24*an*(w*w*w))*u5); [|apply Rmult_le_compat_r; lra]. enough (24*an*(w*w*w)*u5 <= 24*an*(k*k*k)*(V*V*V*V*V)) by lra. apply Rmult_le_compat; [repeat apply Rmult_le_pos; lra|lra| |exact L5]. apply Rmult_le_compat_l; lra. }
assert (T2 : - (6*Rabs nu*(k*k*k)*(V*V*V*V)) <= nu*(9*q*c - 15*c*c*c)*u4).
{ apply Rle_trans with (- (Rabs nu*(6*(w*w*w)))*u4).
  - enough (Rabs nu*(6*(w*w*w))*u4 <= 6*Rabs nu*(k*k*k)*(V*V*V*V)) by lra. replace (6*Rabs nu*(k*k*k)*(V*V*V*V)) with (Rabs nu*(6*(k*k*k))*(V*V*V*V)) by ring. apply Rmult_le_compat; [repeat apply Rmult_le_pos; lra|lra| |exact L4]. apply Rmult_le_compat_l; lra.
  - apply Rmult_le_compat_r; [lra|]. assert (K : Rabs (nu*(9*q*c - 15*c*c*c)) <= Rabs nu*(6*(w*w*w))) by (rewrite Rabs_mult; apply Rmult_le_compat_l; [exact Ra|apply Rabs_le; exact Cn]). apply Rabs_le_between in K. lra. }
assert (T3 : - (60*Rabs mu*(k*k*k)*(V*V*V*V*V*V)) <= mu*(45*q*c - 105*c*c*c)*u6).
{ apply Rle_trans with (- (Rabs mu*(60*(w*w*w)))*u6).
  - enough (Rabs mu*(60*(w*w*w))*u6 <= 60*Rabs mu*(k*k*k)*(V*V*V*V*V*V)) by lra. replace (60*Rabs mu*(k*k*k)*(V*V*V*V*V*V)) with (Rabs mu*(60*(k*k*k))*(V*V*V*V*V*V)) by ring. apply Rmult_le_compat; [repeat apply Rmult_le_pos; lra|lra| |exact L6]. apply Rmult_le_compat_l; lra.
  - apply Rmult_le_compat_r; [lra|]. assert (K : Rabs (mu*(45*q*c - 105*c*c*c)) <= Rabs mu*(60*(w*w*w))) by (rewrite Rabs_mult; apply Rmult_le_compat_l; [exact Rm|apply Rabs_le; exact Cm]). apply Rabs_le_between in K. lra. }
rewrite Ef. unfold G3. fold V. lra.
Qed.

(* the formula : rho = k p < 1, o = 1/(1 - rho) *)
Theorem taylor : let rho := k*p in let o := /(1 - rho) in let A0 := a1*cx + a2*cy + mu in let r := p*p*p*(3*(A0*(p*p)) + nu) in
  let x := cx*p in let y := cy*p in let z := 5*(3*(A0*(p*p)) + nu) - 2*nu in
  let hxx := p*p*p*(x*(z*x - 6*(p*a1)) - (3*(A0*(p*p)) + nu)) - e in let hyy := p*p*p*(y*(z*y - 6*(p*a2)) - (3*(A0*(p*p)) + nu)) - e in
  let hxy := p*p*p*(z*(x*y) - 3*(p*a1*y + p*a2*x)) in
  A0*(p*p*p) + nu*p - e/2*s0 + (a1*(p*p*p) - (r + e)*cx)*dx + (a2*(p*p*p) - (r + e)*cy)*dy + (hxx*(dx*dx) + hyy*(dy*dy))/2 + hxy*(dx*dy)
  - rho*rho*rho*(p*o)*(Rabs nu + p*(an*(o + 3) + Rabs mu*p*(o*(o + 3) + 6))) <= T a1 a2 mu nu e (cx + dx) (cy + dy).
Proof.
intros rho o A0 r x y z hxx hyy hxy. assert (R := r0_pos).
assert (K := third (fun t => T a1 a2 mu nu e (X t) (Y t) + g0 t) (fun t => f1 t + g1 t) (fun t => f2 t + g2 t) (fun t => f3 t + g3 t)). cbv beta in K.
assert (K' : T a1 a2 mu nu e (X 0) (Y 0) + g0 0 + (f1 0 + g1 0) + (f2 0 + g2 0)/2 <= T a1 a2 mu nu e (X 1) (Y 1) + g0 1).
{ apply K.
  - intros t Ht. destruct (ders t Ht) as (D1 & D2 & D3). destruct (dG t Ht) as (E1 & E2 & E3). split; [|split]; [exact (is_derive_plus _ _ _ _ _ D1 E1)|exact (is_derive_plus _ _ _ _ _ D2 E2)|exact (is_derive_plus _ _ _ _ _ D3 E3)].
  - intros t Ht. assert (Q := f3G t Ht). lra. }
clear K. assert (u0 : u 0 = p) by (unfold u, p, r0, s, X, Y, s0; do 2 f_equal; ring).
assert (X0 : X 0 = cx) by (unfold X; ring). assert (Y0 : Y 0 = cy) by (unfold Y; ring). assert (X1 : X 1 = cx + dx) by (unfold X; ring). assert (Y1 : Y 1 = cy + dy) by (unfold Y; ring).
assert (v0 : v 0 = p) by (unfold v, p; f_equal; ring).
assert (v1 : v 1 = p*o) by (unfold v, o, rho, p; field; split; [|lra]; replace (r0 - k) with (r0 - k) by ring; lra).
rewrite X0, Y0, X1, Y1 in K'. unfold G, G1, G2, F1, F2 in K'. rewrite v0, v1, u0 in K'.
assert (T0 : T a1 a2 mu nu e cx cy = A0*(p*p*p) + nu*p - e/2*s0) by reflexivity. rewrite T0 in K'.
assert (As : AA a1 a2 mu cx cy dx dy 0 = A0) by (unfold AA, A0; ring). assert (ms : mm cx cy dx dy 0 = cx*dx + cy*dy) by (unfold mm; ring). rewrite As, ms in K'.
assert (kp : k = rho*r0) by (unfold rho, p; field; lra). assert (pr : p*r0 = 1) by (unfold p; field; lra).
assert (rl : rho < 1) by (unfold rho, p; apply (Rmult_lt_reg_r r0); [exact R|]; rewrite Rmult_assoc, Rinv_l by lra; lra). assert (O : o*(1 - rho) = 1) by (unfold o; apply Rinv_l; lra). assert (oi : /o = 1 - rho) by (unfold o; apply Rinv_inv).
assert (Rem : an*(p*o*(p*o)) + Rabs nu*(p*o) + Rabs mu*(p*o*(p*o)*(p*o)) - (an*(p*p) + Rabs nu*p + Rabs mu*(p*p*p)) - (2*an*k*(p*p*p) + Rabs nu*k*(p*p) + 3*Rabs mu*k*(p*p*p*p)) - (6*an*(k*k)*(p*p*p*p) + 2*Rabs nu*(k*k)*(p*p*p) + 12*Rabs mu*(k*k)*(p*p*p*p*p))/2
  = rho*rho*rho*(p*o)*(Rabs nu + p*(an*(o + 3) + Rabs mu*p*(o*(o + 3) + 6)))).
{ assert (E1 : k*p = rho) by reflexivity.
  replace (2*an*k*(p*p*p) + Rabs nu*k*(p*p) + 3*Rabs mu*k*(p*p*p*p)) with (2*an*(k*p)*(p*p) + Rabs nu*(k*p)*p + 3*Rabs mu*(k*p)*(p*p*p)) by ring.
  replace (6*an*(k*k)*(p*p*p*p) + 2*Rabs nu*(k*k)*(p*p*p) + 12*Rabs mu*(k*k)*(p*p*p*p*p)) with (6*an*((k*p)*(k*p))*(p*p) + 2*Rabs nu*((k*p)*(k*p))*p + 12*Rabs mu*((k*p)*(k*p))*(p*p*p)) by ring.
  rewrite E1. assert (on : o <> 0) by (intros Z; rewrite Z in O; lra). replace rho with (1 - /o) by (rewrite oi; ring). clear - on. field. exact on. }
fold q b in K'. enough (Quad : b*(p*p*p) - 3*A0*(cx*dx + cy*dy)*(p*p*p*p*p) - nu*((cx*dx + cy*dy)*(p*p*p)) - e*(cx*dx + cy*dy) + (- 6*b*(cx*dx + cy*dy)*(p*p*p*p*p) - 3*A0*q*(p*p*p*p*p) + 15*A0*((cx*dx + cy*dy)*(cx*dx + cy*dy))*(p*p*p*p*p*p*p) + nu*(- q*(p*p*p) + 3*((cx*dx + cy*dy)*(cx*dx + cy*dy))*(p*p*p*p*p)) - e*q)/2
  = (a1*(p*p*p) - (r + e)*cx)*dx + (a2*(p*p*p) - (r + e)*cy)*dy + (hxx*(dx*dx) + hyy*(dy*dy))/2 + hxy*(dx*dy)) by lra.
unfold hxx, hyy, hxy, r, z, x, y, b, q. field.
Qed.
End Taylor.

(* the same, with rho >= |delta|/|c| *)
Corollary taylor_rho a1 a2 mu nu e cx cy dx dy an rho : let s0 := cx*cx + cy*cy in let p := /sqrt s0 in 0 < s0 -> sqrt (dx*dx + dy*dy)*p <= rho -> rho < 1 -> 0 <= an -> a1*a1 + a2*a2 <= an*an ->
  let o := /(1 - rho) in let A0 := a1*cx + a2*cy + mu in let r := p*p*p*(3*(A0*(p*p)) + nu) in
  let x := cx*p in let y := cy*p in let z := 5*(3*(A0*(p*p)) + nu) - 2*nu in
  let hxx := p*p*p*(x*(z*x - 6*(p*a1)) - (3*(A0*(p*p)) + nu)) - e in let hyy := p*p*p*(y*(z*y - 6*(p*a2)) - (3*(A0*(p*p)) + nu)) - e in
  let hxy := p*p*p*(z*(x*y) - 3*(p*a1*y + p*a2*x)) in
  A0*(p*p*p) + nu*p - e/2*s0 + (a1*(p*p*p) - (r + e)*cx)*dx + (a2*(p*p*p) - (r + e)*cy)*dy + (hxx*(dx*dx) + hyy*(dy*dy))/2 + hxy*(dx*dy)
  - rho*rho*rho*(p*o)*(Rabs nu + p*(an*(o + 3) + Rabs mu*p*(o*(o + 3) + 6))) <= T a1 a2 mu nu e (cx + dx) (cy + dy).
Proof.
intros s0 p S Hr R1 A0 A1. assert (R0 := sqrt_lt_R0 _ S). fold s0 in R0. set (q := dx*dx + dy*dy) in *. assert (Q : 0 <= q) by (unfold q; nra). assert (Q1 := sqrt_pos q). assert (Q2 := sqrt_sqrt q Q).
assert (P : 0 < p) by (apply Rinv_0_lt_compat; exact R0). assert (Pr : p*sqrt s0 = 1) by (apply Rinv_l; lra).
assert (rho0 : 0 <= rho) by (apply Rle_trans with (2 := Hr); apply Rmult_le_pos; lra).
assert (K1 : sqrt q <= rho*sqrt s0) by (replace (sqrt q) with (sqrt q*p*sqrt s0) by (rewrite Rmult_assoc, Pr; ring); apply Rmult_le_compat_r; lra).
assert (B := taylor a1 a2 mu nu e cx cy dx dy an (rho*sqrt s0) S). fold s0 q in B.
assert (E : rho*sqrt s0*/sqrt s0 = rho) by (field; lra). rewrite E in B. apply B; [apply Rmult_le_pos; lra| |apply Rlt_le_trans with (1*sqrt s0); [apply Rmult_lt_compat_r; lra|lra]|exact A0|exact A1].
rewrite <- Q2. apply Rmult_le_compat; assumption.
Qed.
Print Assumptions taylor_rho.
