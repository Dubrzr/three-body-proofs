(* Two windows of time. A long trip which follows another one cannot begin when u = -pi/2, and a long trip which is followed by another one cannot end when u = pi/2.
   So, in a family of motions which never escape, a long trip keeps its length. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Lips Area Room Sit Air Launch.
Open Scope R_scope.

Lemma period_floor x : exists k : Z, 2*PI*IZR k <= x < 2*PI*IZR k+2*PI.
Proof.
assert (P := PI_RGT_0). destruct (archimed (x/(2*PI))) as [A B]. exists (Rdefinitions.up (x/(2*PI))-1)%Z. rewrite minus_IZR. set (n := IZR (Rdefinitions.up (x/(2*PI)))) in *. assert (E : x = x/(2*PI)*(2*PI)) by (field; lra). set (y := x/(2*PI)) in *. rewrite E. nra.
Qed.
Lemma period_ceil x : exists k : Z, 2*PI*IZR k < x <= 2*PI*IZR k+2*PI.
Proof. destruct (period_floor (-x)) as (k & A & B). exists (-k-1)%Z. rewrite minus_IZR, opp_IZR. lra. Qed.
(* a property which is open and closed along a segment *)
Lemma connected (P : R -> Prop) : P 0 -> (forall t, 0 <= t <= 1 -> P t -> exists d, 0 < d /\ forall t', 0 <= t' <= 1 -> Rabs (t'-t) < d -> P t') ->
  (forall t, 0 <= t <= 1 -> (forall d, 0 < d -> exists t', 0 <= t' <= 1 /\ Rabs (t'-t) < d /\ P t') -> P t) -> P 1.
Proof.
intros P0 O C. set (E := fun x => 0 <= x <= 1 /\ forall t, 0 <= t <= x -> P t).
assert (E0 : E 0) by (split; [lra|]; intros t Ht; now replace t with 0 by lra).
destruct (completeness E) as (c & U & V). { exists 1. intros x [H _]. lra. } { now exists 0. }
assert (c0 : 0 <= c) by now apply U. assert (c1 : c <= 1) by (apply V; intros x [H _]; lra).
assert (B : forall t, 0 <= t < c -> P t). { intros t Ht. apply NNPP. intro N. assert (T : is_upper_bound E t). { intros x [Hx Q]. apply Rnot_lt_le. intro W. apply N, Q. lra. } specialize (V t T). lra. }
assert (Pc : P c). { destruct (Req_dec c 0) as [->|N]; [exact P0|]. apply C; [lra|]. intros d dp. assert (M1 := Rmax_l 0 (c-d/2)). assert (M2 := Rmax_r 0 (c-d/2)). assert (M3 : Rmax 0 (c-d/2) < c) by (apply Rmax_lub_lt; lra). exists (Rmax 0 (c-d/2)). split; [lra|split; [apply Rabs_lt_between; lra|apply B; lra]]. }
destruct (Req_dec c 1) as [<-|N]; [exact Pc|exfalso]. destruct (O c ltac:(lra) Pc) as (d & dp & D). assert (M1 := Rmin_l 1 (c+d/2)). assert (M2 := Rmin_r 1 (c+d/2)). assert (M3 : c < Rmin 1 (c+d/2)) by (apply Rmin_glb_lt; lra).
assert (T : E (Rmin 1 (c+d/2))). { split; [lra|]. intros t Ht. destruct (Rlt_dec t c) as [l|l]; [apply B; lra|]. apply D; [lra|apply Rabs_lt_between; lra]. } specialize (U _ T). lra.
Qed.
Lemma ivt (g : R -> R) a b : (forall s, continuous g s) -> a < b -> g a*g b < 0 -> exists c, a < c < b /\ g c = 0.
Proof.
intros C L S. assert (T : forall g : R -> R, (forall s, continuous g s) -> 0 < g a -> g b < 0 -> exists c, a < c < b /\ g c = 0).
{ intros f Cf A B. destruct (first_zero f a b Cf L A ltac:(lra)) as (c & Hc & Z & _). exists c. split; [|exact Z]. destruct (Req_dec c b) as [E|]; [rewrite E in Z; lra|lra]. }
destruct (Req_dec (g a) 0) as [E|E]; [rewrite E in S; lra|]. destruct (Rlt_dec 0 (g a)) as [A|A]; [apply T; auto; nra|]. destruct (T (fun s => - g s)) as (c & Hc & Z); [intro s; apply (continuous_opp g s), C|lra|nra|]. exists c. split; [exact Hc|lra].
Qed.

(* open and connected sets of starts *)
Definition openset (U : pset) := forall x y, U x y -> exists d, 0 < d /\ forall x' y', Rabs (x'-x) < d -> Rabs (y'-y) < d -> U x' y'.
Definition connex (U : pset) := forall P : pset, (exists x y, U x y /\ P x y) ->
  (forall x y, U x y -> P x y -> exists d, 0 < d /\ forall x' y', U x' y' -> Rabs (x'-x) < d -> Rabs (y'-y) < d -> P x' y') ->
  (forall x y, U x y -> ~ P x y -> exists d, 0 < d /\ forall x' y', U x' y' -> Rabs (x'-x) < d -> Rabs (y'-y) < d -> ~ P x' y') -> forall x y, U x y -> P x y.
(* a property which is open and closed in U goes from one end of a segment of U to the other *)
Lemma segment (U P : pset) x0 y0 x1 y1 : (forall t, 0 <= t <= 1 -> U (x0+t*(x1-x0)) (y0+t*(y1-y0))) -> 
  (forall x y, U x y -> P x y -> exists d, 0 < d /\ forall x' y', U x' y' -> Rabs (x'-x) < d -> Rabs (y'-y) < d -> P x' y') ->
  (forall x y, U x y -> ~ P x y -> exists d, 0 < d /\ forall x' y', U x' y' -> Rabs (x'-x) < d -> Rabs (y'-y) < d -> ~ P x' y') -> P x0 y0 -> P x1 y1.
Proof.
intros S O C P0. set (px := fun t => x0+t*(x1-x0)). set (py := fun t => y0+t*(y1-y0)). set (m := Rabs (x1-x0)+Rabs (y1-y0)+1). assert (A := Rabs_pos (x1-x0)). assert (B := Rabs_pos (y1-y0)). assert (mp : 0 < m) by (unfold m; lra).
assert (dist : forall t t' d, 0 < d -> Rabs (t'-t) < d/m -> Rabs (px t'-px t) < d /\ Rabs (py t'-py t) < d).
{ intros t t' d dp Hd. assert (X : Rabs (t'-t)*m < d) by (apply Rlt_div_r in Hd; lra). assert (T := Rabs_pos (t'-t)). unfold px, py. split; [replace (x0+t'*(x1-x0)-(x0+t*(x1-x0))) with ((t'-t)*(x1-x0)) by ring|replace (y0+t'*(y1-y0)-(y0+t*(y1-y0))) with ((t'-t)*(y1-y0)) by ring]; rewrite Rabs_mult; unfold m in X; nra. }
assert (Q : P (px 1) (py 1)).
{ apply (connected (fun t => P (px t) (py t))).
  - unfold px, py. rewrite !Rmult_0_l, !Rplus_0_r. exact P0.
  - intros t Ht Pt. destruct (O _ _ (S t Ht) Pt) as (d & dp & D). exists (d/m). split; [now apply Rdiv_lt_0_compat|]. intros t' Ht' Hd. destruct (dist t t' d dp Hd) as [D1 D2]. apply D; [now apply S|exact D1|exact D2].
  - intros t Ht H. apply NNPP. intro N. destruct (C _ _ (S t Ht) N) as (d & dp & D). destruct (H (d/m)) as (t' & Ht' & Hd & Pt); [now apply Rdiv_lt_0_compat|]. destruct (dist t t' d dp Hd) as [D1 D2]. exact (D _ _ (S t' Ht') D1 D2 Pt). }
unfold px, py in Q. replace (x0+1*(x1-x0)) with x1 in Q by ring. replace (y0+1*(y1-y0)) with y1 in Q by ring. exact Q.
Qed.
Lemma conv t p q a : 0 <= t <= 1 -> -a < p < a -> -a < q < a -> -a < p+t*(q-p) < a.
Proof.
intros Ht P Q. destruct (Req_dec t 0) as [->|n]; [lra|]. assert (A1 : 0 < t*(a-q)) by (apply Rmult_lt_0_compat; lra). assert (A2 : 0 <= (1-t)*(a-p)) by (apply Rmult_le_pos; lra).
assert (B1 : 0 < t*(a+q)) by (apply Rmult_lt_0_compat; lra). assert (B2 : 0 <= (1-t)*(a+p)) by (apply Rmult_le_pos; lra). lra.
Qed.
Lemma connex_square x0 y0 a : 0 < a -> connex (fun x y => Rabs (x-x0) < a /\ Rabs (y-y0) < a).
Proof.
intros ap P (x1 & y1 & U1 & P1) O C x y Uxy. apply (segment (fun x y => Rabs (x-x0) < a /\ Rabs (y-y0) < a) P x1 y1 x y); auto.
destruct U1 as [A1 B1]. destruct Uxy as [A B]. apply Rabs_lt_between in A1. apply Rabs_lt_between in B1. apply Rabs_lt_between in A. apply Rabs_lt_between in B.
intros t Ht. split; apply Rabs_lt_between; [replace (x1+t*(x-x1)-x0) with ((x1-x0)+t*((x-x0)-(x1-x0))) by ring|replace (y1+t*(y-y1)-y0) with ((y1-y0)+t*((y-y0)-(y1-y0))) by ring]; now apply conv.
Qed.

Section Window.
Variable e : R.
Hypothesis He : 0 < e < 1.
Notation mot := (motion (rho e) (fz e)).

Lemma windowA : exists A0, 0 < A0 /\ forall z w k, mot z w -> let c := -(PI/2)+2*PI*IZR k in z c = 0 -> w c <> 0 -> (exists c', c' < c /\ z c' = 0) -> exists c'', c < c'' <= c+A0 /\ z c'' = 0.
Proof.
destruct (start e He (PI/2) 0 2) as (z1 & w1 & H1 & Z1 & W1). assert (N1 := opening e He z1 w1 H1 Z1 W1).
destruct (start e He (-(PI/2)) 0 2) as (z2 & w2 & H2 & Z2 & W2). destruct (closing e He z2 w2 H2 Z2 W2) as (s2 & S2 & N2).
exists (s2+PI/2). split; [lra|].
assert (K : forall z w k, mot z w -> let c := -(PI/2)+2*PI*IZR k in z c = 0 -> 0 < w c -> (exists c', c' < c /\ z c' = 0) -> exists c'', c < c'' <= c+(s2+PI/2) /\ z c'' = 0).
{ intros z w k H c Z W (c' & L & Z'). set (q := 2*PI*IZR k) in *. assert (Hs := shift e z w k H). fold q in Hs. cbv beta in Hs. set (zz := fun u => z (u+q)) in *. set (ww := fun u => w (u+q)) in *.
  assert (Zb : zz (-(PI/2)) = 0) by exact Z. assert (Wb : 0 < ww (-(PI/2))) by exact W.
  assert (slow : ww (-(PI/2)) < 2).
  { apply Rnot_le_lt. intro F. assert (Hr := rev e zz ww Hs). set (c2 := -(c'-q)). assert (Lc : PI/2 < c2) by (unfold c2, c in *; lra). assert (Zc : - zz (-c2) = 0) by (unfold zz, c2; replace (--(c'-q)+q) with c' by ring; lra).
    destruct F as [F|F].
    - assert (T := ahead e He z1 w1 (fun u => - zz (-u)) (fun u => ww (-u)) (PI/2) c2 H1 Hr Lc ltac:(rewrite Z1, Zb; ring) ltac:(lra) ltac:(rewrite W1; exact F) ltac:(intros s Hs'; apply N1; lra) c2 ltac:(lra)). cbv beta in T. assert (X := N1 c2 Lc). lra.
    - assert (T := same e He z1 w1 (fun u => - zz (-u)) (fun u => ww (-u)) (PI/2) H1 Hr ltac:(rewrite Z1, Zb; ring) ltac:(rewrite W1; exact F) c2). cbv beta in T. assert (X := N1 c2 Lc). lra. }
  assert (ret : exists s, -(PI/2) < s <= s2 /\ zz s <= 0).
  { apply NNPP. intro N. assert (T := ahead e He zz ww z2 w2 (-(PI/2)) s2 Hs H2 S2 ltac:(lra) ltac:(lra) ltac:(lra) ltac:(intros s Hs'; apply Rnot_le_lt; intro X; apply N; now exists s) s2 ltac:(lra)).
    apply N. exists s2. split; lra. }
  destruct ret as (s & Hs1 & Hs2). destruct (slope zz (-(PI/2)) _ (proj1 (Hs (-(PI/2))))) as (d & dp & Up & _). { apply Rmult_lt_0_compat; [now apply rho_p|exact Wb]. }
  assert (M1 := Rmin_l d (s+PI/2)). assert (M2 := Rmin_r d (s+PI/2)). assert (M3 : 0 < Rmin d (s+PI/2)) by (apply Rmin_glb_lt; lra). set (a := -(PI/2)+Rmin d (s+PI/2)/2).
  destruct (first_zero zz a s) as (r & Hr & Zr & _); [intro; now apply (zc e zz ww)|unfold a; lra|rewrite <- Zb; apply Up; unfold a; lra|exact Hs2|].
  exists (r+q). split; [unfold a, c in *; lra|exact Zr]. }
intros z w k H c Z W L. destruct (Rlt_dec 0 (w c)) as [P|P]; [now apply (K z w k H)|].
destruct L as (c' & L & Z'). destruct (K _ _ k (neg e z w H)) as (r & Hr & Zr). - fold c. rewrite Z. ring. - fold c. lra. - exists c'. split; [exact L|]. rewrite Z'. ring. - exists r. split; [exact Hr|lra].
Qed.

Variable A0 : R.
Hypothesis A0p : 0 < A0.
Hypothesis wA : forall z w k, mot z w -> let c := -(PI/2)+2*PI*IZR k in z c = 0 -> w c <> 0 -> (exists c', c' < c /\ z c' = 0) -> exists c'', c < c'' <= c+A0 /\ z c'' = 0.
Lemma wB z w k : mot z w -> let c := PI/2+2*PI*IZR k in z c = 0 -> w c <> 0 -> (exists c', c < c' /\ z c' = 0) -> exists c'', c-A0 <= c'' < c /\ z c'' = 0.
Proof.
intros H c Z W (c' & L & Z'). destruct (wA _ _ (-k)%Z (rev e z w H)) as (r & Hr & Zr).
- cbv beta. rewrite opp_IZR. replace (-(-(PI/2)+2*PI*- IZR k)) with c by (unfold c; ring). lra.
- cbv beta. rewrite opp_IZR. replace (-(-(PI/2)+2*PI*- IZR k)) with c by (unfold c; ring). exact W.
- exists (-c'). split; [rewrite opp_IZR; unfold c in L; lra|]. rewrite Ropp_involutive, Z'. ring.
- exists (-r). cbv beta in Zr. rewrite opp_IZR in Hr. split; [unfold c; lra|lra].
Qed.

(* ---- what persists when the start moves a little ---- *)
Section Persist.
Variables (z w : R -> R) (u0 : R).
Hypothesis H : mot z w.
Definition nearby d (z' w' : R -> R) := mot z' w' /\ Rabs (z u0-z' u0) <= d /\ Rabs (w u0-w' u0) <= d.
Lemma uniform a b eta : a <= b -> 0 < eta -> exists d, 0 < d /\ forall z' w', nearby d z' w' -> forall s, a <= s <= b -> Rabs (z s-z' s) < eta.
Proof.
intros L E. set (R := Rabs (a-u0)+Rabs (b-u0)). set (X := exp (MM e*R)). assert (XP : 0 < X) by apply exp_pos. exists (eta/(4*X)). split; [apply Rdiv_lt_0_compat; lra|]. intros z' w' (H' & D1 & D2) s Hs.
destruct (near e He z w z' w' u0 s _ H H' D1 D2) as [N _]. apply Rle_lt_trans with (1 := N). apply Rle_lt_trans with (2*(eta/(4*X))*X).
- apply Rmult_le_compat_l; [apply Rmult_le_pos; [lra|apply dpos; lra]|]. assert (Y : MM e*Rabs (s-u0) <= MM e*R). { apply Rmult_le_compat_l; [assert (T := MM1 e He); lra|]. unfold R. assert (A := Rle_abs (-(a-u0))). rewrite Rabs_Ropp in A. assert (B := Rle_abs (b-u0)). assert (A' := Rabs_pos (a-u0)). assert (B' := Rabs_pos (b-u0)). apply Rabs_le. lra. }
  destruct Y as [Y|Y]; [left; now apply exp_increasing|rewrite Y; unfold X; lra].
- replace (2*(eta/(4*X))*X) with (eta/2) by (field; lra). lra.
Qed.
Lemma nozero_open a b : a <= b -> (forall s, a <= s <= b -> z s <> 0) -> exists d, 0 < d /\ forall z' w', nearby d z' w' -> forall s, a <= s <= b -> z' s <> 0.
Proof.
intros L N. destruct (continuity_ab_min (fun s => Rabs (z s)) a b L) as (c & C & Hc). { intros s _. apply continuity_pt_filterlim. apply (continuous_comp z Rabs); [now apply (zc e z w)|apply continuous_Rabs]. }
destruct (uniform a b (Rabs (z c)) L (Rabs_pos_lt _ (N c Hc))) as (d & dp & D). exists d. split; [exact dp|]. intros z' w' Hn s Hs E. specialize (D z' w' Hn s Hs). rewrite E, Rminus_0_r in D. specialize (C s Hs). lra.
Qed.
Lemma zero_open a b y : a < y < b -> z y = 0 -> w y <> 0 -> exists d, 0 < d /\ forall z' w', nearby d z' w' -> exists s, a < s < b /\ z' s = 0.
Proof.
intros Hy Z W. assert (S : exists s1 s2, a < s1 < y /\ y < s2 < b /\ z s1*z s2 < 0).
{ assert (T : forall g : R -> R, forall l, is_derive g y l -> 0 < l -> g y = 0 -> exists s1 s2, a < s1 < y /\ y < s2 < b /\ g s1*g s2 < 0).
  { intros g l D l0 g0. destruct (slope g y l D l0) as (d & dp & U & V). set (q := Rmin (d/2) (Rmin ((y-a)/2) ((b-y)/2))). assert (qp : 0 < q) by (repeat apply Rmin_glb_lt; lra). assert (q1 : q <= d/2) by apply Rmin_l. assert (q2 : q <= (y-a)/2) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_l]). assert (q3 : q <= (b-y)/2) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_r]).
    exists (y-q), (y+q). split; [lra|split; [lra|]]. specialize (U (y+q) ltac:(lra)). specialize (V (y-q) ltac:(lra)). rewrite g0 in U, V. nra. }
  assert (R := rho_p e He y). destruct (Rlt_dec 0 (w y)) as [P|P]; [apply (T z _ (proj1 (H y))); [nra|exact Z]|].
  destruct (T (fun s => - z s) _ (proj1 (neg e z w H y))) as (s1 & s2 & A & B & C); [nra|lra|]. exists s1, s2. split; [exact A|split; [exact B|nra]]. }
destruct S as (s1 & s2 & B1 & B2 & S). assert (E1 : 0 < Rabs (z s1)) by (apply Rabs_pos_lt; intro X; rewrite X in S; lra). assert (E2 : 0 < Rabs (z s2)) by (apply Rabs_pos_lt; intro X; rewrite X in S; lra).
destruct (uniform s1 s1 _ (Rle_refl _) E1) as (d1 & dp1 & D1). destruct (uniform s2 s2 _ (Rle_refl _) E2) as (d2 & dp2 & D2). exists (Rmin d1 d2). split; [now apply Rmin_glb_lt|]. intros z' w' (H' & N1 & N2).
assert (F1 := D1 z' w' (conj H' (conj (Rle_trans _ _ _ N1 (Rmin_l _ _)) (Rle_trans _ _ _ N2 (Rmin_l _ _)))) s1 ltac:(lra)). assert (F2 := D2 z' w' (conj H' (conj (Rle_trans _ _ _ N1 (Rmin_r _ _)) (Rle_trans _ _ _ N2 (Rmin_r _ _)))) s2 ltac:(lra)).
destruct (ivt z' s1 s2) as (c & Hc & Zc); [intro; now apply (zc e z' w')|lra| |exists c; split; [lra|exact Zc]].
revert F1 F2 S. unfold Rabs. repeat destruct Rcase_abs; intros; nra.
Qed.
End Persist.

(* ---- the long trip of one motion is a long trip of all of them ---- *)
Section Family.
Variables (u0 : R) (U : pset) (T1 : R).
Hypothesis CU : connex U.
Definition from (z w : R -> R) := mot z w /\ U (z u0) (w u0).
Hypothesis nonzero : forall z w, from z w -> forall s, z s = 0 -> w s <> 0.
Hypothesis before : forall z w, from z w -> exists s, s < T1 /\ z s = 0.
Hypothesis after : forall z w, from z w -> forall T, exists s, T <= s /\ z s = 0.
Theorem long_trip z0 w0 c0 c1 : from z0 w0 -> T1+2*PI <= c0 -> z0 c0 = 0 -> (forall s, c0 < s < c1 -> z0 s <> 0) -> A0+4*PI < c1-c0 ->
  exists k, let al := -(PI/2)+2*PI*IZR k in let L := c1-c0-4*PI in c0 < al <= c0+2*PI /\ forall z w, from z w -> (forall s, al <= s <= al+L -> z s <> 0) /\ exists s, al-2*PI <= s <= al /\ z s = 0.
Proof.
intros I0 L0 Z0 N0 Len. assert (pi0 := PI_RGT_0).
destruct (period_floor (c0+PI/2)) as (k1 & K1 & K2). destruct (period_ceil (c1-PI/2)) as (j & J1 & J2).
exists (k1+1)%Z. rewrite plus_IZR. set (a2 := -(PI/2)+2*PI*(IZR k1+1)). set (b1 := PI/2+2*PI*IZR j). set (a1 := -(PI/2)+2*PI*IZR k1). assert (a12 : a2 = a1+2*PI) by (unfold a1, a2; ring).
assert (c01 : a1 <= c0 < a2) by (unfold a1, a2; lra). assert (c02 : b1 < c1 <= b1+2*PI) by (unfold b1; lra). cbv zeta. split; [lra|].
assert (phase2 : a2 = -(PI/2)+2*PI*IZR (k1+1)) by (rewrite plus_IZR; reflexivity).
set (G := fun z : R -> R => (forall s, a2 <= s <= b1 -> z s <> 0) /\ exists s, a1 <= s <= a2 /\ z s = 0).
assert (long : a2+A0 < b1) by lra.
(* open *)
assert (O : forall z w, from z w -> G z -> exists d, 0 < d /\ forall z' w', nearby z w u0 d z' w' -> G z').
{ intros z w I [N (y & Hy & Zy)]. assert (H := proj1 I).
  destruct (nozero_open z w u0 H a2 b1 ltac:(lra) N) as (d1 & dp1 & D1).
  assert (IN : exists y', a1 < y' < a2 /\ z y' = 0).
  { assert (y <> a2) by (intros ->; exact (N a2 ltac:(lra) Zy)). destruct (Req_dec y a1) as [->|ne]; [|exists y; split; [lra|exact Zy]].
    destruct (wA z w k1 H Zy (nonzero z w I _ Zy)) as (y' & Hy' & Zy'). { destruct (before z w I) as (s & Hs & Zs). exists s. split; [fold a1; lra|exact Zs]. } fold a1 in Hy'.
    exists y'. split; [|exact Zy']. split; [lra|]. apply Rnot_le_lt. intro X. exact (N y' ltac:(lra) Zy'). }
  destruct IN as (y' & Hy' & Zy'). destruct (zero_open z w u0 H a1 a2 y' Hy' Zy' (nonzero z w I _ Zy')) as (d2 & dp2 & D2).
  exists (Rmin d1 d2). split; [now apply Rmin_glb_lt|]. intros z' w' (H' & N1 & N2). split.
  - apply (D1 z' w'). split; [exact H'|]. split; eapply Rle_trans; [exact N1|apply Rmin_l|exact N2|apply Rmin_l].
  - destruct (D2 z' w') as (s & Hs & Zs). { split; [exact H'|]. split; eapply Rle_trans; [exact N1|apply Rmin_r|exact N2|apply Rmin_r]. } exists s. split; [lra|exact Zs]. }
(* closed *)
assert (C : forall z w, from z w -> (forall d, 0 < d -> exists z' w', nearby z w u0 d z' w' /\ G z') -> G z).
{ intros z w I B. assert (H := proj1 I). apply NNPP. intro NG.
  destruct (classic (exists y, a2 <= y <= b1 /\ z y = 0)) as [(y & Hy & Zy)|N1].
  - assert (IN : exists y', a2 < y' < b1 /\ z y' = 0).
    { destruct (Req_dec y a2) as [->|n1]. { rewrite phase2 in Zy. destruct (wA z w (k1+1)%Z H Zy (nonzero z w I _ Zy)) as (y' & Hy' & Zy'). { destruct (before z w I) as (s & Hs & Zs). exists s. rewrite <- phase2. split; [lra|exact Zs]. } rewrite <- phase2 in Hy'. exists y'. split; [lra|exact Zy']. }
      destruct (Req_dec y b1) as [->|n2]; [|exists y; split; [lra|exact Zy]]. destruct (wB z w j H Zy (nonzero z w I _ Zy)) as (y' & Hy' & Zy'). { destruct (after z w I (b1+1)) as (s & Hs & Zs). exists s. split; [fold b1; lra|exact Zs]. } fold b1 in Hy'. exists y'. split; [lra|exact Zy']. }
    destruct IN as (y' & Hy' & Zy'). destruct (zero_open z w u0 H a2 b1 y' Hy' Zy' (nonzero z w I _ Zy')) as (d & dp & D). destruct (B d dp) as (z' & w' & N & G1 & _). destruct (D z' w' N) as (s & Hs & Zs). exact (G1 s ltac:(lra) Zs).
  - destruct (nozero_open z w u0 H a1 a2 ltac:(lra)) as (d & dp & D). { intros s Hs Zs. apply NG. split; [|now exists s]. intros r Hr Zr. apply N1. now exists r. }
    destruct (B d dp) as (z' & w' & N & _ & (s & Hs & Zs)). exact (D z' w' N s Hs Zs). }
(* the motion z0 *)
assert (G0 : G z0).
{ split; [intros s Hs; apply N0; lra|]. exists c0. split; [lra|exact Z0]. }
(* any other motion *)
intros z w I. assert (Gz : G z).
{ assert (near1 : forall z w, mot z w -> forall d x y, 0 < d -> Rabs (x-z u0) < d -> Rabs (y-w u0) < d -> forall z' w', mot z' w' -> z' u0 = x -> w' u0 = y -> nearby z w u0 d z' w') by (intros z1 w1 H1 d x y dp D1 D2 z2 w2 H2 E1 E2; split; [exact H2|]; rewrite E1, E2, (Rabs_minus_sym (z1 u0)), (Rabs_minus_sym (w1 u0)); lra).
  apply (CU (fun x y => forall z w, mot z w -> z u0 = x -> w u0 = y -> G z)) with (x := z u0) (y := w u0) (w := w); [| | |apply I|apply I|reflexivity|reflexivity].
  - exists (z0 u0), (w0 u0). split; [apply I0|]. intros z' w' H' E1 E2. assert (S := same e He z0 w0 z' w' u0 (proj1 I0) H' (eq_sym E1) (eq_sym E2)).
    destruct G0 as [G1 (s & Hs & Zs)]. split. intros r Hr. rewrite <- (proj1 (S r)). now apply G1. exists s. split; [exact Hs|]. now rewrite <- (proj1 (S s)).
  - intros x y Uxy P. destruct (start e He u0 x y) as (z1 & w1 & H1 & E1 & E2). assert (F1 : from z1 w1) by (split; [exact H1|now rewrite E1, E2]). destruct (O z1 w1 F1 (P z1 w1 H1 E1 E2)) as (d & dp & D). exists d. split; [exact dp|].
    intros x' y' _ D1 D2 z' w' H' E1' E2'. apply (D z' w'). apply (near1 z1 w1 H1 d x' y'); auto; now rewrite ?E1, ?E2.
  - intros x y Uxy P. apply NNPP. intro N. apply P. intros z1 w1 H1 E1 E2. apply (C z1 w1); [split; [exact H1|now rewrite E1, E2]|]. intros d dp. apply NNPP. intro N'. apply N. exists d. split; [exact dp|]. intros x' y' U' D1 D2 P'. apply N'.
    destruct (start e He u0 x' y') as (z2 & w2 & H2 & F1 & F2). exists z2, w2. split; [|now apply (P' z2 w2)]. apply (near1 z1 w1 H1 d x' y'); auto; now rewrite ?E1, ?E2. }
destruct Gz as [G1 (s & Hs & Zs)]. split; [intros r Hr; apply G1; lra|exists s; split; [lra|exact Zs]].
Qed.
End Family.
End Window.
