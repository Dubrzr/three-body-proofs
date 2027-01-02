(* A connected open set of motions which never escape: they are all bounded by the same number, in the future and in the past. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Lips Area Room Sit Air Launch Window Final Past.
Open Scope R_scope.

(* ---- a connected open set stays connected without its centre ---- *)
Lemma openset_puncture U : openset U -> openset (fun x y => U x y /\ ~ (x = 0 /\ y = 0)).
Proof.
intros O x y [Uxy N]. destruct (O x y Uxy) as (d & dp & D). set (m := Rmax (Rabs x) (Rabs y)). assert (mp : 0 < m). { unfold m. destruct (Req_dec x 0) as [X|X]; [|apply Rlt_le_trans with (2 := Rmax_l _ _); now apply Rabs_pos_lt]. destruct (Req_dec y 0) as [Y|Y]; [exfalso; now apply N|apply Rlt_le_trans with (2 := Rmax_r _ _); now apply Rabs_pos_lt]. }
exists (Rmin d m). split; [now apply Rmin_glb_lt|]. intros x' y' A B. assert (M1 := Rmin_l d m). assert (M2 := Rmin_r d m). split; [apply D; lra|]. intros [-> ->]. rewrite Rminus_0_l, Rabs_Ropp in A, B. assert (m < m) by (unfold m at 1; apply Rmax_lub_lt; lra). lra.
Qed.
Lemma sumsq a b : a^2+b^2 = 0 -> a = 0 /\ b = 0. Proof. intro H. assert (A := pow2_ge_0 a). assert (B := pow2_ge_0 b). split; apply Rsqr_0_uniq; unfold Rsqr; nra. Qed.
Lemma connex_puncture U : openset U -> connex U -> connex (fun x y => U x y /\ ~ (x = 0 /\ y = 0)).
Proof.
intros O C P (x0 & y0 & [U0 N0] & P0) PO PC x y [Uxy Nxy]. set (V := fun x y => U x y /\ ~ (x = 0 /\ y = 0)) in *.
destruct (classic (U 0 0)) as [Uc|Uc].
2: { assert (Nc : forall x y, U x y -> ~ (x = 0 /\ y = 0)) by (intros a b Uab [-> ->]; contradiction). apply (C P); [now exists x0, y0| | |exact Uxy].
  - intros a b Uab Pab. destruct (PO a b (conj Uab (Nc a b Uab)) Pab) as (d & dp & D). exists d. split; [exact dp|]. intros a' b' U'. apply D. split; [exact U'|now apply Nc].
  - intros a b Uab Pab. destruct (PC a b (conj Uab (Nc a b Uab)) Pab) as (d & dp & D). exists d. split; [exact dp|]. intros a' b' U'. apply D. split; [exact U'|now apply Nc]. }
destruct (O 0 0 Uc) as (d & dp & D). assert (Sq : forall a b, -d < a < d -> -d < b < d -> U a b) by (intros a b A B; apply D; rewrite Rminus_0_r; now apply Rabs_lt_between).
(* P is constant near the centre, out of the centre *)
assert (Cst : forall a b a' b', -d < a < d -> -d < b < d -> ~ (a = 0 /\ b = 0) -> -d < a' < d -> -d < b' < d -> ~ (a' = 0 /\ b' = 0) -> P a b -> P a' b').
{ assert (Sg : forall a b a' b', -d < a < d -> -d < b < d -> -d < a' < d -> -d < b' < d -> (forall t, 0 <= t <= 1 -> ~ (a+t*(a'-a) = 0 /\ b+t*(b'-b) = 0)) -> P a b -> P a' b').
  { intros a b a' b' A B A' B' N. apply (segment V P a b a' b'); auto. intros t Ht. split; [|now apply N]. apply Sq; now apply conv. }
  intros a b a' b' A B N A' B' N' Pab. destruct (classic (exists t, 0 <= t <= 1 /\ a+t*(a'-a) = 0 /\ b+t*(b'-b) = 0)) as [(t & Ht & Ea & Eb)|G].
  - assert (S2 : 0 < a^2+b^2). { assert (X := pow2_ge_0 a). assert (Y := pow2_ge_0 b). destruct (Req_dec (a^2+b^2) 0) as [E|E]; [exfalso; now apply N, sumsq|lra]. } assert (S2' : 0 < a'^2+b'^2). { assert (X := pow2_ge_0 a'). assert (Y := pow2_ge_0 b'). destruct (Req_dec (a'^2+b'^2) 0) as [E|E]; [exfalso; now apply N', sumsq|lra]. }
    (* through the point (-b, a) *)
    assert (P1 : P (-b) a). { apply (Sg a b (-b) a); auto; try lra. intros s Hs [F1 F2]. assert (F : (a+s*(-b-a))^2+(b+s*(a-b))^2 = ((1-s)^2+s^2)*(a^2+b^2)) by ring. rewrite F1, F2 in F. assert (T := pow2_ge_0 (s-1/2)). assert (Y : 0 < (1-s)^2+s^2) by (replace ((1-s)^2+s^2) with (2*(s-1/2)^2+1/2) by field; lra). assert (T' := Rmult_lt_0_compat _ _ Y S2). lra. }
    apply (Sg (-b) a a' b'); auto; try lra. intros s Hs [F1 F2].
    assert (Or : -b*a'+a*b' = 0). { assert (t <> 0) by (intros ->; apply N; split; lra). assert (X : t*(-b*a'+a*b') = a*(b+t*(b'-b))-b*(a+t*(a'-a))) by ring. rewrite Ea, Eb in X. apply Rmult_eq_reg_l with t; [lra|assumption]. }
    assert (F : (-b+s*(a'--b))^2+(a+s*(b'-a))^2 = (1-s)^2*(a^2+b^2)+s^2*(a'^2+b'^2)+2*s*(1-s)*(-b*a'+a*b')) by ring. rewrite F1, F2, Or in F. assert (X1 : 0 <= (1-s)^2) by apply pow2_ge_0. assert (X2 : 0 <= s^2) by apply pow2_ge_0.
    assert (X3 := Rmult_le_pos _ _ X1 (Rlt_le _ _ S2)). assert (X4 := Rmult_le_pos _ _ X2 (Rlt_le _ _ S2')). destruct (Rle_dec s (1/2)).
    assert (Y : 0 < (1-s)^2) by (apply pow_lt; lra). assert (T' := Rmult_lt_0_compat _ _ Y S2). lra. assert (Y : 0 < s^2) by (apply pow_lt; lra). assert (T' := Rmult_lt_0_compat _ _ Y S2'). lra.
  - apply (Sg a b a' b'); auto. intros t Ht [E1 E2]. apply G. now exists t. }
set (h := d/2). assert (hd : -d < h < d) by (unfold h; lra). assert (zd : -d < 0 < d) by lra. assert (hn : ~ (h = 0 /\ 0 = 0)) by (unfold h; lra).
(* value at the centre: the value around it *)
set (P' := fun a b => (a = 0 /\ b = 0 /\ P h 0) \/ (~ (a = 0 /\ b = 0) /\ P a b)).
assert (T : P' x y).
{ apply (C P'); [exists x0, y0; split; [exact U0|now right]| | |exact Uxy].
  - intros a b Uab [(-> & -> & Ph)|[Nab Pab]].
    + exists d. split; [exact dp|]. intros a' b' _ A B. rewrite Rminus_0_r in A, B. apply Rabs_lt_between in A. apply Rabs_lt_between in B. destruct (classic (a' = 0 /\ b' = 0)) as [[-> ->]|N']; [left; auto|right]. split; [exact N'|]. now apply (Cst h 0 a' b').
    + destruct (PO a b (conj Uab Nab) Pab) as (r & rp & R). destruct (openset_puncture U O a b (conj Uab Nab)) as (r' & rp' & R'). exists (Rmin r r'). split; [now apply Rmin_glb_lt|]. intros a' b' U' A B. assert (M1 := Rmin_l r r'). assert (M2 := Rmin_r r r').
      assert (V' : V a' b') by (apply R'; lra). right. split; [apply V'|]. apply R; [exact V'|lra|lra].
  - intros a b Uab NP. destruct (classic (a = 0 /\ b = 0)) as [[-> ->]|Nab].
    + exists d. split; [exact dp|]. intros a' b' _ A B. rewrite Rminus_0_r in A, B. apply Rabs_lt_between in A. apply Rabs_lt_between in B. intros [(-> & -> & Ph)|[N' P1]]; apply NP; left; split; auto. split; [reflexivity|]. now apply (Cst a' b' h 0).
    + destruct (PC a b (conj Uab Nab)) as (r & rp & R). { intro Pab. apply NP. right. now split. } destruct (openset_puncture U O a b (conj Uab Nab)) as (r' & rp' & R'). exists (Rmin r r'). split; [now apply Rmin_glb_lt|]. intros a' b' U' A B. assert (M1 := Rmin_l r r'). assert (M2 := Rmin_r r r').
      assert (V' : V a' b') by (apply R'; lra). intros [(E1 & E2 & _)|[_ P1]]; [apply (proj2 V'); now split|]. apply (R a' b' V'); [lra|lra|exact P1]. }
destruct T as [(-> & -> & _)|[_ T]]; [exfalso; apply Nxy; now split|exact T].
Qed.

Section Uniform.
Variable e : R.
Hypothesis He : 0 < e < 1.
Notation mot := (motion (rho e) (fz e)).
Notation from := (from e).
Notation thrown := (Final.thrown).
Definition calm u0 (U : pset) := forall z w, from u0 U z w -> forall u, u0 <= u -> ~ thrown z w u.

(* ---- the past ---- *)
Lemma cap u0 U z w b : openset U -> calm u0 U -> from u0 U z w -> b <= u0 -> 0 < z b -> w b < 0 -> 2 < w b^2*z b -> False.
Proof.
intros O C [H Uz] Hb A B F. destruct (O _ _ Uz) as (g & gp & G). set (E := exp (MM e*Rabs (u0-b))). assert (Ep : 0 < E) by apply exp_pos. set (d := g/(4*E)). assert (dp : 0 < d) by (apply Rdiv_lt_0_compat; lra).
set (x := z b) in *. set (y := - w b). assert (yp : 0 < y) by (unfold y; lra). replace (w b^2) with (y^2) in F by (unfold y; ring). set (q := 2*y*x+y^2). assert (qp : 0 < q) by (unfold q; nra).
set (r := Rmin (Rmin (Rmin (x/2) (y/2)) ((y^2*x-2)/(2*q))) d). assert (rp : 0 < r) by (repeat apply Rmin_glb_lt; try lra; apply Rdiv_lt_0_compat; lra).
assert (r1 : r <= x/2) by (do 2 (eapply Rle_trans; [apply Rmin_l|]); apply Rmin_l). assert (r2 : r <= y/2) by (do 2 (eapply Rle_trans; [apply Rmin_l|]); apply Rmin_r). assert (r4 : r <= d) by apply Rmin_r.
assert (r3 : r*q < y^2*x-2). { assert (T : r <= (y^2*x-2)/(2*q)) by (eapply Rle_trans; [apply Rmin_l|apply Rmin_r]). apply Rmult_le_compat_r with (r := q) in T; [|lra]. replace ((y^2*x-2)/(2*q)*q) with ((y^2*x-2)/2) in T by (field; lra). lra. }
apply (no_capture e He b x (w b) r rp); [lra|unfold y in *; lra| |].
- intros x' y' [D1 D2]. apply Rabs_le_between in D1. apply Rabs_le_between in D2. apply Rlt_le_trans with ((y-r)^2*(x-r)).
  + replace ((y-r)^2*(x-r)) with (y^2*x-r*q+r^2*(x+2*y-r)) by (unfold q; ring). assert (0 <= r^2*(x+2*y-r)) by (apply Rmult_le_pos; [apply pow2_ge_0|lra]). lra.
  + apply Rmult_le_compat; [apply pow2_ge_0|lra| |lra]. replace (y'^2) with ((-y')^2) by ring. apply pow_incr. unfold y in *. lra.
- intros z' w' H' [D1 D2] u Hu Th. destruct (near e He z' w' z w b u0 d H' H ltac:(fold x; lra) ltac:(lra)) as [N1 N2]. fold E in N1, N2. replace (2*d*E) with (g/2) in N1, N2 by (unfold d; field; lra).
  apply (C z' w') with (u := Rmax u u0); [split; [exact H'|apply G; lra]|apply Rmax_r|]. apply (thrown_keep e He z' w' u H' Th). apply Rmax_l.
Qed.
Lemma thrown_opp z w u : thrown z w u -> thrown (fun s => - z s) (fun s => - w s) u.
Proof. intros [L|L]; [right|left; exact L]. destruct L as (A & B & C). unfold lau. rewrite !Ropp_involutive. now split. Qed.
Theorem past u0 U z w : openset U -> calm u0 U -> from u0 U z w -> forall T, exists s, s <= T /\ z s = 0.
Proof.
intros O C [H Uz] T. destruct (O _ _ Uz) as (g & gp & G).
destruct (comes_back e He _ _ (-u0) g (rev e z w H) gp) with (T := -T) as (s & Hs & Zs); [|exists (-s); split; [lra|lra]].
cbv beta. rewrite Ropp_involutive. intros r v Hr D1 D2 u Hu Th. assert (H1 := rev e r v Hr).
assert (U1 : U (- r (-u0)) (v (-u0))). { apply G; [|exact D2]. replace (- r (-u0)-z u0) with (-(r (-u0)-- z u0)) by ring. now rewrite Rabs_Ropp. }
destruct Th as [(A & B & F)|(A & B & F)].
- (* falling from below *)
  assert (I1 : from u0 (fun x y => U (-x) (-y)) (fun s => - - r (-s)) (fun s => - v (-s))) by (split; [exact (neg e _ _ H1)|cbv beta; rewrite !Ropp_involutive; exact U1]).
  apply (cap u0 (fun x y => U (-x) (-y)) _ _ (-u)) with (3 := I1); cbv beta; rewrite ?Ropp_involutive; [| |lra|exact A|lra|replace ((- v u)^2) with (v u^2) by ring; exact F].
  + intros x y Uxy. destruct (O _ _ Uxy) as (d & dp & D). exists d. split; [exact dp|]. intros x' y' E1 E2. apply D; [replace (-x'--x) with (-(x'-x)) by ring|replace (-y'--y) with (-(y'-y)) by ring]; now rewrite Rabs_Ropp.
  + intros z' w' [H' U'] u' Hu' Th. apply (C _ _ (conj (neg e _ _ H') U') u' Hu'). now apply thrown_opp.
- apply (cap u0 U _ _ (-u) O C (conj H1 U1)); cbv beta; rewrite ?Ropp_involutive; [lra|exact A|lra|replace (v u^2) with ((- v u)^2) by ring; exact F].
Qed.

(* ---- all the trips are shorter than the same length ---- *)
Theorem tame u0 U : openset U -> connex U -> calm u0 U -> (forall x y, U x y -> ~ (x = 0 /\ y = 0)) -> exists Z, forall z w, from u0 U z w -> forall s, u0 <= s -> Rabs (z s) <= Z.
Proof.
intros O CU C nc. assert (pi0 := PI_RGT_0). assert (vp := Vp e He). destruct (windowA e He) as (A0 & A0p & wA).
destruct (classic (exists x y, U x y)) as [(x0 & y0 & U0)|N]; [|exists 0; intros z w [_ Uz]; exfalso; apply N; now exists (z u0), (w u0)].
destruct (start e He u0 x0 y0) as (q & v & Hq & E1 & E2). assert (Iq : from u0 U q v) by (split; [exact Hq|now rewrite E1, E2]).
assert (nz : forall z w, from u0 U z w -> forall s, z s = 0 -> w s <> 0). { intros z w [H Uz] s Z W. apply (nc _ _ Uz). exact (zero e He z w s H Z W u0). }
assert (bef : forall z w, from u0 U z w -> forall T, exists s, s <= T /\ z s = 0) by (intros z w I; now apply (past u0 U z w)).
assert (aft : forall z w, from u0 U z w -> forall T, exists s, T <= s /\ z s = 0).
{ intros z w [H Uz]. destruct (O _ _ Uz) as (g & gp & G). apply (comes_back e He z w u0 g H gp). intros z' w' H' D1 D2. apply (C z' w'). split; [exact H'|now apply G]. }
(* the trips which end after u0 are not too long *)
assert (trips : exists Lm, 0 < Lm /\ forall z w c0 c1, from u0 U z w -> z c0 = 0 -> u0 < c1 -> (forall s, c0 < s < c1 -> z s <> 0) -> c1-c0 <= Lm).
{ apply NNPP. intro N. assert (long : forall L, 0 < L -> exists z w c0 c1, from u0 U z w /\ z c0 = 0 /\ u0 < c1 /\ (forall s, c0 < s < c1 -> z s <> 0) /\ L < c1-c0).
  { intros L Lp. apply NNPP. intro F. apply N. exists L. split; [exact Lp|]. intros z w c0 c1 I Z0 U1 NN. apply Rnot_lt_le. intro X. apply F. now exists z, w, c0, c1. }
  (* what it says about all the others *)
  assert (W : forall z w c0 c1, from u0 U z w -> z c0 = 0 -> (forall s, c0 < s < c1 -> z s <> 0) -> A0+4*PI < c1-c0 -> exists k, let al := -(PI/2)+2*PI*IZR k in let L := c1-c0-4*PI in c0 < al <= c0+2*PI /\ forall z w, from u0 U z w -> (forall s, al <= s <= al+L -> z s <> 0) /\ exists s, al-2*PI <= s <= al /\ z s = 0).
  { intros z w c0 c1 I Z0 NN Len. apply (long_trip e He A0 A0p wA u0 U (c0-2*PI) CU nz) with (z0 := z) (w0 := w); auto; [|lra]. intros z' w' I'. destruct (bef z' w' I' (c0-2*PI-1)) as (s & Hs & Zs). exists s. split; [lra|exact Zs]. }
  (* the star q has a zero before, and a zero after *)
  destruct (bef q v Iq (u0-4*PI)) as (p & Hp & Zp). destruct (aft q v Iq (u0+2*PI)) as (p' & Hp' & Zp'). set (L0 := A0+4*PI+(p'+4*PI-(p-2*PI))). assert (L0p : 0 < L0) by (unfold L0; lra).
  destruct (O _ _ U0) as (g & gp & G).
  apply (no_room e He u0 x0 y0 (g/2) (2*V e*(2*PI)) (V e)); [lra|apply Rmult_le_pos; lra|lra| |].
  - intros L Lp. destruct (long (L0+L+4*PI) ltac:(lra)) as (z & w & c0 & c1 & I & Z0 & U1 & NN & Len). destruct (W z w c0 c1 I Z0 NN ltac:(unfold L0 in *; lra)) as (k & Hk). exists k. cbv zeta in *. set (al := -(PI/2)+2*PI*IZR k) in *. destruct Hk as [Ha F].
    assert (c0u : u0 <= c0). { apply Rnot_lt_le. intro X. destruct (F q v Iq) as [Fq _]. assert (p' > al+(c1-c0-4*PI)) by (apply Rnot_le_lt; intro Y; exact (Fq p' ltac:(lra) Zp')). assert (p < al) by (apply Rnot_le_lt; intro Y; exact (Fq p ltac:(lra) Zp)). unfold L0 in Len. lra. }
    split; [lra|]. intros z' w' H' B1 B2. assert (I' : from u0 U z' w') by (split; [exact H'|apply G; lra]). destruct (F z' w' I') as [N1 Y]. split; [intros s Hs; apply N1; unfold L0 in *; lra|]. apply (in_box e He z' w' u0 al H' (C z' w' I') Y); [destruct (aft z' w' I' al) as (r & Hr & Zr); now exists r|apply N1; unfold L0 in *; lra].
  - intros z' w' H' B1 B2. assert (I' : from u0 U z' w') by (split; [exact H'|apply G; lra]). split; [exact (nz z' w' I')|exact (aft z' w' I')]. }
destruct trips as (Lm & Lp & T). exists (2*V e*Lm). intros z w I s Hs. assert (B0 : 0 <= 2*V e*Lm) by (apply Rmult_le_pos; lra). destruct (Req_dec (z s) 0) as [X|X]; [rewrite X, Rabs_R0; exact B0|].
destruct (bef z w I (s-1)) as (p & Hp & Zp). destruct (aft z w I (s+1)) as (p' & Hp' & Zp'). destruct (around e z w p p' s (proj1 I) Zp Zp' ltac:(lra) X) as (c0 & c1 & C0 & C1 & Z0 & Z1 & NN).
destruct (aloft e He z w c0 c1 (V e) (proj1 I) ltac:(lra) Z0 Z1 NN (slow_cross e He z w u0 c0 (proj1 I) (C z w I) Z0) (slow_cross e He z w u0 c1 (proj1 I) (C z w I) Z1) s ltac:(lra)) as [_ Y]. assert (Tl := T z w c0 c1 I Z0 ltac:(lra) NN).
apply Rle_trans with (1 := Y). apply Rmult_le_compat_l; lra.
Qed.

(* ---- in the future and in the past ---- *)
Theorem uniform_bound u0 U : openset U -> connex U -> calm u0 U -> exists Z, forall z w, from u0 U z w -> forall s, Rabs (z s) <= Z.
Proof.
intros O CU C. set (U' := fun x y => U x y /\ ~ (x = 0 /\ y = 0)). assert (O' : openset U') by now apply openset_puncture. assert (CU' : connex U') by now apply connex_puncture. assert (C' : calm u0 U') by (intros z w [H [Uz _]]; apply C; now split).
destruct (tame u0 U' O' CU' C' (fun x y K => proj2 K)) as (Z1 & B1).
(* the same family, seen backwards *)
set (Ur := fun x y => U' (-x) y).
assert (Or : openset Ur). { intros x y K. destruct (O' _ _ K) as (d & dp & D). exists d. split; [exact dp|]. intros x' y' E1 E2. apply D; [replace (-x'--x) with (-(x'-x)) by ring; now rewrite Rabs_Ropp|exact E2]. }
assert (CUr : connex Ur).
{ intros P (x0 & y0 & U0 & P0) PO PC x y Uxy. assert (T : P (-(-x)) y); [|now rewrite Ropp_involutive in T].
  apply (CU' (fun a b => P (-a) b)); [exists (-x0), y0; split; [exact U0|now rewrite Ropp_involutive]| | |exact Uxy].
  - intros a b Uab Pab. destruct (PO (-a) b ltac:(unfold Ur; now rewrite Ropp_involutive) Pab) as (d & dp & D). exists d. split; [exact dp|]. intros a' b' K E1 E2. apply D; [unfold Ur; now rewrite Ropp_involutive|replace (-a'--a) with (-(a'-a)) by ring; now rewrite Rabs_Ropp|exact E2].
  - intros a b Uab Pab. destruct (PC (-a) b ltac:(unfold Ur; now rewrite Ropp_involutive) Pab) as (d & dp & D). exists d. split; [exact dp|]. intros a' b' K E1 E2. apply D; [unfold Ur; now rewrite Ropp_involutive|replace (-a'--a) with (-(a'-a)) by ring; now rewrite Rabs_Ropp|exact E2]. }
assert (Cr : calm (-u0) Ur).
{ intros r v [Hr K] u Hu Th. assert (I : from u0 U' (fun s => - r (-s)) (fun s => v (-s))) by (split; [now apply rev|exact K]).
  destruct (thrown_far e He r v u Hr Th 0) as (T & HT & F). destruct (past u0 U' _ _ O' C' I (-T)) as (s & Hs & Zs). specialize (F (-s) ltac:(lra)). replace (r (-s)) with 0 in F by lra. rewrite Rabs_R0 in F. lra. }
assert (Nr : forall x y, Ur x y -> ~ (x = 0 /\ y = 0)) by (intros x y [_ K] [-> ->]; apply K; split; [apply Ropp_0|reflexivity]).
destruct (tame (-u0) Ur Or CUr Cr Nr) as (Z2 & B2).
exists (Rmax 0 (Rmax Z1 Z2)). intros z w [H Uz] s. destruct (classic (z u0 = 0 /\ w u0 = 0)) as [[E1 E2]|N]. { rewrite (proj1 (zero e He z w u0 H E1 E2 s)), Rabs_R0. apply Rmax_l. }
eapply Rle_trans; [|apply Rmax_r]. destruct (Rle_dec u0 s) as [l|l]; [eapply Rle_trans; [apply (B1 z w); [split; [exact H|now split]|exact l]|apply Rmax_l]|].
eapply Rle_trans; [|apply Rmax_r]. assert (I2 : from (-u0) Ur (fun s => - z (-s)) (fun s => w (-s))) by (split; [now apply rev|unfold Ur; cbv beta; rewrite !Ropp_involutive; now split]). assert (X := B2 _ _ I2 (-s) ltac:(lra)). cbv beta in X. now rewrite Ropp_involutive, Rabs_Ropp in X.
Qed.
End Uniform.
