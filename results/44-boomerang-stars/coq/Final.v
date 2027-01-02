(* As close as you like to a motion without bound, another one is thrown away for ever. *)
From Coq Require Import Reals Lra Lia Psatz Classical ClassicalChoice. From Coquelicot Require Import Coquelicot. Require Import Lips Area Room Sit Air Launch Window.
Open Scope R_scope.

Section Final.
Variable e : R.
Hypothesis He : 0 < e < 1.
Notation mot := (motion (rho e) (fz e)).
Definition thrown (z w : R -> R) u := lau z w u \/ lau (fun s => - z s) (fun s => - w s) u.

Lemma stays (g : R -> R) T : (forall s, continuous g s) -> (forall s, T <= s -> g s <> 0) -> 0 < g T -> forall s, T <= s -> 0 < g s.
Proof. intros C N P s Hs. apply Rnot_le_lt. intro X. destruct (Req_dec T s) as [->|ne]; [lra|]. destruct (first_zero g T s C ltac:(lra) P X) as (c & Hc & Z & _). exact (N c ltac:(lra) Z). Qed.
Lemma around z w p q s : mot z w -> z p = 0 -> z q = 0 -> p < s < q -> z s <> 0 -> exists c0 c1, p <= c0 < s /\ s < c1 <= q /\ z c0 = 0 /\ z c1 = 0 /\ forall r, c0 < r < c1 -> z r <> 0.
Proof.
intros H P Q Hs N.
assert (T : forall g : R -> R, (forall s, continuous g s) -> g p = 0 -> g q = 0 -> 0 < g s -> exists c0 c1, p <= c0 < s /\ s < c1 <= q /\ g c0 = 0 /\ g c1 = 0 /\ forall r, c0 < r < c1 -> 0 < g r).
{ intros g C A B S. destruct (last_zero g p s C ltac:(lra) ltac:(lra) S) as (c0 & H0 & Z0 & P0). destruct (first_zero g s q C ltac:(lra) S ltac:(lra)) as (c1 & H1 & Z1 & P1). exists c0, c1. repeat split; try assumption; try lra. intros r Hr. destruct (Rle_dec r s); [apply P0|apply P1]; lra. }
destruct (Rlt_dec 0 (z s)) as [S|S].
- destruct (T z (fun s => zc e z w s H) P Q S) as (c0 & c1 & A & B & C & D & E). exists c0, c1. repeat split; try assumption; try lra. intros r Hr X. specialize (E r Hr). lra.
- destruct (T (fun s => - z s) (fun s => zc e _ _ s (neg e z w H)) ltac:(lra) ltac:(lra) ltac:(lra)) as (c0 & c1 & A & B & C & D & E). exists c0, c1. repeat split; try assumption; try lra. intros r Hr X. specialize (E r Hr). lra.
Qed.
(* during a trip: speed and height *)
Lemma aloft z w c0 c1 V : mot z w -> c0 < c1 -> z c0 = 0 -> z c1 = 0 -> (forall r, c0 < r < c1 -> z r <> 0) -> Rabs (w c0) <= V -> Rabs (w c1) <= V -> forall s, c0 <= s <= c1 -> Rabs (w s) <= V /\ Rabs (z s) <= 2*V*(s-c0).
Proof.
intros H L Z0 Z1 N B0 B1. assert (Vp : 0 <= V) by (eapply Rle_trans; [apply Rabs_pos|exact B0]).
assert (T : forall z w, mot z w -> (forall r, c0 < r < c1 -> 0 < z r) -> Rabs (w c0) <= V -> Rabs (w c1) <= V -> forall s, c0 <= s <= c1 -> Rabs (w s) <= V).
{ clear -He L Vp. intros z w H P B0 B1 s Hs. apply Rabs_le_between in B0. apply Rabs_le_between in B1. apply Rabs_le. split.
  - destruct (Req_dec s c1) as [->|n]; [lra|]. assert (X := slowing e He z w s c1 H ltac:(lra) ltac:(intros r Hr; apply P; lra)). lra.
  - destruct (Req_dec c0 s) as [<-|n]; [lra|]. assert (X := slowing e He z w c0 s H ltac:(lra) ltac:(intros r Hr; apply P; lra)). lra. }
assert (W : forall s, c0 <= s <= c1 -> Rabs (w s) <= V).
{ set (m0 := (c0+c1)/2). assert (Nm : z m0 <> 0) by (apply N; unfold m0; lra).
  assert (S : (forall r, c0 < r < c1 -> 0 < z r) \/ (forall r, c0 < r < c1 -> 0 < - z r)).
  { assert (K : forall g : R -> R, (forall s, continuous g s) -> (forall r, c0 < r < c1 -> g r <> 0) -> 0 < g m0 -> forall r, c0 < r < c1 -> 0 < g r).
    { intros g C NN P r Hr. apply Rnot_le_lt. intro X. assert (r <> m0) by (intros ->; lra). destruct (Rlt_dec m0 r) as [l|l].
      destruct (first_zero g m0 r C l P X) as (c & Hc & Zc & _). apply (NN c); [unfold m0 in Hc; lra|exact Zc].
      destruct (last_zero g r m0 C ltac:(lra) X P) as (c & Hc & Zc & _). apply (NN c); [unfold m0 in Hc; lra|exact Zc]. }
    destruct (Rlt_dec 0 (z m0)) as [P|P]; [left; apply (K z); auto; intro; now apply (zc e z w)|right; apply (K (fun s => - z s)); [intro; now apply (zc e _ _ s (neg e z w H))|intros r Hr X; apply (N r Hr); lra|lra]]. }
  destruct S as [P|P]; [now apply (T z w)|]. intros s Hs. rewrite <- Rabs_Ropp. apply (T _ _ (neg e z w H)); auto; rewrite Rabs_Ropp; assumption. }
intros s Hs. split; [now apply W|]. assert (X := mvt_bound z (fun s => rho e s*w s) c0 s (2*V) ltac:(lra) ltac:(intros; apply H)). rewrite Z0, Rminus_0_r in X. apply X. intros r Hr. rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; [|apply W; lra]. assert (R := rho_b e He r). apply Rabs_le. lra.
Qed.
(* a star which does not come back any more: a neighbour is thrown away *)
Lemma perturb z w u0 T g : mot z w -> 0 < g -> (forall s, T <= s -> 0 < z s) -> exists z' w', mot z' w' /\ Rabs (z' u0-z u0) < g /\ Rabs (w' u0-w u0) < g /\ exists u, T < u /\ lau z' w' u.
Proof.
intros H gp P. set (E := exp (MM e*Rabs (u0-T))). assert (Ep : 0 < E) by apply exp_pos. set (h := g/(4*E)). assert (hp : 0 < h) by (apply Rdiv_lt_0_compat; lra).
destruct (start e He T (z T) (w T+h)) as (z' & w' & H' & E1 & E2). exists z', w'. split; [exact H'|].
destruct (near e He z' w' z w T u0 h H' H) as [N1 N2]; [rewrite E1, Rminus_diag_eq, Rabs_R0 by reflexivity; lra|rewrite E2; replace (w T+h-w T) with h by ring; rewrite Rabs_pos_eq; lra|]. fold E in N1, N2. replace (2*h*E) with (g/2) in N1, N2 by (unfold h; field; lra).
split; [lra|split; [lra|]]. apply (parab e He z w z' w' T H H'); [now rewrite E1|left; apply P; lra|rewrite E2; lra|intros s Hs; apply P; lra].
Qed.

Lemma thrown_keep z w a : mot z w -> thrown z w a -> forall s, a <= s -> thrown z w s.
Proof. intros H [L|L] s Hs; [left; now apply (lau_keep e He z w a)|right; now apply (lau_keep e He _ _ a (neg e z w H))]. Qed.
Lemma thrown_neg z w u : thrown (fun s => - z s) (fun s => - w s) u -> thrown z w u.
Proof. intros [L|L]; [now right|left]. destruct L as (A & B & C). unfold lau in *. rewrite !Ropp_involutive in *. now split. Qed.
Definition V := 2/(1-e).
Lemma Vp : 2 < V. Proof. unfold V. apply Rlt_div_r; lra. Qed.
(* if no neighbour is thrown away, the star comes back again and again *)
Lemma comes_back z w u0 g : mot z w -> 0 < g -> (forall z' w', mot z' w' -> Rabs (z' u0-z u0) < g -> Rabs (w' u0-w u0) < g -> forall u, u0 <= u -> ~ thrown z' w' u) -> forall T, exists s, T <= s /\ z s = 0.
Proof.
intros H gp calm T. apply NNPP. intro N. set (T1 := Rmax T u0). assert (M1 := Rmax_l T u0). assert (M2 := Rmax_r T u0). fold T1 in M1, M2.
assert (NN : forall s, T1 <= s -> z s <> 0) by (intros s Hs X; apply N; exists s; split; [lra|exact X]).
destruct (Rlt_dec 0 (z T1)) as [P|P].
- destruct (perturb z w u0 T1 g H gp) as (z' & w' & H' & D1 & D2 & u & Hu & Lu); [apply stays; [intro; now apply (zc e z w)|exact NN|exact P]|]. apply (calm z' w' H' D1 D2 u); [lra|now left].
- assert (P' : 0 < - z T1) by (specialize (NN T1 (Rle_refl _)); lra).
  destruct (perturb _ _ u0 T1 g (neg e z w H) gp) as (z' & w' & H' & D1 & D2 & u & Hu & Lu); [apply (stays (fun s => - z s)); [intro s; now apply (zc e _ _ s (neg e z w H))|intros s Hs X; apply (NN s Hs); lra|exact P']|].
  apply (calm _ _ (neg e z' w' H')) with (u := u); [| |lra|].
  + replace (- z' u0-z u0) with (-(z' u0-- z u0)) by ring. now rewrite Rabs_Ropp.
  + replace (- w' u0-w u0) with (-(w' u0-- w u0)) by ring. now rewrite Rabs_Ropp.
  + apply thrown_neg. left. destruct Lu as (L1 & L2 & L3). unfold lau. rewrite !Ropp_involutive. now split.
Qed.
Lemma slow_cross z w u0 c : mot z w -> (forall u, u0 <= u -> ~ thrown z w u) -> z c = 0 -> Rabs (w c) <= V.
Proof.
intros H calm Z. apply Rnot_lt_le. intro F. assert (v := Vp). assert (VV : 4/(1-e) <= V^2). { unfold V. replace ((2/(1-e))^2) with (4/(1-e)*/(1-e)) by (field; lra). assert (1 <= /(1-e)) by (rewrite <- Rinv_1 at 1; apply Rinv_le_contravar; lra). assert (0 < 4/(1-e)) by (apply Rdiv_lt_0_compat; lra). nra. }
assert (T : exists u, thrown z w u).
{ destruct (Rlt_dec 0 (w c)) as [P|P].
  - rewrite Rabs_pos_eq in F by lra. destruct (fast e He z w c H Z P ltac:(nra)) as (u & Hu & Lu). exists u. now left.
  - assert (P' : w c < 0) by (destruct (Req_dec (w c) 0) as [X|X]; [rewrite X, Rabs_R0 in F; lra|lra]). rewrite Rabs_left in F by exact P'. destruct (fast e He _ _ c (neg e z w H) ltac:(lra) ltac:(lra) ltac:(nra)) as (u & Hu & Lu). exists u. now right. }
destruct T as (u & T). apply (calm (Rmax u u0) (Rmax_r _ _)). apply (thrown_keep z w u H T). apply Rmax_l.
Qed.

(* ---- there is not enough room ---- *)
Lemma no_room u0 x0 y0 a X Y : 0 < a -> 0 <= X -> 0 <= Y ->
  (forall L, 0 < L -> exists k, let al := -(PI/2)+2*PI*IZR k in u0 <= al /\ forall z w, mot z w -> Rabs (z u0-x0) <= a -> Rabs (w u0-y0) <= a -> (forall s, al <= s <= al+L -> z s <> 0) /\ Rabs (z al) <= X /\ Rabs (w al) <= Y) ->
  (forall z w, mot z w -> Rabs (z u0-x0) <= a -> Rabs (w u0-y0) <= a -> (forall s, z s = 0 -> w s <> 0) /\ forall T, exists s, T <= s /\ z s = 0) -> False.
Proof.
intros ap Xp Yp window ret. assert (pi0 := PI_RGT_0).
(* the returns are in a bounded time *)
assert (bounded : forall al, exists N, 0 <= N /\ forall z w, mot z w -> Rabs (z u0-x0) <= a -> Rabs (w u0-y0) <= a -> exists s, al <= s <= al+N /\ z s = 0).
{ intro al. assert (loc : forall p : R*R, exists del : posreal, Rabs (fst p-x0) <= a -> Rabs (snd p-y0) <= a -> forall z w, mot z w -> Rabs (z u0-fst p) < del -> Rabs (w u0-snd p) < del -> exists s, al <= s <= al+/del /\ z s = 0).
  { intros (p & q). simpl. destruct (classic (Rabs (p-x0) <= a /\ Rabs (q-y0) <= a)) as [[B1 B2]|N]; [|exists (mkposreal 1 Rlt_0_1); intros B1 B2; exfalso; now apply N].
    destruct (start e He u0 p q) as (z & w & H & E1 & E2). destruct (ret z w H ltac:(now rewrite E1) ltac:(now rewrite E2)) as [nz I3]. destruct (I3 (al+1)) as (y & Hy & Zy).
    destruct (zero_open e He z w u0 H (y-1) (y+1) y ltac:(lra) Zy (nz y Zy)) as (r & rp & R). set (del := Rmin r (/(y+1-al))). assert (delp : 0 < del) by (apply Rmin_glb_lt; [exact rp|apply Rinv_0_lt_compat; lra]). exists (mkposreal del delp). simpl. intros _ _ z' w' H' D1 D2.
    destruct (R z' w') as (s & Hs & Zs). { split; [exact H'|]. rewrite E1, E2, (Rabs_minus_sym p), (Rabs_minus_sym q). assert (T := Rmin_l r (/(y+1-al))). fold del in T. lra. }
    exists s. split; [|exact Zs]. assert (T := Rmin_r r (/(y+1-al))). fold del in T. assert (y+1-al <= /del). { rewrite <- (Rinv_involutive (y+1-al)) by lra. apply Rinv_le_contravar; [exact delp|exact T]. } lra. }
  destruct (choice _ loc) as (dl & Dl). destruct (compactness_value_2d (x0-a) (x0+a) (y0-a) (y0+a) (fun p q => dl (p,q))) as (d0 & D0). exists (/d0). assert (dp0 := cond_pos d0). split; [left; now apply Rinv_0_lt_compat|].
  intros z w H B1 B2. specialize (D0 (z u0) (w u0)). apply Rabs_le_between in B1. apply Rabs_le_between in B2. destruct (NNPP _ (D0 ltac:(lra) ltac:(lra))) as (p & q & P1 & P2 & N1 & N2 & L).
  destruct (Dl (p,q) ltac:(simpl; apply Rabs_le; lra) ltac:(simpl; apply Rabs_le; lra) z w H N1 N2) as (s & Hs & Zs). exists s. split; [|exact Zs]. assert (/dl (p,q) <= /d0) by (apply Rinv_le_contravar; assumption). lra. }
(* as many disjoint patches of the same area as we like, in the box *)
set (s3 := 2*a*a). assert (s3p : 0 < s3) by (unfold s3; nra).
assert (patches : forall n, exists N (U : pset), 0 <= N /\ cont U (INR n*s3) /\ (forall x y, U x y -> Rabs x <= X /\ Rabs y <= Y) /\ forall z w, mot z w -> U (z (-(PI/2))) (w (-(PI/2))) -> exists s, -(PI/2) <= s <= -(PI/2)+N /\ z s = 0).
{ induction n as [|n (N & U & Np & CU & BU & RU)].
  - exists 0, (fun _ _ => False). split; [lra|split; [exists nil; simpl; split; [exact I|lra]|split; [intros x y []|intros z w _ []]]].
  - destruct (window (N+1) ltac:(lra)) as (k & alu & F). cbv zeta in alu, F. set (al := -(PI/2)+2*PI*IZR k) in *. destruct (bounded al) as (N' & Np' & B').
    set (P := fun x y => exists z w, mot z w /\ z al = x /\ w al = y /\ Rabs (z u0-x0) < a /\ Rabs (w u0-y0) < a).
    assert (CP : cont P s3) by (apply (area_kept e He u0 al x0 y0 a s3 alu ap); unfold s3; nra).
    exists (Rmax N N'), (fun x y => U x y \/ P x y). assert (M1 := Rmax_l N N'). assert (M2 := Rmax_r N N'). split; [lra|split; [|split]].
    + rewrite S_INR, Rmult_plus_distr_r, Rmult_1_l. apply (cont_add U P); auto. intros x y Ux (z & w & H & E1 & E2 & B1 & B2).
      destruct (RU _ _ (shift e z w k H)) as (s & Hs & Zs). { cbv beta. fold al. now rewrite E1, E2. } cbv beta in Zs. destruct (F z w H ltac:(lra) ltac:(lra)) as [NN _]. apply (NN (s+2*PI*IZR k)); [unfold al; lra|exact Zs].
    + intros x y [Ux|(z & w & H & E1 & E2 & B1 & B2)]; [now apply BU|]. destruct (F z w H ltac:(lra) ltac:(lra)) as [_ B]. now rewrite E1, E2 in B.
    + intros z w H [Ux|(z' & w' & H' & E1 & E2 & B1 & B2)]. { destruct (RU z w H Ux) as (s & Hs & Zs). exists s. split; [lra|exact Zs]. }
      destruct (B' z' w' H' ltac:(lra) ltac:(lra)) as (s & Hs & Zs). assert (S := same e He _ _ z w (-(PI/2)) (shift e z' w' k H') H). cbv beta in S. fold al in S. exists (s-2*PI*IZR k). split; [unfold al in Hs; lra|]. rewrite <- (proj1 (S E1 E2 (s-2*PI*IZR k))). replace (s-2*PI*IZR k+2*PI*IZR k) with s by ring. exact Zs. }
destruct (INR_unbounded (4*X*Y/s3)) as (n & Hn). destruct (patches n) as (N & U & _ & CU & BU & _). assert (B := box_bound U X Y (INR n*s3) Xp Yp BU CU). apply (Rmult_gt_compat_r s3) in Hn; [|exact s3p]. replace (4*X*Y/s3*s3) with (4*X*Y) in Hn by (field; lra). lra.
Qed.
(* in a trip, at a moment which follows a crossing by at most two turns, the star is in a fixed box *)
Lemma in_box z w u0 al : mot z w -> (forall u, u0 <= u -> ~ thrown z w u) -> (exists s, al-2*PI <= s <= al /\ z s = 0) -> (exists s, al <= s /\ z s = 0) -> z al <> 0 -> Rabs (z al) <= 2*V*(2*PI) /\ Rabs (w al) <= V.
Proof.
intros H calm (y & Hy & Zy) (q & Hq & Zq) nal. assert (vp := Vp). assert (y <> al) by (intros ->; exact (nal Zy)). assert (q <> al) by (intros ->; exact (nal Zq)).
destruct (around z w y q al H Zy Zq ltac:(lra) nal) as (b0 & b1 & B0 & B1 & Y0 & Y1 & NN).
destruct (aloft z w b0 b1 V H ltac:(lra) Y0 Y1 NN (slow_cross z w u0 b0 H calm Y0) (slow_cross z w u0 b1 H calm Y1) al ltac:(lra)) as [T1 T2]. split; [|exact T1]. apply Rle_trans with (1 := T2). apply Rmult_le_compat_l; lra.
Qed.

Section Core.
Variables (u0 a : R) (z0 w0 : R -> R).
Hypothesis ap : 0 < a.
Hypothesis H0 : mot z0 w0.
Hypothesis unb : forall Z T, exists s, T <= s /\ Z < Rabs (z0 s).
Hypothesis calm : forall z w, mot z w -> Rabs (z u0-z0 u0) < a -> Rabs (w u0-w0 u0) < a -> forall u, u0 <= u -> ~ thrown z w u.
Lemma cross z w : mot z w -> Rabs (z u0-z0 u0) < a -> Rabs (w u0-w0 u0) < a -> forall T, exists s, T <= s /\ z s = 0.
Proof.
intros H A B. set (g := Rmin (a-Rabs (z u0-z0 u0)) (a-Rabs (w u0-w0 u0))). assert (gp : 0 < g) by (apply Rmin_glb_lt; lra). assert (g1 := Rmin_l (a-Rabs (z u0-z0 u0)) (a-Rabs (w u0-w0 u0))). assert (g2 := Rmin_r (a-Rabs (z u0-z0 u0)) (a-Rabs (w u0-w0 u0))). fold g in g1, g2.
assert (tri : forall x y c d : R, Rabs (x-y) < d -> d <= a-Rabs (y-c) -> Rabs (x-c) < a) by (intros x y c d D1 D2; replace (x-c) with ((x-y)+(y-c)) by ring; eapply Rle_lt_trans; [apply Rabs_triang|lra]).
apply (comes_back z w u0 g H gp). intros z' w' H' D1 D2. apply (calm z' w' H' (tri _ _ _ _ D1 g1) (tri _ _ _ _ D2 g2)).
Qed.
Lemma start_nz : z0 u0 <> 0 \/ w0 u0 <> 0.
Proof. apply NNPP. intro N. apply not_or_and in N. destruct N as [A B]. apply NNPP in A. apply NNPP in B. destruct (unb 0 u0) as (s & _ & S). rewrite (proj1 (zero e He z0 w0 u0 H0 A B s)), Rabs_R0 in S. lra. Qed.

Theorem core : False.
Proof.
assert (pi0 := PI_RGT_0). assert (vp := Vp). destruct (windowA e He) as (A0 & A0p & wA).
(* a square which does not contain the star at rest in the middle *)
set (mx := Rmax (Rabs (z0 u0)) (Rabs (w0 u0))). assert (mxp : 0 < mx). { unfold mx. destruct start_nz as [N|N]; [apply Rlt_le_trans with (2 := Rmax_l _ _)|apply Rlt_le_trans with (2 := Rmax_r _ _)]; now apply Rabs_pos_lt. }
assert (self : forall r, 0 < r -> Rabs (z0 u0-z0 u0) < r /\ Rabs (w0 u0-w0 u0) < r) by (intros r Hr; rewrite !Rminus_diag_eq, Rabs_R0 by reflexivity; lra).
destruct (cross z0 w0 H0 (proj1 (self a ap)) (proj2 (self a ap)) (u0+1)) as (y1 & Hy1 & Zy1).
assert (nz0 : forall s, z0 s = 0 -> w0 s <> 0). { intros s Z W. destruct (unb 0 u0) as (r & _ & S). rewrite (proj1 (zero e He z0 w0 s H0 Z W r)), Rabs_R0 in S. lra. }
destruct (zero_open e He z0 w0 u0 H0 (y1-/2) (y1+/2) y1 ltac:(lra) Zy1 (nz0 y1 Zy1)) as (d & dp & D). set (M := y1+/2).
set (a2 := Rmin (Rmin a mx) d). assert (a2p : 0 < a2) by (repeat apply Rmin_glb_lt; assumption). assert (a2a : a2 <= a) by (eapply Rle_trans; [apply Rmin_l|apply Rmin_l]). assert (a2m : a2 <= mx) by (eapply Rle_trans; [apply Rmin_l|apply Rmin_r]). assert (a2d : a2 <= d) by apply Rmin_r.
set (U := fun x y => Rabs (x-z0 u0) < a2 /\ Rabs (y-w0 u0) < a2).
assert (I1 : forall z w, from e u0 U z w -> forall s, z s = 0 -> w s <> 0).
{ intros z w (H & B1 & B2) s Z W. destruct (zero e He z w s H Z W u0) as [E1 E2]. rewrite E1, Rminus_0_l, Rabs_Ropp in B1. rewrite E2, Rminus_0_l, Rabs_Ropp in B2. assert (mx < a2) by (apply Rmax_lub_lt; assumption). lra. }
assert (I2 : forall z w, from e u0 U z w -> exists s, s < M /\ z s = 0).
{ intros z w (H & B1 & B2). destruct (D z w) as (s & Hs & Zs). { split; [exact H|]. rewrite (Rabs_minus_sym (z0 u0)), (Rabs_minus_sym (w0 u0)). lra. } exists s. split; [unfold M; lra|exact Zs]. }
assert (I3 : forall z w, from e u0 U z w -> forall T, exists s, T <= s /\ z s = 0) by (intros z w (H & B1 & B2); apply (cross z w H); lra).
assert (I5 : forall z w, from e u0 U z w -> forall u, u0 <= u -> ~ thrown z w u) by (intros z w (H & B1 & B2); apply (calm z w H); lra).
assert (ins0 : from e u0 U z0 w0) by (split; [exact H0|now apply self]).
(* trips as long as we like *)
assert (trips : forall L, 0 < L -> exists c0 c1, M+2*PI <= c0 /\ z0 c0 = 0 /\ (forall s, c0 < s < c1 -> z0 s <> 0) /\ L < c1-c0).
{ intros L Lp. destruct (I3 z0 w0 ins0 (M+2*PI+1)) as (p & Hp & Zp). destruct (unb (2*V*L) p) as (s & Hs & Bs). assert (B0 : 0 < 2*V*L) by (apply Rmult_lt_0_compat; lra). assert (ns : z0 s <> 0) by (intro X; rewrite X, Rabs_R0 in Bs; lra). assert (p <> s) by (intros <-; lra).
  destruct (I3 z0 w0 ins0 (s+1)) as (q & Hq & Zq). destruct (around z0 w0 p q s H0 Zp Zq ltac:(lra) ns) as (c0 & c1 & C0 & C1 & Z0 & Z1 & N). exists c0, c1. split; [lra|split; [exact Z0|split; [exact N|]]].
  apply Rnot_le_lt. intro X. destruct (aloft z0 w0 c0 c1 V H0 ltac:(lra) Z0 Z1 N (slow_cross z0 w0 u0 c0 H0 (I5 z0 w0 ins0) Z0) (slow_cross z0 w0 u0 c1 H0 (I5 z0 w0 ins0) Z1) s ltac:(lra)) as [_ T].
  assert (2*V*(s-c0) <= 2*V*L) by (apply Rmult_le_compat_l; lra). lra. }
apply (no_room u0 (z0 u0) (w0 u0) (a2/2) (2*V*(2*PI)) V); [lra|apply Rmult_le_pos; lra|lra| |].
- intros L Lp. destruct (trips (L+A0+4*PI) ltac:(lra)) as (c0 & c1 & C0 & Z0 & N & Len).
  destruct (long_trip e He A0 A0p wA u0 U M (connex_square _ _ a2 a2p) I1 I2 I3 z0 w0 c0 c1 ins0 C0 Z0 N ltac:(lra)) as (k & Hk). exists k. cbv zeta in *. set (al := -(PI/2)+2*PI*IZR k) in *. destruct Hk as [alM F]. split; [unfold M in C0; lra|].
  intros z w H B1 B2. assert (I : from e u0 U z w) by (split; [exact H|]; unfold U; lra). destruct (F z w I) as [N1 Y]. split; [intros s Hs; apply N1; lra|]. apply (in_box z w u0 al H (I5 z w I) Y); [|apply N1; lra]. destruct (I3 z w I al) as (q & Hq & Zq). now exists q.
- intros z w H B1 B2. assert (I : from e u0 U z w) by (split; [exact H|]; unfold U; lra). split; [exact (I1 z w I)|exact (I3 z w I)].
Qed.
End Core.

(* ---- the theorem, in the time of the pair ---- *)
Theorem near_unbounded z w u0 a : mot z w -> 0 < a -> (forall Z T, exists s, T <= s /\ Z < Rabs (z s)) ->
  exists z' w', mot z' w' /\ Rabs (z' u0-z u0) < a /\ Rabs (w' u0-w u0) < a /\ exists u, u0 <= u /\ thrown z' w' u.
Proof.
intros H ap U. apply NNPP. intro N. apply (core u0 a z w ap H U). intros z' w' H' A B u Hu T. apply N. exists z', w'. split; [exact H'|split; [exact A|split; [exact B|now exists u]]].
Qed.
Lemma thrown_far z w a : mot z w -> thrown z w a -> forall Z, exists T, a < T /\ forall s, T <= s -> Z < Rabs (z s).
Proof.
intros H [L|L] Z; [destruct (lau_far e He z w a H L Z) as (T & HT & F)|destruct (lau_far e He _ _ a (neg e z w H) L Z) as (T & HT & F)]; exists T; split; auto; intros s Hs; specialize (F s Hs); [|cbv beta in F; rewrite <- Rabs_Ropp]; (eapply Rlt_le_trans; [exact F|apply Rle_abs]).
Qed.
Lemma thrown_open z w u u0 : mot z w -> thrown z w u -> exists d, 0 < d /\ forall z' w', mot z' w' -> Rabs (z' u0-z u0) <= d -> Rabs (w' u0-w u0) <= d -> thrown z' w' u.
Proof.
intros H [L|L].
- destruct (lau_open e He z w u u0 H L) as (d & dp & D). exists d. split; [exact dp|]. intros z' w' H' A B. left. apply D; [exact H'| |]; now rewrite Rabs_minus_sym.
- destruct (lau_open e He _ _ u u0 (neg e z w H) L) as (d & dp & D). exists d. split; [exact dp|]. intros z' w' H' A B. right. apply D; [now apply neg| |]; cbv beta; [replace (- z u0-- z' u0) with (z' u0-z u0) by ring|replace (- w u0-- w' u0) with (w' u0-w u0) by ring]; assumption.
Qed.
End Final.
