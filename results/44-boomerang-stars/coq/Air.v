(* The star in the air: the faster of two stars stays ahead; a star which never comes back goes to infinity; a slightly faster one is thrown away. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Lips Area Room Sit.
Open Scope R_scope.

(* ---- first and last zero of a continuous function ---- *)
Lemma first_zero (g : R -> R) a b : (forall s, continuous g s) -> a < b -> 0 < g a -> g b <= 0 -> exists c, a < c <= b /\ g c = 0 /\ forall s, a <= s < c -> 0 < g s.
Proof.
intros C L A B. set (E := fun x => a <= x <= b /\ forall s, a <= s <= x -> 0 < g s).
destruct (completeness E) as (c & U & V). { exists b. intros x [H _]. lra. } { exists a. split; [lra|]. intros s Hs. now replace s with a by lra. }
assert (ac : a <= c). { apply U. split; [lra|]. intros s Hs. now replace s with a by lra. }
assert (cb : c <= b) by (apply V; intros x [H _]; lra).
assert (P : forall s, a <= s < c -> 0 < g s). { intros s Hs. apply NNPP. intro N. assert (T : is_upper_bound E s). { intros x [Hx P]. apply Rnot_lt_le. intro W. apply N, P. lra. } specialize (V s T). lra. }
assert (Z : g c = 0).
{ destruct (Rtotal_order (g c) 0) as [H|[H|H]]; [exfalso|exact H|exfalso].
  - destruct (eps_cont g c (- g c) (C c) ltac:(lra)) as (d & dp & D). assert (c <> a) by (intros ->; lra). assert (T := D (Rmax a (c-d/2))). assert (M1 := Rmax_l a (c-d/2)). assert (M2 := Rmax_r a (c-d/2)). assert (M3 : Rmax a (c-d/2) < c) by (apply Rmax_lub_lt; lra).
    specialize (T ltac:(apply Rabs_lt_between; lra)). apply Rabs_lt_between in T. specialize (P (Rmax a (c-d/2)) ltac:(lra)). lra.
  - assert (cb' : c < b) by (destruct (Req_dec c b) as [->|]; lra). destruct (eps_cont g c (g c) (C c) H) as (d & dp & D). assert (M1 := Rmin_l b (c+d/2)). assert (M2 := Rmin_r b (c+d/2)). assert (M3 : c < Rmin b (c+d/2)) by (apply Rmin_glb_lt; lra).
    assert (T : E (Rmin b (c+d/2))). { split; [lra|]. intros s Hs. destruct (Rlt_dec s c) as [l|l]; [apply P; lra|]. specialize (D s ltac:(apply Rabs_lt_between; lra)). apply Rabs_lt_between in D. lra. }
    specialize (U _ T). lra. }
exists c. split; [split; [|exact cb]|split; assumption]. destruct (Req_dec a c) as [<-|]; lra.
Qed.
Lemma last_zero (g : R -> R) a b : (forall s, continuous g s) -> a < b -> g a <= 0 -> 0 < g b -> exists c, a <= c < b /\ g c = 0 /\ forall s, c < s <= b -> 0 < g s.
Proof.
intros C L A B. destruct (first_zero (fun s => g (-s)) (-b) (-a)) as (c & Hc & Z & P); [|lra|now rewrite Ropp_involutive|now rewrite Ropp_involutive|].
- intro s. apply cont_eps. intros eps He. destruct (eps_cont g (-s) eps (C (-s)) He) as (d & dp & D). exists d. split; [exact dp|]. intros s' H. apply D. replace (-s'--s) with (-(s'-s)) by ring. now rewrite Rabs_Ropp.
- exists (-c). split; [lra|split; [exact Z|]]. intros s Hs. specialize (P (-s) ltac:(lra)). now rewrite Ropp_involutive in P.
Qed.
Lemma slope (g : R -> R) a l : is_derive g a l -> 0 < l -> exists d, 0 < d /\ (forall s, a < s < a+d -> g a < g s) /\ (forall s, a-d < s < a -> g s < g a).
Proof.
intros D L. apply is_derive_Reals in D. destruct (D (l/2) ltac:(lra)) as ((d & dp) & H). simpl in H. exists d. split; [exact dp|].
assert (Q : forall h, h <> 0 -> Rabs h < d -> l/2 < (g (a+h)-g a)/h). { intros h N B. specialize (H h N B). apply Rabs_lt_between in H. lra. }
split; intros s Hs.
- assert (T := Q (s-a) ltac:(lra) ltac:(apply Rabs_lt_between; lra)). replace (a+(s-a)) with s in T by ring. apply Rlt_div_r in T; [|lra]. assert (0 < l/2*(s-a)) by (apply Rmult_lt_0_compat; lra). lra.
- assert (T := Q (s-a) ltac:(lra) ltac:(apply Rabs_lt_between; lra)). replace (a+(s-a)) with s in T by ring. replace ((g s-g a)/(s-a)) with ((g a-g s)/(a-s)) in T by (field; lra). apply Rlt_div_r in T; [|lra]. assert (0 < l/2*(a-s)) by (apply Rmult_lt_0_compat; lra). lra.
Qed.

Section Air.
Variable e : R.
Hypothesis He : 0 < e < 1.
Notation mot := (motion (rho e) (fz e)).
Notation rho := (rho e). Notation K := (K e). Notation fz := (fz e).

Lemma K_dec u x y : 0 <= x -> x < y -> K u y < K u x.
Proof. intros A B. unfold Sit.K. apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; apply sqrt_lt_R0, Qp, He|]. apply sqrt_lt_1_alt. split; [left; apply Qp, He|]. unfold Q. nra. Qed.
Lemma K_anti u x y : 0 <= x -> x <= y -> K u y <= K u x.
Proof. intros A [B| ->]; [left; now apply K_dec|lra]. Qed.
Lemma keep z w a : mot z w -> 0 < w a -> (forall c, a < c -> (forall r, a <= r < c -> 0 < w r) -> w c <> 0) -> forall s, a <= s -> 0 < w s.
Proof.
intros H A B s Hs. apply Rnot_le_lt. intro N. destruct (Req_dec a s) as [->|ne]; [lra|]. destruct (first_zero w a s) as (c & Hc & Z & P); [intro; now apply (wc e z)|lra|exact A|exact N|]. exact (B c (proj1 Hc) P Z).
Qed.
Lemma rising z w a b : mot z w -> a < b -> (forall r, a < r < b -> 0 < w r) -> z a < z b.
Proof. intros H L P. apply (ups z (fun s => rho s*w s) a b L). intros x _; apply H. intros x Hx. apply Rmult_lt_0_compat; [now apply rho_p|now apply P]. Qed.
Lemma rising_le z w a b : mot z w -> a <= b -> (forall r, a < r < b -> 0 < w r) -> z a <= z b.
Proof. intros H [L| ->] P; [left; now apply (rising z w)|lra]. Qed.
Lemma slowing z w a b : mot z w -> a < b -> (forall r, a < r < b -> 0 < z r) -> w b < w a.
Proof. intros H L P. apply (downs w (fun s => - fz s (z s)) a b L). intros x _; apply H. intros x Hx. specialize (P x Hx). unfold Sit.fz. assert (A := rho_p e He x). assert (B := Kp e He x (z x)). assert (0 < rho x*z x*K x (z x)^3) by (apply Rmult_lt_0_compat; [nra|now apply pow_lt]). lra. Qed.

(* the faster star stays ahead *)
Lemma dW z1 w1 z2 w2 s : mot z1 w1 -> mot z2 w2 -> is_derive (fun s => z1 s*w2 s-z2 s*w1 s) s (rho s*(z1 s*z2 s)*(K s (z1 s)^3-K s (z2 s)^3)).
Proof.
intros H1 H2. destruct (H1 s) as [A1 B1]. destruct (H2 s) as [A2 B2].
replace (rho s*(z1 s*z2 s)*(K s (z1 s)^3-K s (z2 s)^3)) with ((rho s*w1 s*w2 s+z1 s*- fz s (z2 s))-(rho s*w2 s*w1 s+z2 s*- fz s (z1 s))) by (unfold Sit.fz; ring).
apply @is_derive_minus; (apply @is_derive_mult; [assumption|assumption|intros; apply Rmult_comm]).
Qed.
Lemma ahead z1 w1 z2 w2 a b : mot z1 w1 -> mot z2 w2 -> a < b -> z1 a = z2 a -> 0 <= z1 a -> w1 a < w2 a -> (forall s, a < s <= b -> 0 < z1 s) ->
  forall s, a < s <= b -> z1 s < z2 s /\ 0 < z1 s*w2 s-z2 s*w1 s.
Proof.
intros H1 H2 L E Z W P. set (D := fun s => z2 s-z1 s). assert (dD : forall s, is_derive D s (rho s*w2 s-rho s*w1 s)) by (intro s; apply @is_derive_minus; [apply H2|apply H1]).
destruct (slope D a _ (dD a)) as (d & dp & Up & _). { assert (T := rho_p e He a). nra. }
assert (D0 : D a = 0) by (unfold D; lra).
assert (W0 : 0 <= z1 a*w2 a-z2 a*w1 a) by (rewrite <- E; nra).
assert (WW : forall c, a < c <= b -> (forall s, a < s < c -> 0 < D s) -> 0 < z1 c*w2 c-z2 c*w1 c).
{ intros c Hc Q. apply Rle_lt_trans with (1 := W0). apply (ups (fun s => z1 s*w2 s-z2 s*w1 s) (fun s => rho s*(z1 s*z2 s)*(K s (z1 s)^3-K s (z2 s)^3)) a c (proj1 Hc)). intros x _; now apply dW.
  intros x Hx. assert (A := P x ltac:(lra)). assert (B := Q x Hx). unfold D in B. assert (R := rho_p e He x). apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; nra|]. assert (T := cube_lt (K x (z2 x)) (K x (z1 x)) ltac:(left; now apply Kp) ltac:(apply K_dec; lra)). lra. }
assert (Pos : forall s, a < s <= b -> 0 < D s).
{ intros s Hs. apply Rnot_le_lt. intro N. set (a' := a+Rmin d (s-a)/2). assert (M1 := Rmin_l d (s-a)). assert (M2 := Rmin_r d (s-a)). assert (M3 : 0 < Rmin d (s-a)) by (apply Rmin_glb_lt; lra).
  destruct (first_zero D a' s) as (c & Hc & Z0 & Q); [intro t; eapply der_cont, dD|unfold a'; lra|rewrite <- D0; apply Up; unfold a'; lra|exact N|].
  assert (Q' : forall t, a < t < c -> 0 < D t). { intros t Ht. destruct (Rlt_dec t a') as [l|l]; [rewrite <- D0; apply Up; unfold a' in l; lra|apply Q; lra]. }
  assert (ac : a < c) by (unfold a' in Hc; lra). assert (T := WW c ltac:(lra) Q'). unfold D in Z0. replace (z2 c) with (z1 c) in T by lra. assert (A := P c ltac:(lra)). assert (w1 c < w2 c) by nra.
  destruct (slope D c _ (dD c)) as (d' & dp' & _ & Dn). { assert (R := rho_p e He c). nra. }
  assert (X1 := Rmax_l ((a+c)/2) (c-d'/2)). assert (X2 := Rmax_r ((a+c)/2) (c-d'/2)). assert (X3 : Rmax ((a+c)/2) (c-d'/2) < c) by (apply Rmax_lub_lt; lra). assert (Y := Dn (Rmax ((a+c)/2) (c-d'/2)) ltac:(lra)). assert (Y' := Q' (Rmax ((a+c)/2) (c-d'/2)) ltac:(lra)). unfold D in Y, Y'. lra. }
intros s Hs. split; [specialize (Pos s Hs); unfold D in Pos; lra|]. apply WW; [exact Hs|]. intros t Ht. apply Pos. lra.
Qed.

(* ---- a star which never comes back ---- *)
Section Never.
Variables (z w : R -> R) (a : R).
Hypothesis H : mot z w.
Hypothesis P : forall s, a < s -> 0 < z s.
Lemma never_w s : a < s -> 0 < w s.
Proof.
intro Hs. apply Rnot_le_lt. intro N. set (t := s+1). assert (T : w t < 0) by (assert (X := slowing z w s t H ltac:(unfold t; lra) ltac:(intros r Hr; apply P; lra)); lra).
set (k := (1-e)*- w t). assert (kp : 0 < k) by (apply Rmult_lt_0_compat; lra).
assert (B : forall r, t <= r -> z r <= z t-k*(r-t)).
{ intros r Hr. assert (Y := down (fun r => z r+k*(r-t)) (fun r => rho r*w r+k) t r Hr). cbv beta in Y. enough (z r+k*(r-t) <= z t+k*(t-t)) by lra. apply Y.
  - intros x _. apply @is_derive_plus; [apply H|]. auto_derive; [exact I|ring].
  - intros x Hx. assert (X : w x < w t) by (apply (slowing z w t x H); [lra|]; intros y Hy; apply P; unfold t in Hy; lra). assert (R := rho_b e He x). unfold k. nra. }
set (r := t+z t/k+1). assert (zt : 0 < z t) by (apply P; unfold t; lra). assert (0 < z t/k) by now apply Rdiv_lt_0_compat. assert (Y := B r ltac:(unfold r; lra)). assert (X := P r ltac:(unfold r, t; unfold t in H0; lra)).
replace (k*(r-t)) with (z t+k) in Y by (unfold r; field; lra). lra.
Qed.
Lemma never_up s t : a < s -> s < t -> z s < z t.
Proof. intros A B. apply (rising z w s t H B). intros r Hr. apply never_w. lra. Qed.
Lemma never_far Z : exists T, a < T /\ forall s, T <= s -> Z < z s.
Proof.
apply NNPP. intro N. assert (B : forall s, a < s -> z s <= Z). { intros s Hs. apply Rnot_lt_le. intro X. apply N. exists s. split; [exact Hs|]. intros t Ht. destruct (Req_dec s t) as [<-|ne]; [exact X|]. assert (Y := never_up s t Hs ltac:(lra)). lra. }
set (b := a+1). assert (zb : 0 < z b) by (apply P; unfold b; lra). assert (Zp : 0 < Z) by (assert (Y := B b ltac:(unfold b; lra)); lra).
set (q := / sqrt (Z^2+1)). assert (S : 0 < Z^2+1) by nra. assert (qp : 0 < q) by now apply Rinv_0_lt_compat, sqrt_lt_R0.
assert (qK : forall s, a < s -> q <= K s (z s)).
{ intros s Hs. unfold q, Sit.K. apply Rinv_le_contravar; [apply sqrt_lt_R0, Qp, He|]. apply sqrt_le_1_alt. unfold Q. assert (A := P s Hs). assert (C := B s Hs). assert (R := rho_b e He s). nra. }
set (k := (1-e)*z b*q^3). assert (kp : 0 < k) by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra|now apply pow_lt]).
assert (G : forall s, b <= s -> w s <= w b-k*(s-b)).
{ intros s Hs. assert (Y := down (fun r => w r+k*(r-b)) (fun r => - fz r (z r)+k) b s Hs). cbv beta in Y. enough (w s+k*(s-b) <= w b+k*(b-b)) by lra. apply Y.
  - intros x _. apply @is_derive_plus; [apply H|]. auto_derive; [exact I|ring].
  - intros x Hx. assert (X : z b < z x) by (apply never_up; unfold b in *; lra). assert (R := rho_b e He x). assert (C := qK x ltac:(unfold b in Hx; lra)). assert (C3 := cube_le q (K x (z x)) ltac:(lra) C). assert (q3 : 0 < q^3) by now apply pow_lt.
    unfold Sit.fz, k. assert ((1-e)*z b <= rho x*z x) by (apply Rmult_le_compat; lra). assert ((1-e)*z b*q^3 <= rho x*z x*K x (z x)^3) by (apply Rmult_le_compat; [apply Rmult_le_pos; lra|lra|assumption|assumption]). lra. }
assert (wb : 0 < w b) by (apply never_w; unfold b; lra). set (r := b+w b/k+1). assert (0 < w b/k) by now apply Rdiv_lt_0_compat. assert (Y := G r ltac:(unfold r; lra)). assert (X := never_w r ltac:(unfold r, b; unfold b in H0; lra)).
replace (k*(r-b)) with (w b+k) in Y by (unfold r; field; lra). lra.
Qed.
Lemma never_energy s : a < s -> 2*/ sqrt (z s^2+1) <= w s^2.
Proof.
intro Hs. apply Rnot_lt_le. intro N. set (g := fun s => w s^2-2*/ sqrt (z s^2+1)). set (k := - g s). assert (kp : 0 < k) by (unfold k, g; lra).
assert (S : forall x, 0 < z x^2+1) by (intro x; assert (0 <= z x^2) by apply pow2_ge_0; lra).
destruct (never_far (2/k)) as (T & HT & B). set (t := Rmax T (s+1)). assert (T1 := Rmax_l T (s+1)). assert (T2 := Rmax_r T (s+1)). fold t in T1, T2. specialize (B t T1).
assert (Y : g t <= g s).
{ apply (down g (fun x => 2*w x*- fz x (z x)-2*(-(2*z x*(rho x*w x)/2)*(/ sqrt (z x^2+1))^3)) s t ltac:(lra)).
  - intros x _. unfold g. apply @is_derive_minus.
    + replace (2*w x*- fz x (z x)) with (INR 2*- fz x (z x)*w x^pred 2) by (simpl; ring). apply (is_derive_pow w 2). apply H.
    + apply (is_derive_scal (fun x => / sqrt (z x^2+1))). apply (dinv (fun x => z x^2+1)); [|apply S]. replace (2*z x*(rho x*w x)) with (INR 2*(rho x*w x)*z x^pred 2+0) by (simpl; ring). apply @is_derive_plus; [|apply @is_derive_const]. apply (is_derive_pow z 2). apply H.
  - intros x Hx. assert (zx := P x ltac:(lra)). assert (wx := never_w x ltac:(lra)). assert (R := rho_p e He x). set (n := / sqrt (z x^2+1)).
    assert (np : 0 <= n) by (left; apply Rinv_0_lt_compat, sqrt_lt_R0, S). assert (nK : n <= K x (z x)). { unfold n, Sit.K. apply Rinv_le_contravar; [apply sqrt_lt_R0, Qp, He|]. apply sqrt_le_1_alt. unfold Q. assert (RR := rho_b e He x). nra. }
    assert (C := cube_le _ _ np nK). unfold Sit.fz. replace (2*w x*-(rho x*z x*K x (z x)^3)-2*(-(2*z x*(rho x*w x)/2)*n^3)) with (-(2*(w x*(rho x*z x)*(K x (z x)^3-n^3)))) by field.
    assert (0 <= w x*(rho x*z x)*(K x (z x)^3-n^3)) by (apply Rmult_le_pos; [apply Rmult_le_pos; [lra|apply Rmult_le_pos; lra]|lra]). lra. }
(* at the time t the star is too far *)
assert (zt : 0 < z t) by (apply P; lra). assert (kz : 2 < k*z t). { apply Rmult_lt_compat_l with (r := k) in B; [|exact kp]. replace (k*(2/k)) with 2 in B by (field; lra). exact B. }
assert (V : z t*/ sqrt (z t^2+1) <= 1). { assert (A := sqrt_lt_R0 _ (S t)). apply Rmult_le_reg_r with (sqrt (z t^2+1)); [exact A|]. rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra. rewrite <- (sqrt_pow2 (z t)) at 1 by lra. apply sqrt_le_1_alt. lra. }
assert (nn : 0 < / sqrt (z t^2+1)) by apply Rinv_0_lt_compat, sqrt_lt_R0, S. set (n := / sqrt (z t^2+1)) in *.
assert (g t = w t^2-2*n) by reflexivity. assert (0 <= w t^2) by apply pow2_ge_0. assert (k <= 2*n) by (unfold k; lra). nra.
Qed.
End Never.

(* ---- thrown away ---- *)
Definition lau (z w : R -> R) u := 0 < z u /\ 0 < w u /\ 2 < w u^2*z u.
Lemma lau_w z w a : mot z w -> lau z w a -> forall s, a <= s -> 0 < w s /\ w a^2-2/z a <= w s^2-2/z s /\ 0 < z s.
Proof.
intros H (A & B & C).
assert (G : forall c, a <= c -> (forall r, a < r < c -> 0 < w r) -> w a^2-2/z a <= w c^2-2/z c /\ 0 < z c).
{ intros c Hc Pw. assert (zp : forall r, a <= r <= c -> 0 < z r). { intros r Hr. apply Rlt_le_trans with (1 := A). apply (rising_le z w); [exact H|lra|]. intros y Hy. apply Pw. lra. }
  split; [|apply zp; lra]. apply (up (fun s => w s^2-2/z s) (fun x => 2*w x*- fz x (z x)-2*(-(rho x*w x)/z x^2)) a c Hc).
  - intros x Hx. apply @is_derive_minus. { replace (2*w x*- fz x (z x)) with (INR 2*- fz x (z x)*w x^pred 2) by (simpl; ring). apply (is_derive_pow w 2). apply H. }
    unfold Rdiv at 1. apply (is_derive_scal (fun x => / z x)). apply is_derive_inv; [apply H|]. specialize (zp x Hx). lra.
  - intros x Hx. specialize (zp x ltac:(lra)). specialize (Pw x Hx). assert (R := rho_p e He x). assert (k := Kz e He x (z x)). rewrite Rabs_pos_eq in k by lra. assert (kp := Kp e He x (z x)).
    assert (T : (z x*K x (z x))^3 <= 1). { replace 1 with (1^3) by ring. apply cube_le; [apply Rmult_le_pos; lra|exact k]. }
    unfold Sit.fz. replace (2*w x*-(rho x*z x*K x (z x)^3)-2*(-(rho x*w x)/z x^2)) with (2*(w x*rho x)/z x^2*(1-(z x*K x (z x))^3)) by (field; lra).
    apply Rmult_le_pos; [|lra]. apply dpos; [|now apply pow_lt]. apply Rmult_le_pos; [lra|]. apply Rmult_le_pos; lra. }
assert (E0 : 0 < w a^2-2/z a). { apply Rlt_Rminus. apply Rlt_div_l; lra. }
assert (Pw : forall s, a <= s -> 0 < w s).
{ apply (keep z w a H B). intros c Hc Pr Z0. destruct (G c ltac:(lra) ltac:(intros r Hr; apply Pr; lra)) as [X Y]. rewrite Z0 in X. assert (0 < 2/z c) by (apply Rdiv_lt_0_compat; lra). simpl in X. lra. }
intros s Hs. split; [now apply Pw|]. apply G; [exact Hs|]. intros r Hr. apply Pw. lra.
Qed.
Lemma lau_far z w a : mot z w -> lau z w a -> forall Z, exists T, a < T /\ forall s, T <= s -> Z < z s.
Proof. intros H L Z. apply (never_far z w a H). intros s Hs. apply (lau_w z w a H L s). lra. Qed.
Lemma lau_keep z w a : mot z w -> lau z w a -> forall s, a <= s -> lau z w s.
Proof. intros H L s Hs. destruct (lau_w z w a H L s Hs) as (A & B & C). destruct L as (A1 & B1 & C1). split; [exact C|split; [exact A|]]. assert (0 < w a^2-2/z a) by (apply Rlt_Rminus; apply Rlt_div_l; lra). apply Rlt_div_l; lra. Qed.
Lemma lau_open z w u u0 : mot z w -> lau z w u -> exists d, 0 < d /\ forall z' w', mot z' w' -> Rabs (z u0-z' u0) <= d -> Rabs (w u0-w' u0) <= d -> lau z' w' u.
Proof.
intros H (A & B & C). set (x := z u) in *. set (y := w u) in *. set (q := 2*y*x+y^2). assert (qp : 0 < q) by (unfold q; nra).
set (h := Rmin (Rmin (x/2) (y/2)) ((y^2*x-2)/(2*q))). assert (hp : 0 < h) by (apply Rmin_glb_lt; [apply Rmin_glb_lt; lra|apply Rdiv_lt_0_compat; lra]).
assert (h1 : h <= x/2) by (eapply Rle_trans; [apply Rmin_l|apply Rmin_l]). assert (h2 : h <= y/2) by (eapply Rle_trans; [apply Rmin_l|apply Rmin_r]).
assert (h3 : h*q < y^2*x-2). { assert (T := Rmin_r (Rmin (x/2) (y/2)) ((y^2*x-2)/(2*q))). fold h in T. apply Rmult_le_compat_r with (r := q) in T; [|lra]. replace ((y^2*x-2)/(2*q)*q) with ((y^2*x-2)/2) in T by (field; lra). lra. }
set (E := exp (MM e*Rabs (u-u0))). assert (Ep : 0 < E) by apply exp_pos. exists (h/(2*E)). split; [apply Rdiv_lt_0_compat; lra|]. intros z' w' H' D1 D2.
destruct (near e He z w z' w' u0 u _ H H' D1 D2) as [N1 N2]. fold E x y in N1, N2. replace (2*(h/(2*E))*E) with h in N1, N2 by (field; lra). apply Rabs_le_between in N1. apply Rabs_le_between in N2.
split; [lra|split; [lra|]]. apply Rlt_le_trans with ((y-h)^2*(x-h)).
- replace ((y-h)^2*(x-h)) with (y^2*x-h*q+h^2*(x+2*y-h)) by (unfold q; ring). assert (0 <= h^2*(x+2*y-h)) by (apply Rmult_le_pos; [apply pow2_ge_0|lra]). lra.
- apply Rmult_le_compat; [apply pow2_ge_0|lra|apply pow_incr; lra|lra].
Qed.

(* slightly faster than a star which never comes back: thrown away *)
Lemma parab z1 w1 z2 w2 a : mot z1 w1 -> mot z2 w2 -> z1 a = z2 a -> 0 <= z1 a -> w1 a < w2 a -> (forall s, a < s -> 0 < z1 s) -> exists u, a < u /\ lau z2 w2 u.
Proof.
intros H1 H2 E Z W P1. apply NNPP. intro N.
assert (A : forall s, a < s -> z1 s < z2 s /\ 0 < z1 s*w2 s-z2 s*w1 s). { intros s Hs. apply (ahead z1 w1 z2 w2 a s H1 H2 Hs E Z W); [intros t Ht; apply P1; lra|lra]. }
assert (P2 : forall s, a < s -> 0 < z2 s) by (intros s Hs; assert (X := P1 s Hs); assert (Y := A s Hs); lra).
set (b := a+1). set (k := z2 b/z1 b). assert (zb := P1 b ltac:(unfold b; lra)). assert (k1 : 1 < k). { unfold k. apply Rlt_div_r; [exact zb|]. assert (T := A b ltac:(unfold b; lra)). lra. }
assert (R : forall s, b <= s -> k*z1 s <= z2 s).
{ intros s Hs. assert (zs := P1 s ltac:(unfold b in Hs; lra)). apply Rle_div_r; [exact zs|]. unfold k.
  apply (up (fun s => z2 s/z1 s) (fun s => (rho s*w2 s*z1 s-z2 s*(rho s*w1 s))/z1 s^2) b s Hs).
  - intros x Hx. apply is_derive_div; [apply H2|apply H1|]. assert (T := P1 x ltac:(unfold b in Hx; lra)). lra.
  - intros x Hx. apply dpos; [|apply pow_lt, P1; unfold b in Hx; lra]. replace (rho x*w2 x*z1 x-z2 x*(rho x*w1 x)) with (rho x*(z1 x*w2 x-z2 x*w1 x)) by ring. apply Rmult_le_pos; [left; now apply rho_p|]. left. apply A. unfold b in Hx; lra. }
destruct (never_far z1 w1 a H1 P1 (/(k-1))) as (T & HT & F). set (s := Rmax T b). assert (S1 := Rmax_l T b). assert (S2 := Rmax_r T b). fold s in S1, S2. specialize (F s S1). specialize (R s S2). assert (as_ : a < s) by lra.
assert (L : w2 s^2*z2 s <= 2). { apply Rnot_lt_le. intro X. apply N. exists s. split; [exact as_|]. split; [now apply P2|split; [now apply (never_w z2 w2 a)|exact X]]. }
assert (En := never_energy z1 w1 a H1 P1 s as_). destruct (A s as_) as [_ V]. assert (X1 := P1 s as_). assert (X2 := P2 s as_). assert (Y1 := never_w z1 w1 a H1 P1 s as_). assert (Y2 := never_w z2 w2 a H2 P2 s as_).
set (x := z1 s) in *. set (y := z2 s) in *. set (v := w1 s) in *. set (v' := w2 s) in *. assert (Sq : 0 < x^2+1) by nra. assert (Sp := sqrt_lt_R0 _ Sq). assert (SS : sqrt (x^2+1)*sqrt (x^2+1) = x^2+1) by (apply sqrt_sqrt; lra). set (q := sqrt (x^2+1)) in *.
assert (En' : 2 <= v^2*q). { apply Rmult_le_compat_r with (r := q) in En; [|lra]. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in En by lra. exact En. }
assert (q1 : q <= x+1) by (apply Rnot_lt_le; intro; nra).
(* y v < x v' ; hence y^2 v^2 < x^2 v'^2 , y^3 < x^2 q *)
assert (I1 : (y*v)^2 < (x*v')^2). { assert (0 < y*v) by now apply Rmult_lt_0_compat. nra. }
assert (I2 : y^3 < x^2*q).
{ assert (J1 : y^2*2 <= y^2*(v^2*q)) by (apply Rmult_le_compat_l; [apply pow2_ge_0|exact En']). assert (J2 : y^2*(v^2*q) < x^2*v'^2*q). { replace (y^2*(v^2*q)) with ((y*v)^2*q) by ring. replace (x^2*v'^2*q) with ((x*v')^2*q) by ring. now apply Rmult_lt_compat_r. }
  assert (J3 : x^2*q*(v'^2*y) <= x^2*q*2) by (apply Rmult_le_compat_l; [apply Rmult_le_pos; [apply pow2_ge_0|lra]|exact L]). assert (J4 : y^2*2*y < x^2*v'^2*q*y) by (apply Rmult_lt_compat_r; lra). replace (x^2*v'^2*q*y) with (x^2*q*(v'^2*y)) in J4 by ring. nra. }
(* but y >= k x with k > 1 and x large *)
assert (F' : 1 < (k-1)*x). { apply Rmult_lt_compat_l with (r := k-1) in F; [|lra]. rewrite Rinv_r in F by lra. exact F. }
assert (kx : x+1 < k*x) by lra. assert (G : x^2*(x+1) < y^3). { replace (y^3) with (y^2*y) by ring. assert (x^2 < y^2) by nra. assert (0 < x^2) by nra. nra. } assert (x^2*q <= x^2*(x+1)) by (apply Rmult_le_compat_l; [apply pow2_ge_0|lra]). lra.
Qed.

(* too fast at the crossing: thrown away *)
Lemma fast z w a : mot z w -> z a = 0 -> 0 < w a -> 4/(1-e) < w a^2 -> exists u, a < u /\ lau z w u.
Proof.
intros H Z W F. set (n := (1-e)/2). assert (np : 0 < n) by (unfold n; lra). set (N := fun x => / sqrt (z x^2+n^2)). assert (S : forall x, 0 < z x^2+n^2) by (intro x; assert (0 <= z x^2) by apply pow2_ge_0; assert (0 < n^2) by (now apply pow_lt); lra).
assert (Np : forall x, 0 < N x) by (intro x; apply Rinv_0_lt_compat, sqrt_lt_R0, S).
set (k := w a^2-4/(1-e)). assert (kp : 0 < k) by (unfold k; lra). assert (Na : 2*N a = 4/(1-e)). { unfold N. rewrite Z. replace (0^2+n^2) with (n^2) by ring. rewrite sqrt_pow2 by lra. unfold n. field. lra. }
assert (G : forall c, a <= c -> (forall r, a < r < c -> 0 < w r) -> k < w c^2).
{ intros c Hc Pw. assert (zp : forall r, a <= r <= c -> 0 <= z r). { intros r Hr. rewrite <- Z. apply (rising_le z w); [exact H|lra|]. intros y Hy. apply Pw. lra. }
  assert (Y : w a^2-2*N a <= w c^2-2*N c). { apply (up (fun s => w s^2-2*N s) (fun x => 2*w x*- fz x (z x)-2*(-(2*z x*(rho x*w x)/2)*N x^3)) a c Hc).
    - intros x _. apply @is_derive_minus. { replace (2*w x*- fz x (z x)) with (INR 2*- fz x (z x)*w x^pred 2) by (simpl; ring). apply (is_derive_pow w 2). apply H. }
      apply (is_derive_scal N). apply (dinv (fun x => z x^2+n^2)); [|apply S]. replace (2*z x*(rho x*w x)) with (INR 2*(rho x*w x)*z x^pred 2+0) by (simpl; ring). apply @is_derive_plus; [|apply @is_derive_const]. apply (is_derive_pow z 2). apply H.
    - intros x Hx. specialize (zp x ltac:(lra)). specialize (Pw x Hx). assert (R := rho_p e He x). assert (KN : K x (z x) <= N x). { unfold Sit.K, N. apply Rinv_le_contravar; [apply sqrt_lt_R0, S|]. apply sqrt_le_1_alt. unfold Q. assert (RR := rho_b e He x). unfold n. nra. }
      assert (C := cube_le _ _ (Rlt_le _ _ (Kp e He x (z x))) KN). unfold Sit.fz. replace (2*w x*-(rho x*z x*K x (z x)^3)-2*(-(2*z x*(rho x*w x)/2)*N x^3)) with (2*(w x*(rho x*z x)*(N x^3-K x (z x)^3))) by field.
      apply Rmult_le_pos; [lra|]. apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; [lra|]. apply Rmult_le_pos; lra. }
  assert (T := Np c). unfold k. lra. }
assert (Pw : forall s, a <= s -> 0 < w s). { apply (keep z w a H W). intros c Hc Pr Z0. assert (X := G c ltac:(lra) ltac:(intros r Hr; apply Pr; lra)). rewrite Z0 in X. simpl in X. lra. }
assert (Pz : forall s, a < s -> 0 < z s). { intros s Hs. rewrite <- Z. apply (rising z w a s H Hs). intros r Hr. apply Pw. lra. }
destruct (never_far z w a H Pz (2/k)) as (T & HT & B). exists T. split; [exact HT|]. specialize (B T ltac:(lra)). split; [now apply Pz|split; [apply Pw; lra|]]. assert (X := G T ltac:(lra) ltac:(intros r Hr; apply Pw; lra)).
apply Rmult_lt_compat_l with (r := k) in B; [|exact kp]. replace (k*(2/k)) with 2 in B by (field; lra). assert (zT := Pz T HT). nra.
Qed.
End Air.
