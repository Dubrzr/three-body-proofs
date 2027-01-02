(* The same speed 2, two moments. Launched while the pair opens (u = pi/2), the star never comes back. Launched while it closes (u = -pi/2), it comes back. For all eccentricities. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Lips Area Room Sit Air.
Open Scope R_scope.

Lemma cos_low x : 1-x^2/2 <= cos x.
Proof.
assert (S : forall t, sin t^2 <= t^2). { intro t. assert (P : forall t, 0 <= t -> sin t^2 <= t^2). { intros r Hr. destruct Hr as [Hr|<-]; [|rewrite sin_0; lra]. destruct (Rle_dec r 1) as [L|L]. assert (A := sin_lt_x r Hr). assert (B : 0 < sin r) by (apply sin_gt_0; [exact Hr|assert (T := PI2_3_2); lra]). nra. assert (B := SIN_bound r). nra. }
  destruct (Rle_dec 0 t) as [L|L]; [now apply P|]. specialize (P (-t) ltac:(lra)). rewrite sin_neg in P. nra. }
replace x with (2*(x/2)) at 2 by field. rewrite cos_2a_sin. specialize (S (x/2)). nra.
Qed.
Lemma sin_up x : 0 <= x -> sin x <= x. Proof. intros [H|<-]; [left; now apply sin_lt_x|rewrite sin_0; lra]. Qed.
Lemma pi_low : 1.567 < PI/2.
Proof.
apply Rnot_le_lt. intro N. assert (C : cos 1.567 <= 0) by (apply cos_le_0; [exact N|assert (T := PI2_3_2); lra]).
destruct (pre_cos_bound 1.567 1 ltac:(lra) ltac:(lra)) as [B _]. unfold cos_approx, cos_term in B. simpl in B. lra.
Qed.
Lemma quart z : 0 <= z -> z^2+1 <= (1+0.265*z)^4.
Proof.
intro H. assert (A : 0 <= (z-3.5)^2*(z+7)) by (apply Rmult_le_pos; [apply pow2_ge_0|lra]). assert (B := pow2_ge_0 (z-2.669)).
assert (D : forall k, (1+k*z)^4-(z^2+1) = z*(4*k+(6*k^2-1)*z+4*k^3*z^2+k^4*z^3)) by (intro; ring). specialize (D 0.265).
assert (C : 0 <= 4*0.265+(6*0.265^2-1)*z+4*0.265^3*z^2+0.265^4*z^3) by nra. assert (0 <= z*(4*0.265+(6*0.265^2-1)*z+4*0.265^3*z^2+0.265^4*z^3)) by (apply Rmult_le_pos; assumption). lra.
Qed.

Section Launch.
Variable e : R.
Hypothesis He : 0 < e < 1.
Notation mot := (motion (rho e) (fz e)).
Notation rho := (rho e). Notation K := (K e). Notation fz := (fz e).

Lemma sink u k : sin (u+2*PI*IZR k) = sin u.
Proof. replace (u+2*PI*IZR k) with (u-PI/2+2*PI*IZR k+PI/2) by ring. rewrite <- (Rplus_comm (PI/2)), <- cos_sin, cosk, cos_sin. f_equal. ring. Qed.

Section Energy.
Variables z w : R -> R.
Hypothesis H : mot z w.
Definition En s := w s^2/2-K s (z s).
Lemma dEn s : is_derive En s (e/4*(rho s*sin s*K s (z s)^3)).
Proof.
unfold En. replace (e/4*(rho s*sin s*K s (z s)^3)) with (w s*- fz s (z s)--((2*z s*(rho s*w s)+rho s*(e*sin s)/2)/2)*K s (z s)^3) by (unfold Sit.fz; field).
apply @is_derive_minus.
- apply (is_derive_ext (fun s => /2*w s^2)); [intro t; change (/2*w t^2 = w t^2/2); field|]. replace (w s*- fz s (z s)) with (/2*(INR 2*- fz s (z s)*w s^pred 2)) by (simpl; field). apply (is_derive_scal (fun s => w s^2)). apply (is_derive_pow w 2). apply H.
- apply (dinv (fun s => Q e s (z s))); [|apply Qp, He]. unfold Q. apply @is_derive_plus.
  + replace (2*z s*(rho s*w s)) with (INR 2*(rho s*w s)*z s^pred 2) by (simpl; ring). apply (is_derive_pow z 2). apply H.
  + unfold Sit.rho. auto_derive; [exact I|field].
Qed.
Lemma En_up a b : a <= b -> (forall s, a < s < b -> 0 <= sin s) -> En a <= En b.
Proof. intros L S. apply (up En (fun s => e/4*(rho s*sin s*K s (z s)^3)) a b L); [intros; apply dEn|]. intros x Hx. specialize (S x Hx). assert (R := rho_p e He x). assert (k := pow_lt _ 3 (Kp e He x (z x))). apply Rmult_le_pos; [lra|]. apply Rmult_le_pos; [apply Rmult_le_pos|]; lra. Qed.
Lemma En_down a b : a <= b -> (forall s, a < s < b -> sin s <= 0) -> En b <= En a.
Proof. intros L S. apply (down En (fun s => e/4*(rho s*sin s*K s (z s)^3)) a b L); [intros; apply dEn|]. intros x Hx. specialize (S x Hx). assert (R := rho_p e He x). assert (k := pow_lt _ 3 (Kp e He x (z x))). assert (0 <= rho x*- sin x*K x (z x)^3) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). nra. Qed.
(* what is won after the middle c is less than what was lost before, and conversely: the star is farther *)
Lemma dmir c t : is_derive (fun t => En (c+t)-En (c-t)) t (e/4*(rho (c+t)*sin (c+t)*K (c+t) (z (c+t))^3)+e/4*(rho (c-t)*sin (c-t)*K (c-t) (z (c-t))^3)).
Proof.
replace (e/4*(rho (c+t)*sin (c+t)*K (c+t) (z (c+t))^3)+e/4*(rho (c-t)*sin (c-t)*K (c-t) (z (c-t))^3)) with (e/4*(rho (c+t)*sin (c+t)*K (c+t) (z (c+t))^3)--(e/4*(rho (c-t)*sin (c-t)*K (c-t) (z (c-t))^3))) by ring.
apply @is_derive_minus; [|apply der_rev, dEn]. replace (e/4*(rho (c+t)*sin (c+t)*K (c+t) (z (c+t))^3)) with (1*(e/4*(rho (c+t)*sin (c+t)*K (c+t) (z (c+t))^3))) by ring. apply (is_derive_comp En (fun t => c+t) t _ 1); [apply dEn|]. auto_derive; auto.
Qed.
Lemma Ksym c t x y : rho (c+t) = rho (c-t) -> 0 <= x -> x <= y -> K (c+t) y^3 <= K (c-t) x^3.
Proof. intros R A B. apply cube_le; [left; now apply Kp|]. replace (K (c-t) x) with (K (c+t) x) by (unfold Sit.K, Q; now rewrite R). now apply K_anti. Qed.
Lemma rho_mir c t : sin c = 0 -> rho (c+t) = rho (c-t). Proof. intro S. unfold Sit.rho. rewrite cos_plus, cos_minus, S. ring. Qed.
Lemma mirror1 k y : let c := PI+2*PI*IZR k in 0 <= y <= PI -> 0 <= z (c-y) -> (forall r, c-y < r < c+y -> 0 < w r) -> En (c-y) <= En (c+y).
Proof.
intros c Hy Z W. assert (Sc : sin c = 0) by (unfold c; rewrite sink; apply sin_PI). assert (Cc : cos c = -1) by (unfold c; rewrite cosk; apply cos_PI).
assert (T := up (fun t => En (c+t)-En (c-t)) _ 0 y (proj1 Hy) (fun t _ => dmir c t)). cbv beta in T. rewrite Rplus_0_r, Rminus_0_r in T. enough (En c-En c <= En (c+y)-En (c-y)) by lra. apply T. clear T.
intros t Ht. rewrite (rho_mir c t Sc), sin_plus, sin_minus, Sc, Cc. assert (S := sin_ge_0 t ltac:(lra) ltac:(lra)). assert (R := rho_p e He (c-t)).
assert (X := Ksym c t (z (c-t)) (z (c+t)) (rho_mir c t Sc)). assert (Z1 : z (c-y) <= z (c-t)) by (apply (rising_le e He z w _ _ H); [lra|]; intros r Hr; apply W; lra). assert (Z2 : z (c-t) <= z (c+t)) by (apply (rising_le e He z w _ _ H); [lra|]; intros r Hr; apply W; lra).
specialize (X ltac:(lra) Z2). set (A := K (c+t) (z (c+t))^3) in *. set (B := K (c-t) (z (c-t))^3) in *.
replace (e/4*(rho (c-t)*(0*cos t+-1*sin t)*A)+e/4*(rho (c-t)*(0*cos t--1*sin t)*B)) with (e/4*(rho (c-t)*sin t*(B-A))) by ring. apply Rmult_le_pos; [lra|]. apply Rmult_le_pos; [apply Rmult_le_pos|]; lra.
Qed.
Lemma mirror2 k y : let c := 0+2*PI*IZR k in 0 <= y <= PI -> 0 <= z (c-y) -> (forall r, c-y < r < c+y -> 0 < w r) -> En (c+y) <= En (c-y).
Proof.
intros c Hy Z W. assert (Sc : sin c = 0) by (unfold c; rewrite sink; apply sin_0). assert (Cc : cos c = 1) by (unfold c; rewrite cosk; apply cos_0).
assert (T := down (fun t => En (c+t)-En (c-t)) _ 0 y (proj1 Hy) (fun t _ => dmir c t)). cbv beta in T. rewrite Rplus_0_r, Rminus_0_r in T. enough (En (c+y)-En (c-y) <= En c-En c) by lra. apply T. clear T.
intros t Ht. rewrite (rho_mir c t Sc), sin_plus, sin_minus, Sc, Cc. assert (S := sin_ge_0 t ltac:(lra) ltac:(lra)). assert (R := rho_p e He (c-t)).
assert (X := Ksym c t (z (c-t)) (z (c+t)) (rho_mir c t Sc)). assert (Z1 : z (c-y) <= z (c-t)) by (apply (rising_le e He z w _ _ H); [lra|]; intros r Hr; apply W; lra). assert (Z2 : z (c-t) <= z (c+t)) by (apply (rising_le e He z w _ _ H); [lra|]; intros r Hr; apply W; lra).
specialize (X ltac:(lra) Z2). set (A := K (c+t) (z (c+t))^3) in *. set (B := K (c-t) (z (c-t))^3) in *.
assert (0 <= e/4*(rho (c-t)*sin t*(B-A))) by (apply Rmult_le_pos; [lra|]; apply Rmult_le_pos; [apply Rmult_le_pos|]; lra).
replace (e/4*(rho (c-t)*(0*cos t+1*sin t)*A)+e/4*(rho (c-t)*(0*cos t-1*sin t)*B)) with (-(e/4*(rho (c-t)*sin t*(B-A)))) by ring. lra.
Qed.
(* the height, from below *)
Lemma climb s k : 0 <= z s -> 0 < w s -> k^2*(z s^2+1) <= 1 -> 0 < k -> 2*k <= w s^2 -> 1.414 <= w s*(1+0.265*z s).
Proof. Abort.
Lemma climb s k : 0 <= z s -> 0 < w s -> 0 < k -> (forall j, 0 < j -> j^2*(z s^2+1) <= 1 -> j <= k) -> 2*k <= w s^2 -> 1.414 <= w s*(1+0.265*z s).
Proof.
intros Z W kp B L. set (q := 1+0.265*z s). assert (qp : 1 <= q) by (unfold q; lra). assert (A := quart (z s) Z). fold q in A.
assert (J : /q^2 <= k). { apply B; [apply Rinv_0_lt_compat, pow_lt; lra|]. replace ((/q^2)^2*(z s^2+1)) with ((z s^2+1)/q^4) by (field; lra). apply Rle_div_l; [apply pow_lt; lra|lra]. }
assert (X : 2 <= (w s*q)^2). { assert (Y : 2*/q^2*q^2 <= w s^2*q^2) by (apply Rmult_le_compat_r; [apply pow2_ge_0|lra]). rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Y by (apply pow_nonzero; lra). replace ((w s*q)^2) with (w s^2*q^2) by ring. exact Y. }
apply Rnot_lt_le. intro N. assert (0 < w s*q) by (apply Rmult_lt_0_compat; lra). nra.
Qed.
Lemma dclimb s : is_derive (fun s => z s+0.1325*z s^2) s (rho s*(w s*(1+0.265*z s))).
Proof. replace (rho s*(w s*(1+0.265*z s))) with (rho s*w s+0.1325*(INR 2*(rho s*w s)*z s^pred 2)) by (simpl; lra). apply @is_derive_plus; [apply H|]. apply (is_derive_scal (fun s => z s^2)). apply (is_derive_pow z 2). apply H. Qed.
End Energy.

Lemma rho_neg s : cos s <= 0 -> 1 <= rho s <= 2. Proof. intro C. unfold Sit.rho. assert (B := COS_bound s). nra. Qed.
Lemma rho_pos s : 0 <= cos s -> rho s <= 1. Proof. intro C. unfold Sit.rho. nra. Qed.

(* ---- launched while the pair opens ---- *)
Theorem opening z w : mot z w -> z (PI/2) = 0 -> w (PI/2) = 2 -> forall s, PI/2 < s -> 0 < z s.
Proof.
intros H Z W. assert (P1 := pi_low). set (a := PI/2) in *. assert (E0 : En z w a = 0). { unfold En. rewrite Z, W. unfold Sit.K, Q, Sit.rho, a. rewrite cos_PI2. replace (0^2+((1-e*0)/2)^2) with ((1/2)^2) by field. rewrite sqrt_pow2 by lra. field. }
set (Up := fun c => forall r, a <= r < c -> 0 < w r).
assert (zp : forall c r, Up c -> a <= r <= c -> 0 <= z r). { intros c r U Hr. rewrite <- Z. apply (rising_le e He z w _ _ H); [lra|]. intros y Hy. apply U. lra. }
assert (w2 : forall c r, Up c -> a <= r <= c -> w r <= 2). { intros c r U Hr. destruct (proj1 Hr) as [L|<-]; [|lra]. left. rewrite <- W. apply (slowing e He z w a r H L). intros y Hy. rewrite <- Z. apply (rising e He z w a y H); [lra|]. intros t Ht. apply U. lra. }
assert (neg : forall s, a <= s <= PI -> cos s <= 0) by (intros s Hs; apply cos_le_0; unfold a in *; lra).
assert (spos : forall s, a <= s <= PI -> 0 <= sin s) by (intros s Hs; apply sin_ge_0; unfold a in *; lra).
(* first half turn *)
assert (S1 : forall c, a <= c <= PI -> 0 <= En z w c). { intros c Hc. rewrite <- E0. apply (En_up z w H a c (proj1 Hc)). intros s Hs. apply spos. lra. }
assert (S2 : Up PI -> e/4*0.43 <= En z w PI).
{ intro U. apply Rle_trans with (En z w (a+0.2)); [|apply (En_up z w H); [unfold a in *; lra|]; intros s Hs; apply spos; unfold a in *; lra].
  assert (T := up (fun s => En z w s-e/4*2.15*(s-a)) (fun s => e/4*(rho s*sin s*K s (z s)^3)-e/4*2.15) a (a+0.2) ltac:(lra)). cbv beta in T. rewrite E0 in T. enough (0-e/4*2.15*(a-a) <= En z w (a+0.2)-e/4*2.15*(a+0.2-a)) by lra. apply T.
  - intros x _. apply @is_derive_minus; [now apply dEn|]. auto_derive; [exact I|ring].
  - intros x Hx. set (y := x-a). assert (Ey : x = PI/2+y) by (unfold y, a; ring). assert (Sx : sin x = cos y) by (rewrite Ey; symmetry; apply cos_sin). assert (Cx : cos x = - sin y) by (rewrite Ey; assert (G := sin_cos y); lra).
    assert (yb : 0 < y < 0.2) by (unfold y; lra). assert (c1 := cos_low y). assert (s1 := sin_up y ltac:(lra)). assert (xPI : a <= x <= PI) by (unfold a in *; lra). assert (R := rho_neg x (neg x xPI)).
    assert (R2 : rho x <= 1.2) by (unfold Sit.rho; rewrite Cx; nra).
    assert (zx : z x <= 0.48). { assert (T' := mvt_bound z (fun s => rho s*w s) a x 2.4 ltac:(lra) ltac:(intros; apply H)). rewrite Z, Rminus_0_r in T'. assert (A := zp PI x U xPI). rewrite (Rabs_pos_eq (z x)) in T' by exact A. apply Rle_trans with (2.4*(x-a)); [|unfold y in yb; lra]. apply T'.
      intros t Ht. assert (tPI : a <= t <= PI) by lra. assert (Rt := rho_neg t (neg t tPI)). assert (Rt2 : rho t <= 1.2). { set (v := t-a). assert (Ev : t = PI/2+v) by (unfold v, a; ring). assert (Ct : cos t = - sin v) by (rewrite Ev; assert (G := sin_cos v); lra). assert (sv := sin_up v ltac:(unfold v; lra)). unfold Sit.rho. rewrite Ct. assert (v < 0.2) by (unfold v; lra). nra. }
      assert (wt := w2 PI t U tPI). assert (wt' := U t ltac:(lra)). rewrite Rabs_pos_eq by (apply Rmult_le_pos; lra). replace 2.4 with (1.2*2) by lra. apply Rmult_le_compat; lra. }
    assert (zx0 := zp PI x U xPI). assert (k := K_ge e He x (z x) 1.3 ltac:(lra) ltac:(unfold Q; nra)). assert (k3 := cube_le 1.3 _ ltac:(lra) k).
    assert (A1 : 0.98 <= rho x*sin x). { rewrite Sx. assert (0.98 <= cos y) by nra. nra. } assert (A2 : 0.98*1.3^3 <= rho x*sin x*K x (z x)^3) by (apply Rmult_le_compat; [lra|apply pow_le; lra|exact A1|exact k3]). assert (2.15 <= 0.98*1.3^3) by lra. nra. }
assert (S3 : Up PI -> 1.79 <= z PI).
{ intro U. assert (T := up (fun s => z s+0.1325*z s^2-1.414*(s-a)) (fun s => rho s*(w s*(1+0.265*z s))-1.414) a PI ltac:(unfold a in *; lra)). cbv beta in T. rewrite Z in T.
  assert (Y : 0+0.1325*0^2-1.414*(a-a) <= z PI+0.1325*z PI^2-1.414*(PI-a)).
  { apply T. intros x _. apply @is_derive_minus; [now apply (dclimb z w H)|]. auto_derive; [exact I|ring].
    intros x Hx. assert (xPI : a <= x <= PI) by lra. assert (R := rho_neg x (neg x xPI)). assert (zx := zp PI x U xPI). assert (wx := U x ltac:(lra)). assert (Ex := S1 x xPI). unfold En in Ex. assert (kp := Kp e He x (z x)).
    assert (C : 1.414 <= w x*(1+0.265*z x)). { apply (climb z w x (K x (z x))); [exact zx|exact wx|exact kp| |lra]. intros j jp Hj. apply K_ge; [exact He|exact jp|]. eapply Rle_trans; [|exact Hj]. apply Rmult_le_compat_l; [apply pow2_ge_0|]. unfold Q. nra. }
    nra. }
  apply Rnot_lt_le. intro N. assert (zP := zp PI PI U ltac:(unfold a in *; lra)). assert (1.414*1.567 < 1.414*(PI-a)) by (unfold a in *; lra). nra. }
(* second half turn *)
assert (S4 : forall c, Up c -> PI <= c <= 2*PI -> 0 <= En z w c).
{ intros c U Hc. assert (UP : Up PI) by (intros r Hr; apply U; lra). specialize (S2 UP). specialize (S3 UP).
  assert (T := up (fun s => En z w s+e/4*0.1745*(cos s+e/2*sin s^2)) (fun s => e/4*(rho s*sin s*K s (z s)^3)+e/4*0.1745*(- sin s+e*sin s*cos s)) PI c ltac:(lra)). cbv beta in T.
  assert (Y : En z w PI+e/4*0.1745*(cos PI+e/2*sin PI^2) <= En z w c+e/4*0.1745*(cos c+e/2*sin c^2)).
  { apply T. intros x _. apply @is_derive_plus; [now apply dEn|]. auto_derive; [exact I|field].
    intros x Hx. assert (sx : sin x <= 0) by (apply sin_le_0; lra). assert (zx : z PI <= z x) by (apply (rising_le e He z w _ _ H); [lra|]; intros r Hr; apply U; unfold a in *; lra). assert (R := rho_p e He x).
    assert (k := K_le e He x (z x) 0.5587 ltac:(lra) ltac:(unfold Q; assert (0 <= (rho x/2)^2) by apply pow2_ge_0; nra)). assert (k3 := cube_le _ _ (Rlt_le _ _ (Kp e He x (z x))) k). assert (k4 : K x (z x)^3 <= 0.1745) by lra.
    replace (e/4*(rho x*sin x*K x (z x)^3)+e/4*0.1745*(- sin x+e*sin x*cos x)) with (e/4*(rho x*- sin x*(0.1745-K x (z x)^3))) by (unfold Sit.rho; ring). apply Rmult_le_pos; [lra|]. apply Rmult_le_pos; [apply Rmult_le_pos|]; lra. }
  rewrite cos_PI, sin_PI in Y. assert (S := sin2_cos2 c). unfold Rsqr in S. assert (CB := COS_bound c).
  assert (X : cos c+e/2*sin c^2 <= 1). { assert (0 <= sin c^2) by apply pow2_ge_0. assert (e/2*sin c^2 <= 1/2*sin c^2) by (apply Rmult_le_compat_r; lra). replace (sin c^2) with (1-cos c*cos c) in * by (simpl; lra). nra. }
  assert (e/4*0.1745*(cos c+e/2*sin c^2) <= e/4*0.1745*1) by (apply Rmult_le_compat_l; lra). lra. }
(* then, period after period *)
assert (S5 : forall n c, Up c -> 2*PI*INR (S n) <= c <= 2*PI*INR (S n)+2*PI -> 0 <= En z w c).
{ assert (pi0 := PI_RGT_0). induction n as [|n IH]; intros c U Hc.
  1: set (b := 2*PI*INR 1) in *.
  2: set (b := 2*PI*INR (S (S n))) in *.
  1: assert (B0 : 0 <= En z w b) by (apply S4; [intros r Hr; apply U; lra|unfold b; simpl; lra]).
  2: assert (B0 : 0 <= En z w b) by (apply IH; [intros r Hr; apply U; lra|unfold b; rewrite !S_INR; lra]).
  all: assert (ba : a <= b) by (unfold b, a; rewrite S_INR; match goal with |- _ <= 2*PI*(INR ?m+1) => assert (X := pos_INR m); nra end).
  all: apply Rle_trans with (1 := B0); assert (ib : exists k, b = 2*PI*IZR k) by (unfold b; rewrite INR_IZR_INZ; eexists; reflexivity); destruct ib as (k & ib).
  all: assert (up1 : forall t, b <= t <= b+PI -> t <= c -> En z w b <= En z w t) by (intros t Ht tc; apply (En_up z w H); [lra|]; intros s Hs; replace s with (s-b+2*PI*IZR k) by (rewrite ib; ring); rewrite sink; apply sin_ge_0; lra).
  all: destruct (Rle_dec c (b+PI)) as [L|L]; [apply up1; lra|].
  all: set (y := c-b-PI); apply Rle_trans with (En z w (PI+2*PI*IZR k-y)); [apply up1; unfold y; rewrite <- ib; lra|].
  all: replace c with (PI+2*PI*IZR k+y) by (unfold y; rewrite <- ib; ring); apply (mirror1 z w H k y); [unfold y; lra|apply (zp c); [exact U|unfold y; rewrite <- ib; lra]|intros r Hr; apply U; unfold y in Hr; rewrite <- ib in Hr; lra]. }
assert (S6 : forall c, a < c -> Up c -> w c <> 0).
{ intros c Hc U wc0. assert (Ec : 0 <= En z w c).
  { destruct (Rle_dec c PI) as [L1|L1]; [apply S1; lra|]. destruct (Rle_dec c (2*PI)) as [L2|L2]; [apply S4; [exact U|lra]|].
    assert (pi0 := PI_RGT_0). destruct (nfloor_ex (c/(2*PI))) as (n & N1 & N2); [apply dpos; lra|]. assert (M1 : INR n*(2*PI) <= c) by (apply Rle_div_r in N1; lra). assert (M2 : c < (INR n+1)*(2*PI)) by (apply Rlt_div_l in N2; lra).
    destruct n as [|n]; [simpl in M2; lra|]. apply (S5 n c U). lra. }
  unfold En in Ec. rewrite wc0 in Ec. assert (k := Kp e He c (z c)). simpl in Ec. lra. }
intros s Hs. assert (Pw : forall s, a <= s -> 0 < w s) by (apply (keep e z w a H); [lra|]; intros c Hc U; now apply S6). rewrite <- Z. apply (rising e He z w a s H Hs). intros r Hr. apply Pw. lra.
Qed.

(* ---- launched while the pair closes ---- *)
Theorem closing z w : mot z w -> z (-(PI/2)) = 0 -> w (-(PI/2)) = 2 -> exists s, -(PI/2) < s /\ z s <= 0.
Proof.
intros H Z W. apply NNPP. intro N. assert (P1 := pi_low). set (b := -(PI/2)) in *. assert (P : forall s, b < s -> 0 < z s) by (intros s Hs; apply Rnot_le_lt; intro X; apply N; now exists s).
assert (Wp := never_w e He z w b H P).
assert (E0 : En z w b = 0). { unfold En. rewrite Z, W. unfold Sit.K, Q, Sit.rho, b. rewrite cos_neg, cos_PI2. replace (0^2+((1-e*0)/2)^2) with ((1/2)^2) by field. rewrite sqrt_pow2 by lra. field. }
(* the height from below *)
assert (Hg : forall s, b <= s -> 1.414*(s+PI/2-e*(sin s+1)) <= z s+0.1325*z s^2).
{ intros s Hs. assert (T := up (fun s => z s+0.1325*z s^2-1.414*(s+PI/2-e*(sin s+1))) (fun s => rho s*(w s*(1+0.265*z s))-1.414*rho s) b s Hs). cbv beta in T. rewrite Z in T.
  replace (sin b) with (-1) in T by (unfold b; rewrite sin_neg, sin_PI2; reflexivity). replace (b+PI/2) with 0 in T by (unfold b; ring).
  enough (0+0.1325*0^2-1.414*(0-e*(-1+1)) <= z s+0.1325*z s^2-1.414*(s+PI/2-e*(sin s+1))) by lra. apply T.
  - intros x _. apply @is_derive_minus; [now apply (dclimb z w H)|]. unfold Sit.rho. auto_derive; [exact I|ring].
  - intros x Hx. assert (R := rho_p e He x). assert (zx := P x ltac:(lra)). assert (wx := Wp x ltac:(lra)). assert (Ex := never_energy e He z w b H P x ltac:(lra)).
    assert (Sq : 0 < z x^2+1) by nra. assert (C : 1.414 <= w x*(1+0.265*z x)). { apply (climb z w x (/ sqrt (z x^2+1))); [lra|exact wx|apply Rinv_0_lt_compat, sqrt_lt_R0, Sq| |exact Ex]. intros j jp Hj. assert (Sp := sqrt_lt_R0 _ Sq). apply Rmult_le_reg_r with (sqrt (z x^2+1)); [exact Sp|]. rewrite Rinv_l by lra. assert (SS := sqrt_sqrt _ (Rlt_le _ _ Sq)). set (r := sqrt (z x^2+1)) in *. apply Rnot_lt_le. intro X. nra. }
    replace (rho x*(w x*(1+0.265*z x))-1.414*rho x) with (rho x*(w x*(1+0.265*z x)-1.414)) by ring. apply Rmult_le_pos; lra. }
set (h := PI/2). fold h in P1. assert (hb : b = -h) by reflexivity.
assert (zh : 1.35 <= z h). { assert (T := Hg h ltac:(lra)). assert (S := SIN_bound h). fold h in T. assert (zp := P h ltac:(lra)). apply Rnot_lt_le. intro X. assert (e*(sin h+1) <= 1*2) by (apply Rmult_le_compat; lra). nra. }
assert (zh2 : 1.14 <= z (h-0.2)). { assert (T := Hg (h-0.2) ltac:(lra)). assert (S := SIN_bound (h-0.2)). fold h in T. assert (zp := P (h-0.2) ltac:(lra)). apply Rnot_lt_le. intro X. assert (e*(sin (h-0.2)+1) <= 1*2) by (apply Rmult_le_compat; lra). nra. }
(* the height from above, at the beginning *)
assert (zl : forall x, 0 <= x <= h -> 0 <= z (b+x) <= 2*x).
{ intros x Hx. destruct (proj1 Hx) as [xp|<-]; [|rewrite Rplus_0_r, Z; lra]. split; [left; apply P; lra|]. assert (T := mvt_bound z (fun s => rho s*w s) b (b+x) 2 ltac:(lra) ltac:(intros; apply H)). rewrite Z, Rminus_0_r in T. assert (zx := P (b+x) ltac:(lra)). rewrite Rabs_pos_eq in T by lra. replace (2*x) with (2*(b+x-b)) by ring. apply T.
  intros t Ht. assert (R := rho_p e He t). assert (R1 := rho_pos t ltac:(apply cos_ge_0; unfold h in *; lra)). assert (wt := Wp t ltac:(lra)). assert (wt' : w t <= 2) by (left; rewrite <- W; apply (slowing e He z w b t H); [lra|]; intros r Hr; apply P; lra). rewrite Rabs_pos_eq by (apply Rmult_le_pos; lra). replace 2 with (1*2) by ring. apply Rmult_le_compat; lra. }
(* from -pi/2 to pi/2 *)
set (D := fun t => En z w (0+t)-En z w (0-t)).
assert (piece : forall x0 x1 A B c, 0 <= x0 -> x0 < x1 -> x1 <= 0.2 -> 0 < A -> A^2*(4*x1^2+/4) <= 1 -> 0 < B -> 1 <= B^2*(1.14^2+((1-x1)/2)^2) -> B <= A -> 0 <= c -> c <= (1-x1^2/2)*(1-x1)*(A^3-B^3) -> D (h-x0) <= D (h-x1)-e/4*c*(x1-x0)).
{ intros x0 x1 A B c X0 X1 X2 Ap HA Bp HB BA cp Hc. assert (T := down (fun t => D t+e/4*c*t) (fun t => e/4*(rho (0+t)*sin (0+t)*K (0+t) (z (0+t))^3)+e/4*(rho (0-t)*sin (0-t)*K (0-t) (z (0-t))^3)+e/4*c) (h-x1) (h-x0) ltac:(lra)). cbv beta in T.
  enough (D (h-x0)+e/4*c*(h-x0) <= D (h-x1)+e/4*c*(h-x1)) by lra. apply T; clear T.
  - intros t _. apply @is_derive_plus; [apply (dmir z w H 0 t)|]. auto_derive; [exact I|ring].
  - intros t Ht. cbv beta. set (x := h-t). assert (Hx : x0 < x < x1) by (unfold x; lra). assert (S0 : sin 0 = 0) by apply sin_0. rewrite (rho_mir 0 t S0), !Rplus_0_l, !Rminus_0_l. rewrite sin_neg, rho_even.
    assert (Ct : cos t = sin x) by (replace t with (PI/2-x) by (unfold x, h; ring); apply cos_shift). assert (St : sin t = cos x) by (replace t with (PI/2-x) by (unfold x, h; ring); apply sin_shift).
    assert (c1 := cos_low x). assert (s1 := sin_up x ltac:(lra)). assert (s0 : 0 <= sin x) by (apply sin_ge_0; unfold h in *; lra). assert (es : 0 <= e*sin x <= 1*x1) by (split; [apply Rmult_le_pos|apply Rmult_le_compat]; lra). assert (Rt : 1-x1 <= rho t <= 1) by (unfold Sit.rho; rewrite Ct; lra).
    assert (zt := zl x ltac:(lra)). replace (b+x) with (-t) in zt by (rewrite hb; unfold x; ring).
    assert (KA : A <= K (-t) (z (-t))). { apply K_ge; [exact He|exact Ap|]. apply Rle_trans with (2 := HA). apply Rmult_le_compat_l; [apply pow2_ge_0|]. unfold Q. rewrite rho_even. assert (Y1 : z (-t)^2 <= (2*x1)^2) by (apply pow_incr; lra). assert (Y2 : (rho t/2)^2 <= (1/2)^2) by (apply pow_incr; lra). replace ((2*x1)^2) with (4*x1^2) in Y1 by ring. lra. }
    assert (zt' : z (h-0.2) <= z t) by (apply (rising_le e He z w _ _ H); [lra|]; intros r Hr; apply Wp; lra).
    assert (KB : K t (z t) <= B). { apply K_le; [exact He|exact Bp|]. apply Rle_trans with (1 := HB). apply Rmult_le_compat_l; [apply pow2_ge_0|]. unfold Q. assert (1.14^2 <= z t^2) by (apply pow_incr; lra). assert (((1-x1)/2)^2 <= (rho t/2)^2) by (apply pow_incr; lra). lra. }
    assert (A3 := cube_le A _ ltac:(lra) KA). assert (B3 := cube_le _ B (Rlt_le _ _ (Kp e He t (z t))) KB). assert (AB := cube_le B A ltac:(lra) BA).
    assert (X12 : x^2 <= x1^2) by (apply pow_incr; lra). assert (St' : 1-x1^2/2 <= sin t) by (rewrite St; lra). assert (c <= rho t*sin t*(K (-t) (z (-t))^3-K t (z t)^3)).
    { apply Rle_trans with (1 := Hc). replace ((1-x1^2/2)*(1-x1)*(A^3-B^3)) with ((1-x1)*(1-x1^2/2)*(A^3-B^3)) by ring. apply Rmult_le_compat; [apply Rmult_le_pos; nra|lra| |lra]. apply Rmult_le_compat; nra. }
    replace (e/4*(rho t*sin t*K t (z t)^3)+e/4*(rho t*- sin t*K (-t) (z (-t))^3)+e/4*c) with (e/4*(c-rho t*sin t*(K (-t) (z (-t))^3-K t (z t)^3))) by ring. nra. }
assert (D1 := piece 0 0.1 1.856 0.828 5.2 ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)).
assert (D2 := piece 0.1 0.2 1.5617 0.828 2.54 ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)).
assert (pos0 : forall s, b <= s -> 0 <= z s) by (intros s [Hs|<-]; [left; now apply P|lra]).
assert (D3 : D (h-0.2) <= 0). { assert (T := mirror2 z w H 0%Z (h-0.2)). cbv zeta in T. replace (0+2*PI*0) with 0 in T by ring. unfold D. enough (En z w (0+(h-0.2)) <= En z w (0-(h-0.2))) by lra. apply T; [unfold h in *; lra|apply pos0; lra|]. intros r Hr. apply Wp. lra. }
assert (D4 : En z w h <= - (e/4*0.774)). { assert (X : D (h-0) = En z w h). { unfold D. rewrite Rminus_0_r, Rplus_0_l, Rminus_0_l. rewrite <- hb, E0. ring. } rewrite X in D1. lra. }
(* from pi/2 to pi *)
assert (D5 : En z w PI <= - (e/4*0.27)).
{ assert (T := down (fun s => En z w s+e/4*0.3353*(cos s+e/2*sin s^2)) (fun s => e/4*(rho s*sin s*K s (z s)^3)+e/4*0.3353*(- sin s+e*sin s*cos s)) h PI ltac:(unfold h; assert (X := PI_RGT_0); lra)). cbv beta in T.
  assert (Y : En z w PI+e/4*0.3353*(cos PI+e/2*sin PI^2) <= En z w h+e/4*0.3353*(cos h+e/2*sin h^2)).
  { apply T. intros x _. apply @is_derive_plus; [now apply dEn|]. auto_derive; [exact I|field].
    intros x Hx. assert (sx : 0 <= sin x) by (apply sin_ge_0; unfold h in *; lra). assert (zx : z h <= z x) by (apply (rising_le e He z w _ _ H); [lra|]; intros r Hr; apply Wp; lra). assert (R := rho_neg x ltac:(apply cos_le_0; unfold h in *; lra)).
    assert (k := K_le e He x (z x) 0.6947 ltac:(lra) ltac:(unfold Q; nra)). assert (k3 := cube_le _ _ (Rlt_le _ _ (Kp e He x (z x))) k). assert (k4 : K x (z x)^3 <= 0.3353) by lra.
    assert (0 <= e/4*(rho x*sin x*(0.3353-K x (z x)^3))) by (apply Rmult_le_pos; [lra|]; apply Rmult_le_pos; [apply Rmult_le_pos|]; lra).
    replace (e/4*(rho x*sin x*K x (z x)^3)+e/4*0.3353*(- sin x+e*sin x*cos x)) with (-(e/4*(rho x*sin x*(0.3353-K x (z x)^3)))) by (unfold Sit.rho; ring). lra. }
  rewrite cos_PI, sin_PI in Y. unfold h in Y at 2 3. rewrite cos_PI2, sin_PI2 in Y. assert (e/4*0.3353*(0+e/2*1^2+1) <= e/4*0.3353*(3/2)) by (apply Rmult_le_compat_l; lra). lra. }
(* then, period after period *)
assert (pi0 := PI_RGT_0).
assert (D6 : forall n c, PI+2*PI*INR n <= c <= PI+2*PI*INR n+2*PI -> En z w c <= En z w PI).
{ assert (step : forall n c, PI+2*PI*INR n <= c <= PI+2*PI*INR n+2*PI -> En z w c <= En z w (PI+2*PI*INR n)).
  { intros n c Hc. set (k := (Z.of_nat n+1)%Z). set (a := PI+2*PI*INR n) in *. assert (ak : 0+2*PI*IZR k = a+PI) by (unfold a, k; rewrite plus_IZR, <- INR_IZR_INZ; ring).
    assert (dn : forall t, a <= t <= a+PI -> En z w t <= En z w a). { intros t Ht. apply (En_down z w H); [lra|]. intros s Hs. replace s with (s-a-PI+2*PI*IZR k) by lra. rewrite sink. replace (s-a-PI) with (-(PI-(s-a))) by ring. rewrite sin_neg. assert (0 <= sin (PI-(s-a))) by (apply sin_ge_0; lra). lra. }
    destruct (Rle_dec c (a+PI)) as [L|L]; [apply dn; lra|]. set (y := c-a-PI). apply Rle_trans with (En z w (0+2*PI*IZR k-y)); [|apply dn; rewrite ak; unfold y; lra].
    replace c with (0+2*PI*IZR k+y) by (rewrite ak; unfold y; ring). assert (an : 0 <= 2*PI*INR n) by (apply Rmult_le_pos; [lra|apply pos_INR]). apply (mirror2 z w H k y); [unfold y; lra|apply pos0; rewrite ak; unfold y, a, b in *; lra|]. intros r Hr. apply Wp. rewrite ak in Hr. unfold y, a, b in *. lra. }
  induction n as [|n IH]; intros c Hc. { assert (X := step O c Hc). simpl in X. replace (PI+2*PI*0) with PI in X by ring. exact X. }
  eapply Rle_trans; [apply (step (S n) c Hc)|]. apply IH. rewrite S_INR. lra. }
destruct (never_far e He z w b H P (4/(0.27*e))) as (T & HT & F). set (s := Rmax T PI). assert (T1 := Rmax_l T PI). assert (T2 := Rmax_r T PI). fold s in T1, T2. specialize (F s T1).
destruct (nfloor_ex ((s-PI)/(2*PI))) as (n & N1 & N2); [apply dpos; lra|]. assert (M1 : INR n*(2*PI) <= s-PI) by (apply Rle_div_r in N1; lra). assert (M2 : s-PI < (INR n+1)*(2*PI)) by (apply Rlt_div_l in N2; lra).
assert (X := D6 n s ltac:(lra)). unfold En at 1 in X. assert (0 <= w s^2) by apply pow2_ge_0. assert (kz := Kz e He s (z s)). assert (zs := P s ltac:(unfold b; lra)). rewrite Rabs_pos_eq in kz by lra.
assert (k0 : e/4*0.27 <= K s (z s)) by lra. apply Rmult_lt_compat_l with (r := 0.27*e) in F; [|lra]. replace (0.27*e*(4/(0.27*e))) with 4 in F by (assert (qq : 0 < 0.27) by lra; set (q := 0.27) in *; clearbody q; field; lra). assert (e/4*0.27*z s <= K s (z s)*z s) by (apply Rmult_le_compat_r; lra). lra.
Qed.
End Launch.
