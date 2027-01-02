(* Result XLVII. Three equal masses : the triangle of Lagrange and the line of Euler. One of the two traces is negative. *)
From Coq Require Import Reals Lra Lia Arith.
From Interval Require Import Tactic.
Require Import Sums.
Require Plane Blocks Heavy.
Open Scope R_scope.

(* three bodies on a line, at the distances a and b : the virial identity is enough *)
Lemma line a b : 0 < a -> 0 < b -> a*a + b*b + (a + b)*(a + b) = 3*(/a + /b + /(a + b)) -> 3/2 < /(a*a*a) + /(b*b*b) + /((a + b)*(a + b)*(a + b)).
Proof.
intros a0 b0 E. set (s := a + b) in *. assert (s0 : 0 < s) by (unfold s; lra). set (p := a*b). assert (p0 : 0 < p) by (unfold p; nra).
set (th := p*/(s*s)). set (g := s*s*s). assert (ss : 0 < s*s) by nra. assert (is := Rinv_0_lt_compat _ ss). assert (g0 : 0 < g) by (unfold g; nra).
assert (t0 : 0 < th) by (unfold th; nra). assert (Ep : p = th*(s*s)) by (unfold th; field; lra).
assert (t1 : th <= 1/4) by (apply (Rmult_le_reg_r (s*s)); [exact ss|]; rewrite <- Ep; unfold p, s; assert (Q := Rle_0_sqr (a - b)); unfold Rsqr in Q; nra).
assert (E1 : 2*(1 - th)*th*g = 3*(1 + th)).
{ assert (Q : (a*a + b*b + s*s)*(p*s) = 3*(s*s + p)) by (rewrite E; unfold p, s; field; repeat split; lra).
  replace (a*a + b*b + s*s) with (2*(s*s - p)) in Q by (unfold p, s; ring). rewrite Ep in Q. apply (Rmult_eq_reg_l (s*s)); [|lra]. unfold g. lra. }
assert (F : /(a*a*a) + /(b*b*b) + /g = ((1 - 3*th) + th*th*th)*/(th*th*th*g)).
{ assert (Q : /(a*a*a) + /(b*b*b) = (s*s*s - 3*p*s)*/(p*p*p)) by (unfold p, s; field; lra). rewrite Q, Ep. unfold g. field. split; lra. }
fold g. rewrite F. assert (t3 : 0 < th*th*th*g) by (repeat apply Rmult_lt_0_compat; assumption).
apply (Rmult_lt_reg_r (th*th*th*g)); [exact t3|]. replace (((1 - 3*th) + th*th*th)*/(th*th*th*g)*(th*th*th*g)) with ((1 - 3*th) + th*th*th) by (field; split; lra).
apply (Rmult_lt_reg_l (4*(1 - th))); [lra|]. replace (4*(1 - th)*(3/2*(th*th*th*g))) with (3*(th*th)*(2*(1 - th)*th*g)) by field. rewrite E1.
cut (0 < 4*(1 - th)*(1 - 3*th + th*th*th) - 3*(th*th)*(3*(1 + th))); [lra|]. assert (B : 0 <= th <= 1/4) by lra. interval with (i_bisect th).
Qed.

Section Three.
Variables X Y : nat -> R.
Hypothesis apart : forall i j, (i < 3)%nat -> (j < 3)%nat -> i <> j -> 0 < Plane.r2 X Y i j.
Hypothesis centralX : forall i, (i < 3)%nat -> sm 3 (fun j => od i j ((X j - X i)*Plane.w X Y i j)) = - X i.
Hypothesis centralY : forall i, (i < 3)%nat -> sm 3 (fun j => od i j ((Y j - Y i)*Plane.w X Y i j)) = - Y i.
Notation r := (Plane.r X Y). Notation w := (Plane.w X Y). Notation r2 := (Plane.r2 X Y).
Lemma rp i j : (i < 3)%nat -> (j < 3)%nat -> i <> j -> 0 < r i j. Proof. intros. now apply sqrt_lt_R0, apart. Qed.
Lemma p1_3 : Plane.p1 3 X Y = 3 - 2*(w 0%nat 1%nat + w 0%nat 2%nat + w 1%nat 2%nat).
Proof. unfold Plane.p1, s2, od. simpl. rewrite (Plane.w_sym X Y 1 0), (Plane.w_sym X Y 2 0), (Plane.w_sym X Y 2 1). ring. Qed.

Lemma eqs (Z : nat -> R) : (forall i, (i < 3)%nat -> sm 3 (fun j => od i j ((Z j - Z i)*w i j)) = - Z i) ->
  (w 0%nat 1%nat - 1/3)*(Z 1%nat - Z 0%nat) + (w 0%nat 2%nat - 1/3)*(Z 2%nat - Z 0%nat) = 0 /\ (w 0%nat 1%nat - 1/3)*(Z 0%nat - Z 1%nat) + (w 1%nat 2%nat - 1/3)*(Z 2%nat - Z 1%nat) = 0.
Proof.
intros H. assert (H0 := H 0%nat ltac:(lia)). assert (H1 := H 1%nat ltac:(lia)). assert (H2 := H 2%nat ltac:(lia)). unfold od in H0, H1, H2. simpl in H0, H1, H2.
rewrite (Plane.w_sym X Y 1 0) in H1. rewrite (Plane.w_sym X Y 2 0), (Plane.w_sym X Y 2 1) in H2. split; lra.
Qed.

Lemma virial3 : r 0%nat 1%nat*r 0%nat 1%nat + r 0%nat 2%nat*r 0%nat 2%nat + r 1%nat 2%nat*r 1%nat 2%nat = 3*(/r 0%nat 1%nat + /r 0%nat 2%nat + /r 1%nat 2%nat).
Proof.
assert (V := Heavy.virial 3 (fun _ => 1) X Y apart).
assert (C : forall Z : nat -> R, (forall i, (i < 3)%nat -> sm 3 (fun j => od i j ((Z j - Z i)*w i j)) = - Z i) -> forall i, (i < 3)%nat -> sm 3 (fun j => od i j (1*((Z j - Z i)*w i j))) = - Z i).
{ intros Z H i Hi. rewrite <- (H i Hi). apply sm_ext; intros j _. f_equal. ring. }
specialize (V (C X centralX) (C Y centralY)). unfold s2, od in V. simpl in V. rewrite <- !(Heavy.rq X Y), <- !(Heavy.r2q X Y) in V.
rewrite <- !Plane.r_sq in V. rewrite (Plane.r_sym X Y 1 0), (Plane.r_sym X Y 2 0), (Plane.r_sym X Y 2 1) in V.
assert (D : forall i, r i i*r i i = 0) by (intros i; rewrite Plane.r_sq; unfold Plane.r2; ring). rewrite !D in V. lra.
Qed.

Definition area : R := (X 1%nat - X 0%nat)*(Y 2%nat - Y 0%nat) - (X 2%nat - X 0%nat)*(Y 1%nat - Y 0%nat).

Lemma on_a_line : area = 0 -> Plane.p1 3 X Y < 0.
Proof.
intros Z. rewrite p1_3. assert (R1 := rp 0 1 ltac:(lia) ltac:(lia) ltac:(lia)). assert (R2 := rp 0 2 ltac:(lia) ltac:(lia) ltac:(lia)). assert (R3 := rp 1 2 ltac:(lia) ltac:(lia) ltac:(lia)).
assert (V := virial3). unfold Plane.w. set (a := r 0%nat 1%nat) in *. set (b := r 0%nat 2%nat) in *. set (c := r 1%nat 2%nat) in *.
assert (T : exists t, X 2%nat - X 0%nat = t*(X 1%nat - X 0%nat) /\ Y 2%nat - Y 0%nat = t*(Y 1%nat - Y 0%nat)).
{ unfold area in Z. destruct (Req_dec (X 1%nat - X 0%nat) 0) as [E|E].
  - destruct (Req_dec (Y 1%nat - Y 0%nat) 0) as [E'|E'].
    + exfalso. assert (Q := apart 0 1 ltac:(lia) ltac:(lia) ltac:(lia)). unfold Plane.r2 in Q. rewrite E, E' in Q. lra.
    + exists ((Y 2%nat - Y 0%nat)/(Y 1%nat - Y 0%nat)). split; [|field; exact E']. rewrite E in Z |- *. rewrite Rmult_0_r. apply (Rmult_eq_reg_r (Y 1%nat - Y 0%nat)); [lra|exact E'].
  - exists ((X 2%nat - X 0%nat)/(X 1%nat - X 0%nat)). split; [field; exact E|]. apply (Rmult_eq_reg_l (X 1%nat - X 0%nat)); [|exact E]. transitivity ((X 2%nat - X 0%nat)*(Y 1%nat - Y 0%nat)); [lra|field; exact E]. }
destruct T as (t & T1 & T2).
assert (Hb : b*b = t*t*(a*a)). { unfold a, b. rewrite !Plane.r_sq. unfold Plane.r2. rewrite T1, T2. ring. }
assert (Hc : c*c = (t - 1)*(t - 1)*(a*a)).
{ unfold a, c. rewrite !Plane.r_sq. unfold Plane.r2. replace (X 2%nat - X 1%nat) with ((t - 1)*(X 1%nat - X 0%nat)) by lra. replace (Y 2%nat - Y 1%nat) with ((t - 1)*(Y 1%nat - Y 0%nat)) by lra. ring. }
assert (sq : forall u v, 0 < u -> 0 <= v -> u*u = v*v -> u = v) by (intros u v Hu Hv H; nra).
assert (L : forall u v z, 0 < u -> 0 < v -> z = u + v -> u*u + v*v + z*z = 3*(/u + /v + /z) -> 3/2 < /u*/u*/u + /v*/v*/v + /z*/z*/z).
{ intros u v z Hu Hv -> H. assert (Q := line u v Hu Hv H). rewrite !Rinv_mult in Q. exact Q. }
destruct (Rle_dec t 0) as [t0|t0].
- assert (b = - t*a) by (apply sq; [assumption|nra|nra]). assert (c = (1 - t)*a) by (apply sq; [assumption|nra|nra]). assert (Q := L a b c R1 R2 ltac:(nra) ltac:(lra)). lra.
- destruct (Rle_dec t 1) as [t1|t1].
  + assert (b = t*a) by (apply sq; [assumption|nra|nra]). assert (c = (1 - t)*a) by (apply sq; [assumption|nra|nra]). assert (Q := L b c a R2 R3 ltac:(nra) ltac:(lra)). lra.
  + assert (b = t*a) by (apply sq; [assumption|nra|nra]). assert (c = (t - 1)*a) by (apply sq; [assumption|nra|nra]). assert (Q := L a c b R1 R3 ltac:(nra) ltac:(lra)). lra.
Qed.

Lemma triangle : area <> 0 -> Plane.p2 3 X Y < 0.
Proof.
intros Z. destruct (eqs X centralX) as [X0 X1]. destruct (eqs Y centralY) as [Y0 Y1].
assert (cancel : forall u, u*area = 0 -> u = 0) by (intros u H; destruct (Rmult_integral _ _ H) as [H'|H']; [exact H'|now elim Z]).
assert (A : w 0%nat 1%nat = 1/3).
{ cut (w 0%nat 1%nat - 1/3 = 0); [lra|]. apply cancel. unfold area.
  transitivity (((w 0%nat 1%nat - 1/3)*(X 1%nat - X 0%nat) + (w 0%nat 2%nat - 1/3)*(X 2%nat - X 0%nat))*(Y 2%nat - Y 0%nat) - ((w 0%nat 1%nat - 1/3)*(Y 1%nat - Y 0%nat) + (w 0%nat 2%nat - 1/3)*(Y 2%nat - Y 0%nat))*(X 2%nat - X 0%nat)); [ring|rewrite X0, Y0; ring]. }
assert (B : w 0%nat 2%nat = 1/3).
{ cut (w 0%nat 2%nat - 1/3 = 0); [lra|]. apply cancel. unfold area.
  transitivity (((w 0%nat 1%nat - 1/3)*(Y 1%nat - Y 0%nat) + (w 0%nat 2%nat - 1/3)*(Y 2%nat - Y 0%nat))*(X 1%nat - X 0%nat) - ((w 0%nat 1%nat - 1/3)*(X 1%nat - X 0%nat) + (w 0%nat 2%nat - 1/3)*(X 2%nat - X 0%nat))*(Y 1%nat - Y 0%nat)); [ring|rewrite X0, Y0; ring]. }
assert (C : w 1%nat 2%nat = 1/3).
{ cut (w 1%nat 2%nat - 1/3 = 0); [lra|]. apply cancel. unfold area.
  transitivity (((w 0%nat 1%nat - 1/3)*(Y 0%nat - Y 1%nat) + (w 1%nat 2%nat - 1/3)*(Y 2%nat - Y 1%nat))*(X 1%nat - X 0%nat) - ((w 0%nat 1%nat - 1/3)*(X 0%nat - X 1%nat) + (w 1%nat 2%nat - 1/3)*(X 2%nat - X 1%nat))*(Y 1%nat - Y 0%nat)); [ring|rewrite X1, Y1; ring]. }
(* the three sides are equal *)
assert (inj : forall i j, (i < 3)%nat -> (j < 3)%nat -> i <> j -> w i j = 1/3 -> r i j*r i j*r i j = 3).
{ intros i j Hi Hj N H. assert (Q := rp i j Hi Hj N). unfold Plane.w in H. set (c := r i j) in *. replace 3 with (/(1/3)) by field. rewrite <- H. field. lra. }
assert (A' := inj 0%nat 1%nat ltac:(lia) ltac:(lia) ltac:(lia) A). assert (B' := inj 0%nat 2%nat ltac:(lia) ltac:(lia) ltac:(lia) B). assert (C' := inj 1%nat 2%nat ltac:(lia) ltac:(lia) ltac:(lia) C).
assert (R1 := rp 0 1 ltac:(lia) ltac:(lia) ltac:(lia)). assert (R2 := rp 0 2 ltac:(lia) ltac:(lia) ltac:(lia)). assert (R3 := rp 1 2 ltac:(lia) ltac:(lia) ltac:(lia)).
assert (cube : forall u v, 0 < u -> 0 < v -> u*u*u = 3 -> v*v*v = 3 -> u = v).
{ intros u v Hu Hv H1 H2. assert (Q : (u - v)*(u*u + u*v + v*v) = 0) by (transitivity (u*u*u - v*v*v); [ring|lra]). destruct (Rmult_integral _ _ Q); [lra|nra]. }
assert (E1 : r 0%nat 2%nat = r 0%nat 1%nat) by now apply cube. assert (E2 : r 1%nat 2%nat = r 0%nat 1%nat) by now apply cube.
assert (q1 := Plane.r_sq X Y 0 1). assert (q2 := Plane.r_sq X Y 0 2). assert (q3 := Plane.r_sq X Y 1 2). rewrite E1 in q2. rewrite E2 in q3. set (g := r 0%nat 1%nat*r 0%nat 1%nat) in *. assert (g0 : 0 < g) by (unfold g; now apply Rmult_lt_0_compat).
(* the directions of two sides, doubled : their scalar product is -1/2 *)
assert (dir : forall a b a' b' : R, a*a + b*b = g -> a'*a' + b'*b' = g -> (a' - a)*(a' - a) + (b' - b)*(b' - b) = g ->
  ((a*a - b*b)*/g + (a'*a' - b'*b')*/g)*((a*a - b*b)*/g + (a'*a' - b'*b')*/g) + (2*a*b*/g + 2*a'*b'*/g)*(2*a*b*/g + 2*a'*b'*/g) = 1).
{ intros a b a' b' H1 H2 H3. assert (S : 2*(a*a' + b*b') = g) by lra.
  transitivity (((a*a + b*b)*(a*a + b*b) + (a'*a' + b'*b')*(a'*a' + b'*b') + (2*(a*a' + b*b')*(2*(a*a' + b*b')) - 2*(a*a + b*b)*(a'*a' + b'*b')))*(/g*/g)); [ring|]. rewrite S, H1, H2. field. lra. }
unfold Plane.r2 in q1, q2, q3.
assert (d0 := dir (X 1%nat - X 0%nat) (Y 1%nat - Y 0%nat) (X 2%nat - X 0%nat) (Y 2%nat - Y 0%nat) ltac:(lra) ltac:(lra) ltac:(lra)).
assert (d1 := dir (X 0%nat - X 1%nat) (Y 0%nat - Y 1%nat) (X 2%nat - X 1%nat) (Y 2%nat - Y 1%nat) ltac:(lra) ltac:(lra) ltac:(lra)).
assert (d2 := dir (X 0%nat - X 2%nat) (Y 0%nat - Y 2%nat) (X 1%nat - X 2%nat) (Y 1%nat - Y 2%nat) ltac:(lra) ltac:(lra) ltac:(lra)).
assert (G1 : r2 0%nat 1%nat = g) by (unfold Plane.r2; lra). assert (G2 : r2 0%nat 2%nat = g) by (unfold Plane.r2; lra). assert (G3 : r2 1%nat 2%nat = g) by (unfold Plane.r2; lra).
unfold Plane.p2, Plane.trS2, s2, od. simpl. unfold Plane.c2_, Plane.s2_.
rewrite (Plane.w_sym X Y 1 0), (Plane.w_sym X Y 2 0), (Plane.w_sym X Y 2 1), (Plane.r2_sym X Y 1 0), (Plane.r2_sym X Y 2 0), (Plane.r2_sym X Y 2 1), A, B, C, G1, G2, G3.
match goal with |- ?l < 0 => replace l with (3 - 12 + 5*(6/9) + 3*(1/2*(4/9)) + 9/2*(1/9)*(
  (((X 1%nat - X 0%nat)*(X 1%nat - X 0%nat) - (Y 1%nat - Y 0%nat)*(Y 1%nat - Y 0%nat))*/g + ((X 2%nat - X 0%nat)*(X 2%nat - X 0%nat) - (Y 2%nat - Y 0%nat)*(Y 2%nat - Y 0%nat))*/g)*(((X 1%nat - X 0%nat)*(X 1%nat - X 0%nat) - (Y 1%nat - Y 0%nat)*(Y 1%nat - Y 0%nat))*/g + ((X 2%nat - X 0%nat)*(X 2%nat - X 0%nat) - (Y 2%nat - Y 0%nat)*(Y 2%nat - Y 0%nat))*/g)
  + (2*(X 1%nat - X 0%nat)*(Y 1%nat - Y 0%nat)*/g + 2*(X 2%nat - X 0%nat)*(Y 2%nat - Y 0%nat)*/g)*(2*(X 1%nat - X 0%nat)*(Y 1%nat - Y 0%nat)*/g + 2*(X 2%nat - X 0%nat)*(Y 2%nat - Y 0%nat)*/g)
  + ((((X 0%nat - X 1%nat)*(X 0%nat - X 1%nat) - (Y 0%nat - Y 1%nat)*(Y 0%nat - Y 1%nat))*/g + ((X 2%nat - X 1%nat)*(X 2%nat - X 1%nat) - (Y 2%nat - Y 1%nat)*(Y 2%nat - Y 1%nat))*/g)*(((X 0%nat - X 1%nat)*(X 0%nat - X 1%nat) - (Y 0%nat - Y 1%nat)*(Y 0%nat - Y 1%nat))*/g + ((X 2%nat - X 1%nat)*(X 2%nat - X 1%nat) - (Y 2%nat - Y 1%nat)*(Y 2%nat - Y 1%nat))*/g)
  + (2*(X 0%nat - X 1%nat)*(Y 0%nat - Y 1%nat)*/g + 2*(X 2%nat - X 1%nat)*(Y 2%nat - Y 1%nat)*/g)*(2*(X 0%nat - X 1%nat)*(Y 0%nat - Y 1%nat)*/g + 2*(X 2%nat - X 1%nat)*(Y 2%nat - Y 1%nat)*/g))
  + ((((X 0%nat - X 2%nat)*(X 0%nat - X 2%nat) - (Y 0%nat - Y 2%nat)*(Y 0%nat - Y 2%nat))*/g + ((X 1%nat - X 2%nat)*(X 1%nat - X 2%nat) - (Y 1%nat - Y 2%nat)*(Y 1%nat - Y 2%nat))*/g)*(((X 0%nat - X 2%nat)*(X 0%nat - X 2%nat) - (Y 0%nat - Y 2%nat)*(Y 0%nat - Y 2%nat))*/g + ((X 1%nat - X 2%nat)*(X 1%nat - X 2%nat) - (Y 1%nat - Y 2%nat)*(Y 1%nat - Y 2%nat))*/g)
  + (2*(X 0%nat - X 2%nat)*(Y 0%nat - Y 2%nat)*/g + 2*(X 1%nat - X 2%nat)*(Y 1%nat - Y 2%nat)*/g)*(2*(X 0%nat - X 2%nat)*(Y 0%nat - Y 2%nat)*/g + 2*(X 1%nat - X 2%nat)*(Y 1%nat - Y 2%nat)*/g))
  )) by (field; lra) end.
rewrite d0, d1, d2. lra.
Qed.
End Three.

Theorem three X Y : (forall i j, (i < 3)%nat -> (j < 3)%nat -> i <> j -> 0 < Plane.r2 X Y i j) ->
  (forall i, (i < 3)%nat -> sm 3 (fun j => od i j ((X j - X i)*Plane.w X Y i j)) = - X i) ->
  (forall i, (i < 3)%nat -> sm 3 (fun j => od i j ((Y j - Y i)*Plane.w X Y i j)) = - Y i) ->
  Plane.p1 3 X Y < 0 \/ Plane.p2 3 X Y < 0.
Proof.
intros A CX CY. destruct (Req_dec (area X Y) 0) as [E|E]; [left; now apply on_a_line|right; now apply triangle].
Qed.
