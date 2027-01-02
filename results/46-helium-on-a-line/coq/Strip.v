(* Segments in the coordinates (h, v) ; the states of bound motions are in a strip ; an electron far away does not come back before a hit of the other one. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Bool. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Ineq2 Bar Bar2 Rev Open Alg Var Grow Deriv Curve Order Exist. Open Scope R_scope.

Section Strip.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation D := (D e). Notation e1 := (e1 e). Notation N0 := (N0 e). Notation M0 := (M0 e). Notation fl := (fl e). Notation inc := (inc e). Notation hh := (hh e). Notation dh := (dh e).

Definition ray (h v : R) := sqrt ((1-3/10*e)/(v^2/2-h)).
Definition hv (h v : R) : state := (ray h v, v*ray h v).
Lemma ray_pos h v : 0 < v^2/2-h -> 0 < ray h v /\ ray h v^2 = (1-3/10*e)/(v^2/2-h).
Proof. intros P. assert (Q : 0 < (1-3/10*e)/(v^2/2-h)) by (apply Rdiv_lt_0_compat; lra). split; [now apply sqrt_lt_R0|]. unfold ray. set (q := (1-3/10*e)/(v^2/2-h)) in *. transitivity (sqrt q*sqrt q); [ring|apply sqrt_sqrt; lra]. Qed.
Lemma hv_hh h v : 0 < v^2/2-h -> hh (hv h v) = h /\ vv (hv h v) = v.
Proof. intros P. destruct (ray_pos h v P) as (R1 & R2). unfold Deriv.hh, vv, hv. cbn [fst snd]. split; [|field; lra]. replace ((v*ray h v)^2) with (v^2*ray h v^2) by ring. rewrite R2. field. lra. Qed.
Lemma hv_of x : 0 < fst x -> hv (hh x) (vv x) = x.
Proof.
intros F. assert (Q := rr_hv e x F). assert (r2 : 0 < fst x^2) by (now apply pow_lt). assert (P : 0 < vv x^2/2 - hh x). { destruct (Rlt_dec 0 (vv x^2/2 - hh x)) as [L|L]; [exact L|exfalso]. nra. }
assert (E : ray (hh x) (vv x) = fst x). { unfold ray. replace ((1-3/10*e)/(vv x^2/2-hh x)) with (fst x^2) by (rewrite <- Q; field; lra). rewrite <- (Rsqr_pow2 (fst x)). apply sqrt_Rsqr. lra. }
destruct x as [r w]. unfold hv. rewrite E. cbn [fst snd] in *. f_equal. unfold vv. cbn [fst snd]. field. lra.
Qed.
Lemma hv_D h v : -(1+7/10*e) < h < 0 -> D (hv h v).
Proof.
intros Hh. assert (V2 : 0 <= v^2) by apply pow2_ge_0. assert (P : 0 < v^2/2-h) by lra. destruct (ray_pos h v P) as (R1 & R2). destruct (hv_hh h v P) as (H1 & H2).
assert (E2 := e2_hh e (hv h v) R1). rewrite H1 in E2. cbn [hv fst] in E2. set (r2 := ray h v^2) in *. assert (r2p : 0 < r2) by (unfold r2; now apply pow_lt).
split; [exact R1|]. split; [|rewrite E2; nra]. unfold Alt.e1. rewrite E2. cbn [hv fst]. fold r2. destruct (Rle_dec (-1) h) as [L|L]; [nra|].
assert (r2 < 1). { rewrite R2. apply Rmult_lt_reg_r with (v^2/2-h); [exact P|]. replace ((1-3/10*e)/(v^2/2-h)*(v^2/2-h)) with (1-3/10*e) by (field; lra). lra. } nra.
Qed.
(* a curve given by h(t) and v(t) *)
Lemma hv_inc (H V : R -> R) t H' V' : is_derive H t H' -> is_derive V t V' -> -(1+7/10*e) < H t < 0 -> 0 <= H' -> 0 <= V' -> 0 < H' \/ 0 < V' -> exists a b, incat e true (fun t => hv (H t) (V t)) t a b /\ dh (hv (H t) (V t)) a b = H' /\ dv (hv (H t) (V t)) a b = V'.
Proof.
intros DH DV Hh H0 V0 N. assert (V2 : 0 <= V t^2) by apply pow2_ge_0. assert (P : 0 < V t^2/2-H t) by lra. destruct (ray_pos (H t) (V t) P) as (R1 & R2).
assert (D1 : is_derive (fun t => V t^2/2 - H t) t (V t*V' - H')).
{ evar_last; [apply (is_derive_minus (fun t => V t^2/2) H); [apply (is_derive_ext (fun t => /2*V t^2)); [intros; unfold Rdiv; apply Rmult_comm|apply (is_derive_scal (fun t => V t^2)); exact (is_derive_pow V 2 t V' DV)]|exact DH]|]. unfold minus, plus, opp; simpl. field. }
assert (Q : 0 < (1-3/10*e)/(V t^2/2-H t)) by (apply Rdiv_lt_0_compat; lra).
assert (D2 := is_derive_div (fun _ => 1-3/10*e) (fun t => V t^2/2 - H t) t 0 _ (@is_derive_const R_AbsRing R_NormedModule (1-3/10*e) t) D1 (Rgt_not_eq _ _ P)).
assert (Da := is_derive_sqrt _ t _ D2 Q). fold (ray (H t) (V t)) in Da. set (r := ray (H t) (V t)) in *. set (K := 1-3/10*e) in *. assert (Kp : 0 < K) by (unfold K; lra). set (P0 := V t^2/2 - H t) in *.
assert (Da' : is_derive (fun t => ray (H t) (V t)) t (-(r^3/(2*K))*(V t*V'-H'))).
{ evar_last; [exact Da|]. unfold minus, plus, opp, scal; simpl; unfold mult; simpl. fold K. fold P0. change (V t*(V t*1)/2 - H t) with P0. fold K.
  change (sqrt (K/P0)) with r. apply Rmult_eq_reg_l with (2*r); [|lra]. transitivity (-(K/P0^2)*(V t*V'-H')); [field; lra|]. transitivity (-(r^2*(K/P0))/K*(V t*V'-H')); [rewrite R2; field; lra|]. rewrite <- R2. field. lra. }
clear Da. rename Da' into Da. set (a := -(r^3/(2*K))*(V t*V'-H')) in *. exists a, (V'*r + V t*a).
assert (Db : is_derive (fun t => V t*ray (H t) (V t)) t (V'*r + V t*a)) by (exact (is_derive_mult V (fun t => ray (H t) (V t)) t _ _ DV Da Rmult_comm)).
assert (E1 : dh (hv (H t) (V t)) a (V'*r + V t*a) = H') by (unfold Deriv.dh, hv; cbn [fst snd]; fold r K; unfold a; field; lra).
assert (E2 : dv (hv (H t) (V t)) a (V'*r + V t*a) = V') by (unfold dv, hv; cbn [fst snd]; fold r; field; lra).
split; [|auto]. unfold incat. cbn [sg]. rewrite E1, E2. split; [exact Da|]. split; [exact Db|]. split; [lra|]. split; [lra|]. destruct N; [left|right]; lra.
Qed.
Lemma seg_inc h0 v0 h1 v1 : -(1+7/10*e) < h0 < 0 -> -(1+7/10*e) < h1 < 0 -> h0 <= h1 -> v0 <= v1 -> h0 < h1 \/ v0 < v1 -> inc true (fun t => hv (h0+t*(h1-h0)) (v0+t*(v1-v0))) 0 1 /\
  forall t, 0 <= t <= 1 -> exists a b, incat e true (fun t => hv (h0+t*(h1-h0)) (v0+t*(v1-v0))) t a b /\ dh (hv (h0+t*(h1-h0)) (v0+t*(v1-v0))) a b = h1-h0 /\ dv (hv (h0+t*(h1-h0)) (v0+t*(v1-v0))) a b = v1-v0.
Proof.
intros H0 H1 Hh Hv N. assert (Hs : forall t, 0 <= t <= 1 -> -(1+7/10*e) < h0+t*(h1-h0) < 0) by (intros t Ht; split; nra).
assert (K : forall t, 0 <= t <= 1 -> exists a b, incat e true (fun t => hv (h0+t*(h1-h0)) (v0+t*(v1-v0))) t a b /\ dh (hv (h0+t*(h1-h0)) (v0+t*(v1-v0))) a b = h1-h0 /\ dv (hv (h0+t*(h1-h0)) (v0+t*(v1-v0))) a b = v1-v0).
{ intros t Ht. apply (hv_inc (fun t => h0+t*(h1-h0)) (fun t => v0+t*(v1-v0))); [auto_derive; [exact Logic.I|ring]|auto_derive; [exact Logic.I|ring]|now apply Hs|lra|lra|lra]. }
split; [|exact K]. intros t Ht. split; [now apply hv_D, Hs|]. destruct (K t Ht) as (a & b & H & _). now exists a, b.
Qed.
(* a first curve, from a state where the electron at the nucleus leaves to a state where the other one leaves *)
Lemma first_curve : exists g, inc true g 0 1 /\ good e true g 0 1.
Proof.
set (W := 100/e). assert (W0 : 200 <= W) by (unfold W; apply (proj1 (Rle_div_r 200 100 e ltac:(lra))); lra). assert (W2 : W^2*e^2 = 10000) by (unfold W; field; lra). assert (Wp : 0 <= W^2) by apply pow2_ge_0.
assert (L1 : 20000 <= W^2*e) by nra.
destruct (seg_inc (-1/2) (-W) (-1/2) W ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)) as (I & _). exists (fun t => hv (-1/2+t*(-1/2- -1/2)) (-W+t*(W- -W))). split; [exact I|].
assert (Rb : forall v, v^2 = W^2 -> 0 < ray (-1/2) v^2 <= 1/1000*e /\ 0 < ray (-1/2) v /\ e2 (hv (-1/2) v) = -ray (-1/2) v^2/2 - 3/10*e).
{ intros v Ev. assert (P : 0 < v^2/2 - -1/2) by (rewrite Ev; lra). destruct (ray_pos (-1/2) v P) as (R1 & R2). split; [|split; [exact R1|]].
  - split; [now apply pow_lt|]. rewrite R2, Ev. apply Rmult_le_reg_r with (W^2/2 - -1/2); [lra|]. replace ((1-3/10*e)/(W^2/2 - -1/2)*(W^2/2 - -1/2)) with (1-3/10*e) by (field; lra). nra.
  - rewrite (e2_hh e (hv (-1/2) v) R1). destruct (hv_hh (-1/2) v P) as (-> & _). unfold hv. cbn [fst]. field. }
unfold good. replace (-1/2+0*(-1/2- -1/2)) with (-1/2) by lra. replace (-1/2+1*(-1/2- -1/2)) with (-1/2) by lra. replace (-W+0*(W- -W)) with (-W) by ring. replace (-W+1*(W- -W)) with W by ring.
destruct (Rb (-W) ltac:(ring)) as (A1 & A2 & A3). destruct (Rb W eq_refl) as (B1 & B2 & B3). split.
- split; [cbn [hv snd]; nra|]. unfold Alt.e1. rewrite A3. cbn [hv fst]. assert (e*ray (-1/2) (-W)^2 <= 1/2*ray (-1/2) (-W)^2) by (apply Rmult_le_compat_r; lra). lra.
- split; [cbn [hv snd]; apply Rmult_lt_0_compat; lra|]. rewrite B3. lra.
Qed.
Theorem every_path l : exists x y, D x /\ path e l x y.
Proof. destruct first_curve as (g & I & G). destruct (every_list e He l true g 0 1 ltac:(lra) I G) as (t & y & Ht & P). exists (g t), y. split; [apply (I t Ht)|exact P]. Qed.

End Strip.
