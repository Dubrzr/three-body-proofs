(* Sequences of hits which are infinite on both sides : existence, by compactness. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Bool Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Ineq2 Bar Bar2 Rev Open Alg Var Grow Deriv Curve Order Exist Strip. Open Scope R_scope.

(* a nested sequence of nonempty bounded sets of states has an accumulation point *)
Lemma accum1 (P : nat -> state -> Prop) (f : state -> R) M : (forall n, exists z, P n z) -> (forall n m z, (n <= m)%nat -> P m z -> P n z) -> (forall n z, P n z -> Rabs (f z) <= M) ->
  exists r, forall eps, 0 < eps -> forall n, exists z, P n z /\ Rabs (f z - r) < eps.
Proof.
intros Ne Ns Bd. set (E := fun r => exists n, forall z, P n z -> r <= f z). destruct (completeness E) as (r & Ub & Lb).
- exists M. intros r (n & H). destruct (Ne n) as (z & Hz). specialize (H z Hz). specialize (Bd n z Hz). apply Rabs_le_between in Bd. lra.
- exists (-M). exists O. intros z Hz. specialize (Bd O z Hz). apply Rabs_le_between in Bd. lra.
- exists r. intros eps Heps n.
  assert (A : exists m, forall z, P m z -> r - eps < f z). { destruct (classic (exists x, E x /\ r - eps < x)) as [(x & (m & H) & L)|N]; [exists m; intros z Hz; specialize (H z Hz); lra|exfalso].
    assert (r <= r - eps); [|lra]. apply Lb. intros x Hx. destruct (Rle_dec x (r-eps)) as [L|L]; [exact L|exfalso; apply N; exists x; split; [exact Hx|lra]]. }
  destruct A as (m & A). destruct (classic (exists z, P (max m n) z /\ f z < r + eps)) as [(z & Hz & L)|N].
  + exists z. split; [apply (Ns n (max m n)); [lia|exact Hz]|]. specialize (A z (Ns m (max m n) z ltac:(lia) Hz)). apply Rabs_lt_between'. lra.
  + exfalso. assert (r + eps <= r); [|lra]. apply Ub. exists (max m n). intros z Hz. destruct (Rle_dec (r+eps) (f z)) as [L|L]; [exact L|exfalso; apply N; exists z; split; [exact Hz|lra]].
Qed.
Lemma accum (P : nat -> state -> Prop) M : (forall n, exists z, P n z) -> (forall n m z, (n <= m)%nat -> P m z -> P n z) -> (forall n z, P n z -> Rabs (fst z) <= M /\ Rabs (snd z) <= M) ->
  exists y, forall eps, 0 < eps -> forall n, exists z, P n z /\ near z y eps.
Proof.
intros Ne Ns Bd. destruct (accum1 P fst M Ne Ns (fun n z H => proj1 (Bd n z H))) as (r & Hr).
set (Q := fun n z => P n z /\ Rabs (fst z - r) < /(INR n+1)). assert (Ip : forall n, 0 < INR n + 1) by (intros n; assert (H := pos_INR n); lra).
destruct (accum1 Q snd M) as (w & Hw).
- intros n. destruct (Hr (/(INR n+1)) ltac:(apply Rinv_0_lt_compat; apply Ip) n) as (z & H1 & H2). now exists z.
- intros n m z L (H1 & H2). split; [now apply (Ns n m)|]. eapply Rlt_le_trans; [exact H2|]. apply Rinv_le_contravar; [apply Ip|]. apply le_INR in L. lra.
- intros n z (H1 & _). apply (Bd n z H1).
- exists (r, w). intros eps Heps n. destruct (archimed (/eps)) as (Ar & _). assert (ep : 0 < /eps) by (now apply Rinv_0_lt_compat). set (k := Z.to_nat (up (/eps))).
  assert (Ek : INR k = IZR (up (/eps))) by (unfold k; rewrite INR_IZR_INZ, Z2Nat.id; [reflexivity|]; apply le_IZR; lra).
  destruct (Hw eps Heps (max n k)) as (z & (H1 & H2) & H3). exists z. split; [apply (Ns n (max n k)); [lia|exact H1]|]. split; cbn [fst snd]; [|exact H3]. eapply Rlt_le_trans; [exact H2|].
  rewrite <- (Rinv_inv eps). apply Rinv_le_contravar; [exact ep|]. assert (L : INR k <= INR (max n k)) by (apply le_INR; lia). lra.
Qed.

Section Limit.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation D := (D e). Notation Tr := (Tr e). Notation e1 := (e1 e). Notation N0 := (N0 e). Notation M0 := (M0 e). Notation fl := (fl e). Notation lv := (lv e). Notation path := (path e).

(* the outer electron is not far if it is the next one to hit *)
Lemma X_near x x' : D x -> fX e x x' -> fst x < 3.
Proof.
intros Dx (z & U & Az & H1 & _). destruct (Rlt_dec (fst x) 3) as [L|L]; [exact L|exfalso]. destruct (arc_reg e x z U Dx Az) as (k & kp & S & I & P). assert (U0 : 0 < U) by apply Az. assert (Z : forall i, (i < 8)%nat -> z 0 i = st e x i) by apply Az. assert (O : forall u, 0 < u < U -> ok (z u)) by apply Az.
set (t := fun u => z u 7%nat). set (r1 := rr1 z). set (r2 := rr2 z).
assert (C : forall i, (i < 8)%nat -> forall u, 0 <= u <= U -> continuous (fun u => z u i) u) by (intros i Hi; apply (arc_cont e x z U i Az Hi)).
assert (C1 : forall u, 0 <= u <= U -> continuous r1 u). { intros u Hu. eapply der_cont. exact (is_derive_pow _ 2 u _ (da e z (-k) (U+k) S I u ltac:(lra))). }
assert (C2 : forall u, 0 <= u <= U -> continuous r2 u). { intros u Hu. eapply der_cont. exact (is_derive_pow _ 2 u _ (db e z (-k) (U+k) S I u ltac:(lra))). }
assert (Ct : forall u, 0 <= u <= U -> continuous t u) by (intros; apply C; [lia|lra]).
assert (Z2 : 9 <= r2 0) by (unfold r2, rr2; rewrite !Z by lia; cbn [Alt.st]; nra). assert (Z1 : r1 0 = 0) by (unfold r1, rr1; rewrite !Z by lia; cbn [Alt.st]; ring). assert (Zt : t 0 = 0) by (unfold t; rewrite Z by lia; reflexivity).
(* first time at which r2 = 4 *)
destruct (first_fail (fun u => 4 < r2 u) U U0) as [A|(v & Hv & A & B)].
{ destruct (cont_pos (fun u => r2 u - 4) 0 (continuous_minus r2 (fun _ => 4) 0 (C2 0 ltac:(lra)) (continuous_const _ _)) ltac:(lra)) as (d & dp & Hd). exists d. split; [exact dp|]. intros u Hu. specialize (Hd u ltac:(rewrite Rminus_0_r, Rabs_right; lra)). lra. }
{ intros u Hu H. destruct (cont_pos (fun u => r2 u - 4) u (continuous_minus r2 (fun _ => 4) u (C2 u ltac:(lra)) (continuous_const _ _)) ltac:(lra)) as (d & dp & Hd). exists d. split; [exact dp|]. intros w Hw. specialize (Hd w ltac:(apply Rabs_lt_between'; lra)). lra. }
{ specialize (A U ltac:(lra)). unfold r2, rr2 in A. rewrite H1 in A. nra. }
assert (kkd : forall u, 0 <= u <= U -> is_derive t u (kk (z u))) by (intros u Hu; apply (dt e z (-k) (U+k) u S); lra).
assert (Vv : v < U). { destruct (Req_dec v U) as [->|N]; [exfalso|lra]. 
  assert (Q : 0 <= (fun u => r2 u - 4) U); [|unfold r2, rr2 in Q; rewrite H1 in Q; lra]. apply (cont_ge (fun u => r2 u - 4) 0 U U0); [apply (continuous_minus r2 (fun _ => 4)); [apply C2; lra|apply continuous_const]|intros u Hu; specialize (A u Hu); lra]. }
(* facts on (0, v) *)
assert (F : forall u, 0 < u < v -> 0 < kk (z u) /\ r1 u <= 4/3 /\ 0 < r1 u /\ Motion.Fo e (r1 u) (r2 u) <= -9/32 /\ -(3/4) <= pp2 z u).
{ intros u Hu. destruct (O u ltac:(lra)) as (o1 & o2 & o3 & o4). destruct (I u ltac:(lra)) as (I1 & I2 & I3 & I4). assert (Pu := P u ltac:(lra)). assert (Au := A u Hu). unfold r2, rr2 in Au.
  set (a := z u 0%nat) in *. set (b := z u 1%nat) in *. set (r := z u 6%nat) in *. assert (w2 := pow2_ge_0 (z u 3%nat)). assert (w1 := pow2_ge_0 (z u 2%nat)). assert (b2 : 0 < b^2) by (now apply pow_lt). assert (a2 : 0 < a^2) by (now apply pow_lt). assert (r2p : 0 < r^2) by (now apply pow_lt).
  assert (E2 : -(r^2/4) <= z u 5%nat). { apply Rmult_le_reg_r with (b^2); [exact b2|]. replace ((r*b)^2) with (r^2*b^2) in Au by ring. lra. }
  assert (E1 : z u 4%nat <= -(3/4)*r^2) by lra. assert (R1 : r1 u = r^2*a^2) by (unfold r1, rr1; fold a r; ring). assert (Ra : r^2*a^2 <= 4/3) by nra. assert (Rp : 0 < r^2*a^2) by (now apply Rmult_lt_0_compat).
  split; [unfold kk; apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [lra|now apply pow_lt]|apply pow_lt; now apply Rmult_lt_0_compat]|]. rewrite R1. split; [exact Ra|]. split; [exact Rp|]. split.
  - change (Motion.Fo e (r^2*a^2) (r2 u)) with (Fk e (r^2*a^2) (r2 u)). replace (r^2*a^2) with ((r*a)^2) by ring. assert (Q := Fk1 e a b r o1 Pu I1). unfold r2, rr2. fold b r. rewrite Q. assert (N := N4 e He a ltac:(nra)).
    assert (a4 : 0 <= a^4 <= 1) by (replace (a^4) with (a^2*a^2) by ring; nra). assert (X : 0 < (r*a)^4) by (apply pow_lt; now apply Rmult_lt_0_compat). assert (X2 : (r*a)^4 <= 16/9) by (replace ((r*a)^4) with ((r^2*a^2)*(r^2*a^2)) by ring; nra).
    apply Rmult_le_reg_r with ((r*a)^4); [exact X|]. replace (-(1-e*a^4)/(r*a)^4*(r*a)^4) with (-(1-e*a^4)) by (field; split; lra). nra.
  - unfold pp2. fold b r. assert (Rb : 0 < r*b) by (now apply Rmult_lt_0_compat). apply Rmult_le_reg_r with (r*b); [exact Rb|]. replace (z u 3%nat/(r*b)*(r*b)) with (z u 3%nat) by (field; split; lra).
    assert (z u 3%nat^2 <= 2) by nra. assert (2 < r*b) by nra. nra. }
(* the time until v *)
assert (T : 20/3 <= t v).
{ assert (M : (fun u => r2 u + 3/4*t u) 0 <= (fun u => r2 u + 3/4*t u) v).
  { apply (incr (fun u => r2 u + 3/4*t u) (fun u => pp2 z u*kk (z u) + 3/4*kk (z u)) 0 v ltac:(lra)).
    - intros u Hu. destruct (O u ltac:(lra)) as (o1 & o2 & _). apply (is_derive_plus r2 (fun u => 3/4*t u)); [apply (drr2 e z (-k) (U+k) S I P u ltac:(lra) o2)|apply (is_derive_scal t); apply kkd; lra].
    - intros u Hu. apply (continuous_plus r2 (fun u => 3/4*t u)); [apply C2; lra|apply (continuous_scal_r (3/4) t); apply Ct; lra].
    - intros u Hu. destruct (F u Hu) as (f1 & _ & _ & _ & f5). nra. }
  cbv beta in M. rewrite Zt in M. assert (r2 v <= 4) by (destruct (Rle_dec (r2 v) 4) as [L4|L4]; [exact L4|exfalso; apply B; lra]). lra. }
(* the middle *)
destruct (IVT_interv (fun u => t u - t v/2) 0 v) as (m & Hm & Em); [intros u Hu; apply continuity_pt_filterlim; apply (continuous_minus t (fun _ => t v/2)); [apply Ct; lra|apply continuous_const]|lra|cbv beta; lra|cbv beta; lra|]. cbv beta in Em.
assert (m0 : 0 < m < v) by (split; [destruct (Req_dec m 0) as [->|]; lra|destruct (Req_dec m v) as [->|]; lra]).
assert (Dp : forall u, 0 < u < v -> is_derive (pp1 z) u (Motion.Fo e (r1 u) (r2 u)*kk (z u))) by (intros u Hu; destruct (O u ltac:(lra)) as (o1 & _); apply (dpp1 e z (-k) (U+k) S I P u ltac:(lra) o1)).
assert (Dr : forall u, 0 < u < v -> is_derive r1 u (pp1 z u*kk (z u))) by (intros u Hu; destruct (O u ltac:(lra)) as (o1 & _); apply (drr1 z (-k) (U+k)) || apply (drr1 e z (-k) (U+k) S I P u ltac:(lra) o1)).
(* the speed p1 + 9/32 t decreases *)
assert (Sp : forall a b, 0 < a -> a <= b -> b < v -> pp1 z b + 9/32*t b <= pp1 z a + 9/32*t a).
{ intros a b Ha Hab Hb. apply Ropp_le_cancel. apply (incr (fun u => -(pp1 z u + 9/32*t u)) (fun u => -(Motion.Fo e (r1 u) (r2 u)*kk (z u) + 9/32*kk (z u))) a b Hab).
  - intros u Hu. apply (is_derive_opp (fun u => pp1 z u + 9/32*t u)). apply (is_derive_plus (pp1 z) (fun u => 9/32*t u)); [apply Dp; lra|apply (is_derive_scal t); apply kkd; lra].
  - intros u Hu. apply (continuous_opp (fun u => pp1 z u + 9/32*t u)). apply (continuous_plus (pp1 z) (fun u => 9/32*t u)); [eapply der_cont; apply Dp; lra|apply (continuous_scal_r (9/32) t); apply Ct; lra].
  - intros u Hu. destruct (F u ltac:(lra)) as (f1 & _ & _ & f4 & _). nra. }
assert (Rm := F m m0). destruct Rm as (_ & Rm & _).
assert (Dq : forall u, 0 < u < v -> is_derive (fun u => r1 u + 9/64*(t u - t m)^2) u (kk (z u)*(pp1 z u + 9/32*(t u - t m)))).
{ intros u Hu. assert (D1 : is_derive (fun u => t u - t m) u (kk (z u))). { evar_last; [apply (is_derive_minus t (fun _ => t m)); [apply kkd; lra|apply @is_derive_const]|unfold minus, plus, opp, zero; simpl; ring]. }
  evar_last; [apply (is_derive_plus r1 (fun u => 9/64*(t u - t m)^2)); [apply Dr; lra|apply (is_derive_scal (fun u => (t u - t m)^2)); exact (is_derive_pow (fun u => t u - t m) 2 u _ D1)]|]. unfold plus; simpl. field. }
assert (Cq : forall u, 0 <= u <= v -> continuous (fun u => r1 u + 9/64*(t u - t m)^2) u).
{ intros u Hu. apply (continuous_plus r1 (fun u => 9/64*(t u - t m)^2)); [apply C1; lra|]. apply (continuous_scal_r (9/64) (fun u => (t u - t m)^2)).
  assert (D1 : is_derive (fun u => t u - t m) u (kk (z u))). { evar_last; [apply (is_derive_minus t (fun _ => t m)); [apply kkd; lra|apply @is_derive_const]|unfold minus, plus, opp, zero; simpl; ring]. } exact (der_cont _ _ _ (is_derive_pow (fun u => t u - t m) 2 u _ D1)). }
destruct (Rle_dec (pp1 z m) 0) as [Lm|Lm].
- (* after the middle the electron 1 falls *)
  assert (M : -(fun u => r1 u + 9/64*(t u - t m)^2) m <= -(fun u => r1 u + 9/64*(t u - t m)^2) v).
  { apply (incr (fun u => -(r1 u + 9/64*(t u - t m)^2)) (fun u => -(kk (z u)*(pp1 z u + 9/32*(t u - t m)))) m v ltac:(lra)).
    - intros u Hu. apply (is_derive_opp (fun u => r1 u + 9/64*(t u - t m)^2)). apply Dq. lra.
    - intros u Hu. apply (continuous_opp (fun u => r1 u + 9/64*(t u - t m)^2)). apply Cq. lra.
    - intros u Hu. assert (Q := Sp m u ltac:(lra) ltac:(lra) ltac:(lra)). destruct (F u ltac:(lra)) as (f1 & _). nra. }
  cbv beta in M. assert (0 <= r1 v) by (unfold r1, rr1; apply pow2_ge_0). assert ((t v - t m)^2 >= 100/9) by nra. replace (t m - t m) with 0 in M by ring. lra.
- assert (M : (fun u => r1 u + 9/64*(t u - t m)^2) 0 <= (fun u => r1 u + 9/64*(t u - t m)^2) m).
  { apply (incr (fun u => r1 u + 9/64*(t u - t m)^2) (fun u => kk (z u)*(pp1 z u + 9/32*(t u - t m))) 0 m ltac:(lra)).
    - intros u Hu. apply Dq. lra. - intros u Hu. apply Cq. lra.
    - intros u Hu. assert (Q := Sp u m ltac:(lra) ltac:(lra) ltac:(lra)). destruct (F u ltac:(lra)) as (f1 & _). nra. }
  cbv beta in M. rewrite Zt, Z1 in M. assert ((0 - t m)^2 >= 100/9) by nra. replace (t m - t m) with 0 in M by ring. lra.
Qed.

(* ---------- states with a hit of each electron in the future and in the past ---------- *)
Definition conf (x : state) := D x /\ e2 x <= -(33/100)*e /\ e1 x <= -(701/1000)*e + 7/10*e*fst x^2.
Lemma path_notN0 l : forall x y, D x -> path l x y -> In false l -> ~ N0 x.
Proof.
induction l as [|s l IH]; intros x y Dx H In0 Nx; [contradiction|]. destruct H as (x' & H1 & H2). destruct (N0_C e He x Dx Nx) as [K|(x2 & K & N2)]; [exact (fl_lv e s true x x' Dx H1 K)|].
destruct s; [|exact (fl_neg e He true x x2 x' Dx K H1)]. rewrite <- (fl_fl e true x _ _ H1 K) in N2. destruct In0 as [Q|Q]; [discriminate|]. exact (IH x' y (fl_D e true x x' Dx H1) H2 Q N2).
Qed.
Lemma fl_notM0 s x x' : D x -> fl s x x' -> ~ M0 x. Proof. intros Dx H Mx. exact (fl_lv e s false x x' Dx H (M0_lv e He x Dx Mx)). Qed.
Lemma in_cons (l : list bool) : In false l -> exists s l', l = s :: l'. Proof. destruct l as [|s l']; [contradiction|]. intros _. now exists s, l'. Qed.
Lemma conf_mid l1 l2 w x y : D w -> path l1 w x -> path l2 x y -> In false l1 -> In false l2 -> conf x /\ ~ N0 x.
Proof.
intros Dw P1 P2 I1 I2. assert (Dx := path_D e l1 w x Dw P1). assert (P1' := path_rev e He l1 w x Dw P1). assert (Dx' := Rv_D e x Dx). assert (I1' : In false (List.rev l1)) by (now apply -> in_rev).
assert (A1 := path_notN0 l2 x y Dx P2 I2). assert (A2 := path_notN0 _ _ _ Dx' P1' I1'). destruct (in_cons l2 I2) as (s & l2' & E2). destruct (in_cons _ I1') as (s' & l1' & E1). rewrite E2 in P2. rewrite E1 in P1'. destruct P2 as (x2 & P2 & _). destruct P1' as (x1 & P1' & _).
assert (B1 := fl_notM0 s x x2 Dx P2). assert (B2 := fl_notM0 s' _ x1 Dx' P1'). unfold Bar.N0, Bar2.M0 in *. rewrite ?Rv_e2, ?Rv_e1 in *. cbn [Rv fst snd] in *. split; [split; [exact Dx|]|exact A1].
destruct (Rtotal_order (snd x) 0) as [W|[W|W]].
- split; [destruct (Rle_dec (e2 x) (-(33/100)*e)) as [L|L]; [exact L|exfalso; apply A2; split; lra]|destruct (Rle_dec (e1 x) (-(701/1000)*e + 7/10*e*fst x^2)) as [L|L]; [exact L|exfalso; apply B1; split; lra]].
- split; [unfold e2; rewrite W; lra|destruct (Rle_dec (e1 x) (-(701/1000)*e + 7/10*e*fst x^2)) as [L|L]; [exact L|exfalso; apply B1; split; lra]].
- split; [destruct (Rle_dec (e2 x) (-(33/100)*e)) as [L|L]; [exact L|exfalso; apply A1; split; lra]|destruct (Rle_dec (e1 x) (-(701/1000)*e + 7/10*e*fst x^2)) as [L|L]; [exact L|exfalso; apply B2; split; lra]].
Qed.
Lemma conf_far x : conf x -> e/50 <= fst x^2. Proof. intros (_ & A & B). unfold Alt.e1 in B. nra. Qed.
Lemma conf_lim y : (forall eps, 0 < eps -> exists x, conf x /\ near x y eps) -> conf y.
Proof.
intros H. assert (q := sqrt_lt_R0 (e/50) ltac:(lra)). assert (qq : sqrt (e/50)*sqrt (e/50) = e/50) by (apply sqrt_sqrt; lra). set (q0 := sqrt (e/50)) in *.
assert (F : q0/2 <= fst y). { destruct (H (q0/2) ltac:(lra)) as (x & Cx & (N1 & _)). assert (A := conf_far x Cx). assert (0 < fst x) by apply Cx. assert (q0 <= fst x) by nra. apply Rabs_lt_between in N1. lra. }
assert (K : forall de, 0 < de -> e2 y <= -(33/100)*e + de /\ e1 y <= -(701/1000)*e + 7/10*e*fst y^2 + de).
{ intros de Hde. destruct (st_near e He y (de/4) ltac:(lra)) as (d & dp & Hd). destruct (H (Rmin d 1) ltac:(apply Rmin_pos; lra)) as (x & Cx & Nx). specialize (Hd x (near_le _ _ _ _ (Rmin_l d 1) Nx)). assert (Nx' := near_le _ _ _ _ (Rmin_r d 1) Nx).
  assert (H4 := Hd 4%nat ltac:(lia)). assert (H5 := Hd 5%nat ltac:(lia)). cbn [Alt.st] in H4, H5. apply Rabs_le_between in H4. apply Rabs_le_between in H5. destruct Cx as (_ & C2 & C1).
  assert (E : fst x^2 <= fst y^2 + de/2). { assert (Ex : fst x^2 = - e - e1 x - e2 x) by (unfold Alt.e1; ring). assert (Ey : fst y^2 = - e - e1 y - e2 y) by (unfold Alt.e1; ring). lra. }
  split; [lra|]. assert (7/10*e*fst x^2 <= 7/10*e*(fst y^2+de/2)) by (apply Rmult_le_compat_l; lra). nra. }
assert (E2 : e2 y <= -(33/100)*e). { destruct (Rle_dec (e2 y) (-(33/100)*e)) as [L|L]; [exact L|exfalso]. destruct (K ((e2 y + 33/100*e)/2) ltac:(lra)) as (A & _). lra. }
assert (E1 : e1 y <= -(701/1000)*e + 7/10*e*fst y^2). { destruct (Rle_dec (e1 y) (-(701/1000)*e + 7/10*e*fst y^2)) as [L|L]; [exact L|exfalso]. destruct (K ((e1 y + 701/1000*e - 7/10*e*fst y^2)/2) ltac:(lra)) as (_ & A). lra. }
split; [|auto]. split; [lra|]. split; [|lra]. unfold Alt.e1 in *. assert (0 <= snd y^2) by apply pow2_ge_0. unfold e2 in *. destruct (Rle_dec (fst y^2) 1) as [L|L]; [nra|lra].
Qed.
(* the limit of states with the same hits has these hits *)
Lemma limit_fl s y : D y -> (forall eps, 0 < eps -> exists x x', near x y eps /\ fl s x x' /\ ~ N0 x' /\ e/50 <= fst x'^2) -> exists y', fl s y y'.
Proof.
intros Dy H. assert (Neg : C e (negb s) y -> False).
{ intros K. destruct (C_open e He (negb s) y Dy K) as (d & dp & Hd). destruct (H d dp) as (x & x' & N & F & _). destruct (Hd x N) as (Dx & Q). exact (C_neg e He s x Dx (or_introl (ex_intro _ x' F)) Q). }
destruct (five' e He s y Dy) as [K|[K|[K|[K|K]]]]; [exact K|exfalso|exfalso; apply Neg; now left|exfalso; apply Neg; now right|exfalso].
- destruct (open_lv e He s y Dy K) as (d & dp & Hd). destruct (H d dp) as (x & x' & N & F & N1 & _). destruct (Hd x N) as (Dx & [Q|(x2 & Q & N2)]); [exact (fl_lv e s s x x' Dx F Q)|]. rewrite <- (fl_fl e s x _ _ F Q) in N2. contradiction.
- destruct (open_Tr e He y Dy K (e/10) ltac:(lra)) as (d & dp & Hd). destruct (H d dp) as (x & x' & N & F & _ & Big). destruct (Hd x N) as (Dx & [Q|(x2 & Q & W & Sm)]); [exact (fl_Tr e s x x' Dx F Q)|].
  assert (E : x2 = x'). { destruct s, Q as [Q|Q]; [exact (fl_fl e true x _ _ Q F)|exfalso; exact (fl_neg e He true x x' x2 Dx F Q)|exfalso; exact (fl_neg e He true x x2 x' Dx Q F)|exact (fl_fl e false x _ _ Q F)]. }
  rewrite E in Sm. assert (0 < fst x') by apply (fl_D e s x x' Dx F). nra.
Qed.
(* l : hits to follow ; l2 : a further list which contains a hit of the other electron *)
Lemma limit_path l l2 : In false l2 -> forall y, D y -> (forall eps, 0 < eps -> exists x l0 w v, near x y eps /\ D w /\ In false l0 /\ path l0 w x /\ path (l ++ l2) x v) -> exists y', path l y y'.
Proof.
intros I2. induction l as [|s l IH]; intros y Dy H; [now exists y|].
assert (Mid : forall x l0 w v, D w -> In false l0 -> path l0 w x -> path ((s :: l) ++ l2) x v -> exists x', fl s x x' /\ ~ N0 x' /\ e/50 <= fst x'^2 /\ path (l0 ++ s :: nil) w x' /\ path (l ++ l2) x' v).
{ intros x l0 w v Dw I0 P1 P2. cbn [app Exist.path] in P2. destruct P2 as (x' & F & P2). exists x'. assert (P3 : path (l0 ++ s :: nil) w x') by (apply (path_app e He); exists x; split; [exact P1|]; now exists x').
  destruct (conf_mid _ _ w x' v Dw P3 P2 ltac:(apply in_or_app; now left) ltac:(apply in_or_app; now right)) as (Cx & Nx). split; [exact F|]. split; [exact Nx|]. split; [now apply conf_far|]. auto. }
destruct (limit_fl s y Dy) as (y1 & Fy).
{ intros eps Heps. destruct (H eps Heps) as (x & l0 & w & v & N & Dw & I0 & P1 & P2). destruct (Mid x l0 w v Dw I0 P1 P2) as (x' & F & Nx & Bx & _). now exists x, x'. }
destruct (IH y1 (fl_D e s y y1 Dy Fy)) as (y2 & P); [|exists y2, y1; auto].
intros eps Heps. destruct (open_fl e He s y y1 Dy Fy eps Heps) as (d & dp & Hd). destruct (H d dp) as (x & l0 & w & v & N & Dw & I0 & P1 & P2). destruct (Mid x l0 w v Dw I0 P1 P2) as (x' & F & _ & _ & P3 & P4).
destruct (Hd x N) as (_ & x2 & F2 & N2). rewrite (fl_fl e s x _ _ F2 F) in N2. exists x', (l0 ++ s :: nil), w, v. split; [exact N2|]. split; [exact Dw|]. split; [apply in_or_app; now left|auto].
Qed.

(* ---------- sequences infinite on both sides ---------- *)
Definition pre (f : nat -> bool) n := map f (seq 0 n).
Lemma pre_S f n : pre f (S n) = pre f n ++ f n :: nil. Proof. unfold pre. rewrite seq_S, map_app. reflexivity. Qed.
Lemma pre_in f n k : (k < n)%nat -> f k = false -> In false (pre f n). Proof. intros H E. unfold pre. rewrite <- E. apply in_map. apply in_seq. lia. Qed.
Lemma pre_split f n m : (n <= m)%nat -> pre f m = pre f n ++ map f (seq n (m-n)). Proof. intros H. unfold pre. rewrite <- map_app. f_equal. rewrite <- seq_app. f_equal. lia. Qed.
Definition often (f : nat -> bool) := forall n, exists k, (n <= k)%nat /\ f k = false.
Definition two (fut pas : nat -> bool) n z := exists w v, D w /\ path (List.rev (pre pas n)) w z /\ path (pre fut n) z v.
Definition bi (fut pas : nat -> bool) z := D z /\ forall n, (exists v, path (pre fut n) z v) /\ (exists v, path (pre pas n) (Rv z) v).
Lemma two_le fut pas n m z : (n <= m)%nat -> two fut pas m z -> two fut pas n z.
Proof.
intros H (w & v & Dw & P1 & P2). rewrite (pre_split fut n m H) in P2. rewrite (pre_split pas n m H), rev_app_distr in P1. apply (path_app e He) in P1. apply (path_app e He) in P2. destruct P1 as (w' & Q1 & P1). destruct P2 as (v' & P2 & _).
exists w', v'. split; [exact (path_D e _ w w' Dw Q1)|auto].
Qed.
Lemma two_rev fut pas n z : two fut pas n z -> two pas fut n (Rv z).
Proof.
intros (w & v & Dw & P1 & P2). assert (Dz := path_D e _ w z Dw P1). exists (Rv v), (Rv w). split; [apply Rv_D; exact (path_D e _ z v Dz P2)|]. split; [exact (path_rev e He _ z v Dz P2)|].
assert (Q := path_rev e He _ w z Dw P1). now rewrite rev_involutive in Q.
Qed.
Lemma two_ex fut pas n : exists z, two fut pas n z.
Proof. destruct (every_path e He (List.rev (pre pas n) ++ pre fut n)) as (w & v & Dw & P). apply (path_app e He) in P. destruct P as (z & P1 & P2). exists z, w, v. auto. Qed.
Lemma half fut pas z : often fut -> often pas -> D z -> (forall eps, 0 < eps -> forall n, exists x, two fut pas n x /\ near x z eps) -> forall n, exists v, path (pre fut n) z v.
Proof.
intros Of Op Dz H n. destruct (Of n) as (k & Hk & Ek). destruct (Op O) as (j & _ & Ej). assert (I2 : In false (map fut (seq n (S k-n)))) by (rewrite <- Ek; apply in_map; apply in_seq; lia).
apply (limit_path (pre fut n) _ I2 z Dz). intros eps Heps. destruct (H eps Heps (max (S k) (S j))) as (x & T & N). destruct (two_le fut pas (S k) (max (S k) (S j)) x ltac:(lia) T) as (_ & v & _ & _ & P2). destruct (two_le fut pas (S j) (max (S k) (S j)) x ltac:(lia) T) as (w & _ & Dw & P1 & _).
exists x, (List.rev (pre pas (S j))), w, v. split; [exact N|]. split; [exact Dw|]. split; [apply -> in_rev; apply (pre_in pas (S j) j); [lia|exact Ej]|]. split; [exact P1|]. rewrite <- (pre_split fut n (S k) ltac:(lia)). exact P2.
Qed.
Theorem bi_exists fut pas : often fut -> often pas -> fut O = false -> exists z, bi fut pas z.
Proof.
intros Of Op F0. destruct (Op O) as (j & _ & Ej). set (N := S j). assert (N1 : (1 <= N)%nat) by (unfold N; lia).
assert (Cf : forall x, two fut pas N x -> conf x). { intros x (w & v & Dw & P1 & P2). apply (conf_mid _ _ w x v Dw P1 P2); [apply -> in_rev; apply (pre_in pas N j); [unfold N; lia|exact Ej]|apply (pre_in fut N O); [lia|exact F0]]. }
destruct (accum (fun n z => two fut pas (N+n) z) 3) as (z & Hz).
- intros n. apply two_ex.
- intros n m x L T. apply (two_le fut pas (N+n) (N+m)); [lia|exact T].
- intros n x T. apply (two_le fut pas N) in T; [|lia]. destruct (Cf x T) as (Dx & _). destruct T as (w & v & Dw & P1 & P2).
  replace (pre fut N) with (fut O :: map fut (seq 1 (N-1))) in P2 by (unfold pre; destruct N; [lia|]; cbn; now rewrite Nat.sub_0_r). destruct P2 as (x' & F & _). rewrite F0 in F. assert (A := X_near x x' Dx F). destruct Dx as (D1 & D2 & D3). unfold e2 in D3.
  split; [apply Rabs_le; lra|apply Rabs_le; split; nra].
- assert (Cz : conf z) by (apply conf_lim; intros eps Heps; destruct (Hz eps Heps O) as (x & T & Nx); exists x; split; [apply Cf; now rewrite Nat.add_0_r in T|exact Nx]).
  assert (Dz : D z) by apply Cz. assert (Hz' : forall eps, 0 < eps -> forall n, exists x, two fut pas n x /\ near x z eps) by (intros eps Heps n; destruct (Hz eps Heps n) as (x & T & Nx); exists x; split; [apply (two_le fut pas n (N+n)); [lia|exact T]|exact Nx]).
  exists z. split; [exact Dz|]. intros n. split; [exact (half fut pas z Of Op Dz Hz' n)|]. apply (half pas fut (Rv z) Op Of (Rv_D e z Dz)). intros eps Heps m. destruct (Hz' eps Heps m) as (x & T & (N2 & N3)). exists (Rv x). split; [now apply two_rev|].
  split; cbn [Rv fst snd]; [exact N2|]. replace (- snd x - - snd z) with (-(snd x - snd z)) by ring. now rewrite Rabs_Ropp.
Qed.
End Limit.
