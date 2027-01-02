(* The state at the next hit, as a function of the state : derivative along a curve, signs, growth. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Ineq2 Bar Bar2 Rev Open Alg Var Grow. Open Scope R_scope.

Section Deriv.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Notation D := (D e). Notation arc := (arc e). Notation st := (st e). Notation fS := (fS e). Notation fX := (fX e). Notation e1 := (e1 e).

(* derivative of the start *)
Definition dst (x : state) (a b : R) (i : nat) : R := match i with 3%nat => b | 4%nat => -(2*fst x*a) - snd x*b | 5%nat => snd x*b | 6%nat => a | _ => 0 end.
Lemma dst_ok (g : R -> state) t a b : is_derive (fun t => fst (g t)) t a -> is_derive (fun t => snd (g t)) t b -> forall i, (i < 8)%nat -> is_derive (fun t => st (g t) i) t (dst (g t) a b i).
Proof.
intros Da Db. assert (D2 : is_derive (fun t => e2 (g t)) t (snd (g t)*b)).
{ unfold e2. evar_last; [apply (is_derive_minus (fun t => snd (g t)^2/2) (fun _ => 1)); [apply (is_derive_ext (fun t => /2*snd (g t)^2)); [intros; unfold Rdiv; apply Rmult_comm|apply (is_derive_scal (fun t => snd (g t)^2)); exact (is_derive_pow (fun t => snd (g t)) 2 t b Db)]|apply @is_derive_const]|]. unfold minus, plus, opp, zero; simpl. field. }
assert (D1 : is_derive (fun t => e1 (g t)) t (-(2*fst (g t)*a) - snd (g t)*b)).
{ unfold Alt.e1. evar_last; [apply (is_derive_minus (fun t => - e - fst (g t)^2) (fun t => e2 (g t))); [apply (is_derive_minus (fun _ => - e) (fun t => fst (g t)^2)); [apply @is_derive_const|exact (is_derive_pow (fun t => fst (g t)) 2 t a Da)]|exact D2]|]. unfold minus, plus, opp, zero; simpl. ring. }
apply all8; cbn [Alt.st dst]; try apply @is_derive_const; assumption.
Qed.

Lemma JJ_ext z q z' q' : (forall i, (i < 8)%nat -> z i = z' i) -> (forall i, (i < 8)%nat -> q i = q' i) -> JJ4 z q -> JJ4 z' q'.
Proof. intros Ez Eq J. unfold JJ4 in *. rewrite <- !Ez by lia. rewrite <- !Eq by lia. exact J. Qed.
(* the variation of a flight *)
Lemma flight_var x z U a b : D x -> arc x z U -> exists zb q k T, 0 < k /\ U < T /\ Sol zb (-k) (T+k) /\ (forall u, 0 <= u <= U -> forall i, (i < 8)%nat -> zb u i = z u i) /\
  (forall u, -k < u < T+k -> inv (zb u)) /\ (forall u, -k < u < T+k -> 0 < zb u 6%nat) /\ var e zb q (-k) (T+k) /\ (forall u, -k < u < T+k -> JJ4 (zb u) (q u)) /\ (forall i, (i < 8)%nat -> zb 0 i = st x i) /\ (forall i, (i < 8)%nat -> q 0 i = dst x a b i) /\
  forall eps, 0 < eps -> exists de, 0 < de /\ forall eta q0, Rabs eta <= de -> prn 8 q0 (dst x a b) de -> exists z', Sol z' (-k) (T+k) /\ (forall i, (i < 8)%nat -> z' 0 i = st x i + eta*q0 i) /\
    exists q', (forall t i, 0 <= t <= T -> (i < 8)%nat -> z' t i = zb t i + eta*q' t i) /\ forall t, 0 <= t <= T -> prn 8 (q' t) (q t) eps.
Proof.
intros Dx (U0 & (k0 & k0p & S) & Z & O). destruct (quotient 8 (V e) (OV e) z (U+k0/2) (k0/2) (dst x a b) ltac:(lra) ltac:(lra) ltac:(eapply sol_inc; [| |exact S]; lra)) as (Y & k & Hk & SY & Y0 & QQ).
set (T := U+k0/2) in *. assert (SB : Sol Y (-k) (T+k)) by (exact (big_fst 8 (V e) Y _ _ SY)).
assert (Yz : forall t, 0 <= t <= T -> forall i, (i < 8)%nat -> Y t i = z t i).
{ apply (unique 8 (V e) (OV e) Y z T k); try (unfold T in *; lra); [exact SB|eapply sol_inc; [| |exact S]; unfold T; lra|]. intros i Hi. rewrite Y0 by lia. now apply jn1. }
assert (YS : forall i, (i < 8)%nat -> Y 0 i = st x i) by (intros i Hi; rewrite (Yz 0 ltac:(unfold T; lra) i Hi); now apply Z).
assert (Y16 : forall t, -k < t < T+k -> Y t 16%nat = 0). { intros t Ht. change 16%nat with (8+8)%nat. rewrite (big_eta 8 (V e) Y _ _ SY t 0 Ht ltac:(unfold T in *; lra)). rewrite Y0 by lia. exact (jn3 8 (z 0) (dst x a b) 0). }
assert (IY : forall u, -k < u < T+k -> inv (Y u)). { intros u Hu. apply (inv_keep e Y (-k) (T+k) 0 u SB ltac:(unfold T in *; lra) Hu). apply (inv_ext e (st x)); [intros; symmetry; now apply YS|apply st_inv]. }
assert (VY : var e Y (fun u i => Y u (i+8)%nat) (-k) (T+k)) by (apply (var_of e Y Y); [exact SY|exact Y16|reflexivity]).
assert (Q0 : forall i, (i < 8)%nat -> Y 0 (i+8)%nat = dst x a b i) by (intros i Hi; rewrite Y0 by lia; exact (jn2 8 (z 0) (dst x a b) 0 i Hi)).
exists Y, (fun u i => Y u (i+8)%nat), k, T. split; [lra|]. split; [unfold T; lra|]. split; [exact SB|]. split; [intros u Hu i Hi; apply Yz; [unfold T; lra|exact Hi]|]. split; [exact IY|].
split; [intros u Hu; apply (rh_pos e Y (-k) (T+k) 0 u SB ltac:(unfold T in *; lra) Hu); rewrite YS by lia; apply Dx|]. split; [exact VY|]. split.
{ intros u Hu. apply (JJ_keep e Y _ (-k) (T+k) 0 u SB IY VY ltac:(unfold T in *; lra) Hu). apply (JJ_ext (st x) (dst x a b)); [intros; symmetry; now apply YS|intros; symmetry; now apply Q0|]. unfold JJ4. cbn [Alt.st dst]. repeat split; ring. }
split; [exact YS|]. split; [exact Q0|]. intros eps Heps. destruct (QQ eps Heps) as (de & dep & H). exists de. split; [exact dep|]. intros eta q0 He1 Hq. destruct (H eta q0 He1 Hq) as (z' & S' & Z' & q' & E' & C').
exists z'. split; [exact S'|]. split; [intros i Hi; rewrite Z' by exact Hi; now rewrite Z by exact Hi|]. exists q'. split; [intros t i Ht Hi; rewrite E' by assumption; now rewrite Yz|exact C'].
Qed.
(* difference quotients of the start *)
Lemma dq_near (f : R -> nat -> R) t l de : 0 < de -> (forall i, (i < 8)%nat -> is_derive (fun t => f t i) t (l i)) -> exists d, 0 < d /\ forall h, h <> 0 -> Rabs h < d -> prn 8 (fun i => (f (t+h) i - f t i)/h) l de.
Proof.
intros Hde Df. assert (A : forall n, (n <= 8)%nat -> exists d, 0 < d /\ forall h, h <> 0 -> Rabs h < d -> forall i, (i < n)%nat -> Rabs ((f (t+h) i - f t i)/h - l i) <= de); [|exact (A 8%nat (le_n _))].
induction n as [|n IH]; intros Hn; [exists 1; split; [lra|]; intros; lia|]. destruct (IH ltac:(lia)) as (d & dp & Hd). assert (Dn := Df n ltac:(lia)). apply is_derive_Reals in Dn. destruct (Dn de Hde) as (d' & Hd').
assert (m1 := Rmin_l d d'). assert (m2 := Rmin_r d d'). exists (Rmin d d'). split; [apply Rmin_pos; [exact dp|apply cond_pos]|]. intros h Hh Hh' i Hi. destruct (Nat.eq_dec i n) as [->|N]; [left; apply Hd'; [exact Hh|lra]|apply Hd; [exact Hh|lra|lia]].
Qed.
Lemma dhit (g : R -> state) t0 a b zb q k T U c j s (G : R -> R) : D (g t0) -> is_derive (fun t => fst (g t)) t0 a -> is_derive (fun t => snd (g t)) t0 b -> 0 < k -> 0 < U < T ->
  (forall i, (i < 8)%nat -> forall u, 0 <= u <= T -> continuous (fun u => q u i) u) -> (c < 8)%nat -> (j < 8)%nat -> zb U c = 0 -> is_derive (fun u => zb u c) U s -> s <> 0 -> is_derive (fun u => zb u j) U 0 ->
  (forall eps, 0 < eps -> exists de, 0 < de /\ forall eta q0, Rabs eta <= de -> prn 8 q0 (dst (g t0) a b) de -> exists z', Sol z' (-k) (T+k) /\ (forall i, (i < 8)%nat -> z' 0 i = st (g t0) i + eta*q0 i) /\
    exists q', (forall t i, 0 <= t <= T -> (i < 8)%nat -> z' t i = zb t i + eta*q' t i) /\ forall t, 0 <= t <= T -> prn 8 (q' t) (q t) eps) ->
  (forall h, 0 < h -> exists d, 0 < d /\ forall t, Rabs (t-t0) < d -> exists z2 k2 U2, 0 < k2 /\ Sol z2 (-k2) (U2+k2) /\ (forall i, (i < 8)%nat -> z2 0 i = st (g t) i) /\ 0 < U2 /\ Rabs (U2-U) < h /\ z2 U2 c = 0 /\ G t = z2 U2 j) -> G t0 = zb U j ->
  is_derive G t0 (q U j).
Proof.
intros Dx Da Db kp HU Cq Hc Hj Zc Dc Ns Dj Cl Hit G0. apply is_derive_Reals. intros eps Heps.
destruct (maj1 (fun u => q u c) 0 T ltac:(lra) (Cq c Hc)) as (Q & Q0 & HQ). assert (As : 0 < Rabs s) by (now apply Rabs_pos_lt).
set (K := 2*(Q+1)/Rabs s + 3). assert (K0 : 0 <= 2*(Q+1)/Rabs s) by (apply Rmult_le_pos; [lra|apply Rlt_le; now apply Rinv_0_lt_compat]). assert (Kp : 3 <= K) by (unfold K; lra).
set (e' := Rmin 1 (eps/K)). assert (e1' := Rmin_l 1 (eps/K)). assert (e2' := Rmin_r 1 (eps/K)). assert (ep : 0 < e') by (apply Rmin_pos; [lra|apply Rdiv_lt_0_compat; lra]). fold e' in e1', e2'.
assert (eK : e'*K <= eps). { apply Rle_trans with (eps/K*K); [apply Rmult_le_compat_r; lra|right; field; lra]. }
apply is_derive_Reals in Dc. apply is_derive_Reals in Dj. destruct (Dc (Rabs s/2) ltac:(lra)) as (h1 & H1). destruct (Dj e' ep) as (h2 & H2). destruct (cont_near (fun u => q u j) U e' (Cq j Hj U ltac:(lra)) ep) as (h3 & h3p & H3).
set (h := Rmin (Rmin h1 h2) (Rmin h3 (Rmin (T-U) U))). assert (h1p := cond_pos h1). assert (h2p := cond_pos h2).
assert (m1 := Rmin_l (Rmin h1 h2) (Rmin h3 (Rmin (T-U) U))). assert (m2 := Rmin_r (Rmin h1 h2) (Rmin h3 (Rmin (T-U) U))). assert (m3 := Rmin_l h1 h2). assert (m4 := Rmin_r h1 h2). assert (m5 := Rmin_l h3 (Rmin (T-U) U)). assert (m6 := Rmin_r h3 (Rmin (T-U) U)). assert (m7 := Rmin_l (T-U) U). assert (m8 := Rmin_r (T-U) U).
assert (hp : 0 < h) by (unfold h; repeat apply Rmin_pos; lra). fold h in m1, m2.
destruct (Cl e' ep) as (de & dep & Cl'). destruct (dq_near (fun t => st (g t)) t0 (dst (g t0) a b) de dep (dst_ok g t0 a b Da Db)) as (d1 & d1p & Hq). destruct (Hit h hp) as (d2 & d2p & Ht).
set (d := Rmin de (Rmin d1 d2)). assert (n1 := Rmin_l de (Rmin d1 d2)). assert (n2 := Rmin_r de (Rmin d1 d2)). assert (n3 := Rmin_l d1 d2). assert (n4 := Rmin_r d1 d2). assert (dp : 0 < d) by (unfold d; repeat apply Rmin_pos; lra). fold d in n1, n2.
exists (mkposreal d dp). intros y Ny Hy. cbn in Hy.
destruct (Cl' y (fun i => (st (g (t0+y)) i - st (g t0) i)/y) ltac:(lra) (Hq y Ny ltac:(lra))) as (z' & S' & Z' & q' & E' & C').
destruct (Ht (t0+y) ltac:(replace (t0+y-t0) with y by ring; lra)) as (z2 & k2 & U2 & k2p & S2 & Z2 & U2p & HU2 & W2 & EG). assert (HU3 := HU2). apply Rabs_lt_between' in HU3.
assert (Ag : forall i, (i < 8)%nat -> z2 U2 i = z' U2 i).
{ set (m := Rmin k k2). assert (r1 := Rmin_l k k2). assert (r2 := Rmin_r k k2). assert (mp : 0 < m) by (apply Rmin_pos; lra). fold m in r1, r2.
  apply (unique 8 (V e) (OV e) z2 z' U2 m); try lra; [eapply sol_inc; [| |exact S2]; lra|eapply sol_inc; [| |exact S']; lra|]. intros i Hi. rewrite (Z2 i Hi), (Z' i Hi). field. exact Ny. }
assert (X := Ag c Hc). rewrite W2, (E' U2 c ltac:(lra) Hc) in X. assert (qc := C' U2 ltac:(lra) c Hc). assert (Qc := HQ U2 ltac:(lra)). cbv beta in Qc.
assert (Bq : Rabs (q' U2 c) <= Q+1). { replace (q' U2 c) with ((q' U2 c - q U2 c) + q U2 c) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
assert (Ay : 0 < Rabs y) by (now apply Rabs_pos_lt).
(* the time of the hit *)
assert (Du : Rabs (U2-U) <= 2*(Q+1)/Rabs s*Rabs y).
{ destruct (Req_dec U2 U) as [->|N]; [rewrite Rminus_eq_0 by reflexivity; rewrite Rabs_R0; apply Rmult_le_pos; lra|]. specialize (H1 (U2-U) ltac:(lra) ltac:(lra)). replace (U+(U2-U)) with U2 in H1 by ring. rewrite Zc, Rminus_0_r in H1.
  assert (Au : 0 < Rabs (U2-U)) by (apply Rabs_pos_lt; lra). assert (B1 : Rabs s/2*Rabs (U2-U) <= Rabs (zb U2 c)).
  { replace (zb U2 c) with (zb U2 c/(U2-U)*(U2-U)) by (field; lra). rewrite Rabs_mult. apply Rmult_le_compat_r; [lra|]. set (r := zb U2 c/(U2-U)) in *. assert (T1 := Rabs_triang (s - r) r). assert (Es : s - r + r = s) by lra. rewrite Es, (Rabs_minus_sym s) in T1. lra. }
  assert (B2 : Rabs (zb U2 c) <= Rabs y*(Q+1)). { replace (zb U2 c) with (- (y*q' U2 c)) by lra. rewrite Rabs_Ropp, Rabs_mult. apply Rmult_le_compat_l; [lra|exact Bq]. }
  apply Rmult_le_reg_l with (Rabs s/2); [lra|]. replace (Rabs s/2*(2*(Q+1)/Rabs s*Rabs y)) with (Rabs y*(Q+1)) by (field; lra). lra. }
(* the component j *)
assert (Dz : Rabs (zb U2 j - zb U j) <= e'*Rabs (U2-U)).
{ destruct (Req_dec U2 U) as [->|N]; [rewrite !Rminus_eq_0 by reflexivity; rewrite Rabs_R0; lra|]. specialize (H2 (U2-U) ltac:(lra) ltac:(lra)). replace (U+(U2-U)) with U2 in H2 by ring. rewrite Rminus_0_r in H2.
  replace (zb U2 j - zb U j) with ((zb U2 j - zb U j)/(U2-U)*(U2-U)) by (field; lra). rewrite Rabs_mult. apply Rmult_le_compat_r; [apply Rabs_pos|lra]. }
assert (qj := C' U2 ltac:(lra) j Hj). specialize (H3 U2 ltac:(lra)). cbv beta in H3.
replace ((G (t0+y) - G t0)/y - q U j) with ((zb U2 j - zb U j)/y + ((q' U2 j - q U2 j) + (q U2 j - q U j))) by (rewrite EG, G0, (Ag j Hj), (E' U2 j ltac:(lra) Hj); field; exact Ny).
eapply Rle_lt_trans; [apply Rabs_triang|]. assert (A1 : Rabs ((zb U2 j - zb U j)/y) <= e'*(2*(Q+1)/Rabs s)).
{ unfold Rdiv at 1. rewrite Rabs_mult, Rabs_inv. apply Rmult_le_reg_r with (Rabs y); [exact Ay|]. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. eapply Rle_trans; [exact Dz|]. rewrite Rmult_assoc. apply Rmult_le_compat_l; lra. }
assert (A2 := Rabs_triang (q' U2 j - q U2 j) (q U2 j - q U j)). unfold K in eK. lra.
Qed.
Lemma same_time x z U z2 U2 : arc x z U -> arc x z2 U2 -> ~ ok (z U) -> ~ ok (z2 U2) -> U = U2.
Proof.
intros A1 A2 B1 B2. assert (K : forall z U z2 U2, arc x z U -> arc x z2 U2 -> ~ ok (z U) -> U < U2 -> False).
{ clear. intros z U z2 U2 A1 A2 B1 L. assert (U0 : 0 < U) by apply A1. apply B1. apply (ok_ext (z2 U)); [intros i Hi; symmetry; apply (agree e x z U z2 U2 A1 A2 ltac:(lra) U ltac:(lra) i Hi)|apply A2; lra]. }
destruct (Rtotal_order U U2) as [L|[->|L]]; [exfalso; eauto|reflexivity|exfalso; eauto].
Qed.

(* ---------- the coordinates h and v ---------- *)
Definition hh (x : state) := (snd x^2/2 - (1-3/10*e))/fst x^2.
Definition vv (x : state) := snd x/fst x.
Definition dh (x : state) a b := snd x*b/fst x^2 - 2*a*(snd x^2/2-(1-3/10*e))/fst x^3.
Definition dv (x : state) a b := b/fst x - snd x*a/fst x^2.
Definition LH (x : state) a b := fst x^4*dh x a b*dv x a b.
Lemma Lam_ext z q z' q' : (forall i, (i < 8)%nat -> z i = z' i) -> (forall i, (i < 8)%nat -> q i = q' i) -> Lam e z q = Lam e z' q' /\ Up e z q = Up e z' q'.
Proof. intros Ez Eq. unfold Up, Psr, Mu, Lam, dc1, dc2. rewrite <- !Ez by lia. rewrite <- !Eq by lia. split; reflexivity. Qed.
Lemma end1 z q : 0 < z 6%nat -> z 0%nat = 0 -> z 1%nat = 1 -> inv z -> JJ4 z q ->
  Lam e z q = -(z 6%nat^4*dv (z 6%nat, z 3%nat) (q 6%nat) (q 3%nat))/(1-e) /\ Up e z q = -((1-e)/(1-3/10*e))*dh (z 6%nat, z 3%nat) (q 6%nat) (q 3%nat).
Proof.
intros P X1 X2 (I1 & I2 & I3 & I4) (J1 & J2 & J3 & J4). rewrite X1, X2 in *. assert (q1 : q 1%nat = 0) by lra. rewrite q1 in *. assert (q5 : q 5%nat = z 3%nat*q 3%nat) by lra. assert (q4 : q 4%nat = - (z 3%nat*q 3%nat) - 2*z 6%nat*q 6%nat) by lra.
assert (E2 : z 5%nat = z 3%nat^2/2 - 1) by lra. assert (E1 : z 4%nat = - e - z 6%nat^2 - (z 3%nat^2/2 - 1)) by lra.
assert (L : Lam e z q = -(z 6%nat^4*dv (z 6%nat, z 3%nat) (q 6%nat) (q 3%nat))/(1-e)) by (unfold Lam, dc1, dc2, dv; cbn [fst snd]; rewrite X1, X2, q1; field; lra).
split; [exact L|]. unfold Up. rewrite L. unfold Mu, Psr, h1, dc1, dv, dh. cbn [fst snd]. rewrite X1, X2, q4, E1. field. lra.
Qed.
Lemma LU_exch z q : Lam e (exch z) (exch q) = - Lam e z q /\ (z 6%nat <> 0 -> inv z -> JJ4 z q -> Up e (exch z) (exch q) = - Up e z q).
Proof.
assert (L : Lam e (exch z) (exch q) = - Lam e z q) by (unfold Lam, dc1, dc2; cbn [exch]; ring). split; [exact L|]. intros N (I1 & I2 & I3 & I4) (J1 & J2 & J3 & J4). unfold Up. rewrite L.
assert (Ps : Psr e (exch z) = Psr e z) by (unfold Psr; cbn [exch]; ring). rewrite Ps.
assert (M : Mu e (exch z) (exch q) = - Mu e z q); [|rewrite M; ring]. unfold Mu, dc1. cbn [exch].
transitivity (- (q 4%nat/z 6%nat^2 - 2*z 4%nat*q 6%nat/z 6%nat^3 - 2*e*z 6%nat*z 0%nat*(q 6%nat*z 0%nat+z 6%nat*q 0%nat)/z 6%nat^4) + (q 4%nat + q 5%nat + 2*z 6%nat*q 6%nat)/z 6%nat^2 - 2*q 6%nat/z 6%nat^3*(z 4%nat + z 5%nat + e + z 6%nat^2)
  - 2*e*q 6%nat/z 6%nat^3*(z 0%nat^2 + z 1%nat^2 - 1) - 2*e/z 6%nat^2*(z 0%nat*q 0%nat + z 1%nat*q 1%nat)); [field; exact N|]. rewrite J4, J1, I1. replace (z 4%nat + z 5%nat + e + z 6%nat^2) with 0 by lra. field. exact N.
Qed.
Lemma end2 z q : 0 < z 6%nat -> z 1%nat = 0 -> z 0%nat = 1 -> inv z -> JJ4 z q ->
  Lam e z q = (z 6%nat^4*dv (z 6%nat, z 2%nat) (q 6%nat) (q 2%nat))/(1-e) /\ Up e z q = ((1-e)/(1-3/10*e))*dh (z 6%nat, z 2%nat) (q 6%nat) (q 2%nat).
Proof.
intros P X1 X2 I J. destruct (end1 (exch z) (exch q) P X1 X2 (exch_inv e z I) (JJ_exch z q J)) as (A & B). destruct (LU_exch z q) as (C & E). specialize (E (Rgt_not_eq _ _ P) I J). rewrite C in A. rewrite E in B. cbn [exch] in A, B. split; [|lra].
apply Ropp_eq_compat in A. rewrite Ropp_involutive in A. rewrite A. field. lra.
Qed.
(* ---------- along a flight ---------- *)
Section Flight.
Variables (x : state) (z : R -> nat -> R) (U : R). Hypothesis Dx : D x. Hypothesis Az : arc x z U.
Variables (zb q : R -> nat -> R) (k T : R).
Hypothesis kp : 0 < k. Hypothesis UT : U < T. Hypothesis SB : Sol zb (-k) (T+k). Hypothesis Ez : forall u, 0 <= u <= U -> forall i, (i < 8)%nat -> zb u i = z u i.
Hypothesis I : forall u, -k < u < T+k -> inv (zb u). Hypothesis P : forall u, -k < u < T+k -> 0 < zb u 6%nat. Hypothesis Vq : var e zb q (-k) (T+k). Hypothesis J : forall u, -k < u < T+k -> JJ4 (zb u) (q u).
Let l u := Lam e (zb u) (q u). Let m u := Up e (zb u) (q u).
Lemma lc u : 0 <= u <= U -> continuous l u. Proof. intros Hu. apply (ex_derive_continuous l). apply (Lam_ex e He zb q (-k) (T+k) SB I Vq). lra. Qed.
Lemma mc u : 0 <= u <= U -> continuous m u. Proof. intros Hu. apply (ex_derive_continuous m). apply (Up_ex e He zb q (-k) (T+k) SB I P Vq). lra. Qed.
Lemma okb u : 0 < u < U -> ok (zb u). Proof. intros Hu. apply (ok_ext (z u)); [intros i Hi; symmetry; apply Ez; [lra|exact Hi]|apply Az; exact Hu]. Qed.
Lemma grb u : 0 < u < U -> exists dL, is_derive (fun u => l u*m u) u dL /\ kk (zb u)*(2*zb u 6%nat^2*m u^2 + 3*e/(100*(zb u 6%nat^2)^4)*l u^2) <= dL.
Proof. intros Hu. destruct (okb u Hu) as (o1 & o2 & o3 & o4). assert (U0 : 0 < U) by lra. exact (growu e He zb q (-k) (T+k) SB I P Vq J u ltac:(lra) o1 o2 ltac:(lra) ltac:(lra)). Qed.
Lemma kkp u : 0 < u < U -> 0 < kk (zb u).
Proof. intros Hu. destruct (okb u Hu) as (o1 & o2 & o3 & o4). assert (Pu := P u ltac:(lra)). unfold kk. apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [lra|now apply pow_lt]|apply pow_lt; now apply Rmult_lt_0_compat]. Qed.
(* derivative as a function *)
Lemma grf : exists L' : R -> R, forall u, 0 < u < U -> is_derive (fun u => l u*m u) u (L' u) /\ kk (zb u)*(2*zb u 6%nat^2*m u^2 + 3*e/(100*(zb u 6%nat^2)^4)*l u^2) <= L' u.
Proof. exists (Derive (fun u => l u*m u)). intros u Hu. destruct (grb u Hu) as (dL & D1 & D2). assert (E : Derive (fun u : R => l u*m u) u = dL) by (apply is_derive_unique; exact D1). rewrite E. auto. Qed.
Lemma keep : l 0 <= 0 -> m 0 <= 0 -> l 0 < 0 \/ m 0 < 0 -> (l U < 0 /\ m U < 0) /\ forall u, 0 <= u <= U -> l 0*m 0 <= l u*m u.
Proof.
intros l0 m0 N. assert (U0 : 0 < U) by apply Az. destruct grf as (L' & HL). destruct (signs e He l m L' U U0 lc mc) as (A & B); auto.
- intros u Hu. destruct (HL u Hu) as (D1 & D2). split; [exact D1|]. assert (K := kkp u Hu). assert (Pu := P u ltac:(lra)). assert (r2 : 0 < zb u 6%nat^2) by (now apply pow_lt). assert (r8 : 0 < (zb u 6%nat^2)^4) by (now apply pow_lt).
  exists (kk (zb u)*(2*zb u 6%nat^2)), (kk (zb u)*(3*e/(100*(zb u 6%nat^2)^4))). split; [apply Rmult_lt_0_compat; lra|]. split; [apply Rmult_lt_0_compat; [exact K|apply Rdiv_lt_0_compat; lra]|]. lra.
- split; [apply A; lra|exact B].
Qed.
(* when the electron 1 goes from the nucleus to the other end, L is multiplied *)
Lemma more : 0 <= l 0*m 0 -> (forall u, 0 <= u <= U -> l 0*m 0 <= l u*m u) -> zb 0 0%nat = 0 -> zb U 0%nat = 1 -> (1+e/10)*(l 0*m 0) <= l U*m U.
Proof.
intros L0 Mo X0 XU. assert (U0 : 0 < U) by apply Az. destruct grf as (L' & HL). set (L := l 0*m 0) in *. set (G := fun X : R => X^3/3 - X^5/5).
assert (DG : forall u, 0 <= u <= U -> is_derive (fun u => G (zb u 0%nat)) u ((zb u 0%nat^2-zb u 0%nat^4)*(zb u 1%nat*(zb u 1%nat^3*zb u 2%nat - zb u 0%nat^3*zb u 3%nat)))).
{ intros u Hu. assert (Dx1 := dX1 e zb (-k) (T+k) u SB ltac:(lra)). assert (D1 : is_derive G (zb u 0%nat) (zb u 0%nat^2-zb u 0%nat^4)) by (unfold G; auto_derive; [exact Logic.I|field]).
  evar_last; [exact (is_derive_comp G (fun u => zb u 0%nat) u _ _ D1 Dx1)|]. unfold scal; simpl; unfold mult; simpl. ring. }
assert (M : (fun u => l u*m u - 9/10*e*L*G (zb u 0%nat)) 0 <= (fun u => l u*m u - 9/10*e*L*G (zb u 0%nat)) U).
{ apply (incr (fun u => l u*m u - 9/10*e*L*G (zb u 0%nat)) (fun u => L' u - 9/10*e*L*((zb u 0%nat^2-zb u 0%nat^4)*(zb u 1%nat*(zb u 1%nat^3*zb u 2%nat - zb u 0%nat^3*zb u 3%nat)))) 0 U ltac:(lra)).
  - intros u Hu. apply (is_derive_minus (fun u => l u*m u) (fun u => 9/10*e*L*G (zb u 0%nat))); [apply (HL u Hu)|apply (is_derive_scal (fun u => G (zb u 0%nat))); apply DG; lra].
  - intros u Hu. apply (continuous_minus (fun u => l u*m u) (fun u => 9/10*e*L*G (zb u 0%nat))); [apply (continuous_mult l m); [now apply lc|now apply mc]|apply (continuous_scal_r (9/10*e*L) (fun u => G (zb u 0%nat))); eapply der_cont; now apply DG].
  - intros u Hu. destruct (HL u Hu) as (_ & H). specialize (Mo u ltac:(lra)). destruct (okb u Hu) as (o1 & o2 & o3 & o4). destruct (I u ltac:(lra)) as (I1 & I2 & I3 & I4). assert (Pu := P u ltac:(lra)). clear HL DG.
    set (a := zb u 0%nat) in *. set (b := zb u 1%nat) in *. set (r := zb u 6%nat) in *. set (w1 := zb u 2%nat) in *. set (w2 := zb u 3%nat) in *. set (y := l u) in *. set (v := m u) in *.
    assert (a2 : 0 < a^2) by (now apply pow_lt). assert (b2 : 0 < b^2) by (now apply pow_lt). assert (r3 : 0 < r^3) by (now apply pow_lt).
    assert (W1 : w1^2 <= 2) by nra. assert (W2 : w2^2 <= 2) by nra.
    (* mean inequality *)
    assert (AG : 69/100*e*(y*v)/r^3 <= 2*r^2*v^2 + 3*e/(100*(r^2)^4)*y^2).
    { apply Rmult_le_reg_l with (r^8); [now apply pow_lt|]. replace (r^8*(69/100*e*(y*v)/r^3)) with (69/100*e*(y*(r^5*v))) by (field; lra). replace (r^8*(2*r^2*v^2 + 3*e/(100*(r^2)^4)*y^2)) with (2*(r^5*v)^2 + 3/100*e*y^2) by (field; lra).
      generalize (r^5*v). intros t. assert (0 <= (t - 69/400*e*y)^2) by apply pow2_ge_0. assert (e^2*y^2 <= 1/2*e*y^2) by (assert (0 <= y^2) by apply pow2_ge_0; nra). nra. }
    assert (K1 : kk (zb u)*(69/100*e*(y*v)/r^3) = 138/100*e*(y*v)*(a*b)^2) by (unfold kk; fold a b r; field; lra).
    assert (K2 : kk (zb u)*(69/100*e*(y*v)/r^3) <= L' u). { eapply Rle_trans; [|exact H]. apply Rmult_le_compat_l; [left; now apply kkp|exact AG]. } rewrite K1 in K2.
    (* the other term *)
    assert (A1 : a <= 1) by nra. assert (B1 : b <= 1) by nra. assert (w1b : w1 <= 3/2) by nra. assert (w2b : - w2 <= 3/2) by nra.
    assert (Aa : b^3*w1 - a^3*w2 <= 3/2). { assert (a3 : 0 < a^3) by (now apply pow_lt). assert (b3 : 0 < b^3) by (now apply pow_lt). assert (a^3 + b^3 <= 1). { replace (a^3) with (a^2*a) by ring. replace (b^3) with (b^2*b) by ring. nra. } nra. }
    assert (T1 : (a^2-a^4)*(b*(b^3*w1 - a^3*w2)) <= (a*b)^2*(3/2)).
    { replace (a^2-a^4) with (a^2*b^2) by (replace (b^2) with (1-a^2) by lra; ring). replace ((a*b)^2) with (a^2*b^2) by ring. apply Rmult_le_compat_l; [apply Rmult_le_pos; lra|]. destruct (Rle_dec 0 (b^3*w1 - a^3*w2)); nra. }
    assert (eL : 0 <= 9/10*e*L) by (apply Rmult_le_pos; lra). apply (Rmult_le_compat_l _ _ _ eL) in T1. assert (ab : 0 <= (a*b)^2) by apply pow2_ge_0.
    assert (T2 : 9/10*e*L*((a*b)^2*(3/2)) <= 138/100*e*(y*v)*(a*b)^2). { replace (9/10*e*L*((a*b)^2*(3/2))) with (135/100*e*L*(a*b)^2) by field. apply Rmult_le_compat_r; [exact ab|]. nra. } lra. }
cbv beta in M. rewrite X0, XU in M. unfold G in M. fold L in M. replace (9/10*e*L*(0^3/3-0^5/5)) with 0 in M by field. replace (9/10*e*L*(1^3/3-1^5/5)) with (12/100*e*L) in M by field. assert (0 <= e*L) by (apply Rmult_le_pos; lra). lra.
Qed.
End Flight.
(* ---------- the map from a hit to the next one, along a curve ---------- *)
Lemma near_curve (g : R -> state) t0 a b d : is_derive (fun t => fst (g t)) t0 a -> is_derive (fun t => snd (g t)) t0 b -> 0 < d -> exists d', 0 < d' /\ forall t, Rabs (t-t0) < d' -> near (g t) (g t0) d.
Proof.
intros Da Db dp. destruct (cont_near _ t0 d (der_cont _ _ _ Da) dp) as (d1 & p1 & H1). destruct (cont_near _ t0 d (der_cont _ _ _ Db) dp) as (d2 & p2 & H2).
assert (m1 := Rmin_l d1 d2). assert (m2 := Rmin_r d1 d2). exists (Rmin d1 d2). split; [apply Rmin_pos; lra|]. intros t Ht. split; [apply H1; lra|apply H2; lra].
Qed.
Lemma sgn_start x a b : D x -> 0 <= dh x a b -> 0 <= dv x a b -> 0 < dh x a b \/ 0 < dv x a b ->
  let l := Lam e (st x) (dst x a b) in let m := Up e (st x) (dst x a b) in l <= 0 /\ m <= 0 /\ (l < 0 \/ m < 0) /\ l*m = LH x a b/(1-3/10*e).
Proof.
intros Dx Hh Hv N. assert (F : 0 < fst x) by apply Dx. assert (J : JJ4 (st x) (dst x a b)) by (unfold JJ4; cbn [Alt.st dst]; repeat split; ring).
destruct (end1 (st x) (dst x a b) F eq_refl eq_refl (st_inv e x) J) as (A & B). cbv zeta. rewrite A, B. cbn [Alt.st dst]. destruct x as [r w]. cbn [fst snd] in *. unfold LH. cbn [fst snd].
assert (r4 : 0 < r^4) by (now apply pow_lt). assert (c1 : 0 < /(1-e)) by (apply Rinv_0_lt_compat; lra). assert (c2 : 0 < (1-e)/(1-3/10*e)) by (apply Rdiv_lt_0_compat; lra).
set (H := dh (r,w) a b) in *. set (V := dv (r,w) a b) in *. replace (- (r^4*V)/(1-e)) with (- (r^4*/(1-e)*V)) by (field; lra). assert (c3 : 0 < r^4*/(1-e)) by (now apply Rmult_lt_0_compat).
set (K1 := r^4*/(1-e)) in *. set (K2 := (1-e)/(1-3/10*e)) in *. split; [nra|]. split; [nra|]. split; [destruct N as [N|N]; [right|left]; nra|]. unfold K1, K2. field. lra.
Qed.
Lemma sgn_end1 r w a b : 0 < r -> -(r^4*dv (r,w) a b)/(1-e) < 0 -> -((1-e)/(1-3/10*e))*dh (r,w) a b < 0 -> 0 < dh (r,w) a b /\ 0 < dv (r,w) a b.
Proof.
intros F. assert (r4 : 0 < r^4) by (now apply pow_lt). assert (c1 : 0 < /(1-e)) by (apply Rinv_0_lt_compat; lra). assert (c2 : 0 < (1-e)/(1-3/10*e)) by (apply Rdiv_lt_0_compat; lra). assert (c3 : 0 < r^4*/(1-e)) by (now apply Rmult_lt_0_compat).
replace (- (r^4*dv (r,w) a b)/(1-e)) with (- (r^4*/(1-e)*dv (r,w) a b)) by (field; lra). intros A B. split; nra.
Qed.
(* the derivative of the next state is read on the variation *)
Lemma derS x z U a b zb q k T (g G : R -> state) t0 : D x -> arc x z U -> z U 0%nat = 0 -> 0 < k -> U < T -> Sol zb (-k) (T+k) -> (forall u, 0 <= u <= U -> forall i, (i < 8)%nat -> zb u i = z u i) -> var e zb q (-k) (T+k) ->
  (forall eps, 0 < eps -> exists de, 0 < de /\ forall eta q0, Rabs eta <= de -> prn 8 q0 (dst x a b) de -> exists z', Sol z' (-k) (T+k) /\ (forall i, (i < 8)%nat -> z' 0 i = st x i + eta*q0 i) /\
    exists q', (forall t i, 0 <= t <= T -> (i < 8)%nat -> z' t i = zb t i + eta*q' t i) /\ forall t, 0 <= t <= T -> prn 8 (q' t) (q t) eps) ->
  g t0 = x -> is_derive (fun t => fst (g t)) t0 a -> is_derive (fun t => snd (g t)) t0 b -> (exists d, 0 < d /\ forall t, Rabs (t-t0) < d -> fS (g t) (G t)) ->
  G t0 = (z U 6%nat, z U 3%nat) /\ is_derive (fun t => fst (G t)) t0 (q U 6%nat) /\ is_derive (fun t => snd (G t)) t0 (q U 3%nat).
Proof.
intros Dx Az H0 kp UT SB Ez Vq Cl Eg Da Db (d0 & d0p & HG). subst x. assert (EG : G t0 = (z U 6%nat, z U 3%nat)).
{ destruct (HG t0 ltac:(rewrite Rminus_eq_0 by reflexivity; rewrite Rabs_R0; exact d0p)) as (z2 & U2 & A2 & X & _ & _ & E). assert (B1 : ~ ok (z U)) by (intros O; destruct O as (o1 & o2 & _); lra). assert (B2 : ~ ok (z2 U2)) by (intros O; destruct O as (o1 & o2 & _); lra).
  rewrite E, (same_end e _ z U z2 U2 Az A2 B1 B2 6%nat ltac:(lia)), (same_end e _ z U z2 U2 Az A2 B1 B2 3%nat ltac:(lia)). reflexivity. }
assert (U0 : 0 < U) by apply Az. destruct (hit1 e (g t0) z U Dx Az H0) as (X2 & W1 & _).
assert (EU : forall i, (i < 8)%nat -> zb U i = z U i) by (intros i Hi; apply Ez; [lra|exact Hi]).
assert (b0 : zb U 0%nat = 0) by (rewrite EU by lia; exact H0). assert (b1 : zb U 1%nat = 1) by (rewrite EU by lia; exact X2). assert (b2 : zb U 2%nat = - sqrt 2) by (rewrite EU by lia; exact W1).
assert (Hit : forall h, 0 < h -> exists d, 0 < d /\ forall t, Rabs (t-t0) < d -> exists z2 U2, arc (g t) z2 U2 /\ Rabs (U2-U) < h /\ z2 U2 0%nat = 0 /\ G t = (z2 U2 6%nat, z2 U2 3%nat)).
{ intros h hp. destruct (event e He (g t0) z U Dx Az (after_S e (g t0) z U Dx Az H0) h hp) as (d1 & d1p & E1). destruct (near_curve g t0 a b d1 Da Db d1p) as (d2 & d2p & E2).
  assert (m1 := Rmin_l d0 d2). assert (m2 := Rmin_r d0 d2). exists (Rmin d0 d2). split; [apply Rmin_pos; lra|]. intros t Ht. destruct (HG t ltac:(lra)) as (z2 & U2 & A2 & X & _ & _ & E). destruct (E1 (g t) (E2 t ltac:(lra))) as (_ & z3 & U3 & A3 & B3 & _ & T3).
  exists z2, U2. split; [exact A2|]. split; [|auto]. rewrite (same_time (g t) z2 U2 z3 U3 A2 A3 ltac:(intros (o & _); lra) B3). exact T3. }
assert (sp := s2p). assert (Hc : forall i, (i < 8)%nat -> forall u, 0 <= u <= T -> continuous (fun u => q u i) u) by (intros i Hi u Hu; eapply der_cont; apply (Vq u ltac:(lra) i Hi)).
assert (Ds : is_derive (fun u => zb u 0%nat) U (- sqrt 2)). { evar_last; [apply (dX1 e zb (-k) (T+k) U SB); lra|]. rewrite b0, b1, b2. ring. }
assert (HitG : forall j, (j < 8)%nat -> forall F : R -> R, (forall t (z2 : R -> nat -> R) (U2 : R), G t = (z2 U2 6%nat, z2 U2 3%nat) -> F t = z2 U2 j) -> forall h, 0 < h -> exists d, 0 < d /\ forall t, Rabs (t-t0) < d -> exists z2 k2 U2, 0 < k2 /\ Sol z2 (-k2) (U2+k2) /\ (forall i, (i < 8)%nat -> z2 0 i = st (g t) i) /\ 0 < U2 /\ Rabs (U2-U) < h /\ z2 U2 0%nat = 0 /\ F t = z2 U2 j).
{ intros j Hj F HF h hp. destruct (Hit h hp) as (d & dp & Hd). exists d. split; [exact dp|]. intros t Ht. destruct (Hd t Ht) as (z2 & U2 & (A1 & (k2 & k2p & S2) & Z2 & _) & A3 & A4 & A5). exists z2, k2, U2. repeat (split; [assumption|]). now apply HF. }
assert (D6 : is_derive (fun t => fst (G t)) t0 (q U 6%nat)).
{ apply (dhit g t0 a b zb q k T U 0%nat 6%nat (- sqrt 2)); auto; try lia; try lra.
  - evar_last; [apply (drh e zb (-k) (T+k) U SB); lra|]. rewrite b0. ring.
  - apply HitG; [lia|]. intros t z2 U2 ->. reflexivity.
  - rewrite EG. cbn [fst]. symmetry. apply EU. lia. }
assert (D3 : is_derive (fun t => snd (G t)) t0 (q U 3%nat)).
{ apply (dhit g t0 a b zb q k T U 0%nat 3%nat (- sqrt 2)); auto; try lia; try lra.
  - evar_last; [apply (dw2 e zb (-k) (T+k) U SB); lra|]. rewrite b0. ring.
  - apply HitG; [lia|]. intros t z2 U2 ->. reflexivity.
  - rewrite EG. cbn [snd]. symmetry. apply EU. lia. }
auto.
Qed.
Theorem dS (g G : R -> state) t0 a b : D (g t0) -> is_derive (fun t => fst (g t)) t0 a -> is_derive (fun t => snd (g t)) t0 b -> (exists d, 0 < d /\ forall t, Rabs (t-t0) < d -> fS (g t) (G t)) ->
  0 <= dh (g t0) a b -> 0 <= dv (g t0) a b -> 0 < dh (g t0) a b \/ 0 < dv (g t0) a b ->
  exists a' b', is_derive (fun t => fst (G t)) t0 a' /\ is_derive (fun t => snd (G t)) t0 b' /\ 0 < dh (G t0) a' b' /\ 0 < dv (G t0) a' b' /\ LH (g t0) a b <= LH (G t0) a' b'.
Proof.
intros Dx Da Db (d0 & d0p & HG) Hh Hv N. destruct (HG t0 ltac:(rewrite Rminus_eq_0 by reflexivity; rewrite Rabs_R0; exact d0p)) as (z & U & Az & H0 & H4 & H5 & EG).
destruct (flight_var (g t0) z U a b Dx Az) as (zb & q & k & T & kp & UT & SB & Ez & I & P & Vq & J & Z0 & Q0 & Cl). assert (U0 : 0 < U) by apply Az. destruct (hit1 e (g t0) z U Dx Az H0) as (X2 & W1 & _).
destruct (derS (g t0) z U a b zb q k T g G t0 Dx Az H0 kp UT SB Ez Vq Cl eq_refl Da Db (ex_intro _ d0 (conj d0p HG))) as (_ & D6 & D3).
assert (EU : forall i, (i < 8)%nat -> zb U i = z U i) by (intros i Hi; apply Ez; [lra|exact Hi]).
assert (b0 : zb U 0%nat = 0) by (rewrite EU by lia; exact H0). assert (b1 : zb U 1%nat = 1) by (rewrite EU by lia; exact X2).
exists (q U 6%nat), (q U 3%nat). split; [exact D6|]. split; [exact D3|]. assert (EG' : G t0 = (zb U 6%nat, zb U 3%nat)) by (rewrite EG, !EU by lia; reflexivity). rewrite EG'.
destruct (sgn_start (g t0) a b Dx Hh Hv N) as (S1 & S2 & S3 & S4). destruct (Lam_ext (st (g t0)) (dst (g t0) a b) (zb 0) (q 0)) as (L1 & L2); [intros; symmetry; now apply Z0|intros; symmetry; now apply Q0|]. rewrite L1, L2 in *.
destruct (keep (g t0) z U Az zb q k T kp UT SB Ez I P Vq J S1 S2 S3) as ((K1 & K2) & K3). specialize (K3 U ltac:(lra)). assert (PU := P U ltac:(lra)).
destruct (end1 (zb U) (q U) PU b0 b1 (I U ltac:(lra)) (J U ltac:(lra))) as (M1 & M2). rewrite M1 in K1. rewrite M2 in K2. destruct (sgn_end1 _ _ _ _ PU K1 K2) as (R1 & R2). split; [exact R1|]. split; [exact R2|].
rewrite S4, M1, M2 in K3. apply Rmult_le_reg_r with (/(1-3/10*e)); [apply Rinv_0_lt_compat; lra|]. eapply Rle_trans; [exact K3|]. right. unfold LH. cbn [fst]. field. lra.
Qed.
(* the derivative of the next state is read on the variation *)
Lemma derX x z U a b zb q k T (g G : R -> state) t0 : D x -> arc x z U -> z U 1%nat = 0 -> 0 < k -> U < T -> Sol zb (-k) (T+k) -> (forall u, 0 <= u <= U -> forall i, (i < 8)%nat -> zb u i = z u i) -> var e zb q (-k) (T+k) ->
  (forall eps, 0 < eps -> exists de, 0 < de /\ forall eta q0, Rabs eta <= de -> prn 8 q0 (dst x a b) de -> exists z', Sol z' (-k) (T+k) /\ (forall i, (i < 8)%nat -> z' 0 i = st x i + eta*q0 i) /\
    exists q', (forall t i, 0 <= t <= T -> (i < 8)%nat -> z' t i = zb t i + eta*q' t i) /\ forall t, 0 <= t <= T -> prn 8 (q' t) (q t) eps) ->
  g t0 = x -> is_derive (fun t => fst (g t)) t0 a -> is_derive (fun t => snd (g t)) t0 b -> (exists d, 0 < d /\ forall t, Rabs (t-t0) < d -> fX (g t) (G t)) ->
  G t0 = (z U 6%nat, z U 2%nat) /\ is_derive (fun t => fst (G t)) t0 (q U 6%nat) /\ is_derive (fun t => snd (G t)) t0 (q U 2%nat).
Proof.
intros Dx Az H0 kp UT SB Ez Vq Cl Eg Da Db (d0 & d0p & HG). subst x. assert (EG : G t0 = (z U 6%nat, z U 2%nat)).
{ destruct (HG t0 ltac:(rewrite Rminus_eq_0 by reflexivity; rewrite Rabs_R0; exact d0p)) as (z2 & U2 & A2 & X & _ & _ & E). assert (B1 : ~ ok (z U)) by (intros O; destruct O as (o1 & o2 & _); lra). assert (B2 : ~ ok (z2 U2)) by (intros O; destruct O as (o1 & o2 & _); lra).
  rewrite E, (same_end e _ z U z2 U2 Az A2 B1 B2 6%nat ltac:(lia)), (same_end e _ z U z2 U2 Az A2 B1 B2 2%nat ltac:(lia)). reflexivity. }
assert (U0 : 0 < U) by apply Az. destruct (hit2 e (g t0) z U Dx Az H0) as (X2 & W1 & _).
assert (EU : forall i, (i < 8)%nat -> zb U i = z U i) by (intros i Hi; apply Ez; [lra|exact Hi]).
assert (b0 : zb U 1%nat = 0) by (rewrite EU by lia; exact H0). assert (b1 : zb U 0%nat = 1) by (rewrite EU by lia; exact X2). assert (b2 : zb U 3%nat = - sqrt 2) by (rewrite EU by lia; exact W1).
assert (Hit : forall h, 0 < h -> exists d, 0 < d /\ forall t, Rabs (t-t0) < d -> exists z2 U2, arc (g t) z2 U2 /\ Rabs (U2-U) < h /\ z2 U2 1%nat = 0 /\ G t = (z2 U2 6%nat, z2 U2 2%nat)).
{ intros h hp. destruct (event e He (g t0) z U Dx Az (after_X e (g t0) z U Dx Az H0) h hp) as (d1 & d1p & E1). destruct (near_curve g t0 a b d1 Da Db d1p) as (d2 & d2p & E2).
  assert (m1 := Rmin_l d0 d2). assert (m2 := Rmin_r d0 d2). exists (Rmin d0 d2). split; [apply Rmin_pos; lra|]. intros t Ht. destruct (HG t ltac:(lra)) as (z2 & U2 & A2 & X & _ & _ & E). destruct (E1 (g t) (E2 t ltac:(lra))) as (_ & z3 & U3 & A3 & B3 & _ & T3).
  exists z2, U2. split; [exact A2|]. split; [|auto]. rewrite (same_time (g t) z2 U2 z3 U3 A2 A3 ltac:(intros (_ & o & _); lra) B3). exact T3. }
assert (sp := s2p). assert (Hc : forall i, (i < 8)%nat -> forall u, 0 <= u <= T -> continuous (fun u => q u i) u) by (intros i Hi u Hu; eapply der_cont; apply (Vq u ltac:(lra) i Hi)).
assert (Ds : is_derive (fun u => zb u 1%nat) U (- sqrt 2)). { evar_last; [apply (dX2 e zb (-k) (T+k) U SB); lra|]. rewrite b0, b1, b2. ring. }
assert (HitG : forall j, (j < 8)%nat -> forall F : R -> R, (forall t (z2 : R -> nat -> R) (U2 : R), G t = (z2 U2 6%nat, z2 U2 2%nat) -> F t = z2 U2 j) -> forall h, 0 < h -> exists d, 0 < d /\ forall t, Rabs (t-t0) < d -> exists z2 k2 U2, 0 < k2 /\ Sol z2 (-k2) (U2+k2) /\ (forall i, (i < 8)%nat -> z2 0 i = st (g t) i) /\ 0 < U2 /\ Rabs (U2-U) < h /\ z2 U2 1%nat = 0 /\ F t = z2 U2 j).
{ intros j Hj F HF h hp. destruct (Hit h hp) as (d & dp & Hd). exists d. split; [exact dp|]. intros t Ht. destruct (Hd t Ht) as (z2 & U2 & (A1 & (k2 & k2p & S2) & Z2 & _) & A3 & A4 & A5). exists z2, k2, U2. repeat (split; [assumption|]). now apply HF. }
assert (D6 : is_derive (fun t => fst (G t)) t0 (q U 6%nat)).
{ apply (dhit g t0 a b zb q k T U 1%nat 6%nat (- sqrt 2)); auto; try lia; try lra.
  - evar_last; [apply (drh e zb (-k) (T+k) U SB); lra|]. rewrite b0. ring.
  - apply HitG; [lia|]. intros t z2 U2 ->. reflexivity.
  - rewrite EG. cbn [fst]. symmetry. apply EU. lia. }
assert (D3 : is_derive (fun t => snd (G t)) t0 (q U 2%nat)).
{ apply (dhit g t0 a b zb q k T U 1%nat 2%nat (- sqrt 2)); auto; try lia; try lra.
  - evar_last; [apply (dw1 e zb (-k) (T+k) U SB); lra|]. rewrite b0. ring.
  - apply HitG; [lia|]. intros t z2 U2 ->. reflexivity.
  - rewrite EG. cbn [snd]. symmetry. apply EU. lia. }
auto.
Qed.
Theorem dX (g G : R -> state) t0 a b : D (g t0) -> is_derive (fun t => fst (g t)) t0 a -> is_derive (fun t => snd (g t)) t0 b -> (exists d, 0 < d /\ forall t, Rabs (t-t0) < d -> fX (g t) (G t)) ->
  0 <= dh (g t0) a b -> 0 <= dv (g t0) a b -> 0 < dh (g t0) a b \/ 0 < dv (g t0) a b ->
  exists a' b', is_derive (fun t => fst (G t)) t0 a' /\ is_derive (fun t => snd (G t)) t0 b' /\ dh (G t0) a' b' < 0 /\ dv (G t0) a' b' < 0 /\ (1+e/10)*LH (g t0) a b <= LH (G t0) a' b'.
Proof.
intros Dx Da Db (d0 & d0p & HG) Hh Hv N. destruct (HG t0 ltac:(rewrite Rminus_eq_0 by reflexivity; rewrite Rabs_R0; exact d0p)) as (z & U & Az & H0 & H4 & H5 & EG).
destruct (flight_var (g t0) z U a b Dx Az) as (zb & q & k & T & kp & UT & SB & Ez & I & P & Vq & J & Z0 & Q0 & Cl). assert (U0 : 0 < U) by apply Az. destruct (hit2 e (g t0) z U Dx Az H0) as (X2 & W1 & _).
destruct (derX (g t0) z U a b zb q k T g G t0 Dx Az H0 kp UT SB Ez Vq Cl eq_refl Da Db (ex_intro _ d0 (conj d0p HG))) as (_ & D6 & D3).
assert (EU : forall i, (i < 8)%nat -> zb U i = z U i) by (intros i Hi; apply Ez; [lra|exact Hi]).
assert (b0 : zb U 1%nat = 0) by (rewrite EU by lia; exact H0). assert (b1 : zb U 0%nat = 1) by (rewrite EU by lia; exact X2).
exists (q U 6%nat), (q U 2%nat). split; [exact D6|]. split; [exact D3|]. assert (EG' : G t0 = (zb U 6%nat, zb U 2%nat)) by (rewrite EG, !EU by lia; reflexivity). rewrite EG'.
destruct (sgn_start (g t0) a b Dx Hh Hv N) as (S1 & S2 & S3 & S4). destruct (Lam_ext (st (g t0)) (dst (g t0) a b) (zb 0) (q 0)) as (L1 & L2); [intros; symmetry; now apply Z0|intros; symmetry; now apply Q0|]. rewrite L1, L2 in *.
destruct (keep (g t0) z U Az zb q k T kp UT SB Ez I P Vq J S1 S2 S3) as ((K1 & K2) & K3). assert (PU := P U ltac:(lra)).
assert (K4 := more (g t0) z U Az zb q k T kp UT SB Ez I P Vq J ltac:(nra) K3 ltac:(rewrite Z0 by lia; reflexivity) b1).
destruct (end2 (zb U) (q U) PU b0 b1 (I U ltac:(lra)) (J U ltac:(lra))) as (M1 & M2). rewrite M1 in K1. rewrite M2 in K2. destruct (sgn_end1 (zb U 6%nat) (zb U 2%nat) (- q U 6%nat) (- q U 2%nat) PU) as (R1 & R2).
{ replace (- (zb U 6%nat^4*dv (zb U 6%nat, zb U 2%nat) (- q U 6%nat) (- q U 2%nat))/(1-e)) with (zb U 6%nat^4*dv (zb U 6%nat, zb U 2%nat) (q U 6%nat) (q U 2%nat)/(1-e)) by (unfold dv; cbn [fst snd]; field; lra). exact K1. }
{ replace (- ((1-e)/(1-3/10*e))*dh (zb U 6%nat, zb U 2%nat) (- q U 6%nat) (- q U 2%nat)) with ((1-e)/(1-3/10*e)*dh (zb U 6%nat, zb U 2%nat) (q U 6%nat) (q U 2%nat)) by (unfold dh; cbn [fst snd]; field; lra). exact K2. }
split; [unfold dh in *; cbn [fst snd] in *; lra|]. split; [unfold dv in *; cbn [fst snd] in *; lra|].
cbv zeta beta in K4. rewrite S4, M1, M2 in K4. apply Rmult_le_reg_r with (/(1-3/10*e)); [apply Rinv_0_lt_compat; lra|]. replace ((1+e/10)*LH (g t0) a b*/(1-3/10*e)) with ((1+e/10)*(LH (g t0) a b/(1-3/10*e))) by (field; lra). eapply Rle_trans; [exact K4|]. right. unfold LH. cbn [fst]. field. lra.
Qed.
End Deriv.
