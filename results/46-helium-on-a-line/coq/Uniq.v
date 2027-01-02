(* Sequences of hits which are infinite on both sides : uniqueness. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Bool. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Ineq2 Bar Bar2 Rev Open Alg Var Grow Deriv Curve Order Exist Strip Limit. Open Scope R_scope.

Section Uniq.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation D := (D e). Notation N0 := (N0 e). Notation fl := (fl e). Notation nx := (nx e). Notation inc := (inc e). Notation incat := (incat e). Notation path := (path e). Notation hh := (hh e). Notation dh := (dh e). Notation LH := (LH e). Notation conf := (conf e). Notation bi := (bi e).

Lemma conf_strip x : conf x -> -(1+7/10*e) < hh x < 0.
Proof.
intros ((F & _) & A & B). assert (r2 : 0 < fst x^2) by (now apply pow_lt). assert (E := e2_hh e x F). unfold Alt.e1 in B. rewrite E in *. split; nra.
Qed.
Lemma conf_v x : conf x -> Rabs (vv x) <= 100/e.
Proof.
intros Cx. assert (Far := conf_far e He x Cx). destruct Cx as ((F & _ & G) & _). unfold e2 in G. assert (E : snd x = vv x*fst x) by (unfold vv; field; lra). assert (ie : 200 <= 100/e) by (apply (proj1 (Rle_div_r 200 100 e ltac:(lra))); lra).
assert (V2 : vv x^2 <= 100/e). { apply (proj1 (Rle_div_r _ _ e ltac:(lra))). rewrite E in G. assert (0 <= vv x^2) by apply pow2_ge_0. assert (vv x^2*fst x^2 < 2) by (replace ((vv x*fst x)^2) with (vv x^2*fst x^2) in G by ring; lra). nra. }
apply Rabs_le. split; nra.
Qed.
Lemma hv_inj x x' : 0 < fst x -> 0 < fst x' -> hh x = hh x' -> vv x = vv x' -> x = x'.
Proof. intros F F' H V. rewrite <- (hv_of e He x F), <- (hv_of e He x' F'). now rewrite H, V. Qed.
Lemma strict (f df : R -> R) : (forall t, 0 <= t <= 1 -> is_derive f t (df t)) -> (forall t, 0 <= t <= 1 -> 0 < df t) -> f 0 < f 1.
Proof.
intros H P. destruct (MVT_gen f 0 1 df) as (c & Hc & E).
- intros x Hx. rewrite Rmin_left, Rmax_right in Hx by lra. apply H. lra.
- intros x Hx. rewrite Rmin_left, Rmax_right in Hx by lra. apply continuity_pt_filterlim. exact (der_cont _ _ _ (H x Hx)).
- rewrite Rmin_left, Rmax_right in Hc by lra. specialize (P c Hc). lra.
Qed.

(* two motions with the same hits *)
Section Two.
Variables (f : nat -> bool) (x y : nat -> state).
Hypothesis Of : often f.
Hypothesis Fx : forall k, fl (f k) (x k) (x (S k)). Hypothesis Fy : forall k, fl (f k) (y k) (y (S k)).
Hypothesis Cx : forall k, conf (x k) /\ ~ N0 (x k). Hypothesis Cy : forall k, conf (y k) /\ ~ N0 (y k).
Fixpoint gr (m : R) (k : nat) : R := match k with O => m | S k => (if f k then 1 else 1+e/10)*gr m k end.
Lemma gr_pos m k : 0 < m -> 0 < gr m k. Proof. intros Hm. induction k as [|k IH]; cbn [gr]; [exact Hm|]. apply Rmult_lt_0_compat; [destruct (f k); lra|exact IH]. Qed.
Lemma gr_le m k j : 0 < m -> (k <= j)%nat -> gr m k <= gr m j.
Proof. intros Hm L. induction L as [|j L IH]; [lra|]. cbn [gr]. assert (P := gr_pos m j Hm). destruct (f j); nra. Qed.
Lemma gr_big m B : 0 < m -> exists k, f k = false /\ B < gr m k.
Proof.
intros Hm. assert (A : forall n, exists k, m*(1+INR n*(e/10)) <= gr m k).
{ induction n as [|n (k & Hk)]; [exists O; cbn; lra|]. destruct (Of k) as (j & Lj & Ej). exists (S j). cbn [gr]. rewrite Ej, S_INR. assert (L := gr_le m k j Hm Lj). assert (N := pos_INR n).
  assert (m*(1+INR n*(e/10)) <= gr m j) by lra. assert (0 <= m*INR n*(e/10)) by (repeat apply Rmult_le_pos; lra). assert (e/10*(m*(1+INR n*(e/10))) <= e/10*gr m j) by (apply Rmult_le_compat_l; lra). assert (0 <= e/10*(m*INR n*(e/10))) by (apply Rmult_le_pos; lra). lra. }
destruct (archimed (Rabs B/(m*(e/10)))) as (Ar & _). assert (me : 0 < m*(e/10)) by (apply Rmult_lt_0_compat; lra). assert (Q : 0 <= Rabs B/(m*(e/10))) by (apply Rmult_le_pos; [apply Rabs_pos|now apply Rlt_le, Rinv_0_lt_compat]).
set (n := Z.to_nat (up (Rabs B/(m*(e/10))))). assert (En : INR n = IZR (up (Rabs B/(m*(e/10))))) by (unfold n; rewrite INR_IZR_INZ, Z2Nat.id; [reflexivity|]; apply le_IZR; lra).
destruct (A n) as (k & Hk). destruct (Of k) as (j & Lj & Ej). exists j. split; [exact Ej|]. assert (L := gr_le m k j Hm Lj). assert (Rabs B < INR n*(m*(e/10))). { rewrite En. apply Rmult_lt_reg_r with (/(m*(e/10))); [now apply Rinv_0_lt_compat|]. rewrite Rmult_assoc, Rinv_r, Rmult_1_r by lra. exact Ar. }
assert (Ab := Rle_abs B). lra.
Qed.
Lemma one_step o g k : inc o g 0 1 -> g 0 = x k -> g 1 = y k -> forall t, 0 <= t <= 1 -> exists x', fl (f k) (g t) x'.
Proof.
intros I E0 E1 t Ht. destruct (all_fl e He (f k) o g 0 1 (x (S k)) (y (S k)) ltac:(lra) I ltac:(rewrite E0; apply Fx) ltac:(rewrite E1; apply Fy) (proj2 (Cx (S k))) (proj2 (Cy (S k))) t Ht) as (x' & H & _). now exists x'.
Qed.
Lemma transport m g0 : 0 < m -> inc true g0 0 1 -> g0 0 = x O -> g0 1 = y O -> (forall t, 0 <= t <= 1 -> exists a b, incat true g0 t a b /\ m <= LH (g0 t) a b) ->
  forall k, exists o g, inc o g 0 1 /\ g 0 = x k /\ g 1 = y k /\ forall t, 0 <= t <= 1 -> exists a b, incat o g t a b /\ gr m k <= LH (g t) a b.
Proof.
intros Hm I0 E0 E1 L0. induction k as [|k (o & g & I & G0 & G1 & L)]; [now exists true, g0|]. assert (Fl := one_step o g k I G0 G1).
exists (turn (f k) o), (fun t => nx (f k) (g t)). split; [now apply next_inc|]. split; [rewrite G0; apply nx_eq, Fx|]. split; [rewrite G1; apply nx_eq, Fy|].
intros t Ht. destruct (L t Ht) as (a & b & Hi & HL). destruct (next_at e He (f k) o g 0 1 t I Ht (Fl t Ht) a b Hi) as (_ & a' & b' & Hi' & _ & _ & HL'). exists a', b'. split; [exact Hi'|]. cbn [gr]. eapply Rle_trans; [|exact HL']. apply Rmult_le_compat_l; [destruct (f k); lra|exact HL].
Qed.
Lemma no_strict : hh (x O) < hh (y O) -> vv (x O) < vv (y O) -> False.
Proof.
intros H V. destruct (Cx O) as (C0 & _). destruct (Cy O) as (C1 & _). assert (S0 := conf_strip _ C0). assert (S1 := conf_strip _ C1). assert (F0 : 0 < fst (x O)) by apply C0. assert (F1 : 0 < fst (y O)) by apply C1.
destruct (seg_inc e He (hh (x O)) (vv (x O)) (hh (y O)) (vv (y O)) S0 S1 ltac:(lra) ltac:(lra) ltac:(lra)) as (I & K). set (g := fun t => hv e (hh (x O) + t*(hh (y O) - hh (x O))) (vv (x O) + t*(vv (y O) - vv (x O)))) in *.
assert (g0 : g 0 = x O) by (unfold g; rewrite !Rmult_0_l, !Rplus_0_r; now apply hv_of). assert (g1 : g 1 = y O) by (unfold g; rewrite !Rmult_1_l; replace (hh (x O) + (hh (y O) - hh (x O))) with (hh (y O)) by ring; replace (vv (x O) + (vv (y O) - vv (x O))) with (vv (y O)) by ring; now apply hv_of).
(* L is bounded below on the segment *)
set (Q := (vv (x O)^2 + vv (y O)^2)/2 + 2). assert (Q0 : 2 <= Q) by (unfold Q; assert (A1 := pow2_ge_0 (vv (x O))); assert (A2 := pow2_ge_0 (vv (y O))); lra). set (c := (1-3/10*e)/Q). assert (cp : 0 < c) by (apply Rdiv_lt_0_compat; lra).
set (m := c^2*(hh (y O) - hh (x O))*(vv (y O) - vv (x O))). assert (mp : 0 < m) by (unfold m; apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [now apply pow_lt|lra]|lra]).
assert (L0 : forall t, 0 <= t <= 1 -> exists a b, incat true g t a b /\ m <= LH (g t) a b).
{ intros t Ht. destruct (K t Ht) as (a & b & Hi & Ea & Eb). exists a, b. split; [exact Hi|]. unfold Deriv.LH. fold (g t) in Ea, Eb. rewrite Ea, Eb. unfold m. apply Rmult_le_compat_r; [lra|]. apply Rmult_le_compat_r; [lra|].
  assert (Dg : D (g t)) by (apply (I t Ht)). assert (Fg : 0 < fst (g t)) by apply Dg. assert (c <= fst (g t)^2); [|replace (fst (g t)^4) with (fst (g t)^2*fst (g t)^2) by ring; replace (c^2) with (c*c) by ring; apply Rmult_le_compat; lra].
  assert (Hgt : -(2) < hh (x O) + t*(hh (y O) - hh (x O)) < 0) by (split; nra). set (v := vv (x O) + t*(vv (y O) - vv (x O))). assert (Hv : v^2 <= vv (x O)^2 + vv (y O)^2). { assert (A1 := pow2_ge_0 (vv (x O))). assert (A2 := pow2_ge_0 (vv (y O))). assert (A3 := pow2_ge_0 (vv (x O) - vv (y O))). assert (v^2 <= (1-t)*vv (x O)^2 + t*vv (y O)^2) by (unfold v; assert (0 <= t*(1-t)) by nra; nra). nra. }
  assert (V2 : 0 <= v^2) by apply pow2_ge_0. destruct (ray_pos e He (hh (x O) + t*(hh (y O) - hh (x O))) v ltac:(lra)) as (_ & R2). unfold g, hv. cbn [fst]. fold v. rewrite R2. unfold c, Rdiv. apply Rmult_le_compat_l; [lra|]. apply Rinv_le_contravar; [lra|]. unfold Q. lra. }
set (B := 4 + 200/e). assert (Bp : 4 < B) by (unfold B; assert (0 < 200/e) by (apply Rdiv_lt_0_compat; lra); lra).
destruct (gr_big m (81*B^2) mp) as (k & Ek & Hk). destruct (transport m g mp I g0 g1 L0 k) as (o & u & Iu & U0 & U1 & Lu). assert (Fl := one_step o u k Iu U0 U1). rewrite Ek in Fl.
(* at a hit of the other electron the derivative of h + v is large *)
assert (Der : forall t, 0 <= t <= 1 -> exists l, is_derive (fun t => sg o*(hh (u t) + vv (u t))) t l /\ B <= l).
{ intros t Ht. destruct (Lu t Ht) as (a & b & (H1 & H2 & H3 & H4 & _) & HL). destruct (Iu t Ht) as (Du & _). assert (Fu : 0 < fst (u t)) by apply Du. destruct (Fl t Ht) as (x' & Hx). assert (Nr := X_near e He (u t) x' Du Hx).
  exists (sg o*(dh (u t) a b + dv (u t) a b)). split; [apply (is_derive_scal (fun t => hh (u t) + vv (u t))); apply (is_derive_plus (fun t => hh (u t)) (fun t => vv (u t))); [now apply d_hh|now apply d_vv]|].
  unfold Deriv.LH in HL. set (p := sg o*dh (u t) a b) in *. set (q := sg o*dv (u t) a b) in *. assert (E : dh (u t) a b*dv (u t) a b = p*q) by (unfold p, q, sg; destruct o; ring). rewrite Rmult_assoc, E in HL.
  assert (pq : 0 <= p*q) by (now apply Rmult_le_pos). assert (f4 : 0 <= fst (u t)^4 <= 81). { split; [apply pow_le; lra|]. replace 81 with (3^4) by ring. apply pow_incr. lra. } assert (B2 : B^2 < p*q) by nra.
  replace (sg o*(dh (u t) a b + dv (u t) a b)) with (p+q) by (unfold p, q; ring). destruct (Rle_dec B (p+q)) as [L|L]; [exact L|exfalso]. nra. }
set (w := fun t => sg o*(hh (u t) + vv (u t))). assert (W : B + w 0 <= w 1).
{ assert (Mo : (fun t => w t - B*t) 0 <= (fun t => w t - B*t) 1); [|cbv beta in Mo; lra]. apply (incr (fun t => w t - B*t) (fun t => Derive w t - B) 0 1 ltac:(lra)).
  - intros t Ht. destruct (Der t ltac:(lra)) as (l & Dl & _). apply (is_derive_minus w (fun t => B*t)); [apply Derive_correct; now exists l|auto_derive; [exact Logic.I|ring]].
  - intros t Ht. destruct (Der t Ht) as (l & Dl & _). apply (continuous_minus w (fun t => B*t)); [exact (der_cont _ _ _ Dl)|apply (ex_derive_continuous (fun t : R => B*t)); auto_derive; exact Logic.I].
  - intros t Ht. destruct (Der t ltac:(lra)) as (l & Dl & Bl). replace (Derive w t) with l by (symmetry; apply is_derive_unique; exact Dl). lra. }
unfold w in W. rewrite U0, U1 in W. destruct (Cx k) as (Cxk & _). destruct (Cy k) as (Cyk & _). assert (T0 := conf_strip _ Cxk). assert (T1 := conf_strip _ Cyk). assert (V0 := conf_v _ Cxk). assert (V1 := conf_v _ Cyk). apply Rabs_le_between in V0. apply Rabs_le_between in V1.
assert (Be : B = 4 + 2*(100/e)) by (unfold B; field; lra). destruct o; cbn [sg] in W; lra.
Qed.
End Two.
Lemma no_order (f : nat -> bool) x y : often f -> (forall k, fl (f k) (x k) (x (S k))) -> (forall k, fl (f k) (y k) (y (S k))) -> (forall k, conf (x k) /\ ~ N0 (x k)) -> (forall k, conf (y k) /\ ~ N0 (y k)) ->
  hh (x O) <= hh (y O) -> vv (x O) <= vv (y O) -> x O = y O.
Proof.
intros Of Fx Fy Cx Cy H V. destruct (Cx O) as (C0 & _). destruct (Cy O) as (C1 & _). assert (F0 : 0 < fst (x O)) by apply C0. assert (F1 : 0 < fst (y O)) by apply C1.
destruct (Req_dec (hh (x O)) (hh (y O))) as [Eh|Nh]; [destruct (Req_dec (vv (x O)) (vv (y O))) as [Ev|Nv]; [now apply hv_inj|]|]; exfalso.
all: destruct (seg_inc e He (hh (x O)) (vv (x O)) (hh (y O)) (vv (y O)) (conf_strip _ C0) (conf_strip _ C1) ltac:(lra) ltac:(lra) ltac:(lra)) as (I & _); set (g := fun t => hv e (hh (x O) + t*(hh (y O) - hh (x O))) (vv (x O) + t*(vv (y O) - vv (x O)))) in *.
all: assert (g0 : g 0 = x O) by (unfold g; rewrite !Rmult_0_l, !Rplus_0_r; now apply hv_of); assert (g1 : g 1 = y O) by (unfold g; rewrite !Rmult_1_l; replace (hh (x O) + (hh (y O) - hh (x O))) with (hh (y O)) by ring; replace (vv (x O) + (vv (y O) - vv (x O))) with (vv (y O)) by ring; now apply hv_of).
all: assert (Fl := one_step f x y Fx Fy Cx Cy true g O I g0 g1); set (G := fun t => nx (f O) (g t)); assert (G0 : G 0 = x 1%nat) by (unfold G; rewrite g0; apply nx_eq, Fx); assert (G1 : G 1 = y 1%nat) by (unfold G; rewrite g1; apply nx_eq, Fy).
all: assert (Der : forall t, 0 <= t <= 1 -> exists p q, is_derive (fun t => hh (G t)) t p /\ is_derive (fun t => vv (G t)) t q /\ 0 < sg (turn (f O) true)*p /\ 0 < sg (turn (f O) true)*q) by
  (intros t Ht; destruct (I t Ht) as (_ & a & b & Hi); destruct (next_at e He (f O) true g 0 1 t I Ht (Fl t Ht) a b Hi) as (DG & a' & b' & (K1 & K2 & _) & P1 & P2 & _); exists (dh (G t) a' b'), (dv (G t) a' b'); split; [now apply d_hh; [apply DG| |]|]; split; [now apply d_vv; [apply DG| |]|]; auto).
all: assert (Of' : often (fun k => f (S k))) by (intros n; destruct (Of (S n)) as (k & Lk & Ek); exists (pred k); split; [lia|]; replace (S (pred k)) with k by lia; exact Ek).
all: assert (Sh : 0 < sg (turn (f O) true)*(hh (y 1%nat) - hh (x 1%nat))) by
  (rewrite <- G0, <- G1; assert (T := strict (fun t => sg (turn (f O) true)*hh (G t)) (fun t => sg (turn (f O) true)*Derive (fun t => hh (G t)) t)); cbv beta in T; rewrite Rmult_minus_distr_l; apply Rlt_Rminus; apply T;
   [intros t Ht; destruct (Der t Ht) as (p & q & D1 & _); apply (is_derive_scal (fun t => hh (G t))); apply Derive_correct; now exists p|intros t Ht; destruct (Der t Ht) as (p & q & D1 & _ & P1 & _); replace (Derive (fun t => hh (G t)) t) with p by (symmetry; apply is_derive_unique; exact D1); exact P1]).
all: assert (Sv : 0 < sg (turn (f O) true)*(vv (y 1%nat) - vv (x 1%nat))) by
  (rewrite <- G0, <- G1; assert (T := strict (fun t => sg (turn (f O) true)*vv (G t)) (fun t => sg (turn (f O) true)*Derive (fun t => vv (G t)) t)); cbv beta in T; rewrite Rmult_minus_distr_l; apply Rlt_Rminus; apply T;
   [intros t Ht; destruct (Der t Ht) as (p & q & _ & D1 & _); apply (is_derive_scal (fun t => vv (G t))); apply Derive_correct; now exists q|intros t Ht; destruct (Der t Ht) as (p & q & _ & D1 & _ & P1); replace (Derive (fun t => vv (G t)) t) with q by (symmetry; apply is_derive_unique; exact D1); exact P1]).
all: destruct (f O); cbn [turn negb sg] in Sh, Sv;
  [apply (no_strict (fun k => f (S k)) (fun k => x (S k)) (fun k => y (S k)) Of' (fun k => Fx (S k)) (fun k => Fy (S k)) (fun k => Cx (S k)) (fun k => Cy (S k))); lra
  |apply (no_strict (fun k => f (S k)) (fun k => y (S k)) (fun k => x (S k)) Of' (fun k => Fy (S k)) (fun k => Fx (S k)) (fun k => Cy (S k)) (fun k => Cx (S k))); lra].
Qed.

(* ---------- the states after k hits ---------- *)
Fixpoint ork (f : nat -> bool) (k : nat) (z : state) : state := match k with O => z | S k => nx (f k) (ork f k z) end.
Lemma path_det l : forall x a b, path l x a -> path l x b -> a = b.
Proof. induction l as [|s l IH]; intros x a b H K; cbn [Exist.path] in *; [congruence|]. destruct H as (x1 & H1 & H2). destruct K as (x2 & K1 & K2). rewrite (fl_fl e s x _ _ H1 K1) in H2. exact (IH x2 a b H2 K2). Qed.
Lemma ork_path f z : (forall n, exists v, path (pre f n) z v) -> forall k, path (pre f k) z (ork f k z) /\ fl (f k) (ork f k z) (ork f (S k) z).
Proof.
intros H. assert (A : forall k, path (pre f k) z (ork f k z)).
{ induction k as [|k IH]; [reflexivity|]. destruct (H (S k)) as (v & P). rewrite pre_S in P. apply (path_app e He) in P. destruct P as (m & P1 & (v' & P2 & _)). rewrite (path_det _ _ _ _ P1 IH) in P2. rewrite pre_S. apply (path_app e He). exists (ork f k z). split; [exact IH|]. exists (ork f (S k) z). split; [exact (nx_ok e _ _ _ P2)|reflexivity]. }
intros k. split; [apply A|]. destruct (H (S k)) as (v & P). rewrite pre_S in P. apply (path_app e He) in P. destruct P as (m & P1 & (v' & P2 & _)). rewrite (path_det _ _ _ _ P1 (A k)) in P2. exact (nx_ok e _ _ _ P2).
Qed.
Lemma bi_rev fut pas z : bi fut pas z -> bi pas fut (Rv z).
Proof. intros (Dz & H). split; [now apply Rv_D|]. intros n. destruct (H n) as (A & B). split; [exact B|]. now rewrite Rv_Rv. Qed.
Lemma ork_conf fut pas z : often fut -> often pas -> bi fut pas z -> forall k, conf (ork fut k z) /\ ~ N0 (ork fut k z).
Proof.
intros Of Op (Dz & H) k. assert (OP := ork_path fut z (fun n => proj1 (H n))). destruct (Op O) as (j & _ & Ej). destruct (Of k) as (m & Lm & Em).
destruct (proj2 (H (S j))) as (v & Pv). assert (Dv := path_D e _ _ v (Rv_D e z Dz) Pv). assert (P1 := path_rev e He _ _ v (Rv_D e z Dz) Pv). rewrite Rv_Rv in P1.
destruct (proj1 (H (S m))) as (v' & P2). rewrite (pre_split fut k (S m) ltac:(lia)) in P2. apply (path_app e He) in P2. destruct P2 as (q & Q1 & P2). rewrite (path_det _ _ _ _ Q1 (proj1 (OP k))) in P2.
apply (conf_mid e He (List.rev (pre pas (S j)) ++ pre fut k) (map fut (seq k (S m-k))) (Rv v) (ork fut k z) v' (Rv_D e v Dv)).
- apply (path_app e He). exists z. split; [exact P1|apply OP]. - exact P2.
- apply in_or_app. left. apply -> in_rev. apply (pre_in pas (S j) j); [lia|exact Ej]. - rewrite <- Em. apply in_map, in_seq. lia.
Qed.
Lemma bi_order fut pas z z' : often fut -> often pas -> bi fut pas z -> bi fut pas z' -> hh z <= hh z' -> vv z <= vv z' -> z = z'.
Proof.
intros Of Op Bz Bz' H V. exact (no_order fut (fun k => ork fut k z) (fun k => ork fut k z') Of (fun k => proj2 (ork_path fut z (fun n => proj1 (proj2 Bz n)) k)) (fun k => proj2 (ork_path fut z' (fun n => proj1 (proj2 Bz' n)) k))
  (ork_conf fut pas z Of Op Bz) (ork_conf fut pas z' Of Op Bz') H V).
Qed.
Lemma Rv_hh x : hh (Rv x) = hh x. Proof. unfold Deriv.hh, Rv. cbn [fst snd]. f_equal. field. Qed.
Lemma Rv_vv x : vv (Rv x) = - vv x. Proof. unfold vv, Rv. cbn [fst snd]. unfold Rdiv. ring. Qed.
Theorem bi_unique fut pas z z' : often fut -> often pas -> bi fut pas z -> bi fut pas z' -> z = z'.
Proof.
intros Of Op Bz Bz'. assert (R1 := bi_rev _ _ _ Bz). assert (R2 := bi_rev _ _ _ Bz').
assert (Inj : Rv z = Rv z' -> z = z') by (intros E; rewrite <- (Rv_Rv z), <- (Rv_Rv z'); now rewrite E).
destruct (Rle_dec (hh z) (hh z')) as [L1|L1]; destruct (Rle_dec (vv z) (vv z')) as [L2|L2].
- exact (bi_order fut pas z z' Of Op Bz Bz' L1 L2).
- apply Inj. apply (bi_order pas fut _ _ Op Of R1 R2); [now rewrite !Rv_hh|rewrite !Rv_vv; lra].
- apply Inj. symmetry. apply (bi_order pas fut _ _ Op Of R2 R1); [rewrite !Rv_hh; lra|rewrite !Rv_vv; lra].
- symmetry. apply (bi_order fut pas z' z Of Op Bz' Bz); lra.
Qed.
End Uniq.
