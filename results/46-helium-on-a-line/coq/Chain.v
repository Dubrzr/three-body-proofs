(* Chains of flights : growth of perturbations, and the multipliers of a closed chain. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Bar Bar2 Rev Open Alg Var Grow Deriv Curve Exist Omega Phys Matrix. Open Scope R_scope.

Lemma eig_pos al be ga de ka : 0 < al -> 0 < be -> 0 < ga -> 0 < de -> al*de - be*ga = 1 -> (forall x y, 0 < x -> 0 < y -> ka*(x*y) <= (al*x+be*y)*(ga*x+de*y)) -> exists L, 1 < L /\ L + /L = al + de /\ ka <= L^2.
Proof.
intros a b g d Det H. set (t := al+de). assert (Ht : 4 < t^2) by (unfold t; assert (0 < be*ga) by (now apply Rmult_lt_0_compat); assert (0 <= (al-de)^2) by apply pow2_ge_0; nra). assert (tp : 0 < t) by (unfold t; lra). set (s := sqrt (t^2-4)). assert (sp : 0 < s) by (apply sqrt_lt_R0; lra).
assert (s2 : s^2 = t^2-4) by (apply Phys.sq; lra). set (L := (t+s)/2). assert (Lp : 0 < L) by (unfold L; lra). assert (Le : L*L = t*L - 1) by (unfold L; nra).
assert (sb : Rabs (al-de) < s). { destruct (Rlt_le_dec (Rabs (al-de)) s) as [Q|Q]; [exact Q|exfalso]. assert (0 <= Rabs (al-de)) by apply Rabs_pos. assert (E : Rabs (al-de)^2 = (al-de)^2) by (apply pow2_abs). assert (s^2 <= Rabs (al-de)^2) by (apply pow_incr; lra). assert (0 < be*ga) by (now apply Rmult_lt_0_compat). unfold t in s2. nra. }
apply Rabs_def2 in sb. set (y := L-al). assert (yp : 0 < y) by (unfold y, L, t; lra). assert (G := H be y b yp).
assert (E1 : al*be+be*y = L*be) by (unfold y; ring). assert (E2 : ga*be+de*y = L*y) by (unfold y; replace (ga*be) with (al*de-1) by lra; replace (L*(L-al)) with (L*L - al*L) by ring; rewrite Le; unfold t; ring). rewrite E1, E2 in G.
assert (xy : 0 < be*y) by (now apply Rmult_lt_0_compat). assert (L1 : 1 < L) by (unfold L; assert (2 < t) by nra; lra).
exists L. split; [exact L1|]. split; [apply (Rmult_eq_reg_r L); [|lra]; rewrite Rmult_plus_distr_r, Rinv_l by lra; fold t; lra|]. apply (Rmult_le_reg_r (be*y)); [exact xy|]. replace (L^2*(be*y)) with (L*be*(L*y)) by ring. exact G.
Qed.
Lemma eig (o : bool) al be ga de ka : 0 < sg o*al -> 0 < sg o*be -> 0 < sg o*ga -> 0 < sg o*de -> al*de - be*ga = 1 -> (forall x y, 0 < x -> 0 < y -> ka*(x*y) <= (al*x+be*y)*(ga*x+de*y)) -> exists L, 1 < sg o*L /\ L + /L = al + de /\ ka <= L^2.
Proof.
destruct o; cbn [sg]; rewrite ?Rmult_1_l; intros a b g d Det H; [destruct (eig_pos al be ga de ka a b g d Det H) as (L & L1 & L2 & L3); exists L; rewrite Rmult_1_l; auto|].
destruct (eig_pos (-al) (-be) (-ga) (-de) ka ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)) as (L & L1 & L2 & L3); [rewrite <- Det; ring|intros x y Hx Hy; eapply Rle_trans; [exact (H x y Hx Hy)|right; ring]|]. exists (-L). split; [lra|]. split; [rewrite Rinv_opp; lra|replace ((-L)^2) with (L^2) by ring; exact L3].
Qed.

Section Chain.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation D := (D e). Notation fl := (fl e). Notation path := (path e). Notation nx := (nx e).
Notation dh := (dh e). Notation LH := (LH e).

Definition fac (s : bool) := if s then 1 else 1+e/10.
Lemma cone1 s x x' m11 m12 m21 m22 : D x -> fl s x x' -> (forall g G t0 a b, cur g t0 x a b -> (exists d, 0 < d /\ forall t, Rabs (t-t0) < d -> fl s (g t) (G t)) -> cur G t0 x' (m11*a+m12*b) (m21*a+m22*b)) ->
  forall a b, 0 <= dh x a b -> 0 <= dv x a b -> 0 < dh x a b \/ 0 < dv x a b -> 0 < sg s*dh x' (m11*a+m12*b) (m21*a+m22*b) /\ 0 < sg s*dv x' (m11*a+m12*b) (m21*a+m22*b) /\ fac s*LH x a b <= LH x' (m11*a+m12*b) (m21*a+m22*b).
Proof.
intros Dx F HM a b H1 H2 H3. set (g := fun t : R => (fst x+t*a, snd x+t*b)). assert (Cg : cur g 0 x a b).
{ split; [unfold g; rewrite !Rmult_0_l, !Rplus_0_r; now destruct x|]. unfold g; cbn [fst snd]. split; (auto_derive; [exact I|ring]). }
assert (N : exists d, 0 < d /\ forall t, Rabs (t-0) < d -> fl s (g t) (nx s (g t))).
{ destruct (open_fl e He s x x' Dx F 1 ltac:(lra)) as (d & dp & Hd). destruct Cg as (Eg & Da & Db). destruct (near_curve g 0 a b d Da Db dp) as (d' & dp' & Hd'). exists d'. split; [exact dp'|]. intros t Ht. specialize (Hd' t Ht). rewrite Eg in Hd'. destruct (Hd (g t) Hd') as (_ & y & Fy & _). exact (nx_ok e s (g t) y Fy). }
destruct (HM g (fun t => nx s (g t)) 0 a b Cg N) as (EG & D1 & D2). destruct Cg as (Eg & Da & Db). assert (Dx' : D (g 0)) by (rewrite Eg; exact Dx). rewrite <- Eg in H1, H2, H3.
destruct s; cbn [Curve.fl] in N; cbn [sg fac].
- destruct (dS e He g (fun t => nx true (g t)) 0 a b Dx' Da Db N H1 H2 H3) as (a' & b' & D1' & D2' & P1 & P2 & P3). rewrite <- (is_derive_unique _ _ _ D1'), (is_derive_unique _ _ _ D1) in P1, P2, P3. rewrite <- (is_derive_unique _ _ _ D2'), (is_derive_unique _ _ _ D2) in P1, P2, P3. cbv beta in P1, P2, P3. rewrite EG in P1, P2, P3. rewrite Eg in P3. rewrite !Rmult_1_l. auto.
- destruct (dX e He g (fun t => nx false (g t)) 0 a b Dx' Da Db N H1 H2 H3) as (a' & b' & D1' & D2' & P1 & P2 & P3). rewrite <- (is_derive_unique _ _ _ D1'), (is_derive_unique _ _ _ D1) in P1, P2, P3. rewrite <- (is_derive_unique _ _ _ D2'), (is_derive_unique _ _ _ D2) in P1, P2, P3. cbv beta in P1, P2, P3. rewrite EG in P1, P2, P3. rewrite Eg in P3. split; [lra|]. split; [lra|exact P3].
Qed.
(* number of changes of electron *)
Fixpoint chg (l : list bool) : nat := match l with nil => O | s :: l => if s then chg l else S (chg l) end.
Fixpoint sgl (l : list bool) : bool := match l with nil => true | s :: l => Bool.eqb s (sgl l) end.
Lemma sg_mul s o : sg (Bool.eqb s o) = sg s*sg o. Proof. destruct s, o; cbn; ring. Qed.
Lemma fac_chg s l : fac s*(1+e/10)^(chg l) = (1+e/10)^(chg (s :: l)). Proof. destruct s; cbn [fac chg pow]; ring. Qed.
Lemma dh_lin x s a b : dh x (s*a) (s*b) = s*dh x a b. Proof. unfold Deriv.dh, Rdiv. ring. Qed.
Lemma dv_lin x s a b : dv x (s*a) (s*b) = s*dv x a b. Proof. unfold dv, Rdiv. ring. Qed.
Lemma LH_sg x s a b : LH x (sg s*a) (sg s*b) = LH x a b. Proof. unfold Deriv.LH. rewrite dh_lin, dv_lin. destruct s; cbn [sg]; ring. Qed.
Theorem pathmat l : forall x y, D x -> path l x y -> exists m11 m12 m21 m22, m11*m22 - m12*m21 = 1 /\
  (forall g t0 a b, cur g t0 x a b -> exists G, (exists d, 0 < d /\ forall t, Rabs (t-t0) < d -> path l (g t) (G t)) /\ cur G t0 y (m11*a+m12*b) (m21*a+m22*b)) /\
  (forall a b, 0 <= dh x a b -> 0 <= dv x a b -> 0 < dh x a b \/ 0 < dv x a b -> (1+e/10)^(chg l)*LH x a b <= LH y (m11*a+m12*b) (m21*a+m22*b) /\
     (l <> nil \/ (0 < dh x a b /\ 0 < dv x a b) -> 0 < sg (sgl l)*dh y (m11*a+m12*b) (m21*a+m22*b) /\ 0 < sg (sgl l)*dv y (m11*a+m12*b) (m21*a+m22*b))).
Proof.
induction l as [|s l IH]; intros x y Dx P; cbn [Exist.path] in P.
- subst y. exists 1, 0, 0, 1. split; [ring|]. assert (E1 : forall a b, 1*a+0*b = a) by (intros; ring). assert (E2 : forall a b, 0*a+1*b = b) by (intros; ring). split.
  + intros g t0 a b Cg. exists g. rewrite E1, E2. split; [exists 1; split; [lra|reflexivity]|exact Cg].
  + intros a b _ _ _. rewrite E1, E2. cbn [sgl sg chg pow]. rewrite !Rmult_1_l. split; [lra|]. intros [N|H]; [contradiction|exact H].
- destruct P as (x1 & F & P). assert (Dx1 := fl_D e s x x1 Dx F). destruct (mat e He s x x1 Dx F) as (p11 & p12 & p21 & p22 & Dp & Cp). destruct (IH x1 y Dx1 P) as (q11 & q12 & q21 & q22 & Dq & Cq & Kq). assert (Kp := cone1 s x x1 p11 p12 p21 p22 Dx F Cp).
  exists (q11*p11+q12*p21), (q11*p12+q12*p22), (q21*p11+q22*p21), (q21*p12+q22*p22). split; [transitivity ((q11*q22-q12*q21)*(p11*p22-p12*p21)); [ring|rewrite Dp, Dq; ring]|].
  assert (E1 : forall a b, (q11*p11+q12*p21)*a+(q11*p12+q12*p22)*b = q11*(p11*a+p12*b)+q12*(p21*a+p22*b)) by (intros; ring). assert (E2 : forall a b, (q21*p11+q22*p21)*a+(q21*p12+q22*p22)*b = q21*(p11*a+p12*b)+q22*(p21*a+p22*b)) by (intros; ring).
  split.
  + intros g t0 a b Cg. assert (N : exists d, 0 < d /\ forall t, Rabs (t-t0) < d -> fl s (g t) (nx s (g t))).
    { destruct (open_fl e He s x x1 Dx F 1 ltac:(lra)) as (d & dp & Hd). destruct Cg as (Eg & Da & Db). destruct (near_curve g t0 a b d Da Db dp) as (d' & dp' & Hd'). exists d'. split; [exact dp'|]. intros t Ht. specialize (Hd' t Ht). rewrite Eg in Hd'. destruct (Hd (g t) Hd') as (_ & w & Fw & _). exact (nx_ok e s (g t) w Fw). }
    assert (C1 := Cp g (fun t => nx s (g t)) t0 a b Cg N). destruct (Cq _ _ _ _ C1) as (G & (d2 & dp2 & H2) & CG). destruct N as (d1 & dp1 & H1). exists G. rewrite E1, E2. split; [|exact CG]. exists (Rmin d1 d2). split; [now apply Rmin_pos|]. intros t Ht. assert (r1 := Rmin_l d1 d2). assert (r2 := Rmin_r d1 d2). cbn [Exist.path]. exists (nx s (g t)). split; [apply H1; lra|apply H2; lra].
  + intros a b H1 H2 H3. destruct (Kp a b H1 H2 H3) as (K1 & K2 & K3). set (a1 := p11*a+p12*b) in *. set (b1 := p21*a+p22*b) in *.
    destruct (Kq (sg s*a1) (sg s*b1)) as (J3 & J); [rewrite dh_lin; lra|rewrite dv_lin; lra|left; rewrite dh_lin; lra|]. destruct J as (J1 & J2); [right; rewrite dh_lin, dv_lin; lra|].
    replace (q11*(sg s*a1)+q12*(sg s*b1)) with (sg s*(q11*a1+q12*b1)) in J1, J2, J3 by ring. replace (q21*(sg s*a1)+q22*(sg s*b1)) with (sg s*(q21*a1+q22*b1)) in J1, J2, J3 by ring. rewrite dh_lin in J1. rewrite dv_lin in J2. rewrite !LH_sg in J3.
    rewrite E1, E2. fold a1 b1. cbn [sgl]. rewrite sg_mul. split; [|intros _; split; lra]. rewrite <- fac_chg. assert (0 < (1+e/10)^(chg l)) by (apply pow_lt; lra).
    eapply Rle_trans; [|exact J3]. replace (fac s*(1+e/10)^(chg l)*LH x a b) with ((1+e/10)^(chg l)*(fac s*LH x a b)) by ring. apply Rmult_le_compat_l; [lra|exact K3].
Qed.
(* a closed chain is hyperbolic *)
Theorem closed l x m11 m12 m21 m22 : D x -> l <> nil -> m11*m22 - m12*m21 = 1 ->
  (forall a b, 0 <= dh x a b -> 0 <= dv x a b -> 0 < dh x a b \/ 0 < dv x a b -> (1+e/10)^(chg l)*LH x a b <= LH x (m11*a+m12*b) (m21*a+m22*b) /\
     (l <> nil \/ (0 < dh x a b /\ 0 < dv x a b) -> 0 < sg (sgl l)*dh x (m11*a+m12*b) (m21*a+m22*b) /\ 0 < sg (sgl l)*dv x (m11*a+m12*b) (m21*a+m22*b))) ->
  exists L, 1 < sg (sgl l)*L /\ L + /L = m11 + m22 /\ (1+e/10)^(chg l) <= L^2.
Proof.
intros Dx Nl Det K. destruct Dx as (rp & _). set (r := fst x) in *. set (w := snd x). set (ka := 1-3/10*e). assert (kp : 0 < ka) by (unfold ka; lra). assert (r4 : 0 < r^4) by (now apply pow_lt).
(* the vectors with (dh,dv) = (1,0) and (0,1) *)
set (a1 := r^3/(2*ka)). set (b1 := w*r^2/(2*ka)). set (a2 := - w*r^2/(2*ka)). set (b2 := - r*(w^2/2-ka)/ka).
assert (h1 : dh x a1 b1 = 1) by (unfold Deriv.dh; fold r w ka; unfold a1, b1; field; lra). assert (v1 : dv x a1 b1 = 0) by (unfold dv; fold r w; unfold a1, b1; field; lra). assert (h2 : dh x a2 b2 = 0) by (unfold Deriv.dh; fold r w ka; unfold a2, b2; field; lra). assert (v2 : dv x a2 b2 = 1) by (unfold dv; fold r w; unfold a2, b2; field; lra).
set (M1 := fun a b => m11*a+m12*b) in *. set (M2 := fun a b => m21*a+m22*b) in *. set (al := dh x (M1 a1 b1) (M2 a1 b1)). set (be := dh x (M1 a2 b2) (M2 a2 b2)). set (ga := dv x (M1 a1 b1) (M2 a1 b1)). set (de := dv x (M1 a2 b2) (M2 a2 b2)).
assert (Lh : forall x1 y1, dh x (M1 (x1*a1+y1*a2) (x1*b1+y1*b2)) (M2 (x1*a1+y1*a2) (x1*b1+y1*b2)) = al*x1+be*y1) by (intros; unfold al, be, Deriv.dh, M1, M2, Rdiv; ring). assert (Lv : forall x1 y1, dv x (M1 (x1*a1+y1*a2) (x1*b1+y1*b2)) (M2 (x1*a1+y1*a2) (x1*b1+y1*b2)) = ga*x1+de*y1) by (intros; unfold ga, de, dv, M1, M2, Rdiv; ring).
assert (Lh0 : forall x1 y1, dh x (x1*a1+y1*a2) (x1*b1+y1*b2) = x1) by (intros; transitivity (x1*dh x a1 b1 + y1*dh x a2 b2); [unfold Deriv.dh, Rdiv; ring|rewrite h1, h2; ring]). assert (Lv0 : forall x1 y1, dv x (x1*a1+y1*a2) (x1*b1+y1*b2) = y1) by (intros; transitivity (x1*dv x a1 b1 + y1*dv x a2 b2); [unfold dv, Rdiv; ring|rewrite v1, v2; ring]).
destruct (proj2 (K a1 b1 ltac:(lra) ltac:(lra) ltac:(lra)) (or_introl Nl)) as (s1 & s3). destruct (proj2 (K a2 b2 ltac:(lra) ltac:(lra) ltac:(lra)) (or_introl Nl)) as (s2 & s4). cbv beta in s1, s2, s3, s4.
assert (Tr : al + de = m11 + m22) by (unfold al, de, Deriv.dh, dv, M1, M2; fold r w ka; unfold a1, b1, a2, b2; field; lra).
assert (Dt : al*de - be*ga = 1) by (rewrite <- Det; unfold al, be, ga, de, Deriv.dh, dv, M1, M2; fold r w ka; unfold a1, b1, a2, b2; field; lra).
destruct (eig (sgl l) al be ga de ((1+e/10)^(chg l)) s1 s2 s3 s4 Dt) as (L & L1 & L2 & L3).
{ intros x1 y1 Hx Hy. destruct (K (x1*a1+y1*a2) (x1*b1+y1*b2)) as (Q & _); [rewrite Lh0; lra|rewrite Lv0; lra|rewrite Lh0; lra|]. unfold Deriv.LH in Q. rewrite Lh0, Lv0 in Q. cbv beta in Q. fold (M1 (x1*a1+y1*a2) (x1*b1+y1*b2)) in Q. fold (M2 (x1*a1+y1*a2) (x1*b1+y1*b2)) in Q. rewrite Lh, Lv in Q. fold r in Q.
  apply (Rmult_le_reg_l (r^4)); [exact r4|]. replace (r^4*((1+e/10)^(chg l)*(x1*y1))) with ((1+e/10)^(chg l)*(r^4*x1*y1)) by ring. replace (r^4*((al*x1+be*y1)*(ga*x1+de*y1))) with (r^4*(al*x1+be*y1)*(ga*x1+de*y1)) by ring. exact Q. }
exists L. split; [exact L1|]. split; [now rewrite L2|exact L3].
Qed.
End Chain.
