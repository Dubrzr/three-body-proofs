(* Theorem 2, for every charge Z >= 2 and every energy E < 0. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Run Rev Open Alg Var Grow Deriv Curve Exist Limit Uniq Omega Phys Matrix Chain Flight Statement Atom One Scale Bound Flights Final. Open Scope R_scope.

Lemma changes_chg l : changes l = chg l. Proof. induction l as [|s l IH]; [reflexivity|]. cbn [changes chg]. now rewrite IH. Qed.

Section Two.
Variables Z E : R.
Hypothesis HZ : 2 <= Z. Hypothesis HE : E < 0.
Notation k := (kk0 Z E). Notation n := (nn0 Z E). Notation e := (1/Z).
Let kp : 0 < k := kp Z E HZ HE. Let np : 0 < n := np Z E HZ HE. Let He : 0 < e <= 1/2 := ee Z HZ.
Lemma kn3 : k^3*n^2 = Z. Proof. exact (k3n2 Z E HZ HE). Qed.
Lemma kn2 : k^2*n^2 = -E. Proof. exact (k2n2 Z E HZ HE). Qed.
Definition Ph (x : state) : R*R := (k*fst (ph x), k*n*snd (ph x)).
Definition St (X : R*R) : state := stp (/k*fst X, /k*/n*snd X).
Lemma Ph_St X : 0 < fst X -> Ph (St X) = X.
Proof. assert (K := kp). assert (N := np). intros H. unfold Ph, St. rewrite ph_stp by (cbn [fst]; apply Rmult_lt_0_compat; [now apply Rinv_0_lt_compat|exact H]). destruct X as [r v]; cbn [fst snd]. f_equal; field; lra. Qed.
Lemma St_Ph x : 0 < fst x -> St (Ph x) = x.
Proof. assert (K := kp). assert (N := np). intros H. unfold Ph, St. cbn [fst snd]. replace (/k*(k*fst (ph x)), /k*/n*(k*n*snd (ph x))) with (ph x) by (destruct (ph x); cbn [fst snd]; f_equal; field; lra). now apply stp_ph. Qed.
Lemma Ph_pos x : 0 < fst x -> 0 < fst (Ph x). Proof. intros H. unfold Ph, ph; cbn [fst]. apply Rmult_lt_0_compat; [exact kp|now apply pow_lt]. Qed.
Lemma fl_to s X X' : flight Z 1 E s X X' -> D e (St X) /\ fl e s (St X) (St X') /\ 0 < fst X /\ 0 < fst X'.
Proof.
assert (K := kp). assert (N := np). intros F. assert (Q := flight_scale _ _ _ (/k) (/n) s X X' (Rinv_0_lt_compat _ K) (Rinv_0_lt_compat _ N) F).
assert (a : (/k)^3*(/n)^2 = /Z) by (transitivity (/(k^3*n^2)); [field; lra|now rewrite kn3]). assert (b : (/k)^2*(/n)^2 = /(-E)) by (transitivity (/(k^2*n^2)); [field; lra|now rewrite kn2]). rewrite a, b in Q.
replace (Z*/Z) with 1 in Q by (field; lra). replace (1*/Z) with e in Q by (field; lra). replace (E*/(-E)) with (-1) in Q by (field; lra). destruct (to_arc e He s _ _ Q) as (D1 & F1 & p1 & p2). cbn [fst] in p1, p2. split; [exact D1|]. split; [exact F1|].
split; [apply (Rmult_lt_reg_l (/k)); [now apply Rinv_0_lt_compat|]; rewrite Rmult_0_r; exact p1|apply (Rmult_lt_reg_l (/k)); [now apply Rinv_0_lt_compat|]; rewrite Rmult_0_r; exact p2].
Qed.
Lemma fl_of s x x' : D e x -> fl e s x x' -> flight Z 1 E s (Ph x) (Ph x').
Proof.
intros Dx F. assert (Q := flight_scale _ _ _ k n s _ _ kp np (of_arc e He s x x' Dx F)). rewrite kn3, kn2 in Q. replace (1*Z) with Z in Q by ring. replace (e*Z) with 1 in Q by (field; lra). replace (-1*-E) with E in Q by ring. exact Q.
Qed.
Lemma ch_to l : forall X Y, l <> nil -> chain Z 1 E l X Y -> D e (St X) /\ 0 < fst X /\ 0 < fst Y /\ path e l (St X) (St Y).
Proof.
induction l as [|s l IH]; intros X Y N C; [contradiction|]. cbn [chain] in C. destruct C as (X1 & F & C). destruct (fl_to s X X1 F) as (D1 & F1 & p1 & p2). split; [exact D1|]. split; [exact p1|]. destruct l as [|s' l].
- cbn [chain] in C. subst X1. split; [exact p2|]. cbn [Exist.path]. now exists (St Y).
- destruct (IH X1 Y ltac:(discriminate) C) as (_ & _ & p3 & P). split; [exact p3|]. cbn [Exist.path]. exists (St X1). split; [exact F1|exact P].
Qed.
Lemma ch_of l : forall x y, D e x -> path e l x y -> chain Z 1 E l (Ph x) (Ph y).
Proof. induction l as [|s l IH]; intros x y Dx P; cbn [Exist.path chain] in *; [now rewrite P|]. destruct P as (x1 & F & P). exists (Ph x1). split; [now apply fl_of|]. apply IH; [exact (fl_D e s x x1 Dx F)|exact P]. Qed.
Lemma ch_one l X Y Y' : chain Z 1 E l X Y -> chain Z 1 E l X Y' -> Y = Y'.
Proof.
destruct l as [|s l]; [cbn; congruence|]. intros C C'. destruct (ch_to (s :: l) X Y ltac:(discriminate) C) as (_ & _ & p & P). destruct (ch_to (s :: l) X Y' ltac:(discriminate) C') as (_ & _ & p' & P'). rewrite <- (Ph_St Y p), <- (Ph_St Y' p'). f_equal. exact (path_det e _ _ _ _ P P').
Qed.
(* change of coordinates *)
Lemma St_curve g X a b : 0 < fst X -> curve g X a b -> cur (fun t => St (g t)) 0 (St X) (a/(2*k*fst (St X))) (snd X/(k*n)*(a/(2*k*fst (St X))) + fst (St X)*(b/(k*n))).
Proof.
assert (K := kp). assert (N := np). intros H (Eg & Da & Db). split; [now rewrite Eg|]. assert (q : 0 < /k*fst X) by (apply Rmult_lt_0_compat; [now apply Rinv_0_lt_compat|exact H]). assert (sq0 : 0 < sqrt (/k*fst X)) by (now apply sqrt_lt_R0).
unfold St at 2 3, stp, sta; cbn [fst snd]. assert (D1 : is_derive (fun t => sqrt (/k*fst (g t))) 0 (a/(2*k*sqrt (/k*fst X)))).
{ evar_last; [apply (is_derive_sqrt (fun t => /k*fst (g t)) 0 (/k*a)); [now apply is_derive_scal|rewrite Eg; exact q]|]. cbv beta. rewrite Eg. field. lra. }
split; [exact D1|]. evar_last; [exact (is_derive_mult (fun t => sqrt (/k*fst (g t))) (fun t => /k*/n*snd (g t)) 0 _ _ D1 (is_derive_scal _ 0 (/k*/n) _ Db) Rmult_comm)|]. unfold plus, mult; simpl. unfold mult; simpl. rewrite Eg. field. lra.
Qed.
Lemma Ph_curve G y a b : 0 < fst y -> cur G 0 y a b -> curve (fun t => Ph (G t)) (Ph y) (2*k*fst y*a) (k*n*(b/fst y - snd y*a/fst y^2)).
Proof.
intros H (Eg & Da & Db). split; [now rewrite Eg|]. assert (Ng : fst (G 0) <> 0) by (rewrite Eg; lra). unfold Ph, ph; cbn [fst snd]. split.
- evar_last; [exact (is_derive_scal _ 0 k _ (is_derive_pow _ 2 0 _ Da))|]. cbv beta. rewrite Eg. simpl. ring.
- evar_last; [exact (is_derive_scal _ 0 (k*n) _ (is_derive_div _ _ 0 _ _ Db Da Ng))|]. cbv beta. rewrite ?Eg. field. lra.
Qed.
Lemma qf_LH X a b : 0 < fst X -> let a' := a/(2*k*fst (St X)) in let b' := snd X/(k*n)*(a/(2*k*fst (St X))) + fst (St X)*(b/(k*n)) in
  (Z-3/10)*a + fst X^2*snd X*b = k^4*n^2*fst (St X)^4*dh e (St X) a' b' /\ b = k*n*dv (St X) a' b' /\ qf Z X a b = k^5*n^3*LH e (St X) a' b'.
Proof.
assert (K := kp). assert (N := np). intros H. cbv zeta. assert (q : 0 < /k*fst X) by (apply Rmult_lt_0_compat; [now apply Rinv_0_lt_compat|exact H]). set (r := sqrt (/k*fst X)). assert (rp : 0 < r) by (now apply sqrt_lt_R0). assert (Er : fst X = k*r^2) by (unfold r; rewrite (sq _ (Rlt_le _ _ q)); field; lra).
assert (Sf : fst (St X) = r) by reflexivity. assert (Ss : snd (St X) = r*(/k*/n*snd X)) by reflexivity.
assert (A1 : (Z-3/10)*a + fst X^2*snd X*b = k^4*n^2*fst (St X)^4*dh e (St X) (a/(2*k*fst (St X))) (snd X/(k*n)*(a/(2*k*fst (St X))) + fst (St X)*(b/(k*n)))).
{ unfold dh. rewrite Sf, Ss, Er. replace (Z-3/10) with (Z*(1-3/10*e)) by (field; lra). rewrite <- kn3 at 1. set (ka := 1-3/10*e). field. lra. }
assert (A2 : b = k*n*dv (St X) (a/(2*k*fst (St X))) (snd X/(k*n)*(a/(2*k*fst (St X))) + fst (St X)*(b/(k*n)))) by (unfold dv; rewrite Sf, Ss; field; lra).
split; [exact A1|]. split; [exact A2|]. unfold qf, LH. set (u1 := dh e _ _ _) in *. set (u2 := dv _ _ _) in *. transitivity ((k^4*n^2*fst (St X)^4*u1)*(k*n*u2)); [rewrite <- A1, <- A2; reflexivity|ring].
Qed.
Theorem two_matrix l X Y : chain Z 1 E l X Y -> exists m11 m12 m21 m22, m11*m22 - m12*m21 = 1 /\
     (forall g a b, curve g X a b -> exists G, (exists d, 0 < d /\ forall t, Rabs t < d -> chain Z 1 E l (g t) (G t)) /\ curve G Y (m11*a+m12*b) (m21*a+m22*b)) /\
     (forall a b, 0 <= (Z-3/10)*a + fst X^2*snd X*b -> 0 <= b -> (1+1/(10*Z))^(changes l)*qf Z X a b <= qf Z Y (m11*a+m12*b) (m21*a+m22*b)) /\
     (l <> nil -> X = Y -> exists L, L <> 0 /\ L + /L = m11 + m22 /\ (1+1/(10*Z))^(changes l) <= L^2).
Proof.
assert (K := kp). assert (N := np). intros C. destruct l as [|s0 l0].
- cbn [chain] in C. subst Y. exists 1, 0, 0, 1. split; [ring|]. split; [|split; [|intros H; contradiction]].
  + intros g a b Cg. exists g. split; [exists 1; split; [lra|reflexivity]|]. replace (1*a+0*b) with a by ring. replace (0*a+1*b) with b by ring. exact Cg.
  + intros a b _ _. cbn [changes pow]. replace (1*a+0*b) with a by ring. replace (0*a+1*b) with b by ring. lra.
- remember (s0 :: l0) as l eqn:El. assert (Nl : l <> nil) by (rewrite El; discriminate). clear El. destruct (ch_to l X Y Nl C) as (Dx & px & py & P). set (x := St X) in *. set (y := St Y) in *. assert (Dy : D e y) by exact (path_D e l x y Dx P).
  destruct (pathmat e He l x y Dx P) as (m11 & m12 & m21 & m22 & Det & Cu & Gr). assert (rx : 0 < fst x) by apply Dx. assert (ry : 0 < fst y) by apply Dy.
  set (v0 := snd X/(k*n)). set (N11 := fst y/fst x*(m11+m12*v0)). set (N12 := 2*fst y*fst x*m12/n). set (N21 := n/(2*fst x*fst y)*((m21+m22*v0) - snd y/fst y*(m11+m12*v0))). set (N22 := fst x/fst y*(m22 - snd y/fst y*m12)).
  set (pa := fun a : R => a/(2*k*fst x)). set (pb := fun a b : R => v0*(a/(2*k*fst x)) + fst x*(b/(k*n))).
  assert (J1 : forall a b, 2*k*fst y*(m11*pa a+m12*pb a b) = N11*a+N12*b) by (intros; unfold pa, pb, N11, N12; field; lra).
  assert (J2 : forall a b, k*n*((m21*pa a+m22*pb a b)/fst y - snd y*(m11*pa a+m12*pb a b)/fst y^2) = N21*a+N22*b) by (intros; unfold pa, pb, N21, N22; field; lra).
  exists N11, N12, N21, N22. split; [rewrite <- Det; unfold N11, N12, N21, N22; field; lra|]. split; [|split].
  + intros g a b Cg. assert (Cs := St_curve g X a b px Cg). fold x in Cs. fold v0 in Cs. change (cur (fun t => St (g t)) 0 x (pa a) (pb a b)) in Cs. destruct (Cu _ _ _ _ Cs) as (G & (d1 & dp1 & H1) & CG). exists (fun t => Ph (G t)).
    destruct (D_open e He x Dx) as (d2 & dp2 & H2). destruct Cs as (E0 & Da & Db). destruct (near_curve (fun t => St (g t)) 0 _ _ d2 Da Db dp2) as (d3 & dp3 & H3). destruct Cg as (Eg & Da' & Db'). destruct (cont_pos (fun t => fst (g t)) 0 (der_cont _ _ _ Da')) as (d4 & dp4 & H4); [rewrite Eg; exact px|].
    split.
    * exists (Rmin d1 (Rmin d3 d4)). split; [repeat apply Rmin_pos; lra|]. intros t Ht. assert (r1 := Rmin_l d1 (Rmin d3 d4)). assert (r2 := Rmin_r d1 (Rmin d3 d4)). assert (r3 := Rmin_l d3 d4). assert (r4 := Rmin_r d3 d4). assert (Et : t - 0 = t) by ring.
      rewrite <- (Ph_St (g t)) by (apply H4; rewrite Et; lra). apply ch_of; [apply H2; rewrite <- E0; apply H3; rewrite Et; lra|apply H1; rewrite Et; lra].
    * rewrite <- (Ph_St Y py). fold y. rewrite <- J1, <- J2. exact (Ph_curve G y _ _ ry CG).
  + intros a b H1 H2. destruct (qf_LH X a b px) as (q1 & q2 & q3). fold x v0 in q1, q2, q3. change (v0*(a/(2*k*fst x)) + fst x*(b/(k*n))) with (pb a b) in q1, q2, q3. change (a/(2*k*fst x)) with (pa a) in q1, q2, q3.
    assert (k1 : 0 < k^4*n^2*fst x^4) by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; now apply pow_lt|now apply pow_lt]). assert (k2 : 0 < k*n) by (now apply Rmult_lt_0_compat). assert (k3 : 0 < k^5*n^3) by (apply Rmult_lt_0_compat; now apply pow_lt).
    assert (d1 : 0 <= dh e x (pa a) (pb a b)) by (rewrite q1 in H1; nra). assert (d2 : 0 <= dv x (pa a) (pb a b)) by (rewrite q2 in H2; nra).
    destruct (qf_LH Y (N11*a+N12*b) (N21*a+N22*b) py) as (_ & _ & q4). fold y in q4. assert (i1 : (N11*a+N12*b)/(2*k*fst y) = m11*pa a+m12*pb a b) by (rewrite <- J1; field; lra). rewrite i1 in q4.
    assert (Wy : snd Y/(k*n) = snd y/fst y). { unfold y, St, stp, sta; cbn [fst snd]. assert (0 < sqrt (/k*fst Y)) by (apply sqrt_lt_R0, Rmult_lt_0_compat; [now apply Rinv_0_lt_compat|exact py]). field. lra. }
    assert (i2 : snd Y/(k*n)*(m11*pa a+m12*pb a b) + fst y*((N21*a+N22*b)/(k*n)) = m21*pa a+m22*pb a b) by (rewrite Wy, <- J2; field; lra). rewrite i2 in q4. rewrite q3, q4, changes_chg. replace (1+1/(10*Z)) with (1+e/10) by (field; lra).
    replace ((1+e/10)^chg l*(k^5*n^3*LH e x (pa a) (pb a b))) with (k^5*n^3*((1+e/10)^chg l*LH e x (pa a) (pb a b))) by ring. apply Rmult_le_compat_l; [lra|].
    destruct (Req_dec (dh e x (pa a) (pb a b)) 0) as [Zh|Zh]; [destruct (Req_dec (dv x (pa a) (pb a b)) 0) as [Zv|Zv]|].
    * (* no perturbation *) assert (b0 : b = 0) by (rewrite q2, Zv; ring). assert (a0 : a = 0). { rewrite Zh, b0 in q1. replace ((Z-3/10)*a + fst X^2*snd X*0) with ((Z-3/10)*a) in q1 by ring. rewrite Rmult_0_r in q1. apply Rmult_integral in q1. destruct q1; lra. }
      assert (z1 : pa a = 0) by (unfold pa; rewrite a0; field; lra). assert (z2 : pb a b = 0) by (unfold pb; rewrite a0, b0; field; lra). rewrite z1, z2. right. unfold LH, dh, dv, Rdiv. ring.
    * apply (Gr (pa a) (pb a b) d1 d2). right. lra.
    * apply (Gr (pa a) (pb a b) d1 d2). left. lra.
  + intros _ EXY. assert (Exy : x = y) by (unfold x, y; now rewrite EXY). rewrite <- Exy in Gr. destruct (closed e He l x m11 m12 m21 m22 Dx Nl Det Gr) as (L & L1 & L2 & L3). exists L. split; [intros L0; rewrite L0, Rmult_0_r in L1; lra|]. split.
    * rewrite L2. assert (Wx : v0 = snd x/fst x). { unfold v0, x, St, stp, sta; cbn [fst snd]. assert (0 < sqrt (/k*fst X)) by (apply sqrt_lt_R0, Rmult_lt_0_compat; [now apply Rinv_0_lt_compat|exact px]). field. lra. } unfold N11, N22. rewrite <- Exy, Wx. field. lra.
    * rewrite changes_chg. replace (1+1/(10*Z)) with (1+e/10) by (field; lra). exact L3.
Qed.
Lemma two_flights c R1 R2 T : both c -> helium Z E R1 R2 -> hits c R1 R2 T -> forall j, flight Z 1 E (Bool.eqb (c j) (c (j+1)%Z)) (at_hit c R1 R2 T j) (at_hit c R1 R2 T (j+1)%Z).
Proof.
assert (K := kp). assert (N := np). intros Bo H I. assert (K' := Rinv_0_lt_compat _ K). assert (N' := Rinv_0_lt_compat _ N). assert (Mo := of_atom Z E HZ HE R1 R2 H). assert (Hi := hits_scale c _ _ R1 R2 T K' N' I).
set (r1 := sc (/k) (/n) R1) in *. set (r2 := sc (/k) (/n) R2) in *. set (T' := fun j => T j/(/n)) in *. assert (Hh := hopk e He c r1 r2 T' Mo Hi Bo).
assert (Key : forall j, XX c r1 r2 T' j = St (at_hit c R1 R2 T j) /\ 0 < fst (at_hit c R1 R2 T j)).
{ intros j. destruct H as (_ & P & N1 & N2 & _). destruct I as (_ & _ & Hz). specialize (Hz j). destruct (P (T j)) as (p1 & p2 & p3). assert (Et : /n*T' j = T j) by (unfold T'; field; lra). unfold XX, at_hit. destruct (c j); cbn [fst].
  - assert (q : 0 < R2 (T j)) by lra. split; [|exact q]. unfold St, stp; cbn [fst snd]. unfold r2. rewrite Dsc by (rewrite Et; apply (N2 _ q)). unfold sc. rewrite Et. f_equal. ring.
  - assert (q : 0 < R1 (T j)) by lra. split; [|exact q]. unfold St, stp; cbn [fst snd]. unfold r1. rewrite Dsc by (rewrite Et; apply (N1 _ q)). unfold sc. rewrite Et. f_equal. ring. }
intros j. destruct (Hh j) as (Dx & _ & _ & _ & _ & _ & _ & F). destruct (Key j) as (e1 & q1). destruct (Key (j+1)%Z) as (e2 & q2). rewrite <- (Ph_St _ q1), <- (Ph_St _ q2), <- e1, <- e2. now apply fl_of.
Qed.
End Two.

Theorem main2 : theorem2.
Proof.
intros Z E HZ HE. split; [|split].
- intros c R1 R2 T Bo H I j. exact (two_flights Z E HZ HE c R1 R2 T Bo H I j).
- intros l x y y' C C'. exact (ch_one Z E HZ HE l x y y' C C').
- intros l x y C. exact (two_matrix Z E HZ HE l x y C).
Qed.
Print Assumptions main2.
