(* Les departs circulaires lointains forment une suite de Cauchy, uniformement en la masse. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Speciale Limite23. Open Scope R_scope.
Section E.
Variable e : R. Hypothesis He : 0<e<1/2.
Notation Inv := (Inv e). Notation Inc := (Inc e). Notation sg := (sg e).
Definition D0 a m := St e (-a) 0 0 m.
Lemma D0_inc a m : 0<=a -> 0<m<=2 -> Inc (D0 a m).
Proof. intros a0 M. assert (R0: 0</(1+0)) by (apply Rinv_0_lt_compat; lra). pose proof (proj1 (Kr_ (/(1+0)) (-a) R0)) as K0. assert (W: 0<En e (-a) 0 0 m). { unfold En. assert (0<=4*m*Kr (/(1+0)) (-a)) by (apply Rmult_le_pos; lra). lra. }
 assert (J: Inv (D0 a m)) by (apply (St_inv e); lra). assert (W3: 0<D0 a m 3%nat). { unfold D0. cbn [St]. apply sqrt_lt_R0. apply Rmult_lt_0_compat; auto. pose proof (cm_ m M). lra. }
 split; auto. split. unfold D0. cbn [St]. lra. split. { unfold Hh,Bb. replace (D0 a m 4%nat) with 1 by (unfold D0; cbn [St]; ring). replace (D0 a m 1%nat) with 0 by reflexivity. unfold Rdiv. replace (2*(1-1)-((1-1)^2+0^2)*/Fh (D0 a m)) with 0 by ring. lra. }
 split; auto. unfold Lg. replace (D0 a m 1%nat) with 0 by reflexivity. rewrite Rmult_0_r,Rminus_0_r. apply Rmult_lt_0_compat; auto. Qed.
(* instant du passage a la hauteur -8 *)
Definition ici x T := 0<=T /\ mv x T 2%nat = -8 /\ (forall t, 0<=t<=T -> mv x t 2%nat<=-8).
Definition Tcx x := iota (ici x).
Lemma ici_u x T T' : Inc x -> ici x T -> ici x T' -> T = T'.
Proof. intros Ix [A1 [A2 A3]] [B1 [B2 B3]]. pose proof (sg0 e He) as S0. destruct (Rtotal_order T T') as [L|[L|L]]; auto; exfalso.
 - assert (M: 2*sg*(T'-T)<=mv x T' 2%nat-mv x T 2%nat). { apply (monte e He x T T' Ix). lra. intros t Ht. specialize (B3 t Ht). lra. } rewrite A2,B2 in M. assert (0<2*sg*(T'-T)) by (apply Rmult_lt_0_compat; lra). lra.
 - assert (M: 2*sg*(T-T')<=mv x T 2%nat-mv x T' 2%nat). { apply (monte e He x T' T Ix). lra. intros t Ht. specialize (A3 t Ht). lra. } rewrite A2,B2 in M. assert (0<2*sg*(T-T')) by (apply Rmult_lt_0_compat; lra). lra. Qed.
Lemma Tcx_ok x : Inc x -> x 2%nat<=-8 -> ici x (Tcx x) /\ Inc (mv x (Tcx x)).
Proof. intros Ix Hx. destruct (atteint e He x (-8) Ix Hx ltac:(lra)) as [T [T0 [T1 [T2 T3]]]]. assert (I: ici x T) by (split; auto).
 assert (C: ici x (Tcx x)). { unfold Tcx. apply (iota_correct (V:=R_CompleteNormedModule) (ici x)). exists T. split; auto. intros T' H'. now apply (ici_u x). } split; auto. now rewrite (ici_u x _ _ Ix C I). Qed.
(* vitesses bornees *)
Lemma vit y t : Inc (mv y t) -> mv y t 2%nat<=-2 -> Rabs (df (mv y t) 1%nat)<=9 /\ Rabs (df (mv y t) 4%nat)<=9.
Proof. intros Iy Hz. pose proof (pv_z e He _ 2 Iy ltac:(lra) ltac:(lra)) as [_ [P V]]. pose proof (F_z e He _ 2 Iy ltac:(lra) ltac:(lra)) as [F0 F1]. pose proof (Inc_b e _ Iy) as [V2 _]. destruct (proj1 Iy) as [Ur _]. replace (8/2^3) with 1 in * by field. replace (16/2^3) with 2 in * by field.
 cbn [df]. set (u := mv y t 4%nat) in *. set (p := mv y t 1%nat) in *. assert (U: 0<=u^2<=9). { split. apply pow2_ge_0. replace 9 with (3^2) by ring. apply pow_incr. lra. }
 split. { replace (u^3-u^2-4*mv y t 6%nat*mv y t 0%nat*mv y t 5%nat^3) with (u^2*(u-1-Fh (mv y t))). 2: { unfold Fh. replace (4*mv y t 6%nat*mv y t 0%nat*mv y t 5%nat^3) with (4*mv y t 6%nat*mv y t 0%nat*mv y t 5%nat^3*((mv y t 0%nat*u)*(mv y t 0%nat*u))) by (rewrite Ur; ring). ring. }
   replace 9 with (9*1) by ring. apply ab_m. rewrite Rabs_right; lra. apply Rabs_le. lra. }
 replace (-p*u^2) with (-(p*u^2)) by ring. rewrite Rabs_Ropp. replace 9 with (1*9) by ring. apply ab_m; auto. rewrite Rabs_right; lra. Qed.
Theorem croise y T d : Inc y -> y 2%nat<=-8 -> 0<=T -> (forall t, 0<=t<=T -> mv y t 2%nat<=-2) -> Rabs (mv y T 2%nat+8)<=d ->
 Rabs (mv y T 1%nat-mv y (Tcx y) 1%nat)<=5/sg*d /\ Rabs (mv y T 4%nat-mv y (Tcx y) 4%nat)<=5/sg*d /\ Rabs (T-Tcx y)<=d/(2*sg).
Proof. intros Iy Hy T0 Hz Hd. pose proof (sg0 e He) as S0. destruct (Tcx_ok y Iy Hy) as [[A1 [A2 A3]] _]. set (T' := Tcx y) in *. apply Rabs_le_between in Hd. pose proof (proj1 Iy) as J.
 assert (L: forall a b, 0<=a<=b -> (forall t, 0<=t<=b -> mv y t 2%nat<=-2) -> mv y b 2%nat-mv y a 2%nat<=d -> b-a<=d/(2*sg) /\ Rabs (mv y b 1%nat-mv y a 1%nat)<=5/sg*d /\ Rabs (mv y b 4%nat-mv y a 4%nat)<=5/sg*d).
 { intros a b ab Hb Hv. pose proof (monte e He y a b Iy ab Hb) as M. assert (B: b-a<=d/(2*sg)). { apply Rmult_le_reg_l with (2*sg). lra. replace (2*sg*(d/(2*sg))) with d by (field; lra). lra. } split; auto.
   assert (G: forall t, a<=t<=b -> Inc (mv y t)). { intros t Ht. apply (Inc_mv e He y t Iy ltac:(lra)). intros s Hs. specialize (Hb s ltac:(lra)). lra. }
   assert (C: 9*(b-a)<=5/sg*d). { apply Rle_trans with (9*(d/(2*sg))). apply Rmult_le_compat_l; lra. replace (9*(d/(2*sg))) with (9/2*(d*/sg)) by (field; lra). replace (5/sg*d) with (5*(d*/sg)) by (unfold Rdiv; ring). assert (0<=d*/sg). { apply Rmult_le_pos. assert (0<=2*sg*(b-a)) by (apply Rmult_le_pos; lra). lra. apply Rlt_le,Rinv_0_lt_compat; lra. } lra. }
   split; (eapply Rle_trans; [|exact C]).
   - apply (lipC (fun t => mv y t 1%nat) (fun t => df (mv y t) 1%nat) 9 a b (proj2 ab)). intros t _. apply (mv_d e He); [exact J|lia]. intros t Ht. apply vit. now apply G. apply Hb. lra.
   - apply (lipC (fun t => mv y t 4%nat) (fun t => df (mv y t) 4%nat) 9 a b (proj2 ab)). intros t _. apply (mv_d e He); [exact J|lia]. intros t Ht. apply vit. now apply G. apply Hb. lra. }
 destruct (Rle_dec T T') as [C|C].
 - destruct (L T T') as [L1 [L2 L3]]. lra. intros t Ht. specialize (A3 t Ht). lra. rewrite A2. lra. rewrite (Rabs_minus_sym (mv y T 1%nat)),(Rabs_minus_sym (mv y T 4%nat)). split; auto. split; auto. rewrite Rabs_minus_sym,Rabs_right; lra.
 - destruct (L T' T) as [L1 [L2 L3]]. lra. exact Hz. rewrite A2. lra. split; auto. split; auto. rewrite Rabs_right; lra. Qed.
Definition pc a m := mv (D0 a m) (Tcx (D0 a m)) 1%nat.
Definition vc a m := mv (D0 a m) (Tcx (D0 a m)) 4%nat-1.
Definition dl a := exp (50/e)*(18/a^3).
Lemma dl0 a : 0<a -> 0<dl a. Proof. intro a0. unfold dl. apply Rmult_lt_0_compat. apply exp_pos. apply Rmult_lt_0_compat. lra. now apply Rinv_0_lt_compat,pow_lt. Qed.
Lemma tri a b c x y : Rabs (a-b)<=x -> Rabs (b-c)<=y -> Rabs (a-c)<=x+y. Proof. intros H K. replace (a-c) with ((a-b)+(b-c)) by ring. now apply ab_p. Qed.
Lemma DD_c x y d : 0<=d -> DD x y<=d^2 -> Rabs (x 1%nat-y 1%nat)<=d /\ Rabs (x 4%nat-y 4%nat)<=d /\ Rabs (x 2%nat-y 2%nat)<=d.
Proof. intros d0 H. unfold DD in H. pose proof (pow2_ge_0 (x 1%nat-y 1%nat)). pose proof (pow2_ge_0 (x 4%nat-y 4%nat)). pose proof (pow2_ge_0 (x 2%nat-y 2%nat)). assert (G: forall v, v^2<=d^2 -> Rabs v<=d). { intros v Hv. rewrite <- (Rabs_right d) by lra. apply Rsqr_le_abs_0. unfold Rsqr. lra. } repeat split; apply G; lra. Qed.
Theorem cauchy a a' m : 8<=a -> a<=a' -> 0<m<=2 -> dl a<6 -> Rabs (pc a m-pc a' m)<=(1+5/sg)*dl a /\ Rabs (vc a m-vc a' m)<=(1+5/sg)*dl a.
Proof. intros a8 aa M D6. pose proof (sg0 e He) as S0. pose proof (dl0 a ltac:(lra)) as d0. pose proof (D0_inc a m ltac:(lra) M) as Ix. pose proof (D0_inc a' m ltac:(lra) M) as Iz. set (x := D0 a m) in *. set (z := D0 a' m) in *.
 assert (Zx: x 2%nat = -a) by reflexivity. assert (Zz: z 2%nat = -a') by reflexivity. destruct (atteint e He z (-a) Iz ltac:(lra) ltac:(lra)) as [T1 [T10 [E1 [H1 Iy]]]]. set (y := mv z T1) in *.
 assert (My: y 6%nat = m). { unfold y. change m with (z 6%nat). rewrite <- (mv_0 e He z (proj1 Iz) 6%nat ltac:(lia)). apply (cst0 (fun t => mv z t 6%nat) (-1) (T1+1)); try lra. intros s _. exact (mv_d e He z s 6 (proj1 Iz) ltac:(lia)). }
 (* le meme mouvement, vu depuis y *)
 assert (Cz: ici z (T1+Tcx y)). { destruct (Tcx_ok y Iy ltac:(lra)) as [[A1 [A2 A3]] _]. split. lra. split. unfold y in A2. rewrite (mv_mv e He z T1 _ 2 (proj1 Iz)) in A2 by lia. exact A2.
   intros t Ht. destruct (Rle_dec t T1). specialize (H1 t ltac:(lra)). lra. specialize (A3 (t-T1) ltac:(lra)). unfold y in A3. rewrite (mv_mv e He z T1 _ 2 (proj1 Iz)) in A3 by lia. now replace (T1+(t-T1)) with t in A3 by ring. }
 assert (Tz: Tcx z = T1+Tcx y) by (apply (ici_u z); auto; apply Tcx_ok; auto; lra). assert (Ez: forall i, (i<8)%nat -> mv z (Tcx z) i = mv y (Tcx y) i). { intros i Hi. rewrite Tz. unfold y. now rewrite (mv_mv e He z T1 _ i (proj1 Iz)). }
 (* ecart de depart *)
 assert (Dxy: DD x y<=(18/a^3)^2). { pose proof (pv_z e He y a Iy ltac:(lra) ltac:(lra)) as [B _]. unfold DD. replace (x 1%nat) with 0 by reflexivity. replace (x 4%nat) with 1 by (unfold x,D0; cbn [St]; ring). rewrite Zx,E1. replace (-a--a) with 0 by ring. nra. }
 assert (Pr: forall s, 0<=s -> (forall t, 0<=t<=s -> mv x t 2%nat<=-2) -> (forall t, 0<=t<=s -> mv y t 2%nat<=-2) -> DD (mv x s) (mv y s)<=dl a^2).
 { intros s s0 Hx Hy. eapply Rle_trans; [apply (proche e He x y s Ix Iy); auto|]. unfold dl. replace (100/e) with (50/e+50/e) by (field; lra). rewrite exp_plus. pose proof (exp_pos (50/e)) as E0. replace ((exp (50/e)*(18/a^3))^2) with (exp (50/e)*exp (50/e)*(18/a^3)^2) by ring. apply Rmult_le_compat_l; auto. apply Rlt_le,Rmult_lt_0_compat; auto. }
 destruct (Tcx_ok x Ix ltac:(lra)) as [[A1 [A2 A3]] _]. fold (pc a m) (vc a m). set (T := Tcx x) in *. assert (Hx: forall t, 0<=t<=T -> mv x t 2%nat<=-2) by (intros t Ht; specialize (A3 t Ht); lra).
 assert (Hy: forall t, 0<=t<=T -> mv y t 2%nat<=-2). { intros t Ht. apply Rnot_lt_le. intro G. assert (Cg: ctn (fun t => -1*mv y t 2%nat+-2) 0 t) by (apply ctn_af; intros s _; apply (mv_c e He); [exact (proj1 Iy)|lia]).
   destruct (premier _ 0 t (proj1 Ht) Cg) as [c [Hc [Ec Pc]]]. rewrite (mv_0 e He y (proj1 Iy)) by lia. lra. lra. assert (Q: DD (mv x c) (mv y c)<=dl a^2). { apply Pr. lra. intros s Hs. apply Hx. lra. intros s Hs. destruct (Req_dec s c) as [->|]. lra. specialize (Pc s ltac:(lra)). lra. }
   apply DD_c in Q; [|lra]. destruct Q as [_ [_ Q]]. specialize (A3 c ltac:(lra)). apply Rabs_le_between in Q. lra. }
 pose proof (Pr T A1 Hx Hy) as Q. apply DD_c in Q; [|lra]. destruct Q as [Q1 [Q2 Q3]]. rewrite A2 in Q3. destruct (croise y T (dl a) Iy ltac:(lra) A1 Hy) as [C1 [C2 _]]. replace (mv y T 2%nat+8) with (-(-8-mv y T 2%nat)) by ring. now rewrite Rabs_Ropp.
 unfold pc,vc. fold x z T. rewrite !Ez by lia. split. eapply Rle_trans; [apply (tri _ _ _ _ _ Q1 C1)|]. lra. replace (mv x T 4%nat-1-(mv y (Tcx y) 4%nat-1)) with (mv x T 4%nat-mv y (Tcx y) 4%nat) by ring. eapply Rle_trans; [apply (tri _ _ _ _ _ Q2 C2)|]. lra. Qed.
End E.
