(* Un troisieme corps assez leger traverse la paire et ne revient jamais. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Speciale Limite23 Famille Contin Depuis. Open Scope R_scope.
Lemma dBb_ (p u r k m:R->R) t : is_derive p t (u t^3-u t^2-4*m t*r t*k t^3) -> is_derive u t (-p t*u t^2) -> is_derive (fun t => (u t-1)^2+p t^2) t (-8*m t*p t*r t*k t^3).
Proof. intros H1 H2. dv. ring. Qed.
Lemma dAt (B z:R->R) c t dB w : is_derive B t dB -> is_derive z t w -> is_derive (fun t => c*atan (2*z t)-B t) t (c*(2*w/(1+(2*z t)^2))-dB).
Proof. intros H1 H2. dv. unfold Rsqr. field. pose proof (pow2_ge_0 (z t)). nra. Qed.
Section E.
Variable e : R. Hypothesis He : 0<e<1/2.
Notation Inv := (Inv e). Notation sg := (sg e). Notation Y := (Y e).
Lemma nrjw x : Inv x -> x 3%nat^2 = 2*(2+x 6%nat)/x 6%nat*(e+4*x 6%nat*x 5%nat-Bb x/2).
Proof. intros [_ [_ [_ [_ [M N]]]]]. unfold nrj in N. unfold Bb. apply Rmult_eq_reg_l with (x 6%nat/2); [|lra]. field_simplify; [|lra]. field_simplify in N. lra. Qed.
Lemma dB x t : Inv x -> is_derive (fun t => Bb (mv x t)) t (-8*mv x t 6%nat*mv x t 1%nat*mv x t 0%nat*mv x t 5%nat^3).
Proof. intro J. pose proof (mv_d e He x t 1 J ltac:(lia)) as D1. pose proof (mv_d e He x t 4 J ltac:(lia)) as D4. cbn [df] in D1,D4. exact (dBb_ (fun t => mv x t 1%nat) (fun t => mv x t 4%nat) (fun t => mv x t 0%nat) (fun t => mv x t 5%nat) (fun t => mv x t 6%nat) t D1 D4). Qed.
Lemma Bc x a b : Inv x -> ctn (fun t => Bb (mv x t)) a b. Proof. intros J t _. apply (ex_derive_continuous (fun t => Bb (mv x t))). eexists. now apply dB. Qed.
Lemma Y0 m : 0<m<=2 -> forall i, (i<8)%nat -> mv (Y m) 0 i = Y m i. Proof. intros M i Hi. now apply (mv_0 e He _ (Y_inv e He m M)). Qed.
Lemma Y_ap m : 0<m<=2 -> 2*sg<=Y m 3%nat /\ Rabs (Y m 1%nat)<=m/128 /\ 1<=Y m 4%nat<=1+m/64.
Proof. intro M. pose proof (passe e He m 0 M (Rle_refl 0)) as [_ [W [P [U V]]]]. rewrite !(Y0 m M) in * by lia. replace (Y m 2%nat) with (-8) in * by reflexivity. replace (Y m 6%nat) with m in * by reflexivity. replace ((--8)^3) with 512 in * by ring. split; [exact W|]. split; lra. Qed.
Theorem faible m t : m = e/20 -> 0<=t -> 0<mv (Y m) t 3%nat.
Proof. intros Em t0. assert (M: 0<m<=2) by lra. pose proof (Y_inv e He m M) as J. pose proof (sg0 e He) as S0. destruct (Y_ap m M) as [W0 [P0 V0]]. set (x := Y m) in *.
 assert (M6: forall s, mv x s 6%nat = m) by (intro s; rewrite (mu e He x s J); reflexivity). assert (B0: Bb (mv x 0)<e/100). { unfold Bb. unfold x. rewrite !(Y0 m M) by lia. fold x. assert (x 1%nat^2<=(m/128)^2) by (rewrite <- (pow2_abs (x 1%nat)); apply pow_incr; split; [apply Rabs_pos|auto]). assert ((x 4%nat-1)^2<=(m/64)^2) by (apply pow_incr; lra). nra. }
 (* tant que la paire a peu d'energie, le troisieme corps file *)
 assert (Vw: forall s, Bb (mv x s)<=e -> 36<mv x s 3%nat^2). { intros s Hs. pose proof (mv_I e He x s J) as Js. rewrite (nrjw _ Js),M6. destruct Js as [_ [_ [k0 _]]]. assert (Q: e/2<=e+4*m*mv x s 5%nat-Bb (mv x s)/2) by (assert (0<=m*mv x s 5%nat) by (apply Rmult_le_pos; lra); lra).
   apply Rlt_le_trans with (2*(2+m)/m*(e/2)). replace (2*(2+m)/m*(e/2)) with (2*(2+m)*(e/m)/2) by (field; lra). replace (e/m) with 20 by (rewrite Em; field; lra). lra. apply Rmult_le_compat_l; auto. pose proof (cm_ m M). lra. }
 assert (Wp: forall c, 0<=c -> (forall s, 0<=s<=c -> Bb (mv x s)<=e) -> 6<mv x c 3%nat). { intros c c0 H. assert (Q: 0<mv x c 3%nat). { apply Rnot_le_lt. intro G. destruct (premier (fun s => mv x s 3%nat) 0 c c0) as [a [Ha [Ea _]]]; auto. intros s _. apply (mv_c e He); [exact J|lia]. unfold x. rewrite (Y0 m M) by lia. fold x. lra. specialize (Vw a (H a ltac:(lra))). rewrite Ea in Vw. lra. } specialize (Vw c (H c ltac:(lra))). nra. }
 assert (Bt: forall s, 0<=s -> Bb (mv x s)<e). { intros s s0. apply Rnot_le_lt. intro G. destruct (premier (fun a => -1*Bb (mv x a)+e) 0 s s0) as [c [Hc [Ec Pc]]]. apply ctn_af. now apply Bc. lra. lra.
   assert (H: forall a, 0<=a<=c -> Bb (mv x a)<=e) by (intros a Ha; destruct (Req_dec a c) as [->|]; [lra|specialize (Pc a ltac:(lra)); lra]).
   pose proof (croit (fun a => (2*m)*atan (2*mv x a 2%nat)-Bb (mv x a)) (fun a => (2*m)*(2*mv x a 3%nat/(1+(2*mv x a 2%nat)^2))-(-8*mv x a 6%nat*mv x a 1%nat*mv x a 0%nat*mv x a 5%nat^3)) 0 c ltac:(lra)) as Q.
   assert (Q': (2*m)*atan (2*mv x 0 2%nat)-Bb (mv x 0)<=(2*m)*atan (2*mv x c 2%nat)-Bb (mv x c)). { apply Q; clear Q.
     - intros a _. apply (dAt (fun a => Bb (mv x a)) (fun a => mv x a 2%nat)). now apply dB. exact (mv_d e He x a 2 J ltac:(lia)).
     - intros a Ha. cbv beta. rewrite M6. specialize (H a ltac:(lra)) as Ba. pose proof (Wp a ltac:(lra) ltac:(intros b Hb; apply H; lra)) as Wa. pose proof (mv_I e He x a J) as Ja. pose proof (bornes e He _ Ja) as [_ [_ [_ [_ [Kr _]]]]]. destruct Ja as [Ur [r0 [k0 [Ek _]]]]. unfold Bb in Ba.
       set (p := mv x a 1%nat) in *. set (u := mv x a 4%nat) in *. set (r := mv x a 0%nat) in *. set (k := mv x a 5%nat) in *. set (z := mv x a 2%nat) in *. set (w := mv x a 3%nat) in *.
       assert (Hp: Rabs p<=3/4). { apply Rabs_le. pose proof (pow2_ge_0 (u-1)). split; nra. } assert (Hu: u<=2) by (pose proof (pow2_ge_0 p); nra). assert (Hr: 1/2<=r) by nra.
       assert (K2: k^2*(1+(2*z)^2)<=4). { replace (k^2*(1+(2*z)^2)) with (4*(k^2*(1/4+z^2))) by field. assert (k^2*(1/4+z^2)<=k^2*(r^2+z^2)) by (apply Rmult_le_compat_l; [apply pow2_ge_0|nra]). lra. }
       assert (D0: 0<1+(2*z)^2) by (pose proof (pow2_ge_0 (2*z)); lra). assert (A: Rabs (8*m*p*r*k^3)<=(6*m)*k^2). { replace (8*m*p*r*k^3) with ((8*m)*(p*((k*r)*k^2))) by ring. replace (6*m*k^2) with (8*m*(3/4*(1*k^2))) by field. apply ab_m. rewrite Rabs_right; lra. apply ab_m; auto. apply ab_m; rewrite Rabs_right; try lra. apply Rle_ge,Rmult_le_pos; lra. apply Rle_ge,pow2_ge_0. }
       assert (C: 6*m*k^2<=(2*m)*(2*w/(1+(2*z)^2))). { apply Rmult_le_reg_r with (1+(2*z)^2); auto. replace ((2*m)*(2*w/(1+(2*z)^2))*(1+(2*z)^2)) with (4*m*w) by (field; lra). replace (6*m*k^2*(1+(2*z)^2)) with (6*m*(k^2*(1+(2*z)^2))) by ring. apply Rle_trans with (6*m*4). apply Rmult_le_compat_l; lra. nra. }
       apply Rabs_le_between in A. lra. }
   pose proof (atan_bound (2*mv x 0 2%nat)) as [A1 _]. pose proof (atan_bound (2*mv x c 2%nat)) as [_ A2]. pose proof PI_4 as P4. assert (Bc': Bb (mv x c) = e) by lra. rewrite Bc' in Q'. assert (m*(atan (2*mv x c 2%nat)-atan (2*mv x 0 2%nat))<=m*4) by (apply Rmult_le_compat_l; lra). lra. }
 pose proof (Wp t t0 ltac:(intros s Hs; apply Rlt_le,Bt; lra)). lra. Qed.
End E.
