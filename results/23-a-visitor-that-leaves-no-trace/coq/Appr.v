(* L'approche. Tant que le troisieme corps n'a pas atteint le plan de la paire, la quantite H ne diminue pas : une paire partie d'un cercle reste presque circulaire, avec des bornes explicites. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis. Open Scope R_scope.
Definition Fh (x:vec) := 4*x 6%nat*(x 0%nat*x 5%nat)^3.
Definition Bb (x:vec) := (x 4%nat-1)^2+x 1%nat^2.
Definition Hh (x:vec) := 2*(x 4%nat-1)-Bb x/Fh x.
Definition Lg (x:vec) := x 0%nat*x 3%nat-x 2%nat*x 1%nat.
Lemma derk (r p z w k:R->R) t : is_derive r t (p t) -> is_derive z t (w t) -> is_derive k t (-k t^3*(r t*p t+z t*w t)) -> k t^2*(r t^2+z t^2) = 1 -> is_derive (fun t => r t*k t) t (-k t^3*z t*(r t*w t-z t*p t)).
Proof. intros H1 H2 H3 E. dv. match goal with |- ?a = _ => replace a with (p t*k t*1-r t*k t^3*(r t*p t+z t*w t)) by ring end. rewrite <- E. ring. Qed.
Lemma derF (q:R->R) (m:R->R) t dq : is_derive q t dq -> is_derive m t 0 -> is_derive (fun t => 4*m t*(q t)^3) t (12*m t*q t^2*dq).
Proof. intros H K. dv. ring. Qed.
Lemma derH (p u F:R->R) t dF : 0<F t -> is_derive u t (-p t*u t^2) -> is_derive p t (u t^2*(u t-1-F t)) -> is_derive F t dF -> is_derive (fun t => 2*(u t-1)-((u t-1)^2+p t^2)/F t) t (((u t-1)^2+p t^2)*dF/F t^2).
Proof. intros F0 H1 H2 H3. dv. lra. field. lra. Qed.
Lemma derL (r p z w u k m:R->R) t : is_derive r t (p t) -> is_derive p t (u t^3-u t^2-4*m t*r t*k t^3) -> is_derive z t (w t) -> is_derive w t (-4*(2+m t)*z t*k t^3) -> is_derive (fun t => r t*w t-z t*p t) t (-z t*(8*r t*k t^3+u t^2*(u t-1))).
Proof. intros H1 H2 H3 H4. dv. ring. Qed.
Section E.
Variable e : R. Hypothesis He : 0<e<1/2.
Notation Inv := (Inv e). Notation nrj := (nrj e).
Section X.
Variable x : vec. Hypothesis I : Inv x.
Notation f := (mv x).
Let Iv t : Inv (f t) := mv_I e He x t I.
Lemma d_ i t : (i<8)%nat -> is_derive (fun t => f t i) t (df (f t) i). Proof. now apply (mv_d e He). Qed.
Lemma c_ i a b : (i<8)%nat -> ctn (fun t => f t i) a b. Proof. intros Hi t _. now apply (mv_c e He). Qed.
Lemma F0_ y : Inv y -> 0<Fh y. Proof. intros [_ [r0 [k0 [_ [[m0 _] _]]]]]. unfold Fh. apply Rmult_lt_0_compat. lra. apply pow_lt. now apply Rmult_lt_0_compat. Qed.
Lemma dF_ t : is_derive (fun t => Fh (f t)) t (-12*f t 6%nat*(f t 0%nat*f t 5%nat)^2*f t 5%nat^3*f t 2%nat*Lg (f t)).
Proof. pose proof (d_ 0 t ltac:(lia)) as D0. pose proof (d_ 2 t ltac:(lia)) as D2. pose proof (d_ 5 t ltac:(lia)) as D5. pose proof (d_ 6 t ltac:(lia)) as D6. cbn [df] in *. destruct (Iv t) as [_ [_ [_ [E _]]]].
 pose proof (derk (fun t => f t 0%nat) (fun t => f t 1%nat) (fun t => f t 2%nat) (fun t => f t 3%nat) (fun t => f t 5%nat) t D0 D2 D5 E) as Q. evar_last. exact (derF (fun t => f t 0%nat*f t 5%nat) (fun t => f t 6%nat) t _ Q D6). unfold Lg. ring. Qed.
Lemma dH_ t : is_derive (fun t => Hh (f t)) t (Bb (f t)*(-12*f t 6%nat*(f t 0%nat*f t 5%nat)^2*f t 5%nat^3*f t 2%nat*Lg (f t))/Fh (f t)^2).
Proof. pose proof (d_ 1 t ltac:(lia)) as D1. pose proof (d_ 4 t ltac:(lia)) as D4. cbn [df] in *. destruct (Iv t) as [Ur _]. apply (derH (fun t => f t 1%nat) (fun t => f t 4%nat) (fun t => Fh (f t)) t _ (F0_ _ (Iv t)) D4).
 - evar_last. exact D1. unfold Fh. set (r := f t 0%nat) in *. set (u := f t 4%nat) in *. set (k := f t 5%nat). set (m := f t 6%nat). replace (4*m*r*k^3) with (4*m*r*k^3*((r*u)*(r*u))) by (rewrite Ur; ring). ring.
 - apply dF_. Qed.
Lemma dL_ t : is_derive (fun t => Lg (f t)) t (-f t 2%nat*(8*f t 0%nat*f t 5%nat^3+f t 4%nat^2*(f t 4%nat-1))).
Proof. pose proof (d_ 0 t ltac:(lia)) as D0. pose proof (d_ 1 t ltac:(lia)) as D1. pose proof (d_ 2 t ltac:(lia)) as D2. pose proof (d_ 3 t ltac:(lia)) as D3. cbn [df] in *.
 exact (derL (fun t => f t 0%nat) (fun t => f t 1%nat) (fun t => f t 2%nat) (fun t => f t 3%nat) (fun t => f t 4%nat) (fun t => f t 5%nat) (fun t => f t 6%nat) t D0 D1 D2 D3). Qed.
Lemma v0_ y : Inv y -> 0<=Hh y -> 0<=y 4%nat-1.
Proof. intros J H. pose proof (F0_ y J) as F0. unfold Hh in H. assert (0<=Bb y/Fh y). { apply Rmult_le_pos. unfold Bb. pose proof (pow2_ge_0 (y 4%nat-1)). pose proof (pow2_ge_0 (y 1%nat)). lra. now apply Rlt_le,Rinv_0_lt_compat. } lra. Qed.
Lemma mono_ c : 0<=c -> (forall s, 0<=s<=c -> f s 2%nat<=0) -> (forall s, 0<=s<=c -> 0<=Lg (f s)) -> 0<=Hh (f 0) -> (forall s, 0<=s<=c -> Hh (f 0)<=Hh (f s)) /\ Lg (f 0)<=Lg (f c) /\ f 0 3%nat<=f c 3%nat.
Proof. intros c0 Hz HL H0. assert (A: forall s, 0<=s<=c -> Hh (f 0)<=Hh (f s)).
 { intros s Hs. apply (croit (fun t => Hh (f t)) _ 0 s (proj1 Hs) (fun t _ => dH_ t)). intros t Ht. cbv beta. destruct (Iv t) as [_ [r0 [k0 [_ [[m0 _] _]]]]]. pose proof (F0_ _ (Iv t)) as F0. specialize (Hz t ltac:(lra)). specialize (HL t ltac:(lra)).
   apply Rmult_le_pos; [|apply Rlt_le,Rinv_0_lt_compat,pow_lt; exact F0]. apply Rmult_le_pos. unfold Bb. pose proof (pow2_ge_0 (f t 4%nat-1)). pose proof (pow2_ge_0 (f t 1%nat)). lra.
   replace (-12*f t 6%nat*(f t 0%nat*f t 5%nat)^2*f t 5%nat^3*f t 2%nat*Lg (f t)) with (12*(f t 6%nat*((f t 0%nat*f t 5%nat)^2*(f t 5%nat^3*(-f t 2%nat*Lg (f t)))))) by ring.
   apply Rmult_le_pos. lra. apply Rmult_le_pos. lra. apply Rmult_le_pos. apply pow2_ge_0. apply Rmult_le_pos. apply pow_le. lra. apply Rmult_le_pos; lra. }
 split; [exact A|]. split.
 - apply (croit (fun t => Lg (f t)) _ 0 c c0 (fun t _ => dL_ t)). intros t Ht. cbv beta. destruct (Iv t) as [_ [r0 [k0 _]]]. specialize (Hz t ltac:(lra)). pose proof (v0_ _ (Iv t) (Rle_trans _ _ _ H0 (A t ltac:(lra)))) as V. apply Rmult_le_pos. lra. apply Rplus_le_le_0_compat. apply Rmult_le_pos. lra. apply pow_le. lra. apply Rmult_le_pos; auto. apply pow2_ge_0.
 - apply (croit (fun t => f t 3%nat) _ 0 c c0 (fun t _ => d_ 3 t ltac:(lia))). intros t Ht. cbv beta. cbn [df]. destruct (Iv t) as [_ [r0 [k0 [_ [[m0 _] _]]]]]. specialize (Hz t ltac:(lra)). replace (-4*(2+f t 6%nat)*f t 2%nat*f t 5%nat^3) with (4*((2+f t 6%nat)*(-f t 2%nat*f t 5%nat^3))) by ring.
   apply Rmult_le_pos. lra. apply Rmult_le_pos. lra. apply Rmult_le_pos. lra. apply pow_le. lra. Qed.
Lemma Lc_ a b : ctn (fun t => Lg (f t)) a b. Proof. intros t _. apply (ex_derive_continuous (fun t => Lg (f t))). eexists. apply dL_. Qed.
Theorem approche c : 0<=c -> (forall s, 0<=s<=c -> f s 2%nat<=0) -> 0<=Hh (f 0) -> 0<Lg (f 0) -> Hh (f 0)<=Hh (f c) /\ Lg (f 0)<=Lg (f c) /\ f 0 3%nat<=f c 3%nat.
Proof. intros c0 Hz H0 L0. assert (P: forall s, 0<=s<=c -> 0<Lg (f s)).
 { intros s Hs. apply Rnot_le_lt. intro N. destruct (premier (fun t => Lg (f t)) 0 s (proj1 Hs) (Lc_ _ _) L0 N) as [d [Hd [Ed Pd]]].
   destruct (mono_ d ltac:(lra)) as [_ [M _]]; auto. intros t Ht. apply Hz. lra. intros t Ht. destruct (Req_dec t d) as [->|]. lra. apply Rlt_le,Pd. lra. lra. }
 destruct (mono_ c c0 Hz) as [M1 [M2 M3]]; auto. intros s Hs. now apply Rlt_le,P. split; auto. apply M1. lra. Qed.
End X.
(* un etat d'approche *)
Definition Inc (x:vec) := Inv x /\ x 2%nat<=0 /\ 0<=Hh x /\ 0<Lg x /\ 0<x 3%nat.
Theorem Inc_mv x c : Inc x -> 0<=c -> (forall s, 0<=s<=c -> mv x s 2%nat<=0) -> Inc (mv x c) /\ x 3%nat<=mv x c 3%nat.
Proof. intros [J [Z [H [L W]]]] c0 Hz. pose proof (mv_0 e He x J) as M0. assert (Eh: Hh (mv x 0) = Hh x) by (unfold Hh,Bb,Fh; rewrite !M0 by lia; reflexivity). assert (El: Lg (mv x 0) = Lg x) by (unfold Lg; rewrite !M0 by lia; reflexivity).
 destruct (approche x J c c0 Hz) as [A1 [A2 A3]]. now rewrite Eh. now rewrite El. rewrite Eh in A1. rewrite El in A2. rewrite M0 in A3 by lia. split; [|exact A3]. split. now apply (mv_I e He). split. apply Hz. lra. split. lra. split; lra. Qed.
(* bornes explicites pendant l'approche *)
Lemma Inc_b x : Inc x -> 0<=x 4%nat-1<=2*Fh x /\ Rabs (x 1%nat)<=Fh x /\ Bb x<=2*(x 4%nat-1)*Fh x /\ 0<x 0%nat<=1 /\ 0<Fh x<=4*x 6%nat*x 5%nat^3.
Proof. intros [J [Z [H [L W]]]]. pose proof (F0_ x J) as F0. pose proof (v0_ x J H) as V0. destruct J as [Ur [r0 [k0 [_ [[m0 _] _]]]]]. assert (B: Bb x<=2*(x 4%nat-1)*Fh x). { unfold Hh in H. apply Rmult_le_compat_r with (r := Fh x) in H; [|lra]. replace ((2*(x 4%nat-1)-Bb x/Fh x)*Fh x) with (2*(x 4%nat-1)*Fh x-Bb x) in H by (field; lra). lra. }
 pose proof B as B'. unfold Bb in B'. pose proof (pow2_ge_0 (x 1%nat)) as p2. pose proof (pow2_ge_0 (x 4%nat-1-Fh x)) as q2. assert (V: x 4%nat-1<=2*Fh x). { destruct (Rle_dec (x 4%nat-1) (2*Fh x)); auto. exfalso. assert (0<(x 4%nat-1)*(x 4%nat-1-2*Fh x)) by (apply Rmult_lt_0_compat; lra). nra. }
 assert (R1: x 0%nat<=1) by nra. assert (Q: x 1%nat^2<=Fh x^2) by nra. split; [lra|]. split. { rewrite <- (Rabs_right (Fh x)) by lra. apply Rsqr_le_abs_0. unfold Rsqr. lra. } split; auto. split; [lra|]. split; auto. unfold Fh. apply Rmult_le_compat_l. lra. apply pow_incr. split. apply Rmult_le_pos; lra. nra. Qed.
Lemma kz x : Inv x -> x 5%nat*Rabs (x 2%nat)<=1.
Proof. intro J. pose proof (bornes e He x J) as [_ [_ [_ [_ [_ B]]]]]. rewrite Rmult_comm. exact B. Qed.
Lemma Inc_w x : Inc x -> x 2%nat<=-2 -> 4*e<=x 3%nat^2 /\ x 3%nat^2 = 2*(2+x 6%nat)/x 6%nat*(e+4*x 6%nat*x 5%nat-Bb x/2) /\ Bb x/2<=2*x 6%nat*x 5%nat.
Proof. intros Ix Hz. pose proof (Inc_b x Ix) as [V [P [B [R1 F1]]]]. destruct Ix as [J [Z [H [L W]]]]. pose proof (kz x J) as K. rewrite Rabs_left in K by lra. destruct J as [Ur [r0 [k0 [Kr [[m0 m1] Nj]]]]]. set (m := x 6%nat) in *. set (k := x 5%nat) in *. set (F := Fh x) in *.
 assert (K2: k<=1/2) by nra. assert (E: x 3%nat^2 = 2*(2+m)/m*(e+4*m*k-Bb x/2)). { unfold nrj,Vis.nrj in Nj. fold m k in Nj. apply Rmult_eq_reg_l with (m/2); [|lra]. replace (m/2*(2*(2+m)/m*(e+4*m*k-Bb x/2))) with ((2+m)*(e+4*m*k-Bb x/2)) by (field; lra). unfold Bb. lra. }
 assert (kk: 0<=k*k<=1/4) by nra. assert (mk: 0<=m*k) by (apply Rmult_le_pos; lra).
 assert (F2: F<=2*k). { eapply Rle_trans; [apply F1|]. replace (4*m*k^3) with (k*(4*m*(k*k))) by ring. rewrite (Rmult_comm 2 k). apply Rmult_le_compat_l. lra. nra. }
 assert (F3: F<=m*k). { eapply Rle_trans; [apply F1|]. replace (4*m*k^3) with (m*k*(4*(k*k))) by ring. apply Rle_trans with (m*k*1); [|lra]. apply Rmult_le_compat_l; lra. }
 assert (B2: Bb x/2<=2*m*k). { apply Rle_trans with (2*(F*F)). nra. assert (F*F<=(m*k)*(2*k)) by (apply Rmult_le_compat; lra). nra. }
 split; [|split; auto]. rewrite E. assert (C: 4<=2*(2+m)/m). { apply Rmult_le_reg_r with m; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. lra. } apply Rmult_le_compat; lra. Qed.
End E.
