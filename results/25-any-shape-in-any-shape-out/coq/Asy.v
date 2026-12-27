(* Energie positive : la taille du trio est une fonction convexe du temps, et la vitesse du troisieme corps a une limite, qui depend continument du depart. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Mouv. Open Scope R_scope.
Definition Gk (c:R) (x:vec) := x 0%nat^2+c*x 2%nat^2.
Definition G1k (c:R) (x:vec) := 2*(x 0%nat*x 1%nat+c*(x 2%nat*x 3%nat)).
Lemma dG_ (r p z w:R->R) c t : is_derive r t (p t) -> is_derive z t (w t) -> is_derive (fun t => r t^2+c*z t^2) t (2*(r t*p t+c*(z t*w t))).
Proof. intros H K. dv. ring. Qed.
Lemma dG1_ (r p z w:R->R) c t p' w' : is_derive r t (p t) -> is_derive p t p' -> is_derive z t (w t) -> is_derive w t w' -> is_derive (fun t => 2*(r t*p t+c*(z t*w t))) t (2*(p t^2+r t*p'+c*(w t^2+z t*w'))).
Proof. intros H1 H2 H3 H4. dv. ring. Qed.
Section E.
Variables e mm : R. Hypotheses (He : 1/2<e<=1) (Hmm : 0<mm).
Notation Inv := (Mouv.Inv e mm).
Definition kap (x:vec) := x 6%nat/(2+x 6%nat).
Definition eta := e-1/2.
Lemma eta0 : 0<eta. Proof. unfold eta. lra. Qed.
Lemma kap0 x : Inv x -> 0<kap x<1. Proof. intros [_ [_ [_ [_ [[m0 _] _]]]]]. unfold kap. split. apply Rmult_lt_0_compat; [auto|apply Rinv_0_lt_compat; lra]. apply Rmult_lt_reg_r with (2+x 6%nat). lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. Qed.
Lemma m6 x t : Inv x -> mv x t 6%nat = x 6%nat.
Proof. intro J. rewrite <- (mv_0 e mm He Hmm x J 6%nat) by lia. apply (cst0 (fun t => mv x t 6%nat) (-(Rabs t+1)) (Rabs t+1)). pose proof (Rabs_pos t). lra. intros s _. exact (mv_d e mm He Hmm x s 6 J ltac:(lia)). pose proof (Rle_abs t). pose proof (Rle_abs (-t)) as H9. rewrite Rabs_Ropp in H9. lra. Qed.
Definition g_ x t := Gk (kap x) (mv x t). Definition g1 x t := G1k (kap x) (mv x t).
Lemma D_ x t i : Inv x -> (i<8)%nat -> is_derive (fun t => mv x t i) t (df (mv x t) i). Proof. intros J H. now apply (mv_d e mm He Hmm). Qed.
Lemma dg x t : Inv x -> is_derive (g_ x) t (g1 x t).
Proof. intro J. exact (dG_ (fun t => mv x t 0%nat) (fun t => mv x t 1%nat) (fun t => mv x t 2%nat) (fun t => mv x t 3%nat) (kap x) t (D_ x t 0 J ltac:(lia)) (D_ x t 2 J ltac:(lia))). Qed.
Lemma dg1 x t : Inv x -> is_derive (g1 x) t (4*eta+2*mv x t 4%nat+8*x 6%nat*mv x t 5%nat).
Proof. intro J. pose proof (mv_I e mm He Hmm x t J) as It. pose proof (m6 x t J) as M6. evar_last. exact (dG1_ (fun t => mv x t 0%nat) (fun t => mv x t 1%nat) (fun t => mv x t 2%nat) (fun t => mv x t 3%nat) (kap x) t _ _ (D_ x t 0 J ltac:(lia)) (D_ x t 1 J ltac:(lia)) (D_ x t 2 J ltac:(lia)) (D_ x t 3 J ltac:(lia))).
 cbn [df]. rewrite M6. pose proof (en e mm _ It) as En. rewrite M6 in En. destruct It as [Ur [r0 [k0 [Kr [[m0 _] _]]]]]. rewrite M6 in m0. unfold kap,eta. set (r := mv x t 0%nat) in *. set (p := mv x t 1%nat) in *. set (z := mv x t 2%nat) in *. set (w := mv x t 3%nat) in *. set (u := mv x t 4%nat) in *. set (k := mv x t 5%nat) in *. set (m := x 6%nat) in *.
 replace (2*(p^2+r*(u^3-u^2-4*m*r*k^3)+m/(2+m)*(w^2+z*(-4*(2+m)*z*k^3)))) with (4*((p^2+(u-1)^2)/2+m*w^2/(2*(2+m)))+2*u^2*(r*u)-2*u*(r*u)-2*(u-1)^2-8*m*k*(k^2*(r^2+z^2))) by (field; lra). rewrite Ur,Kr,En. field. Qed.
Lemma g2pos x t : Inv x -> 4*eta<=4*eta+2*mv x t 4%nat+8*x 6%nat*mv x t 5%nat.
Proof. intro J. pose proof (mv_I e mm He Hmm x t J) as It. pose proof (bornes e mm He Hmm _ It) as [B1 [_ [_ [B4 _]]]]. destruct J as [_ [_ [_ [_ [[m0 _] _]]]]]. assert (0<x 6%nat*mv x t 5%nat) by (apply Rmult_lt_0_compat; lra). lra. Qed.
Lemma g1_c x s t : Inv x -> s<=t -> g1 x s+4*eta*(t-s)<=g1 x t.
Proof. intros J H. assert (Q: g1 x s-4*eta*s<=g1 x t-4*eta*t); [|lra]. apply (croit (fun t => g1 x t-4*eta*t) (fun t => 4*eta+2*mv x t 4%nat+8*x 6%nat*mv x t 5%nat-4*eta) s t H).
 - intros y _. evar_last. apply (is_derive_minus (g1 x) (fun t => 4*eta*t)). now apply dg1. apply (is_derive_scal (fun t => t) y (4*eta)). apply (is_derive_id y). unfold minus,plus,opp,mult,one; simpl. unfold mult; simpl. ring.
 - intros y _. cbv beta. pose proof (g2pos x y J). lra. Qed.
Lemma g_c x s t : Inv x -> 0<=g1 x s -> s<=t -> g_ x s+2*eta*(t-s)^2<=g_ x t.
Proof. intros J H0 H. assert (Q: g_ x s-2*eta*(s-s)^2<=g_ x t-2*eta*(t-s)^2); [|replace (2*eta*(s-s)^2) with 0 in Q by ring; lra]. apply (croit (fun t => g_ x t-2*eta*(t-s)^2) (fun t => g1 x t-4*eta*(t-s)) s t H).
 - intros y _. evar_last. apply (is_derive_minus (g_ x) (fun t => 2*eta*(t-s)^2)). now apply dg. auto_derive; auto. unfold minus,plus,opp; simpl. ring.
 - intros y Hy. cbv beta. pose proof (g1_c x s y J ltac:(lra)). lra. Qed.
Lemma g0 x t : Inv x -> 0<g_ x t. Proof. intro J. pose proof (mv_I e mm He Hmm x t J) as [_ [r0 _]]. pose proof (kap0 x J). unfold g_,Gk. assert (0<mv x t 0%nat^2) by now apply pow_lt. assert (0<=kap x*mv x t 2%nat^2) by (apply Rmult_le_pos; [lra|apply pow2_ge_0]). lra. Qed.
(* la force sur le troisieme corps *)
Definition cw := 4*(2+mm).
Lemma dw_g x t : Inv x -> Rabs (df (mv x t) 3%nat)*g_ x t<=cw.
Proof. intro J. pose proof (mv_I e mm He Hmm x t J) as It. pose proof (bornes e mm He Hmm _ It) as [_ [_ [_ [_ [_ B6]]]]]. pose proof (kap0 x J) as [K0 K1]. pose proof (g0 x t J) as G0. destruct It as [_ [r0 [k0 [Kr [[m0 m1] _]]]]]. cbn [df]. unfold cw. set (z := mv x t 2%nat) in *. set (k := mv x t 5%nat) in *. set (m := mv x t 6%nat) in *. set (r := mv x t 0%nat) in *.
 replace (-4*(2+m)*z*k^3) with (-(4*(2+m)*((z*k)*(k*k)))) by ring. rewrite Rabs_Ropp,!Rabs_mult,(Rabs_right 4),(Rabs_right (2+m)),(Rabs_right k) by lra. pose proof (Rabs_pos z) as z0. assert (Q: k*k*g_ x t<=1). { rewrite <- Kr. replace (k^2*(r^2+z^2)) with (k*k*(r^2+z^2)) by ring. apply Rmult_le_compat_l. apply Rmult_le_pos; lra. unfold g_,Gk. fold z r. pose proof (pow2_ge_0 z). assert (kap x*z^2<=1*z^2) by (apply Rmult_le_compat_r; lra). lra. }
 replace (4*(2+m)*(Rabs z*k*(k*k))*g_ x t) with (4*(2+m)*((Rabs z*k)*(k*k*g_ x t))) by ring. assert (0<=k*k*g_ x t) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). assert (0<=Rabs z*k) by (apply Rmult_le_pos; lra). assert ((Rabs z*k)*(k*k*g_ x t)<=1*1) by (apply Rmult_le_compat; lra). apply Rle_trans with (4*(2+m)*1). apply Rmult_le_compat_l; lra. lra. Qed.
Definition Cq := 2*cw/sqrt (2*eta).
Lemma sa0 : 0<sqrt (2*eta) /\ sqrt (2*eta)*sqrt (2*eta) = 2*eta. Proof. pose proof eta0. split. apply sqrt_lt_R0. lra. apply sqrt_sqrt. lra. Qed.
Lemma Cq0 : 0<Cq. Proof. unfold Cq,cw. apply Rmult_lt_0_compat. lra. apply Rinv_0_lt_compat,sa0. Qed.
Lemma sg x t : Inv x -> 0<sqrt (g_ x t) /\ sqrt (g_ x t)*sqrt (g_ x t) = g_ x t. Proof. intro J. pose proof (g0 x t J). split. now apply sqrt_lt_R0. apply sqrt_sqrt. lra. Qed.
Lemma dq (A a b s t:R) : 0<a+b*(t-s) -> is_derive (fun t => A*(-/(a+b*(t-s)))) t (A*b/(a+b*(t-s))^2). Proof. intro H. auto_derive. lra. field. lra. Qed.
(* apres l'instant ou la taille croit, la vitesse du troisieme corps ne change presque plus *)
Theorem queue x s t : Inv x -> 0<=g1 x s -> s<=t -> Rabs (mv x t 3%nat-mv x s 3%nat)<=Cq/sqrt (g_ x s).
Proof. intros J H0 H. destruct sa0 as [a0 a2]. destruct (sg x s J) as [b0 b2]. set (a := sqrt (2*eta)) in *. set (b := sqrt (g_ x s)) in *. pose proof Cq0 as C0. assert (cw0: 0<cw) by (unfold cw; lra).
 assert (B: forall y, s<=y<=t -> Rabs (df (mv x y) 3%nat)<=Cq*a/(b+a*(y-s))^2).
 { intros y Hy. assert (P: 0<b+a*(y-s)) by (assert (0<=a*(y-s)) by (apply Rmult_le_pos; lra); lra). assert (P2: 0<(b+a*(y-s))^2) by now apply pow_lt. apply Rmult_le_reg_r with ((b+a*(y-s))^2); auto. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. replace (Cq*a) with (2*cw) by (unfold Cq; fold a; field; lra).
   pose proof (dw_g x y J) as W. pose proof (g_c x s y J H0 (proj1 Hy)) as Gy. assert (Q: (b+a*(y-s))^2<=2*g_ x y). { pose proof (pow2_ge_0 (b-a*(y-s))). replace ((b+a*(y-s))^2) with (2*(b*b)+2*(a*a)*(y-s)^2-(b-a*(y-s))^2) by ring. rewrite a2,b2. lra. }
   apply Rle_trans with (Rabs (df (mv x y) 3%nat)*(2*g_ x y)). apply Rmult_le_compat_l; [apply Rabs_pos|exact Q]. lra. }
 assert (E: Cq*a/a*(-/(b+a*(t-s)))-Cq*a/a*(-/(b+a*(s-s)))<=Cq/b). { assert (P: 0<b+a*(t-s)) by (assert (0<=a*(t-s)) by (apply Rmult_le_pos; lra); lra). replace (s-s) with 0 by ring. rewrite Rmult_0_r,Rplus_0_r. replace (Cq*a/a) with Cq by (field; lra). assert (0<Cq*/(b+a*(t-s))) by (apply Rmult_lt_0_compat; [auto|now apply Rinv_0_lt_compat]). unfold Rdiv. lra. }
 set (h := fun y => Cq*a/a*(-/(b+a*(y-s)))) in *. change (Cq*a/a*(-/(b+a*(t-s)))) with (h t) in E. change (Cq*a/a*(-/(b+a*(s-s)))) with (h s) in E.
 assert (Dh: forall y, s<=y<=t -> is_derive h y (Cq*a/(b+a*(y-s))^2)). { intros y Hy. assert (P: 0<b+a*(y-s)) by (assert (0<=a*(y-s)) by (apply Rmult_le_pos; lra); lra). evar_last. apply (dq (Cq*a/a) b a s y P). field. split; lra. }
 assert (A1: h s-mv x s 3%nat<=h t-mv x t 3%nat). { apply (croit (fun y => h y-mv x y 3%nat) (fun y => Cq*a/(b+a*(y-s))^2-df (mv x y) 3%nat) s t H). intros y Hy. apply (is_derive_minus h (fun y => mv x y 3%nat)). now apply Dh. apply D_; auto; lia. intros y Hy. cbv beta. specialize (B y ltac:(lra)). pose proof (Rle_abs (df (mv x y) 3%nat)). lra. }
 assert (A2: h s+mv x s 3%nat<=h t+mv x t 3%nat). { apply (croit (fun y => h y+mv x y 3%nat) (fun y => Cq*a/(b+a*(y-s))^2+df (mv x y) 3%nat) s t H). intros y Hy. apply (is_derive_plus h (fun y => mv x y 3%nat)). now apply Dh. apply D_; auto; lia. intros y Hy. cbv beta. specialize (B y ltac:(lra)). pose proof (Rle_abs (-df (mv x y) 3%nat)) as N. rewrite Rabs_Ropp in N. lra. }
 apply Rabs_le. lra. Qed.
End E.
