(* L'etreinte peut se relacher aussi peu que l'on veut : un visiteur leger et lent. Puis le seuil exact. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Speciale Limite23 Famille Contin Depuis Faible Seuil Retour Symetrie Fin23 Visitor Newton23 NoTrace Lent Capture0 Loosens Grip. Open Scope R_scope.
(* peu d'energie en plus et un visiteur leger : la paire ne s'ecarte guere, par conservation de l'energie *)
Lemma serree e x eps : 0<=e<=1/4 -> Inv e x -> 0<eps<1 -> 2*e+8*x 6%nat<=eps^2 -> 1-eps<=x 4%nat.
Proof. intros He I E0 H. pose proof (enU e x I) as E. destruct (bornesU e x He I) as [B1 [_ [_ [B4 _]]]]. destruct I as [_ [_ [_ [_ [M _]]]]]. assert (0<=x 6%nat*x 3%nat^2/(2*(2+x 6%nat))). { apply Rmult_le_pos. apply Rmult_le_pos; [lra|apply pow2_ge_0]. apply Rlt_le,Rinv_0_lt_compat. lra. }
 apply Rnot_lt_le. intro N. pose proof (pow2_ge_0 (x 1%nat)). assert (x 6%nat*x 5%nat<=x 6%nat*1) by (apply Rmult_le_compat_l; lra). assert (Q: (x 4%nat-1)^2<=eps^2) by lra. assert (eps*eps<(1-x 4%nat)*(1-x 4%nat)) by (apply Rmult_le_0_lt_compat; lra). lra. Qed.
Theorem the_grip_loosens_slightly : slightly_statement.
Proof. intros M a eps HM Ha E0. assert (M2: 0<M^2) by now apply pow_lt. set (U := M^2/(4*a)). assert (U0: 0<U) by (apply Rdiv_lt_0_compat; lra). set (m1 := eps^2/16). assert (e2: 0<eps^2<=eps) by (split; [apply pow_lt; lra|simpl; rewrite Rmult_1_r; rewrite <- (Rmult_1_r eps) at 3; apply Rmult_le_compat_l; lra]).
 destruct (capture_lente m1 ltac:(unfold m1; lra)) as [e1 [He1 Cp]]. set (e' := Rmin e1 (eps^2/4)). assert (e'0: 0<e' /\ e'<=e1 /\ e'<=eps^2/4) by (unfold e'; split; [apply Rmin_pos; lra|split; [apply Rmin_l|apply Rmin_r]]).
 exists (U*(1-2*e')). split. { assert (0<U*(1-2*e')) by (apply Rmult_lt_0_compat; lra). assert (0<U*(2*e')) by (apply Rmult_lt_0_compat; lra). split; lra. }
 intros h Hh. set (e := (1-h/U)/2). assert (Eh: U*(1-2*e) = h) by (unfold e; field; lra). assert (He': 0<e<e'). { split; apply Rmult_lt_reg_l with (2*U); lra. } assert (He: 0<e<1/2) by lra.
 destruct (seuil e He (Cp e 2 ltac:(lra) ltac:(unfold m1; lra))) as [mc [Hc [Pa Ca]]].
 assert (mc1: mc<m1). { apply Rnot_le_lt. intro G. destruct (Cp e mc ltac:(lra) ltac:(lra)) as [t [t0 W]]. pose proof (Pa t t0). lra. }
 destruct (zeros e He mc ltac:(lra) Pa Ca (m1-mc) ltac:(lra)) as [m [Hm [Hm2 P0]]]. assert (Mm: 0<m<=2) by lra. destruct (Ts_ok e He m Mm (Ca m ltac:(lra))) as [[T0 [W0 WT]] ZT]. set (T := Ts e m) in *.
 exists (m*M). split. { split. apply Rmult_lt_0_compat; lra. apply Rmult_lt_compat_r; auto. unfold m1 in Hm. lra. }
 pose proof (Y_inv e He m Mm) as J. assert (M6: Y e m 6%nat = m) by reflexivity. exists (mo M a m T (Y e m)). split. now apply (mo_newton M a m T e). split. now apply (mo_nc M a m T e). split. now apply mo_iso.
 split. { intro t. rewrite (mo_energy M a m T e (Y e m) HM Ha He J M6 t). fold U. rewrite Eh. reflexivity. }
 destruct (circles M a m T e HM Ha He Mm P0 W0) as [C1 C2]. split; auto. split; auto. destruct (depths M a m T e HM Ha He Mm P0 W0) as [D1 [D2 [D3 D4]]]. repeat (split; [assumption|]).
 intro t. unfold potential. rewrite (Newton23.d01 M a m T e (Y e m) Ha He J M6),(Newton23.d02 M a m T e (Y e m) Ha He J M6),(Newton23.d12 M a m T e (Y e m) Ha He J M6). destruct (IX M a m T e (Y e m) He J M6 t) as [Eu [r0 [k0 _]]].
 pose proof (serree e _ eps ltac:(lra) (mv_I e He (Y e m) (T+cad M a*t) J) E0) as S. rewrite (mu e He _ _ J),M6 in S. specialize (S ltac:(unfold m1 in Hm; lra)). change (mv (Y e m) (T+cad M a*t) 4%nat) with (X_ M a T (Y e m) 4 t) in S.
 set (r := X_ M a T (Y e m) 0 t) in *. set (u := X_ M a T (Y e m) 4 t) in *. set (k := X_ M a T (Y e m) 5 t) in *. assert (Uu: u = /r) by (apply Rmult_eq_reg_l with r; [rewrite Rinv_r by lra; exact Eu|lra]).
 assert (V: M*M/(2*(a*r)) = M^2/(2*a)*u) by (rewrite Uu; field; lra). assert (0<M^2/(2*a)) by (apply Rdiv_lt_0_compat; lra). assert ((1-eps)*(M^2/(2*a))<=M^2/(2*a)*u) by (rewrite Rmult_comm; apply Rmult_le_compat_l; lra).
 assert (0<M*(m*M)/(a/k)). { apply Rdiv_lt_0_compat. apply Rmult_lt_0_compat; [auto|apply Rmult_lt_0_compat; lra]. now apply Rdiv_lt_0_compat. } lra. Qed.
Theorem the_exact_threshold : threshold_statement.
Proof. intros M a c HM Ha. assert (U0: 0<M^2/(2*a)) by (apply Rdiv_lt_0_compat; [now apply pow_lt|lra]). split.
 - intros [mu [q [Hmu [[N [C [I [J1 [J2 [F1 F2]]]]]] P]]]]. apply Rnot_le_lt. intro G. destruct (the_grip_must_loosen M mu a a q HM Hmu Ha Ha N C I J1 J2 F1 F2) as [t Ht]. specialize (P t). assert (1*(M^2/(2*a))<=c*(M^2/(2*a))) by (apply Rmult_le_compat_r; lra). lra.
 - intro c1. set (eps := Rmin (1/2) (1-c)). assert (E0: 0<eps<1 /\ eps<=1-c). { unfold eps. pose proof (Rmin_l (1/2) (1-c)). pose proof (Rmin_r (1/2) (1-c)). assert (0<Rmin (1/2) (1-c)) by (apply Rmin_pos; lra). lra. }
   destruct (the_grip_loosens_slightly M a eps HM Ha (proj1 E0)) as [h0 [H0 S]]. destruct (S ((h0+M^2/(4*a))/2) ltac:(lra)) as [mu [Hmu [q [N [C [I [_ [J1 [J2 [F1 [F2 [_ [_ P]]]]]]]]]]]]]. exists mu,q. split. lra. split. unfold no_trace,far_away. tauto.
   intro t. specialize (P t). assert (c*(M^2/(2*a))<=(1-eps)*(M^2/(2*a))) by (apply Rmult_le_compat_r; lra). lra. Qed.
