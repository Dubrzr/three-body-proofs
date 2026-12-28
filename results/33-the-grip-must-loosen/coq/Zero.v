(* Avec exactement l'energie de la paire seule, un visiteur qui monterait toujours viendrait de l'infini et irait a l'infini en ralentissant jusqu'a l'arret, et la paire viendrait d'un cercle et rejoindrait un cercle.
   Un seul passage ne suffit jamais : c'est donc impossible, le visiteur redescend. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Premier Serrage Etreinte. Open Scope R_scope.
Lemma z_up m r p z w u k s t : sys m r p z w u k -> (forall t, 0<=w t) -> s<=t -> z s<=z t.
Proof. intros H w0 st. apply (croit z w s t st). intros x _. apply (dz _ _ _ _ _ _ _ H). intros x _. apply w0. Qed.
Lemma monte m r p z w u k R0 : 0<m -> sys m r p z w u k -> (forall t, 0<=w t) -> (forall t, r t<=R0) -> (exists t, 0<z t) -> forall Q, exists S, forall t, S<=t -> Q<=z t.
Proof. intros m0 H w0 Rb [t1 Z1] Q. apply NNPP. intro N. assert (B: forall t, z t<Q). { intro t. apply Rnot_le_lt. intro G. apply N. exists t. intros s Hs. pose proof (z_up _ _ _ _ _ _ _ t s H w0 Hs). lra. }
 set (S := R0^2+Q^2+1). assert (S1: 1<=S) by (unfold S; pose proof (pow2_ge_0 R0); pose proof (pow2_ge_0 Q); lra). assert (S0: 0</S<=1). { split. apply Rinv_0_lt_compat; lra. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. }
 assert (K: forall t, t1<=t -> /S<=k t). { intros t Ht. destruct (st _ _ _ _ _ _ _ H t) as [_ [r0 [k0 Ek]]]. pose proof (z_up _ _ _ _ _ _ _ t1 t H w0 Ht). pose proof (B t). pose proof (Rb t). assert (A: r t^2+z t^2<=S) by (unfold S; assert (r t^2<=R0^2) by (apply pow_incr; lra); assert (z t^2<=Q^2) by (apply pow_incr; lra); lra).
   apply Rnot_lt_le. intro G. assert (k t*S<1) by (apply Rmult_lt_reg_r with (/S); [lra|]; rewrite Rmult_assoc,Rinv_r,Rmult_1_r,Rmult_1_l by lra; exact G). assert (k t^2*(r t^2+z t^2)<=k t*(k t*S)) by (replace (k t*(k t*S)) with (k t^2*S) by ring; apply Rmult_le_compat_l; [apply pow2_ge_0|auto]). assert (k t<1) by lra. assert (k t*(k t*S)<=1*(k t*S)) by (apply Rmult_le_compat_r; [apply Rmult_le_pos; lra|lra]). lra. }
 set (c := 8*z t1*(/S)^3). assert (A0: 0<(/S)^3) by (apply pow_lt; lra). assert (c0: 0<c) by (unfold c; apply Rmult_lt_0_compat; lra). set (b := t1+(w t1+1)/c). pose proof (w0 t1) as W1. assert (b1: t1<b) by (unfold b; assert (0<(w t1+1)/c) by (apply Rmult_lt_0_compat; [lra|now apply Rinv_0_lt_compat]); lra).
 assert (Q1: -w t1-c*t1<=-w b-c*b).
 { apply (croit (fun t => -w t-c*t) (fun t => 4*(2+m)*(z t*k t^3)-c) t1 b ltac:(lra)).
   - intros t _. pose proof (dw _ _ _ _ _ _ _ H t) as D. dv. ring.
   - intros t Ht. cbv beta. specialize (K t ltac:(lra)). pose proof (z_up _ _ _ _ _ _ _ t1 t H w0 ltac:(lra)) as M1. assert (A: (/S)^3<=k t^3) by (apply pow_incr; lra). assert (B1: z t1*(/S)^3<=z t*k t^3) by (apply Rmult_le_compat; lra). assert (0<=m*(z t*k t^3)) by (apply Rmult_le_pos; [lra|]; assert (0<z t1*(/S)^3) by (now apply Rmult_lt_0_compat); lra). unfold c. lra. }
 pose proof (w0 b) as Wb. assert (E: c*b = c*t1+w t1+1) by (unfold b; field; lra). lra. Qed.
Theorem pas_zero m r p z w u k R0 : 0<m -> sys m r p z w u k -> (forall t, 0<=w t) -> (forall t, r t<=R0) -> (forall t, p t^2+(u t-1)^2<=8*m*k t) -> z 0<0 -> 0<w 0 -> False.
Proof. intros m0 H w0 Rb E Z0 W0.
 (* le film a l'envers et la tete en bas *)
 pose proof (sys_mir _ _ _ _ _ _ _ (sys_rev _ _ _ _ _ _ _ H)) as H'. cbv beta in H'.
 assert (w0': forall t, 0<=- - w (-t)) by (intro t; rewrite Ropp_involutive; apply w0).
 (* z devient positif *)
 assert (P1: exists t, 0<z t). { apply NNPP. intro N. assert (B: forall t, z t<=0) by (intro t; apply Rnot_lt_le; intro G; apply N; now exists t).
   assert (Wu: forall t, 0<=t -> w 0<=w t). { intros t t0. apply (croit w _ 0 t t0 (fun x _ => dw _ _ _ _ _ _ _ H x)). intros x _. cbv beta. pose proof (B x). pose proof (k0 _ _ _ _ _ _ _ H x). assert (0<k x^3) by now apply pow_lt. replace (-4*(2+m)*z x*k x^3) with (4*(2+m)*(-z x*k x^3)) by ring. apply Rmult_le_pos. lra. apply Rmult_le_pos; lra. }
   set (b := (1-z 0)/w 0). assert (b0: 0<b) by (apply Rdiv_lt_0_compat; lra). assert (Q: z 0-w 0*0<=z b-w 0*b). { apply (croit (fun t => z t-w 0*t) (fun t => w t-w 0) 0 b ltac:(lra)). intros t _. pose proof (dz _ _ _ _ _ _ _ H t) as D. dv. ring. intros t Ht. cbv beta. pose proof (Wu t ltac:(lra)). lra. }
   assert (Eb: w 0*b = 1-z 0) by (unfold b; field; lra). pose proof (B b). lra. }
 assert (P2: exists t, 0< -z (-t)). { exists 0. rewrite Ropp_0. lra. }
 assert (L2: bas_ z). { intro K. destruct (monte m _ _ _ _ _ _ R0 m0 H' w0' (fun t => Rb (-t)) P2 K) as [S HS]. exists (-S). intros t Ht. specialize (HS (-t) ltac:(lra)). rewrite Ropp_involutive in HS. lra. }
 assert (L1: bas_ (fun t => -z (-t))). { intro K. destruct (monte m r p z w u k R0 m0 H w0 Rb P1 K) as [S HS]. exists (-S). intros t Ht. specialize (HS (-t) ltac:(lra)). lra. }
 (* la paire vient d'un cercle et rejoint un cercle *)
 assert (Pe: forall r' p' z' w' u' k', sys m r' p' z' w' u' k' -> (forall t, p' t^2+(u' t-1)^2<=8*m*k' t) -> bas_ z' -> nul (fun t => u' t-1) /\ nul p').
 { intros r' p' z' w' u' k' Hs Es Bs. pose proof (nk r' z' u' k' (st _ _ _ _ _ _ _ Hs) Bs) as Nk. assert (A: forall eps, 0<eps -> exists S, forall t, t<=S -> p' t^2+(u' t-1)^2<=eps^2). { intros eps E0. destruct (Nk (eps^2/(8*m))) as [S HS]. apply Rdiv_lt_0_compat. now apply pow_lt. lra. exists S. intros t Ht. specialize (HS t Ht). pose proof (Rle_abs (k' t)). specialize (Es t). assert (8*m*k' t<=8*m*(eps^2/(8*m))) by (apply Rmult_le_compat_l; lra). replace (8*m*(eps^2/(8*m))) with (eps^2) in * by (field; lra). lra. }
   assert (B: forall a eps, 0<eps -> a^2<=eps^2 -> Rabs a<=eps). { intros a eps E0 Ha. rewrite <- (Rabs_right eps) by lra. apply Rsqr_le_abs_0. unfold Rsqr. lra. }
   split; intros eps E0; destruct (A eps E0) as [S HS]; exists S; intros t Ht; specialize (HS t Ht); apply B; auto; pose proof (pow2_ge_0 (p' t)); pose proof (pow2_ge_0 (u' t-1)); lra. }
 destruct (Pe _ _ _ _ _ _ H E L2) as [Lu Lp]. destruct (Pe _ _ _ _ _ _ H') as [Lu' Lp']. { intro t. cbv beta. specialize (E (-t)). lra. } exact L1.
 (* un seul passage *)
 destruct P1 as [t1 T1]. destruct P2 as [t2 T2]. destruct (premiere m r p z w u k H L2 t1 ltac:(lra)) as [T [zT [zn _]]]. destruct (premiere m _ _ _ _ _ _ H' L1 t2 ltac:(lra)) as [T' [zT' [zn' _]]]. cbv beta in zT',zn'.
 pose proof (premier_passage m r p z w u k T m0 (dr _ _ _ _ _ _ _ H) (dp _ _ _ _ _ _ _ H) (dz _ _ _ _ _ _ _ H) (dw _ _ _ _ _ _ _ H) (du _ _ _ _ _ _ _ H) (dk _ _ _ _ _ _ _ H) (st _ _ _ _ _ _ _ H) zT zn Lu Lp L2) as P.
 pose proof (premier_passage m _ _ _ _ _ _ T' m0 (dr _ _ _ _ _ _ _ H') (dp _ _ _ _ _ _ _ H') (dz _ _ _ _ _ _ _ H') (dw _ _ _ _ _ _ _ H') (du _ _ _ _ _ _ _ H') (dk _ _ _ _ _ _ _ H') (st _ _ _ _ _ _ _ H') zT' zn' Lu' Lp' L1) as P'. cbv beta in P'.
 pose proof (Premier.w0 m r z w u k T m0 (dz _ _ _ _ _ _ _ H) (dw _ _ _ _ _ _ _ H) (st _ _ _ _ _ _ _ H) zT zn L2 T ltac:(lra)) as wT.
 assert (TT: T<=-T'). { apply Rnot_lt_le. intro N. pose proof (zn (-T') N). lra. }
 destruct (Req_dec T (-T')) as [Eq|Ne]. rewrite <- Eq in P'. lra.
 assert (Zn: forall t, t<=-T' -> z t<=0). { intros t Ht. pose proof (z_up _ _ _ _ _ _ _ t (-T') H w0 Ht). lra. }
 assert (Wu: forall t, T<=t<=-T' -> w T<=w t). { intros t [A B]. apply (croit w _ T t A (fun x _ => dw _ _ _ _ _ _ _ H x)). intros x Hx. cbv beta. pose proof (Zn x ltac:(lra)). pose proof (k0 _ _ _ _ _ _ _ H x). assert (0<k x^3) by now apply pow_lt. replace (-4*(2+m)*z x*k x^3) with (4*(2+m)*(-z x*k x^3)) by ring. apply Rmult_le_pos. lra. apply Rmult_le_pos; lra. }
 assert (Q: z T-w T*T<=z (-T')-w T*-T'). { apply (croit (fun t => z t-w T*t) (fun t => w t-w T) T (-T') TT). intros t _. pose proof (dz _ _ _ _ _ _ _ H t) as D. dv. ring. intros t Ht. cbv beta. pose proof (Wu t ltac:(lra)). lra. }
 assert (0<w T*(-T'-T)) by (apply Rmult_lt_0_compat; lra). lra. Qed.
