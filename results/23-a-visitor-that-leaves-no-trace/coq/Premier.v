(* Au premier passage du visiteur, la paire est toujours en train de se resserrer, quelles que soient les masses et l'energie.
   Ici, le mouvement est donne par des fonctions quelconques du temps, definies jusqu'a l'instant T du passage. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux. Open Scope R_scope.
(* limite nulle a l'infini passe *)
Definition nul (g:R->R) := forall eps, 0<eps -> exists S, forall t, t<=S -> Rabs (g t)<=eps.
Lemma nul_2 f g : nul f -> nul g -> forall eps, 0<eps -> exists S, forall t, t<=S -> Rabs (f t)<=eps /\ Rabs (g t)<=eps.
Proof. intros F G eps E. destruct (F eps E) as [S1 H1]. destruct (G eps E) as [S2 H2]. exists (Rmin S1 S2). intros t Ht. pose proof (Rmin_l S1 S2). pose proof (Rmin_r S1 S2). split; [apply H1|apply H2]; lra. Qed.
Lemma nul_e f g : (forall t, f t = g t) -> nul f -> nul g. Proof. intros E F eps E0. destruct (F eps E0) as [S H]. exists S. intros t Ht. rewrite <- E. auto. Qed.
Lemma nul_p f g : nul f -> nul g -> nul (fun t => f t+g t).
Proof. intros F G eps E. destruct (nul_2 f g F G (eps/2) ltac:(lra)) as [S H]. exists S. intros t Ht. destruct (H t Ht). eapply Rle_trans. apply Rabs_triang. lra. Qed.
Lemma nul_o f : nul f -> nul (fun t => -f t). Proof. intros F eps E. destruct (F eps E) as [S H]. exists S. intros t Ht. rewrite Rabs_Ropp. auto. Qed.
(* produit d'une fonction de limite nulle par une fonction bornee dans le passe *)
Lemma nul_b f g B S0 : nul f -> (forall t, t<=S0 -> Rabs (g t)<=B) -> nul (fun t => f t*g t).
Proof. intros F G eps E. pose proof (Rabs_pos B) as B0. destruct (F (eps/(Rabs B+1))) as [S H]. apply Rmult_lt_0_compat. auto. apply Rinv_0_lt_compat. lra. exists (Rmin S S0). intros t Ht. pose proof (Rmin_l S S0). pose proof (Rmin_r S S0). rewrite Rabs_mult.
 apply Rle_trans with (eps/(Rabs B+1)*(Rabs B+1)). apply Rmult_le_compat; try apply Rabs_pos. apply H; lra. pose proof (G t ltac:(lra)). pose proof (Rle_abs B). lra. right. field. lra. Qed.
Lemma nul_m f g : nul f -> nul g -> nul (fun t => f t*g t).
Proof. intros F G. destruct (G 1 Rlt_0_1) as [S H]. now apply (nul_b f g 1 S). Qed.
Lemma nul_c f c : nul f -> nul (fun t => c*f t).
Proof. intro F. apply (nul_e (fun t => f t*c)). intro; ring. apply (nul_b f (fun _ => c) (Rabs c) 0); auto. intros. lra. Qed.
Lemma nul_sq f : nul f -> nul (fun t => f t^2). Proof. intro F. apply (nul_e (fun t => f t*f t)). intro; ring. now apply nul_m. Qed.
Lemma sqrt_pl A d : 0<=A -> 0<d -> 0<sqrt (A+d^2) /\ sqrt (A+d^2)*sqrt (A+d^2) = A+d^2 /\ sqrt A<=sqrt (A+d^2).
Proof. intros H K. assert (0<d^2) by now apply pow_lt. split. apply sqrt_lt_R0; lra. split. apply sqrt_sqrt; lra. apply sqrt_le_1; lra. Qed.
Lemma dsq (A c:R->R) d x a b : 0<=A x -> 0<d -> is_derive A x a -> is_derive c x b -> is_derive (fun t => -(sqrt (A t+d^2)-c t)) x (b-a/(2*sqrt (A x+d^2))).
Proof. intros Ax d0 D1 D2. destruct (sqrt_pl (A x) d Ax d0) as [Q _]. assert (d2: 0<d^2) by now apply pow_lt. set (B := d^2) in *.
 assert (D3: is_derive (fun t => sqrt (A t+B)) x (a/(2*sqrt (A x+B)))). { apply (is_derive_sqrt (fun t => A t+B)). evar_last. apply (is_derive_plus A (fun _ => B)). exact D1. apply is_derive_const. unfold plus,zero; simpl. ring. lra. }
 evar_last. apply (is_derive_opp (fun t => sqrt (A t+B)-c t)). apply (is_derive_minus (fun t => sqrt (A t+B)) c). exact D3. exact D2. unfold opp,minus,plus,opp; simpl. ring. Qed.
(* un point qui tourne autour d'un centre mobile ne s'en eloigne pas plus vite que le centre n'avance : si A, carre d'une distance, verifie A' <= 2 sqrt(A) c', et si tout part de 0, alors A <= c^2 *)
Theorem suit (A dA c dc:R->R) T : (forall t, t<=T -> is_derive A t (dA t)) -> (forall t, t<=T -> is_derive c t (dc t)) -> (forall t, t<=T -> 0<=A t) -> (forall t, t<=T -> 0<=dc t /\ dA t^2<=4*A t*dc t^2) ->
 nul A -> nul c -> forall t, t<=T -> A t<=c t^2.
Proof. intros HA Hc A0 Hd NA Nc t Ht.
 assert (K: forall d, 0<d -> sqrt (A t+d^2)<=c t+3*d).
 { intros d d0. assert (d2: 0<d^2) by now apply pow_lt. destruct (nul_2 A c NA Nc (Rmin d (d^2))) as [S HS]. now apply Rmin_glb_lt. set (s := Rmin S t). assert (Hs: s<=S /\ s<=t) by (unfold s; split; [apply Rmin_l|apply Rmin_r]).
   assert (M: -(sqrt (A s+d^2)-c s)<=-(sqrt (A t+d^2)-c t)).
   { apply (croit (fun t => -(sqrt (A t+d^2)-c t)) (fun t => dc t-dA t/(2*sqrt (A t+d^2))) s t (proj2 Hs)).
     - intros x Hx. apply dsq. apply A0. lra. auto. apply HA. lra. apply Hc. lra.
     - intros x Hx. pose proof (A0 x ltac:(lra)) as Ax. destruct (Hd x ltac:(lra)) as [C0 C1]. destruct (sqrt_pl (A x) d Ax d0) as [Q0 [Q1 _]]. set (q := sqrt (A x+d^2)) in *. assert (dA x<=2*q*dc x).
       { apply Rnot_lt_le. intro N. assert (0<=2*q*dc x) by (apply Rmult_le_pos; lra). assert ((2*q*dc x)*(2*q*dc x)<dA x*dA x) by (apply Rmult_le_0_lt_compat; lra). replace ((2*q*dc x)*(2*q*dc x)) with (4*(q*q)*dc x^2) in * by ring. rewrite Q1 in *. pose proof (pow2_ge_0 (dc x)). assert (0<=d^2*dc x^2) by (apply Rmult_le_pos; lra). replace (dA x*dA x) with (dA x^2) in * by ring. replace (4*(A x+d^2)*dc x^2) with (4*A x*dc x^2+4*(d^2*dc x^2)) in * by ring. lra. }
       apply Rmult_le_reg_r with (2*q). lra. replace ((dc x-dA x/(2*q))*(2*q)) with (2*q*dc x-dA x) by (field; lra). lra. }
   destruct (HS s (proj1 Hs)) as [H1 H2]. pose proof (Rmin_l d (d^2)) as m1. pose proof (Rmin_r d (d^2)) as m2. pose proof (Rle_abs (A s)). pose proof (Rle_abs (-c s)) as cs. rewrite Rabs_Ropp in cs.
   assert (sqrt (A s+d^2)<=2*d). { rewrite <- (sqrt_Rsqr (2*d)) by lra. apply sqrt_le_1_alt. unfold Rsqr. replace (2*d*(2*d)) with (4*d^2) by ring. lra. } lra. }
 pose proof (A0 t Ht) as At. apply Rnot_lt_le. intro N. set (X := A t-c t^2). assert (X0: 0<X) by (unfold X; lra). pose proof (Rabs_pos (c t)) as cp. set (d := Rmin 1 (X/(2*(6*Rabs (c t)+9)))).
 assert (d0: 0<d). { apply Rmin_glb_lt. lra. apply Rmult_lt_0_compat; auto. apply Rinv_0_lt_compat. lra. } pose proof (K d d0) as Kd. destruct (sqrt_pl (A t) d At d0) as [Q0 [Q1 _]]. set (q := sqrt (A t+d^2)) in *.
 assert (q*q<=(c t+3*d)*(c t+3*d)) by (apply Rmult_le_compat; lra). rewrite Q1 in *. assert (d1: d<=1) by apply Rmin_l. assert (d2: d*(6*Rabs (c t)+9)<=X/2). { apply Rle_trans with (X/(2*(6*Rabs (c t)+9))*(6*Rabs (c t)+9)). apply Rmult_le_compat_r. lra. apply Rmin_r. right. field. lra. }
 pose proof (Rle_abs (c t)) as ca. assert (6*d*c t<=6*d*Rabs (c t)) by (apply Rmult_le_compat_l; lra). assert (9*(d*d)<=9*(d*1)) by (apply Rmult_le_compat_l; [lra|apply Rmult_le_compat_l; lra]). pose proof (pow2_ge_0 d). replace ((c t+3*d)*(c t+3*d)) with (c t^2+6*d*c t+9*(d*d)) in * by ring. unfold X in *. lra. Qed.
Lemma d2_ (a b:R->R) t a' b' : is_derive a t a' -> is_derive b t b' -> is_derive (fun t => a t^2-16*b t) t (2*a t*a'-16*b').
Proof. intros H K. dv. ring. Qed.
Lemma dpr (a b:R->R) c t a' b' : is_derive a t a' -> is_derive b t b' -> is_derive (fun t => c*(a t*b t)) t (c*(a'*b t+a t*b')).
Proof. intros H K. dv. ring. Qed.
Lemma d3_ (p g u f:R->R) t o dg p0 v0 g0 : p t = p0 -> g t = g0 -> u t-1-f t = v0 -> is_derive u t (-(o*p0)) -> is_derive p t (o*v0) -> is_derive g t dg -> is_derive f t (o*g0) -> is_derive (fun t => (p t+g t)^2+(u t-1-f t)^2) t (2*(p t+g t)*dg).
Proof. intros <- <- <- H1 H2 H3 H4. dv. ring. Qed.
Section A.
Variables (m:R)(r p z w u k:R->R)(T:R).
Hypotheses (m0:0<m)
 (dr : forall t, is_derive r t (p t)) (dp : forall t, is_derive p t (u t^3-u t^2-4*m*r t*k t^3))
 (dz : forall t, is_derive z t (w t)) (dw : forall t, is_derive w t (-4*(2+m)*z t*k t^3))
 (du : forall t, is_derive u t (-p t*u t^2)) (dk : forall t, is_derive k t (-k t^3*(r t*p t+z t*w t)))
 (st : forall t, r t*u t = 1 /\ 0<r t /\ 0<k t /\ k t^2*(r t^2+z t^2) = 1)
 (zT : z T = 0) (zn : forall t, t<T -> z t<0)
 (Lu : nul (fun t => u t-1)) (Lp : nul p) (Lz : forall K, exists S, forall t, t<=S -> z t<=-K).
Definition Fa t := 4*m*(r t*k t)^3.
Definition La t := r t*w t-z t*p t.
Definition Ga t := -12*m*(r t^4*k t^5*z t*La t).
Lemma z0 t : t<=T -> z t<=0. Proof. intros [H| ->]. now apply Rlt_le,zn. lra. Qed.
Lemma u0 t : 0<u t. Proof. destruct (st t) as [E [R0 _]]. apply Rmult_lt_reg_l with (r t); auto. lra. Qed.
Lemma k3 t : 0<k t^3. Proof. apply pow_lt. apply st. Qed.
Lemma dF t : is_derive Fa t (-12*m*(r t*k t)^2*k t^3*z t*La t).
Proof. destruct (st t) as [_ [_ [_ E]]]. pose proof (derk r p z w k t (dr t) (dz t) (dk t) E) as Q. evar_last. exact (derF (fun t => r t*k t) (fun _ => m) t _ Q (is_derive_const _ _)). unfold La. ring. Qed.
Lemma dL t : is_derive La t (-z t*(8*r t*k t^3+u t^2*(u t-1))).
Proof. exact (derL r p z w u k (fun _ => m) t (dr t) (dp t) (dz t) (dw t)). Qed.
Lemma Fu t : Fa t*u t^2 = 4*m*r t*k t^3.
Proof. destruct (st t) as [E _]. unfold Fa. replace (4*m*(r t*k t)^3*u t^2) with (4*m*r t*k t^3*((r t*u t)*(r t*u t))) by ring. rewrite E. ring. Qed.
Lemma dp' t : is_derive p t (u t^2*(u t-1-Fa t)).
Proof. evar_last. apply dp. rewrite <- Fu. ring. Qed.
Lemma F0 t : 0<Fa t. Proof. destruct (st t) as [_ [r0 [k0 _]]]. unfold Fa. apply Rmult_lt_0_compat. lra. apply pow_lt. now apply Rmult_lt_0_compat. Qed.
(* la vitesse du visiteur *)
Lemma w_c s t : s<=t<=T -> w s<=w t.
Proof. intros [H H']. apply (croit w _ s t H (fun x _ => dw x)). intros x Hx. cbv beta. pose proof (z0 x ltac:(lra)). pose proof (k3 x). replace (-4*(2+m)*z x*k x^3) with (4*(2+m)*(-z x*k x^3)) by ring. apply Rmult_le_pos. lra. apply Rmult_le_pos; lra. Qed.
Lemma w0 t : t<=T -> 0<w t.
Proof. intro Ht. apply Rnot_le_lt. intro N. destruct (Lz (Rabs (z t)+1)) as [S HS]. set (s := Rmin S t). assert (Hs: s<=S /\ s<=t) by (unfold s; split; [apply Rmin_l|apply Rmin_r]).
 assert (-z s<=-z t). { apply (croit (fun t => -z t) (fun t => -w t) s t (proj2 Hs)). intros x _. apply (is_derive_opp z x _ (dz x)). intros x Hx. cbv beta. pose proof (w_c x t ltac:(lra)). lra. }
 pose proof (HS s (proj1 Hs)). pose proof (Rle_abs (-z t)). rewrite Rabs_Ropp in *. lra. Qed.
Lemma kz_ t : k t*Rabs (z t)<=1.
Proof. destruct (st t) as [_ [r0 [k0 E]]]. pose proof (Rabs_pos (z t)). assert (k t*Rabs (z t)*(k t*Rabs (z t))<=1). { replace (k t*Rabs (z t)*(k t*Rabs (z t))) with (k t^2*(Rabs (z t)*Rabs (z t))) by ring. rewrite <- Rabs_mult,(Rabs_right (z t*z t)) by (apply Rle_ge,Rle_0_sqr). rewrite <- E. apply Rmult_le_compat_l. apply pow2_ge_0. pose proof (pow2_ge_0 (r t)). lra. } apply Rnot_lt_le. intro N. assert (1*1<k t*Rabs (z t)*(k t*Rabs (z t))) by (apply Rmult_le_0_lt_compat; lra). lra. Qed.
Lemma nk : nul k.
Proof. intros eps E. destruct (Lz (/eps)) as [S HS]. exists S. intros t Ht. specialize (HS t Ht). destruct (st t) as [_ [_ [k0 _]]]. pose proof (kz_ t) as K. assert (ie: 0<//eps) by now rewrite Rinv_inv. assert (i: 0<(/eps)) by now apply Rinv_0_lt_compat. rewrite Rabs_left in K by lra. rewrite Rabs_right by lra.
 apply Rmult_le_reg_r with (/eps); auto. rewrite Rinv_r by lra. apply Rle_trans with (k t*-z t); auto. apply Rmult_le_compat_l; lra. Qed.
(* dans le passe lointain, r est voisin de 1 *)
Lemma r1 d : 0<d<=1 -> exists S, forall t, t<=S -> 1-d<=r t<=1+d.
Proof. intro D. destruct (Lu (d/2) ltac:(lra)) as [S HS]. exists S. intros t Ht. specialize (HS t Ht). apply Rabs_le_between in HS. destruct (st t) as [E [r0 _]]. split. nra. nra. Qed.
Lemma nrk : nul (fun t => r t*k t).
Proof. destruct (r1 1 ltac:(lra)) as [S HS]. apply (nul_e (fun t => k t*r t)). intro; ring. apply (nul_b k r 2 S nk). intros t Ht. specialize (HS t Ht). rewrite Rabs_right; lra. Qed.
Lemma nF : nul Fa.
Proof. unfold Fa. apply nul_c. apply (nul_e (fun t => (r t*k t)*(r t*k t)^2)). intro; ring. apply nul_m. apply nrk. apply nul_sq,nrk. Qed.
(* au debut, la vitesse areolaire L est positive, meme si le visiteur arrive sans vitesse *)
Lemma debut : exists S, S<T /\ forall t, t<=S -> 0<La t.
Proof. set (d := /(2*(1+m))). assert (d0: 0<d<=1/2). { unfold d. split. apply Rinv_0_lt_compat. lra. apply Rmult_le_reg_l with (2*(1+m)). lra. rewrite Rinv_r by lra. lra. } destruct (r1 d ltac:(lra)) as [S1 H1]. set (S := Rmin S1 (T-1)). assert (HS: S<=S1 /\ S<=T-1) by (unfold S; split; [apply Rmin_l|apply Rmin_r]).
 set (al := m*(1+d)/(2+m)). assert (dm: 2*d*(1+m) = 1) by (unfold d; field; lra). assert (al0: 0<al /\ al*(2+m) = m*(1+d) /\ al<1-d). { unfold al. split. apply Rmult_lt_0_compat. apply Rmult_lt_0_compat; lra. apply Rinv_0_lt_compat; lra. split. field. lra. apply Rmult_lt_reg_r with (2+m). lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 assert (B: forall t, t<=S -> (u t-1)^2+p t^2<=(-(al*(w t/z t)))^2).
 { apply (suit (fun t => (u t-1)^2+p t^2) (fun t => -8*m*r t*k t^3*p t) (fun t => -(al*(w t/z t))) (fun t => al*(4*(2+m)*k t^3+w t^2/z t^2)) S).
   - intros t _. pose proof (du t) as D1. pose proof (dp t) as D2. dv. ring.
   - intros t Ht. pose proof (dz t) as D1. pose proof (dw t) as D2. pose proof (zn t ltac:(lra)). dv. lra. field. lra.
   - intros t _. pose proof (pow2_ge_0 (u t-1)). pose proof (pow2_ge_0 (p t)). lra.
   - intros t Ht. pose proof (zn t ltac:(lra)) as zt. pose proof (k3 t) as K3. destruct (H1 t ltac:(lra)) as [_ R1]. destruct (st t) as [_ [r0 _]]. assert (Q: 0<=w t^2/z t^2). { apply Rmult_le_pos. apply pow2_ge_0. apply Rlt_le,Rinv_0_lt_compat. nra. }
     assert (Q2: 4*m*r t*k t^3<=al*(4*(2+m)*k t^3+w t^2/z t^2)). { apply Rle_trans with (4*(al*(2+m))*k t^3). rewrite (proj1 (proj2 al0)). apply Rmult_le_compat_r. lra. replace (4*m*r t) with (4*(m*r t)) by ring. apply Rmult_le_compat_l. lra. apply Rmult_le_compat_l; lra. replace (4*(al*(2+m))*k t^3) with (al*(4*(2+m)*k t^3)) by ring. apply Rmult_le_compat_l; lra. }
     assert (Q3: 0<=4*m*r t*k t^3). { apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; lra. } split. lra. set (X := 4*m*r t*k t^3) in *. set (Y := al*(4*(2+m)*k t^3+w t^2/z t^2)) in *. replace (-8*m*r t*k t^3*p t) with (-2*X*p t) by (unfold X; ring).
     assert (X^2<=Y^2) by (apply pow_incr; lra). pose proof (pow2_ge_0 (p t)). pose proof (pow2_ge_0 (u t-1)). pose proof (pow2_ge_0 Y). assert (p t^2*X^2<=p t^2*Y^2) by (apply Rmult_le_compat_l; lra). assert (0<=(u t-1)^2*Y^2) by (apply Rmult_le_pos; lra). replace ((-2*X*p t)^2) with (4*(p t^2*X^2)) by ring. replace (4*((u t-1)^2+p t^2)*Y^2) with (4*((u t-1)^2*Y^2)+4*(p t^2*Y^2)) by ring. lra.
   - apply nul_p; apply nul_sq; auto.
   - apply (nul_e (fun t => (-al*/z t)*w t)). intro t. unfold Rdiv. ring. apply (nul_b _ w (w S) S). apply nul_c. { intros eps E. destruct (Lz (/eps)) as [S2 HS2]. exists S2. intros t Ht. specialize (HS2 t Ht). assert (i: 0<(/eps)) by now apply Rinv_0_lt_compat. rewrite Rabs_left by (apply Rinv_lt_0_compat; lra). rewrite <- Rinv_opp. rewrite <- (Rinv_inv eps). apply Rinv_le_contravar; lra. }
     intros t Ht. rewrite Rabs_right by (apply Rle_ge,Rlt_le,w0; lra). apply w_c. lra. }
 exists S. split. lra. intros t Ht. specialize (B t Ht). pose proof (zn t ltac:(lra)) as zt. pose proof (w0 t ltac:(lra)) as wt. destruct (H1 t ltac:(lra)) as [R0 _]. pose proof (pow2_ge_0 (u t-1)).
 assert (C: (z t*p t)^2<=(al*w t)^2). { replace ((al*w t)^2) with (z t^2*(-(al*(w t/z t)))^2) by (field; lra). replace ((z t*p t)^2) with (z t^2*p t^2) by ring. apply Rmult_le_compat_l. apply pow2_ge_0. lra. }
 assert (C': Rabs (z t*p t)<=al*w t). { rewrite <- (Rabs_right (al*w t)) by (apply Rle_ge,Rmult_le_pos; lra). apply Rsqr_le_abs_0. unfold Rsqr. lra. } pose proof (Rle_abs (z t*p t)). unfold La. assert (al*w t<(1-d)*w t) by (apply Rmult_lt_compat_r; lra). assert ((1-d)*w t<=r t*w t) by (apply Rmult_le_compat_r; lra). lra. Qed.
(* tant que L est positive, l'etat (u-1,p) de la paire reste dans le disque de centre (F,0) et de rayon F *)
Lemma disque T1 : T1<=T -> (forall t, t<=T1 -> 0<=La t) -> forall t, t<=T1 -> (u t-1-Fa t)^2+p t^2<=Fa t^2.
Proof. intros HT HL. apply (suit (fun t => (u t-1-Fa t)^2+p t^2) (fun t => -2*(u t-1-Fa t)*(-12*m*(r t*k t)^2*k t^3*z t*La t)) Fa (fun t => -12*m*(r t*k t)^2*k t^3*z t*La t) T1).
 - intros t _. pose proof (du t) as D1. pose proof (dp' t) as D2. pose proof (dF t) as D3. dv. ring.
 - intros t _. apply dF.
 - intros t _. pose proof (pow2_ge_0 (u t-1-Fa t)). pose proof (pow2_ge_0 (p t)). lra.
 - intros t Ht. set (D := -12*m*(r t*k t)^2*k t^3*z t*La t). assert (D0: 0<=D). { unfold D. replace (-12*m*(r t*k t)^2*k t^3*z t*La t) with (12*m*((r t*k t)^2*(k t^3*(-z t*La t)))) by ring. apply Rmult_le_pos. lra. apply Rmult_le_pos. apply pow2_ge_0. apply Rmult_le_pos. apply Rlt_le,k3. apply Rmult_le_pos. pose proof (z0 t ltac:(lra)). lra. now apply HL. }
   split; auto. assert (0<=p t^2*D^2) by (apply Rmult_le_pos; apply pow2_ge_0). replace ((-2*(u t-1-Fa t)*D)^2) with (4*((u t-1-Fa t)^2*D^2)) by ring. replace (4*((u t-1-Fa t)^2+p t^2)*D^2) with (4*((u t-1-Fa t)^2*D^2)+4*(p t^2*D^2)) by ring. lra.
 - apply nul_p; apply nul_sq; auto. apply (nul_e (fun t => (u t-1)+-Fa t)). intro; ring. apply nul_p; auto. apply nul_o,nF.
 - apply nF. Qed.
Lemma dq t : (u t-1-Fa t)^2+p t^2<=Fa t^2 -> 0<=u t-1<=2*Fa t /\ -Fa t<=p t<=Fa t.
Proof. intro H. pose proof (F0 t). pose proof (pow2_ge_0 (u t-1-Fa t)). pose proof (pow2_ge_0 (p t)). split; split; nra. Qed.
Lemma La_c T1 s t : T1<=T -> (forall t, t<=T1 -> 0<=La t) -> s<=t<=T1 -> La s<=La t.
Proof. intros HT HL [H H']. apply (croit La _ s t H (fun x _ => dL x)). intros x Hx. cbv beta. destruct (dq x (disque T1 HT HL x ltac:(lra))) as [[V _] _]. pose proof (z0 x ltac:(lra)). pose proof (k3 x). destruct (st x) as [_ [r0 _]]. apply Rmult_le_pos. lra. apply Rplus_le_le_0_compat. apply Rmult_le_pos; lra. apply Rmult_le_pos; auto. apply pow2_ge_0. Qed.
Lemma La_cont a b : ctn La a b. Proof. intros t _. apply (ex_derive_continuous La). eexists. apply dL. Qed.
Theorem L0 t : t<=T -> 0<La t.
Proof. intro Ht. destruct debut as [S [ST HS]]. destruct (Rle_dec t S) as [H|H]. now apply HS. apply Rnot_le_lt. intro N. destruct (premier La S t ltac:(lra) (La_cont _ _) (HS S ltac:(lra)) N) as [c [Hc [Ec Pc]]].
 assert (P: forall s, s<=c -> 0<=La s). { intros s Hs. destruct (Rle_dec s S). now apply Rlt_le,HS. destruct (Req_dec s c) as [->|]. lra. apply Rlt_le,Pc. lra. } pose proof (La_c c S c ltac:(lra) P ltac:(lra)). pose proof (HS S ltac:(lra)). lra. Qed.
Lemma L0' t : t<=T -> 0<=La t. Proof. intro. now apply Rlt_le,L0. Qed.
Lemma D_ t : t<=T -> 0<=u t-1<=2*Fa t /\ -Fa t<=p t<=Fa t. Proof. intro H. apply dq. apply (disque T); auto. lra. exact L0'. Qed.
Lemma Lc s t : s<=t<=T -> La s<=La t. Proof. apply (La_c T). lra. exact L0'. Qed.
(* x = z/r ne fait que croitre *)
Lemma dx t : is_derive (fun t => z t*u t) t (u t^2*La t).
Proof. destruct (st t) as [E _]. pose proof (dz t) as D1. pose proof (du t) as D2. dv. unfold La. replace (u t^2*(r t*w t-z t*p t)) with (w t*u t*(r t*u t)-z t*(p t*u t^2)) by ring. rewrite E. ring. Qed.
Lemma xc s t : s<=t<=T -> z s*u s<=z t*u t.
Proof. intros [H H']. apply (croit (fun t => z t*u t) _ s t H (fun x _ => dx x)). intros x Hx. cbv beta. apply Rmult_le_pos. apply pow2_ge_0. apply L0'. lra. Qed.
Lemma xr t : z t = (z t*u t)*r t. Proof. destruct (st t) as [E _]. replace (z t*u t*r t) with (z t*(r t*u t)) by ring. rewrite E. ring. Qed.
Lemma lieu X : 0<X -> exists t, t<T /\ z t = -X*r t /\ (forall s, s<=t -> z s<=-X*r s) /\ forall s, t<=s<=T -> -X*r s<=z s.
Proof. intro X0. destruct (Lz (2*X)) as [S1 H1]. destruct (Lu (1/2) ltac:(lra)) as [S2 H2]. set (S := Rmin (Rmin S1 S2) (T-1)). assert (HS: S<=S1 /\ S<=S2 /\ S<=T-1). { unfold S. pose proof (Rmin_l (Rmin S1 S2) (T-1)). pose proof (Rmin_r (Rmin S1 S2) (T-1)). pose proof (Rmin_l S1 S2). pose proof (Rmin_r S1 S2). lra. }
 pose proof (H1 S ltac:(lra)) as Z1. pose proof (H2 S ltac:(lra)) as U1. apply Rabs_le_between in U1. assert (XS: z S*u S<=-X) by nra.
 destruct (ivt (fun t => z t*u t) S T (-X) ltac:(lra)) as [c [Hc Ec]]. { intros t _. apply (ex_derive_continuous (fun t => z t*u t)). eexists. apply dx. } left. rewrite zT. lra.
 exists c. assert (cT: c<>T). { intros ->. rewrite zT in Ec. lra. } split. lra. split. rewrite (xr c),Ec. reflexivity. split.
 - intros s Hs. rewrite (xr s) at 1. apply Rmult_le_compat_r. now apply Rlt_le,st. rewrite <- Ec. apply xc. lra.
 - intros s Hs. rewrite (xr s) at 1. apply Rmult_le_compat_r. now apply Rlt_le,st. rewrite <- Ec. apply xc. lra. Qed.
(* tant que le visiteur est loin, L^2 >= 16 r k *)
Lemma bas t : t<=T -> (forall s, s<=t -> z s<=-2*r s) -> 16*(r t*k t)<=La t^2.
Proof. intros Ht Hz. set (G := fun t => La t^2-16*(r t*k t)). assert (Gc: forall s, s<=t -> G s<=G t).
 { intros s Hs. apply (croit G (fun t => -2*z t*La t*((u t-1)*(u t^2-8*k t^3*r t))) s t Hs).
   - intros x _. destruct (st x) as [E [_ [_ E2]]]. evar_last. exact (d2_ La (fun t => r t*k t) x _ _ (dL x) (derk r p z w k x (dr x) (dz x) (dk x) E2)). fold (La x).
     replace (-2*z x*La x*((u x-1)*(u x^2-8*k x^3*r x))) with (-2*z x*La x*((u x-1)*u x^2+8*k x^3*r x-8*k x^3*(r x*u x))) by ring. rewrite E. ring.
   - intros x Hx. cbv beta. destruct (st x) as [E [r0 [k0 E2]]]. destruct (D_ x ltac:(lra)) as [[V _] _]. pose proof (z0 x ltac:(lra)) as zx. pose proof (L0' x ltac:(lra)) as Lx. specialize (Hz x ltac:(lra)).
     assert (Q: k x*r x<=1/2). { apply Rnot_lt_le. intro N. assert (4*r x^2<=z x^2). { replace (z x^2) with ((-z x)*(-z x)) by ring. replace (4*r x^2) with ((2*r x)*(2*r x)) by ring. apply Rmult_le_compat; lra. } assert (k x^2*(r x^2+4*r x^2)<=1). { rewrite <- E2. apply Rmult_le_compat_l. apply pow2_ge_0. lra. } assert (1/2*(1/2)<(k x*r x)*(k x*r x)) by (apply Rmult_le_0_lt_compat; lra). replace (k x^2*(r x^2+4*r x^2)) with (5*((k x*r x)*(k x*r x))) in * by ring. lra. }
     assert (kr0: 0<k x*r x) by now apply Rmult_lt_0_compat. assert (Q3: 8*(k x*r x)^3<=1). { assert ((k x*r x)^3<=(1/2)^3) by (apply pow_incr; lra). lra. }
     assert (U: u x^2-8*k x^3*r x = u x^2*(1-8*(k x*r x)^3)). { replace (u x^2*(1-8*(k x*r x)^3)) with (u x^2-8*k x^3*r x*((r x*u x)*(r x*u x))) by ring. rewrite E. ring. } rewrite U.
     replace (-2*z x*La x) with (2*(-z x*La x)) by ring. apply Rmult_le_pos. apply Rmult_le_pos. lra. apply Rmult_le_pos; lra. apply Rmult_le_pos; auto. apply Rmult_le_pos. apply pow2_ge_0. lra. }
 apply Rnot_lt_le. intro N. set (e := 16*(r t*k t)-La t^2). assert (e0: 0<e) by (unfold e; lra). destruct (nrk (e/32) ltac:(lra)) as [S HS]. set (s := Rmin S t). assert (Hs: s<=S /\ s<=t) by (unfold s; split; [apply Rmin_l|apply Rmin_r]).
 specialize (Gc s (proj2 Hs)). specialize (HS s (proj1 Hs)). pose proof (Rle_abs (r s*k s)). pose proof (pow2_ge_0 (La s)). unfold G in Gc. unfold e in *. lra. Qed.
(* la derivee de F par rapport a l'angle ; elle croit tant que |z| >= r/2 *)
Lemma dG t : is_derive Ga t (12*m*(r t^3*k t^5*(La t^2*(5*(k t^2*z t^2)-1)+r t*z t^2*(8*r t*k t^3+u t^2*(u t-1))))).
Proof. destruct (st t) as [_ [_ [_ E]]]. pose proof (dr t) as D1. pose proof (dz t) as D2. pose proof (dk t) as D3. pose proof (dL t) as D4. unfold Ga.
 assert (D5: is_derive (fun t => r t^4*k t^5*z t) t (r t^3*k t^5*(La t*(1-5*(k t^2*z t^2))))).
 { dv. unfold La. match goal with |- ?l = _ => replace l with (r t^3*k t^5*(4*p t*z t-5*(r t*k t^2*(r t*p t+z t*w t)*z t)+r t*w t)) by ring end. replace (4*p t*z t-5*(r t*k t^2*(r t*p t+z t*w t)*z t)+r t*w t) with (4*p t*z t-5*(p t*z t*(k t^2*(r t^2+z t^2))-p t*z t*(k t^2*z t^2))-5*(r t*w t*(k t^2*z t^2))+r t*w t) by ring. rewrite E. ring. }
 evar_last. exact (dpr (fun t => r t^4*k t^5*z t) La (-12*m) t _ _ D5 D4). cbv beta. ring. Qed.
Lemma dFG t : -12*m*(r t*k t)^2*k t^3*z t*La t = u t^2*Ga t.
Proof. destruct (st t) as [E _]. unfold Ga. replace (u t^2*(-12*m*(r t^4*k t^5*z t*La t))) with (-12*m*(r t*k t)^2*k t^3*z t*La t*((r t*u t)*(r t*u t))) by ring. rewrite E. ring. Qed.
Lemma Ga0 t : t<=T -> 0<=Ga t.
Proof. intro Ht. destruct (st t) as [_ [r0 [k0 _]]]. pose proof (z0 t Ht). pose proof (L0' t Ht). unfold Ga. replace (-12*m*(r t^4*k t^5*z t*La t)) with (12*m*(r t^4*(k t^5*(-z t*La t)))) by ring. apply Rmult_le_pos. lra. apply Rmult_le_pos. apply pow_le; lra. apply Rmult_le_pos. apply pow_le; lra. apply Rmult_le_pos; lra. Qed.
Lemma rk1 t : (r t*k t)^2<=1 /\ Rabs (z t*k t)<=1.
Proof. destruct (st t) as [_ [r0 [k0 E]]]. split. rewrite <- E. replace ((r t*k t)^2) with (k t^2*r t^2) by ring. apply Rmult_le_compat_l. apply pow2_ge_0. pose proof (pow2_ge_0 (z t)). lra. rewrite Rmult_comm,Rabs_mult,(Rabs_right (k t)) by lra. apply kz_. Qed.
Lemma nG : nul Ga.
Proof. apply (nul_e (fun t => -12*m*((r t*k t)^2*((r t*k t)^2*(z t*k t)*La t)))). intro t. unfold Ga. ring. apply nul_c. apply (nul_b _ _ (1*1*La T) T). apply nul_sq,nrk. intros t Ht. destruct (rk1 t) as [A B]. pose proof (L0 t Ht). pose proof (Lc t T ltac:(lra)). apply ab_m; [apply ab_m; auto|]; rewrite Rabs_right; auto. apply Rle_ge,pow2_ge_0. lra. Qed.
(* tant que |z| >= r/2, la paire se resserre *)
Lemma serre T1 : T1<=T -> (forall t, t<=T1 -> z t<=-(1/2)*r t) -> forall t, t<=T1 -> p t<=0.
Proof. intros HT Hz t Ht. set (dg := fun t => 12*m*(r t^3*k t^5*(La t^2*(5*(k t^2*z t^2)-1)+r t*z t^2*(8*r t*k t^3+u t^2*(u t-1))))).
 assert (Q: (p t+Ga t)^2+(u t-1-Fa t)^2<=Ga t^2).
 { apply (suit (fun t => (p t+Ga t)^2+(u t-1-Fa t)^2) (fun t => 2*(p t+Ga t)*dg t) Ga dg T1); auto.
   - intros x _. pose proof (du x) as D1. pose proof (dp' x) as D2. pose proof (dG x) as D3. pose proof (dF x) as D4. rewrite dFG in D4. fold (dg x) in D3. apply (d3_ p Ga u Fa x (u x^2) (dg x) (p x) (u x-1-Fa x) (Ga x)); auto; try ring. evar_last. exact D1. ring.
   - intros x _. apply dG.
   - intros x _. pose proof (pow2_ge_0 (u x-1-Fa x)). pose proof (pow2_ge_0 (p x+Ga x)). lra.
   - intros x Hx. assert (D0: 0<=dg x). { unfold dg. destruct (st x) as [_ [r0 [k0 E]]]. specialize (Hz x Hx). destruct (D_ x ltac:(lra)) as [[V _] _]. pose proof (pow2_ge_0 (z x)) as z2. pose proof (k3 x) as K3. apply Rmult_le_pos. lra. apply Rmult_le_pos. apply Rmult_le_pos; apply pow_le; lra. apply Rplus_le_le_0_compat.
      - apply Rmult_le_pos. apply pow2_ge_0. assert (r x^2<=4*z x^2). { replace (r x^2) with (r x*r x) by ring. replace (4*z x^2) with ((-2*z x)*(-2*z x)) by ring. apply Rmult_le_compat; lra. } assert (k x^2*(r x^2+z x^2)<=k x^2*(4*z x^2+z x^2)). { apply Rmult_le_compat_l. apply pow2_ge_0. lra. } rewrite E in *. replace (k x^2*(4*z x^2+z x^2)) with (5*(k x^2*z x^2)) in * by ring. lra.
      - apply Rmult_le_pos. apply Rmult_le_pos; lra. apply Rplus_le_le_0_compat. apply Rmult_le_pos; lra. apply Rmult_le_pos; auto. apply pow2_ge_0. }
     split; auto. assert (0<=(u x-1-Fa x)^2*dg x^2) by (apply Rmult_le_pos; apply pow2_ge_0). replace ((2*(p x+Ga x)*dg x)^2) with (4*((p x+Ga x)^2*dg x^2)) by ring. replace (4*((p x+Ga x)^2+(u x-1-Fa x)^2)*dg x^2) with (4*((p x+Ga x)^2*dg x^2)+4*((u x-1-Fa x)^2*dg x^2)) by ring. lra.
   - apply nul_p; apply nul_sq. apply nul_p; auto. apply nG. apply (nul_e (fun t => (u t-1)+-Fa t)). intro; ring. apply nul_p; auto. apply nul_o,nF.
   - apply nG. }
 pose proof (Ga0 t ltac:(lra)). pose proof (pow2_ge_0 (u t-1-Fa t)). apply Rnot_lt_le. intro N. assert (0<p t*p t) by now apply Rmult_lt_0_compat. assert (0<=p t*Ga t) by (apply Rmult_le_pos; lra). replace ((p t+Ga t)^2) with (p t*p t+2*(p t*Ga t)+Ga t^2) in Q by ring. lra. Qed.
(* z k ne fait que croitre, et la vitesse de cette croissance est k^3 r L *)
Lemma dzk t : is_derive (fun t => z t*k t) t (k t^3*(r t*La t)).
Proof. destruct (st t) as [_ [_ [_ E]]]. pose proof (dz t) as D1. pose proof (dk t) as D2. assert (K: w t*k t = w t*k t*(k t^2*(r t^2+z t^2))) by (rewrite E; ring). dv. unfold La. transitivity (w t*k t-z t*k t^3*(r t*p t+z t*w t)). ring. rewrite K. ring. Qed.
Theorem premier_passage : p T<0.
Proof. destruct (lieu 2 ltac:(lra)) as [Ta [TaT [Ea [Pa Qa]]]]. destruct (lieu (1/2) ltac:(lra)) as [Tb [TbT [Eb [Pb Qb]]]].
 assert (ab: Ta<=Tb). { apply Rnot_lt_le. intro N. pose proof (Pa Tb ltac:(lra)). destruct (st Tb) as [_ [r0 _]]. lra. }
 set (q := r Ta*k Ta). assert (q0: 0<q /\ q*q = 1/5). { destruct (st Ta) as [_ [r0 [k0 E]]]. split. now apply Rmult_lt_0_compat. unfold q. rewrite Ea in E. replace (r Ta*k Ta*(r Ta*k Ta)) with (1/5*(k Ta^2*(r Ta^2+(-(2)*r Ta)^2))) by field. rewrite E. ring. }
 assert (q1: 447/1000<=q) by nra.
 assert (La2: 267/100<=La Ta). { pose proof (bas Ta ltac:(lra) (fun s Hs => Rle_trans _ _ _ (Pa s Hs) (Req_le _ _ ltac:(ring)))) as B. fold q in B. pose proof (L0 Ta ltac:(lra)). nra. }
 assert (V: forall t, Tb<=t<=T -> u t-1<Fa t).
 { intros t Ht. set (c1 := 4*m/(267/100)). assert (c0: 0<c1) by (unfold c1; apply Rmult_lt_0_compat; lra).
   assert (S1: -(u Ta-1-c1*(z Ta*k Ta))<=-(u t-1-c1*(z t*k t))).
   { apply (croit (fun t => -(u t-1-c1*(z t*k t))) (fun t => p t*u t^2+c1*(k t^3*(r t*La t))) Ta t ltac:(lra)).
     - intros x _. pose proof (du x) as D1. pose proof (dzk x) as D2. evar_last. apply (is_derive_opp (fun t => u t-1-c1*(z t*k t))). apply (is_derive_minus (fun t => u t-1) (fun t => c1*(z t*k t))). apply (is_derive_minus u (fun _ => 1)). exact D1. apply is_derive_const. apply (is_derive_scal (fun t => z t*k t) x c1 _ D2). unfold opp,minus,plus,opp,zero; simpl. ring.
     - intros x Hx. cbv beta. destruct (D_ x ltac:(lra)) as [_ [P _]]. pose proof (Lc Ta x ltac:(lra)) as Lx. destruct (st x) as [_ [r0 _]]. pose proof (k3 x) as K3. pose proof (Fu x) as FU. assert (rk: 0<r x*k x^3) by now apply Rmult_lt_0_compat.
       assert (A1: -(4*m*r x*k x^3)<=p x*u x^2). { rewrite <- FU. replace (-(Fa x*u x^2)) with (-Fa x*u x^2) by ring. apply Rmult_le_compat_r; auto. apply pow2_ge_0. }
       assert (A2: 4*m*r x*k x^3<=c1*(k x^3*(r x*La x))). { replace (4*m*r x*k x^3) with (c1*(267/100*(r x*k x^3))) by (unfold c1; field). apply Rmult_le_compat_l. lra. replace (k x^3*(r x*La x)) with (La x*(r x*k x^3)) by ring. apply Rmult_le_compat_r; lra. } lra. }
   destruct (D_ Ta ltac:(lra)) as [[_ Va] _]. assert (Fq: Fa Ta = 4*m*q/5). { unfold Fa. fold q. replace (4*m*q^3) with (4*m*q*(q*q)) by ring. rewrite (proj2 q0). field. } rewrite Fq in Va.
   assert (zk: z Ta*k Ta = -2*q) by (unfold q; rewrite Ea; ring). rewrite zk in S1. destruct (st t) as [_ [r0 [k0 E]]]. pose proof (z0 t ltac:(lra)) as zt. assert (zk2: 0<=c1*(-z t*k t)) by (apply Rmult_le_pos; [lra|apply Rmult_le_pos; lra]).
   assert (V1: u t-1<=8*m*q/5+2*c1*q). { replace (c1*(-2*q)) with (-(2*c1*q)) in S1 by ring. replace (c1*(-z t*k t)) with (-(c1*(z t*k t))) in zk2 by ring. lra. }
   assert (R2: 2*q<=r t*k t). { pose proof (Qb t Ht) as Zt. assert (z t^2<=r t^2/4). { replace (z t^2) with ((-z t)*(-z t)) by ring. replace (r t^2/4) with ((1/2*r t)*(1/2*r t)) by field. apply Rmult_le_compat; lra. } assert (1<=5/4*((r t*k t)*(r t*k t))). { rewrite <- E. replace (5/4*(r t*k t*(r t*k t))) with (k t^2*(r t^2+r t^2/4)) by field. apply Rmult_le_compat_l. apply pow2_ge_0. lra. } assert (0<r t*k t) by now apply Rmult_lt_0_compat. apply Rnot_lt_le. intro N. assert ((r t*k t)*(r t*k t)<(2*q)*(2*q)) by (apply Rmult_le_0_lt_compat; lra). replace (2*q*(2*q)) with (4*(q*q)) in * by ring. lra. }
   assert (F1: 32*m*q/5<=Fa t). { unfold Fa. replace (32*m*q/5) with (4*m*(2*q)^3). apply Rmult_le_compat_l. lra. apply pow_incr. lra. replace (4*m*(2*q)^3) with (32*m*q*(q*q)) by ring. rewrite (proj2 q0). field. }
   assert (mq: 0<m*q) by now apply Rmult_lt_0_compat. replace (8*m*q/5+2*c1*q) with ((8/5+8/(267/100))*(m*q)) in V1 by (unfold c1; field). replace (32*m*q/5) with (32/5*(m*q)) in F1 by field. assert ((8/5+8/(267/100))*(m*q)<32/5*(m*q)) by (apply Rmult_lt_compat_r; lra). lra. }
 assert (pb: p Tb<=0). { apply (serre Tb ltac:(lra)); [|lra]. intros s Hs. pose proof (Pb s Hs). lra. }
 destruct (MVT_gen p Tb T (fun t => u t^2*(u t-1-Fa t))) as [c [Hc Ec]]. intros x _. apply dp'. intros x _. apply continuity_pt_filterlim,(ex_derive_continuous p). eexists. apply dp.
 rewrite Rmin_left,Rmax_right in Hc by lra. pose proof (V c Hc) as Vc. assert (U2: 0<u c^2) by (apply pow_lt,u0). assert (0<u c^2*(Fa c-(u c-1))) by (apply Rmult_lt_0_compat; lra). assert (0<u c^2*(Fa c-(u c-1))*(T-Tb)) by (apply Rmult_lt_0_compat; lra). replace (u c^2*(u c-1-Fa c)*(T-Tb)) with (-(u c^2*(Fa c-(u c-1))*(T-Tb))) in Ec by ring. lra. Qed.
End A.
