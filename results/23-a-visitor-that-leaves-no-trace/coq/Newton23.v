(* Du mouvement special aux equations de Newton, pour des masses, un rayon et une energie quelconques. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Speciale Limite23 Famille Contin Depuis Faible Seuil Retour Symetrie Fin23 Visitor. Open Scope R_scope.
Lemma dP1 (r p u h:R->R) a c t : r t*u t = 1 -> is_derive r t (c*p t) -> is_derive h t (c*u t^2) -> is_derive (fun t => a*(r t*cos (h t))) t (c*(a*(p t*cos (h t)-u t*sin (h t)))).
Proof. intros E H1 H2. dv. replace (r t*(c*u t^2*-sin (h t))) with (-(r t*u t)*c*u t*sin (h t)) by ring. match goal with |- ?l = ?q => replace l with (a*c*(p t*cos (h t)-(r t*u t)*u t*sin (h t))) by ring end. rewrite E. ring. Qed.
Lemma dP2 (r p u h:R->R) a c t : r t*u t = 1 -> is_derive r t (c*p t) -> is_derive h t (c*u t^2) -> is_derive (fun t => a*(r t*sin (h t))) t (c*(a*(p t*sin (h t)+u t*cos (h t)))).
Proof. intros E H1 H2. dv. match goal with |- ?l = ?q => replace l with (a*c*(p t*sin (h t)+(r t*u t)*u t*cos (h t))) by ring end. rewrite E. ring. Qed.
Lemma dV1 (r p u h k:R->R) m a c t : is_derive p t (c*(u t^3-u t^2-4*m*r t*k t^3)) -> is_derive u t (c*(-p t*u t^2)) -> is_derive h t (c*u t^2) -> is_derive (fun t => c*(a*(p t*cos (h t)-u t*sin (h t)))) t (-(c*c)*a*(u t^2+4*m*r t*k t^3)*cos (h t)).
Proof. intros H1 H2 H3. dv. ring. Qed.
Lemma dV2 (r p u h k:R->R) m a c t : is_derive p t (c*(u t^3-u t^2-4*m*r t*k t^3)) -> is_derive u t (c*(-p t*u t^2)) -> is_derive h t (c*u t^2) -> is_derive (fun t => c*(a*(p t*sin (h t)+u t*cos (h t)))) t (-(c*c)*a*(u t^2+4*m*r t*k t^3)*sin (h t)).
Proof. intros H1 H2 H3. dv. ring. Qed.
Lemma dZ1 (z w:R->R) b a c t : is_derive z t (c*w t) -> is_derive (fun t => b*(a*z t)) t (b*(c*(a*w t))). Proof. intro H. dv. ring. Qed.
Lemma dZ2 (w:R->R) b a c l t : is_derive w t (c*l) -> is_derive (fun t => b*(c*(a*w t))) t (b*(c*c*a*l)). Proof. intro H. dv. ring. Qed.
Lemma dOp (g:R->R) l t : is_derive g t l -> is_derive (fun t => -g t) t (-l). Proof. intro H. dv. ring. Qed.
Lemma d0_ t : is_derive (fun _:R => 0) t 0. Proof. auto_derive; auto. Qed.
Lemma ch_ (x:vec) (f:nat->R->R) i a c t l : is_derive (f i) (a+c*t) l -> is_derive (fun t => f i (a+c*t)) t (c*l).
Proof. intro D. evar_last. apply (is_derive_comp (f i) (fun t => a+c*t) t l c D). auto_derive; auto. ring. unfold scal; simpl; unfold mult; simpl. ring. Qed.
Section Mot.
Variables (M a m T e:R)(x:vec). Hypotheses (HM:0<M)(Ha:0<a)(He:0<e<1/2)(J:Vis.Inv e x)(M6:x 6%nat = m).
Definition cad := sqrt (M/(4*a^3)).
Let Mm : 0<m<=2. Proof. destruct J as [_ [_ [_ [_ [Q _]]]]]. now rewrite M6 in Q. Qed.
Lemma a3 : 0<a^3. Proof. now apply pow_lt. Qed.
Lemma cad0 : 0<cad. Proof. unfold cad. pose proof a3. apply sqrt_lt_R0. apply Rmult_lt_0_compat; auto. apply Rinv_0_lt_compat. lra. Qed.
Lemma cad2 : cad*cad = M/(4*a^3). Proof. unfold cad. pose proof a3. apply sqrt_sqrt. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. lra. Qed.
Definition X_ i t := mv x (T+cad*t) i.
Definition mo : motion := Motion
 (fun i t j => match i,j with
  | 0%nat,0%nat => a*(X_ 0 t*cos (X_ 7 t)) | 0%nat,1%nat => a*(X_ 0 t*sin (X_ 7 t)) | 0%nat,2%nat => -(m/(2+m))*(a*X_ 2 t)
  | 1%nat,0%nat => -(a*(X_ 0 t*cos (X_ 7 t))) | 1%nat,1%nat => -(a*(X_ 0 t*sin (X_ 7 t))) | 1%nat,2%nat => -(m/(2+m))*(a*X_ 2 t) | 2%nat,2%nat => 2/(2+m)*(a*X_ 2 t) | _,_ => 0 end)
 (fun i t j => match i,j with
  | 0%nat,0%nat => cad*(a*(X_ 1 t*cos (X_ 7 t)-X_ 4 t*sin (X_ 7 t))) | 0%nat,1%nat => cad*(a*(X_ 1 t*sin (X_ 7 t)+X_ 4 t*cos (X_ 7 t))) | 0%nat,2%nat => -(m/(2+m))*(cad*(a*X_ 3 t))
  | 1%nat,0%nat => -(cad*(a*(X_ 1 t*cos (X_ 7 t)-X_ 4 t*sin (X_ 7 t)))) | 1%nat,1%nat => -(cad*(a*(X_ 1 t*sin (X_ 7 t)+X_ 4 t*cos (X_ 7 t)))) | 1%nat,2%nat => -(m/(2+m))*(cad*(a*X_ 3 t)) | 2%nat,2%nat => 2/(2+m)*(cad*(a*X_ 3 t)) | _,_ => 0 end).
Lemma dX i t : (i<8)%nat -> is_derive (X_ i) t (cad*df (mv x (T+cad*t)) i).
Proof. intro Hi. unfold X_. apply (ch_ x (fun i t => mv x t i) i T cad t). now apply (mv_d e He). Qed.
Lemma IX t : X_ 0 t*X_ 4 t = 1 /\ 0<X_ 0 t /\ 0<X_ 5 t /\ X_ 5 t^2*(X_ 0 t^2+X_ 2 t^2) = 1 /\ X_ 6 t = m /\ (2+m)*((X_ 1 t^2+(X_ 4 t-1)^2)/2-e-4*m*X_ 5 t)+m*X_ 3 t^2/2 = 0.
Proof. pose proof (mv_I e He x (T+cad*t) J) as [H1 [H2 [H3 [H4 [_ H5]]]]]. pose proof (mu e He x (T+cad*t) J) as H6. rewrite M6 in H6. unfold nrj in H5. rewrite H6 in H5. unfold X_. repeat (split; auto). Qed.
Lemma dsym p q : dist p q = dist q p. Proof. unfold dist. f_equal. ring. Qed.
Lemma cs_ v : cos v*cos v+sin v*sin v = 1. Proof. apply cs1. Qed.
Lemma d01 t : dist (pos mo 0 t) (pos mo 1 t) = 2*(a*X_ 0 t).
Proof. destruct (IX t) as [_ [r0 _]]. unfold dist. cbn [mo pos]. set (r := X_ 0 t) in *. set (h := X_ 7 t). set (z := X_ 2 t). pose proof (cs_ h) as C. match goal with |- sqrt ?v = _ => replace v with (Rsqr (2*(a*r))*(cos h*cos h+sin h*sin h)) by (unfold Rsqr; ring) end. rewrite C,Rmult_1_r. apply sqrt_Rsqr. assert (0<a*r) by now apply Rmult_lt_0_compat. lra. Qed.
Lemma dk1 t : sqrt (a^2*(X_ 0 t^2+X_ 2 t^2)) = a/X_ 5 t.
Proof. destruct (IX t) as [_ [_ [k0 [Q _]]]]. set (k := X_ 5 t) in *. replace (a^2*(X_ 0 t^2+X_ 2 t^2)) with (Rsqr (a/k)). apply sqrt_Rsqr. apply Rmult_le_pos. lra. now apply Rlt_le,Rinv_0_lt_compat. unfold Rsqr. apply Rmult_eq_reg_l with (k^2); [|apply Rgt_not_eq,pow_lt; auto]. replace (k^2*(a^2*(X_ 0 t^2+X_ 2 t^2))) with (a^2*(k^2*(X_ 0 t^2+X_ 2 t^2))) by ring. rewrite Q. field. lra. Qed.
Lemma d02 t : dist (pos mo 0 t) (pos mo 2 t) = a/X_ 5 t.
Proof. rewrite <- dk1. unfold dist. cbn [mo pos]. set (r := X_ 0 t). set (h := X_ 7 t). set (z := X_ 2 t). pose proof (cs_ h) as C. f_equal. transitivity (a^2*(r^2*(cos h*cos h+sin h*sin h)+z^2)). field. lra. rewrite C. ring. Qed.
Lemma d12 t : dist (pos mo 1 t) (pos mo 2 t) = a/X_ 5 t.
Proof. rewrite <- dk1. unfold dist. cbn [mo pos]. set (r := X_ 0 t). set (h := X_ 7 t). set (z := X_ 2 t). pose proof (cs_ h) as C. f_equal. transitivity (a^2*(r^2*(cos h*cos h+sin h*sin h)+z^2)). field. lra. rewrite C. ring. Qed.
Theorem mo_nc : no_collision mo.
Proof. intro t. rewrite d01,d02,d12. destruct (IX t) as [_ [r0 [k0 _]]]. assert (0<a*X_ 0 t) by now apply Rmult_lt_0_compat. assert (0<a/X_ 5 t) by (apply Rmult_lt_0_compat; [auto|now apply Rinv_0_lt_compat]). lra. Qed.
Theorem mo_iso : isosceles mo. Proof. intro t. cbn [mo pos]. repeat split; ring. Qed.
Theorem mo_newton : newton M M (m*M) mo.
Proof. intros t j Hj. destruct (IX t) as [Eu [r0 [k0 [_ [M6' _]]]]]. assert (Uu: X_ 4 t = /X_ 0 t) by (apply Rmult_eq_reg_l with (X_ 0 t); [rewrite Rinv_r by lra; exact Eu|lra]).
 unfold pull. rewrite (dsym (pos mo 1 t) (pos mo 0 t)),(dsym (pos mo 2 t) (pos mo 0 t)),(dsym (pos mo 2 t) (pos mo 1 t)),d01,d02,d12. pose proof cad2 as C2. pose proof (Rgt_not_eq _ _ Ha) as an. assert (mn: 2+m<>0) by lra.
 pose proof (dX 0 t ltac:(lia)) as D0. pose proof (dX 1 t ltac:(lia)) as D1. pose proof (dX 2 t ltac:(lia)) as D2. pose proof (dX 3 t ltac:(lia)) as D3. pose proof (dX 4 t ltac:(lia)) as D4. pose proof (dX 7 t ltac:(lia)) as D7. cbn [df] in D0,D1,D2,D3,D4,D7. fold (X_ 1 t) (X_ 4 t) (X_ 6 t) (X_ 0 t) (X_ 5 t) (X_ 3 t) (X_ 2 t) in D0,D1,D2,D3,D4,D7. rewrite M6' in D1,D3.
 pose proof (dP1 (X_ 0) (X_ 1) (X_ 4) (X_ 7) a cad t Eu D0 D7) as P1. pose proof (dP2 (X_ 0) (X_ 1) (X_ 4) (X_ 7) a cad t Eu D0 D7) as P2. pose proof (dV1 (X_ 0) (X_ 1) (X_ 4) (X_ 7) (X_ 5) m a cad t D1 D4 D7) as V1. pose proof (dV2 (X_ 0) (X_ 1) (X_ 4) (X_ 7) (X_ 5) m a cad t D1 D4 D7) as V2.
 pose proof (fun b => dZ1 (X_ 2) (X_ 3) b a cad t D2) as Z1. pose proof (fun b => dZ2 (X_ 3) b a cad _ t D3) as Z2. rewrite C2,Uu in V1,V2. pose proof (fun b => eq_ind _ (fun v => is_derive (fun t => b*(cad*(a*X_ 3 t))) t (b*(v*a*(-4*(2+m)*X_ 2 t*X_ 5 t^3)))) (Z2 b) _ C2) as Z3. clear Z2 D0 D1 D2 D3 D4 D7.
 cbn [mo pos vel]. set (r := X_ 0 t) in *. set (k := X_ 5 t) in *. set (h := X_ 7 t) in *. set (z := X_ 2 t) in *.
 destruct j as [|[|[|j]]]; [| | |lia]; (split; [|split; [|split; [|split; [|split]]]]).
 - exact P1. - evar_last. exact V1. field. lra. - exact (dOp _ _ t P1). - evar_last. exact (dOp _ _ t V1). field. lra. - apply d0_. - evar_last. apply d0_. field. lra.
 - exact P2. - evar_last. exact V2. field. lra. - exact (dOp _ _ t P2). - evar_last. exact (dOp _ _ t V2). field. lra. - apply d0_. - evar_last. apply d0_. field. lra.
 - exact (Z1 _). - evar_last. exact (Z3 _). field. lra. - exact (Z1 _). - evar_last. exact (Z3 _). field. lra. - exact (Z1 _). - evar_last. exact (Z3 _). field. lra. Qed.
Theorem mo_energy t : energy M M (m*M) mo t = -(M^2/(4*a)*(1-2*e)).
Proof. unfold energy,speed2. rewrite d01,d02,d12. cbn [mo vel]. destruct (IX t) as [Eu [r0 [k0 [_ [_ N]]]]]. pose proof (cs_ (X_ 7 t)) as C. pose proof cad2 as C2. assert (Uu: /X_ 0 t = X_ 4 t) by (apply Rmult_eq_reg_l with (X_ 0 t); [rewrite Rinv_r by lra; lra|lra]).
 set (r := X_ 0 t) in *. set (k := X_ 5 t) in *. set (h := X_ 7 t) in *. set (p := X_ 1 t) in *. set (u := X_ 4 t) in *. set (w := X_ 3 t) in *.
 transitivity ((cad*cad)*a^2*M*((p^2+u^2)*(cos h*cos h+sin h*sin h)+m*w^2/(2+m))-M^2/(2*a)*/r-2*(m*M^2)/a*k). field. lra. rewrite C,C2,Uu. transitivity (M^2/(4*a)*((2/(2+m))*((2+m)*((p^2+(u-1)^2)/2-e-4*m*k)+m*w^2/2)-(1-2*e))). field. lra. rewrite N. field. lra. Qed.
End Mot.
