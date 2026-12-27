(* Quand la vitesse finale du troisieme corps laisse de l'energie a la paire, les deux jumeaux s'eloignent l'un de l'autre pour toujours, a une vitesse limite, dans une direction limite. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Conti Mouv Asy Fin25. Open Scope R_scope.
Definition vers (f:R->R) (l:R) := forall h, 0<h -> exists T, forall t, T<=t -> Rabs (f t-l)<=h.
Lemma vers_ext f g l : (forall t, f t = g t) -> vers f l -> vers g l. Proof. intros E H h h0. destruct (H h h0) as [T HT]. exists T. intros t Ht. rewrite <- E. now apply HT. Qed.
Lemma vers_p f g l k : vers f l -> vers g k -> vers (fun t => f t+g t) (l+k).
Proof. intros H K h h0. destruct (H (h/2) ltac:(lra)) as [T1 H1]. destruct (K (h/2) ltac:(lra)) as [T2 H2]. exists (Rmax T1 T2). intros t Ht. specialize (H1 t (Rle_trans _ _ _ (Rmax_l _ _) Ht)). specialize (H2 t (Rle_trans _ _ _ (Rmax_r _ _) Ht)). replace (f t+g t-(l+k)) with ((f t-l)+(g t-k)) by ring. eapply Rle_trans. apply Rabs_triang. lra. Qed.
Lemma vers_c c : vers (fun _ => c) c. Proof. intros h h0. exists 0. intros t _. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. lra. Qed.
Lemma vers_b f l : vers f l -> exists T B, 0<B /\ forall t, T<=t -> Rabs (f t)<=B.
Proof. intro H. destruct (H 1 ltac:(lra)) as [T HT]. exists T,(Rabs l+1). split. pose proof (Rabs_pos l). lra. intros t Ht. specialize (HT t Ht). replace (f t) with ((f t-l)+l) by ring. eapply Rle_trans. apply Rabs_triang. lra. Qed.
Lemma vers_m f g l k : vers f l -> vers g k -> vers (fun t => f t*g t) (l*k).
Proof. intros H K h h0. destruct (vers_b f l H) as [T0 [B [B0 HB]]]. set (D := B+Rabs k+1). pose proof (Rabs_pos k) as k0. assert (D0: 0<D) by (unfold D; lra). assert (Q: 0<h/(2*D)) by (apply Rmult_lt_0_compat; [auto|apply Rinv_0_lt_compat; lra]). destruct (H _ Q) as [T1 H1]. destruct (K _ Q) as [T2 H2]. exists (Rmax T0 (Rmax T1 T2)). intros t Ht.
 pose proof (Rmax_l T0 (Rmax T1 T2)). pose proof (Rmax_r T0 (Rmax T1 T2)). pose proof (Rmax_l T1 T2). pose proof (Rmax_r T1 T2). specialize (HB t ltac:(lra)). specialize (H1 t ltac:(lra)). specialize (H2 t ltac:(lra)). replace (f t*g t-l*k) with (f t*(g t-k)+(f t-l)*k) by ring. eapply Rle_trans. apply Rabs_triang. rewrite !Rabs_mult.
 assert (Rabs (f t)*Rabs (g t-k)<=B*(h/(2*D))) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs (f t-l)*Rabs k<=h/(2*D)*Rabs k) by (apply Rmult_le_compat_r; auto). assert (E: h = 2*D*(h/(2*D))) by (field; lra). assert (B*(h/(2*D))+h/(2*D)*Rabs k<=D*(h/(2*D))). { replace (B*(h/(2*D))+h/(2*D)*Rabs k) with ((B+Rabs k)*(h/(2*D))) by ring. apply Rmult_le_compat_r; [lra|unfold D; lra]. } lra. Qed.
Lemma vers_o f l : vers f l -> vers (fun t => -f t) (-l). Proof. intros H h h0. destruct (H h h0) as [T HT]. exists T. intros t Ht. specialize (HT t Ht). replace (-f t- -l) with (-(f t-l)) by ring. now rewrite Rabs_Ropp. Qed.
Lemma vers_co (g:R->R) f l : continuous g l -> vers f l -> vers (fun t => g (f t)) (g l).
Proof. intros C H h h0. destruct (proj1 (filterlim_locally g (g l)) C (mkposreal h h0)) as [d Hd]. destruct (H (d/2)) as [T HT]. pose proof (cond_pos d). lra. exists T. intros t Ht. apply Rlt_le. apply (Hd (f t)). change (Rabs (f t-l)<d). specialize (HT t Ht). pose proof (cond_pos d). lra. Qed.
Lemma vers_af f l c T0 : 0<c -> vers f l -> vers (fun t => f (T0+c*t)) l.
Proof. intros c0 H h h0. destruct (H h h0) as [T HT]. exists ((T-T0)/c). intros t Ht. apply HT. apply Rmult_le_compat_l with (r := c) in Ht; [|lra]. replace (c*((T-T0)/c)) with (T-T0) in Ht by (field; lra). lra. Qed.
Lemma dmin_ (f:R->R) c t l : is_derive f t l -> is_derive (fun t => f t-c*t) t (l-c). Proof. intro D. dv. ring. Qed.
Lemma dopm (f:R->R) c t l : is_derive f t l -> is_derive (fun t => -(f t-c*t)) t (-(l-c)). Proof. intro D. dv. ring. Qed.
(* une fonction dont la derivee a une limite croit comme cette limite fois le temps *)
Lemma pente f f' l : (forall t, is_derive f t (f' t)) -> vers f' l -> vers (fun t => f t/t) l.
Proof. intros D H h h0. destruct (H (h/2) ltac:(lra)) as [T1 HT]. set (T := Rmax T1 1). assert (T1': T1<=T /\ 1<=T) by (split; [apply Rmax_l|apply Rmax_r]). set (A := Rabs (f T-l*T)). pose proof (Rabs_pos (f T-l*T)) as A0. fold A in A0. exists (T+2*A/h). intros t Ht. assert (Q0: 0<=2*A/h) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra]).
 assert (U1: f T-(l+h/2)*T>=f t-(l+h/2)*t). { apply Rle_ge. assert (Q: -(f T-(l+h/2)*T)<=-(f t-(l+h/2)*t)); [|lra]. apply (croit (fun t => -(f t-(l+h/2)*t)) (fun t => -(f' t-(l+h/2))) T t ltac:(lra)). intros s _. now apply dopm.
   intros s Hs. cbv beta. specialize (HT s ltac:(lra)). apply Rabs_le_between in HT. lra. }
 assert (U2: f T-(l-h/2)*T<=f t-(l-h/2)*t). { apply (croit (fun t => f t-(l-h/2)*t) (fun t => f' t-(l-h/2)) T t ltac:(lra)). intros s _. now apply dmin_. intros s Hs. cbv beta. specialize (HT s ltac:(lra)). apply Rabs_le_between in HT. lra. }
 assert (t0: 0<t) by lra. assert (B: Rabs (f t-l*t)<=A+h/2*t). { pose proof (Rle_abs (f T-l*T)) as B1. pose proof (Rle_abs (-(f T-l*T))) as B2. rewrite Rabs_Ropp in B2. fold A in B1,B2. assert (0<=h/2*T) by (apply Rmult_le_pos; lra). apply Rabs_le. lra. }
 replace (f t/t-l) with ((f t-l*t)/t) by (field; lra). unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/t)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). apply Rmult_le_reg_r with t; auto. rewrite Rmult_assoc,Rinv_l by lra. rewrite Rmult_1_r. assert (E: A = h/2*(2*A/h)) by (field; lra). assert (h/2*(2*A/h)<=h/2*t) by (apply Rmult_le_compat_l; lra). lra. Qed.
Lemma mono_lim (f:R->R) T B : (forall s t, T<=s<=t -> f s<=f t) -> (forall t, T<=t -> f t<=B) -> exists l, vers f l.
Proof. intros M H. destruct (completeness (fun y => exists t, T<=t /\ y = f t)) as [l [U L]]. exists B. intros y [t [Ht ->]]. now apply H. exists (f T),T. split; auto. lra.
 exists l. intros h h0. assert (N: exists t, T<=t /\ l-h<f t). { apply NNPP. intro N. assert (l<=l-h); [|lra]. apply L. intros y [t [Ht ->]]. apply Rnot_lt_le. intro G. apply N. exists t. auto. } destruct N as [t0 [Ht0 G]]. exists t0. intros t Ht. assert (f t0<=f t) by (apply M; lra). assert (f t<=l) by (apply U; exists t; split; auto; lra). apply Rabs_le. lra. Qed.
Lemma vers_inv f T c : 0<c -> (forall t, T<=t -> c*(t-T)<=f t) -> vers (fun t => /f t) 0.
Proof. intros c0 H h h0. exists (T+/(h*c)+1). intros t Ht. assert (Q: 0</(h*c)) by (apply Rinv_0_lt_compat,Rmult_lt_0_compat; auto). specialize (H t ltac:(lra)). assert (P: /h<c*(t-T)). { replace (/h) with (c*/(h*c)) by (field; lra). apply Rmult_lt_compat_l; lra. } assert (I: 0</h) by now apply Rinv_0_lt_compat. rewrite Rminus_0_r,Rabs_right by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). rewrite <- (Rinv_inv h). apply Rinv_le_contravar; lra. Qed.
Lemma dq2 (r:R->R) t l : is_derive r t l -> is_derive (fun t => r t^2) t (2*(r t*l)). Proof. intro D. dv. ring. Qed.
Lemma dq3 (r p:R->R) t l k : is_derive r t l -> is_derive p t k -> is_derive (fun t => 2*(r t*p t)) t (2*(l*p t+r t*k)). Proof. intros D D'. dv. ring. Qed.
Lemma dq4 (f:R->R) c T t l : is_derive f t l -> is_derive (fun t => f t-c/2*(t-T)^2) t (l-c*(t-T)). Proof. intro D. dv. field. Qed.
Lemma dq5 (f:R->R) c T t l : t-T<>0 -> is_derive f t l -> is_derive (fun t => -(f t+c*/(t-T))) t (-(l-c*/(t-T)^2)). Proof. intros N D. dv; auto. field. auto. Qed.
Section E.
Variables e mm : R. Hypotheses (He : 1/2<e<=1) (Hmm : 0<mm).
Notation Inv := (Mouv.Inv e mm). Notation eta := (eta e).
Variable x : vec. Hypothesis J : Inv x.
Notation X := (fun i t => mv x t i). Notation m := (x 6%nat). Notation om := (om x).
Lemma w_lim : vers (X 3%nat) om. Proof. intros h h0. destruct (om_lim e mm He Hmm x J h h0) as [T [_ H]]. exists T. exact H. Qed.
Definition S2 := 2*eta-kap x*om^2.
Hypothesis S0 : 0<S2.
Lemma dr2 t : is_derive (fun t => X 0%nat t^2) t (2*(X 0%nat t*X 1%nat t)).
Proof. exact (dq2 (X 0%nat) t _ (D_ e mm He Hmm x t 0 J ltac:(lia))). Qed.
Lemma drp t : exists l, is_derive (fun t => 2*(X 0%nat t*X 1%nat t)) t l /\ 2*(2*eta-kap x*X 3%nat t^2)<=l.
Proof. eexists. split. exact (dq3 (X 0%nat) (X 1%nat) t _ _ (D_ e mm He Hmm x t 0 J ltac:(lia)) (D_ e mm He Hmm x t 1 J ltac:(lia))).
 cbn [df]. pose proof (mv_I e mm He Hmm x t J) as It. pose proof (m6 e mm He Hmm x t J) as M6. pose proof (en e mm _ It) as En. pose proof (bornes e mm He Hmm _ It) as [B1 [_ [_ [B4 [B5 _]]]]]. rewrite M6 in *. destruct It as [Ur [r0 [k0 [Kr [[m0 _] _]]]]]. rewrite M6 in m0.
 set (r := mv x t 0%nat) in *. set (p := mv x t 1%nat) in *. set (z := mv x t 2%nat) in *. set (w := mv x t 3%nat) in *. set (u := mv x t 4%nat) in *. set (k := mv x t 5%nat) in *. unfold kap,Asy.eta.
 replace (p*p+r*(u^3-u^2-4*m*r*k^3)) with (2*((p^2+(u-1)^2)/2+m*w^2/(2*(2+m)))-m/(2+m)*w^2-1+u+u*(r*u-1)*(u-1)-4*m*k*(k*r)^2) by (field; lra). rewrite Ur,En. assert (0<=(k*r)^2<=1) by (split; [apply pow2_ge_0|]; rewrite <- (pow1 2); apply pow_incr; split; [apply Rmult_le_pos; lra|exact B5]). assert (0<4*m*k) by (apply Rmult_lt_0_compat; lra). nra. Qed.
Lemma r_grand : exists T, 0<=T /\ forall t, T<=t -> 0<X 1%nat t /\ S2/2*(t-T)^2<=X 0%nat t^2.
Proof. pose proof (kap0 e mm x J) as [K0 K1]. assert (Q: exists T1, 0<=T1 /\ forall t, T1<=t -> kap x*X 3%nat t^2<=kap x*om^2+S2/2).
 { assert (V: vers (fun t => X 3%nat t*X 3%nat t) (om*om)) by (apply vers_m; apply w_lim). destruct (V (S2/2) ltac:(lra)) as [T1 H1]. exists (Rmax 0 T1). split. apply Rmax_l. intros t Ht. specialize (H1 t (Rle_trans _ _ _ (Rmax_r 0 T1) Ht)). cbv beta in *. apply Rabs_le_between in H1. replace (mv x t 3%nat^2) with (mv x t 3%nat*mv x t 3%nat) by ring. replace (om^2) with (om*om) by ring.
   assert (kap x*(mv x t 3%nat*mv x t 3%nat-om*om)<=1*(S2/2)); [|lra]. destruct (Rle_dec 0 (mv x t 3%nat*mv x t 3%nat-om*om)). apply Rmult_le_compat; lra. assert (0<=kap x*-(mv x t 3%nat*mv x t 3%nat-om*om)) by (apply Rmult_le_pos; lra). lra. }
 destruct Q as [T1 [T0 H1]]. set (h := fun t => 2*(X 0%nat t*X 1%nat t)). assert (Hh: forall s t, T1<=s<=t -> h s+S2*(t-s)<=h t).
 { intros s t Hs. assert (Q: h s-S2*s<=h t-S2*t); [|lra]. assert (D: forall y, exists l, is_derive h y l /\ (T1<=y -> S2<=l)). { intro y. destruct (drp y) as [l [Dl Il]]. exists l. split. exact Dl. intro Hy. specialize (H1 y Hy). unfold S2 in *. lra. }
   apply (croit (fun t => h t-S2*t) (fun t => Derive h t-S2) s t ltac:(lra)). intros y _. apply dmin_. apply Derive_correct. destruct (D y) as [l [Dl _]]. now exists l.
   intros y Hy. cbv beta. destruct (D y) as [l [Dl Il]]. rewrite (is_derive_unique _ _ _ Dl). specialize (Il ltac:(lra)). lra. }
 set (T := T1+Rabs (h T1)/S2+1). assert (P: 0<=Rabs (h T1)/S2) by (apply Rmult_le_pos; [apply Rabs_pos|apply Rlt_le,Rinv_0_lt_compat; auto]). assert (HT: S2<=h T). { pose proof (Hh T1 T ltac:(unfold T; lra)) as Q. replace (S2*(T-T1)) with (Rabs (h T1)+S2) in Q by (unfold T; field; lra). pose proof (Rle_abs (-h T1)) as N. rewrite Rabs_Ropp in N. lra. }
 exists T. split. unfold T; lra. intros t Ht. assert (Hp: forall s, T<=s -> 0<h s /\ S2*(s-T)<=h s). { intros s Hs. pose proof (Hh T s ltac:(unfold T in *; lra)) as Q. assert (0<=S2*(s-T)) by (apply Rmult_le_pos; lra). lra. }
 split. { destruct (Hp t Ht) as [Q _]. destruct (mv_I e mm He Hmm x t J) as [_ [r0 _]]. unfold h in Q. cbv beta in Q. apply Rnot_le_lt. intro G. assert (0<=mv x t 0%nat*-mv x t 1%nat) by (apply Rmult_le_pos; lra). lra. }
 assert (Q: X 0%nat T^2-S2/2*(T-T)^2<=X 0%nat t^2-S2/2*(t-T)^2). { apply (croit (fun t => X 0%nat t^2-S2/2*(t-T)^2) (fun t => h t-S2*(t-T)) T t Ht). intros y _. unfold h. apply (dq4 (fun t => X 0%nat t^2)). apply dr2. intros y Hy. cbv beta. destruct (Hp y ltac:(lra)). lra. }
 pose proof (pow2_ge_0 (X 0%nat T)). replace ((T-T)^2) with 0 in Q by ring. lra. Qed.
Definition Sv := sqrt S2.
Lemma Sv0 : 0<Sv /\ Sv*Sv = S2. Proof. split. now apply sqrt_lt_R0. apply sqrt_sqrt. lra. Qed.
Lemma r_lin : exists T, 0<=T /\ forall t, T<=t -> 0<X 1%nat t /\ Sv/2*(t-T)<=X 0%nat t.
Proof. destruct r_grand as [T [T0 H]]. destruct Sv0 as [s0 s2]. exists T. split; auto. intros t Ht. destruct (H t Ht) as [H1 H2]. split; auto. destruct (mv_I e mm He Hmm x t J) as [_ [r0 _]]. apply Rnot_lt_le. intro G. rewrite <- s2 in H2. set (r := mv x t 0%nat) in *. assert (r*r<Sv/2*(t-T)*(Sv/2*(t-T))) by (apply Rmult_le_0_lt_compat; lra). assert (0<=Sv*Sv*(t-T)^2) by (apply Rmult_le_pos; [apply Rle_0_sqr|apply pow2_ge_0]). lra. Qed.
Lemma u_lim : vers (X 4%nat) 0.
Proof. destruct r_lin as [T [_ H]]. destruct Sv0 as [s0 _]. apply (vers_ext (fun t => /X 0%nat t)). intro t. destruct (mv_I e mm He Hmm x t J) as [Ur [r0 _]]. apply Rmult_eq_reg_l with (mv x t 0%nat); [|lra]. rewrite Ur. field. lra. apply (vers_inv _ T (Sv/2)). lra. intros t Ht. now apply H. Qed.
Lemma k_lim : vers (X 5%nat) 0.
Proof. intros h h0. destruct (u_lim h h0) as [T HT]. exists T. intros t Ht. specialize (HT t Ht). cbv beta in *. pose proof (bornes e mm He Hmm _ (mv_I e mm He Hmm x t J)) as [B1 [_ [_ [B4 _]]]]. rewrite Rminus_0_r in *. rewrite Rabs_right in * by lra. lra. Qed.
Theorem p_lim : vers (X 1%nat) Sv.
Proof. destruct Sv0 as [s0 s2]. assert (V: vers (fun t => X 1%nat t*X 1%nat t) (Sv*Sv)).
 { rewrite s2. replace S2 with (2*e-1+(8*m*0+(2*0+(-(0*0)+-(kap x*(om*om)))))) by (unfold S2,Asy.eta; field). apply (vers_ext (fun t => 2*e-1+(8*m*X 5%nat t+(2*X 4%nat t+(-(X 4%nat t*X 4%nat t)+-(kap x*(X 3%nat t*X 3%nat t))))))).
   - intro t. pose proof (en e mm _ (mv_I e mm He Hmm x t J)) as En. rewrite (m6 e mm He Hmm x t J) in En. destruct J as [_ [_ [_ [_ [[m0 _] _]]]]]. unfold kap. assert (E: mv x t 1%nat*mv x t 1%nat = 2*((mv x t 1%nat^2+(mv x t 4%nat-1)^2)/2+m*mv x t 3%nat^2/(2*(2+m)))-(mv x t 4%nat-1)^2-m/(2+m)*mv x t 3%nat^2) by (field; lra). rewrite E,En. ring.
   - apply vers_p. apply vers_c. apply vers_p. apply vers_m. apply vers_c. exact k_lim. apply vers_p. apply vers_m. apply vers_c. exact u_lim. apply vers_p. apply vers_o. apply vers_m; exact u_lim. apply vers_o. apply vers_m. apply vers_c. apply vers_m; exact w_lim. }
 destruct r_lin as [T [_ H]]. intros h h0. destruct (V (h*Sv) ltac:(now apply Rmult_lt_0_compat)) as [T2 H2]. exists (Rmax T T2). intros t Ht. destruct (H t (Rle_trans _ _ _ (Rmax_l _ _) Ht)) as [P _]. specialize (H2 t (Rle_trans _ _ _ (Rmax_r _ _) Ht)). cbv beta in *. set (p := mv x t 1%nat) in *. replace (p*p-Sv*Sv) with ((p-Sv)*(p+Sv)) in H2 by ring. rewrite Rabs_mult,(Rabs_right (p+Sv)) in H2 by lra. pose proof (Rabs_pos (p-Sv)) as A0. apply Rmult_le_reg_r with Sv; auto. assert (0<=Rabs (p-Sv)*p) by (apply Rmult_le_pos; lra). lra. Qed.
Theorem angle_lim : exists f, vers (X 7%nat) f.
Proof. destruct r_lin as [T [_ H]]. destruct Sv0 as [s0 _]. assert (Mo: forall s t, s<=t -> X 7%nat s<=X 7%nat t). { intros s t Hs. apply (croit (X 7%nat) (fun t => mv x t 4%nat^2) s t Hs). intros y _. exact (D_ e mm He Hmm x y 7 J ltac:(lia)). intros y _. apply pow2_ge_0. }
 set (c := 4/(Sv*Sv)). assert (c0: 0<c) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat,Rmult_lt_0_compat; auto]). apply (mono_lim (X 7%nat) (T+1) (X 7%nat (T+1)+c)). intros s t Hs. apply Mo. lra. intros t Ht.
 assert (Q: X 7%nat (T+1)+c*/(T+1-T)-0<=c*/(T+1-T)+(X 7%nat (T+1)+c)-c+0) by lra. assert (R: -(X 7%nat (T+1)+c*/(T+1-T))<=-(X 7%nat t+c*/(t-T))).
 { apply (croit (fun t => -(X 7%nat t+c*/(t-T))) (fun t => -(mv x t 4%nat^2-c*/(t-T)^2)) (T+1) t Ht). intros y Hy. apply (dq5 (X 7%nat)). lra. exact (D_ e mm He Hmm x y 7 J ltac:(lia)).
   intros y Hy. cbv beta. destruct (H y ltac:(lra)) as [_ L]. cbv beta in L. destruct (mv_I e mm He Hmm x y J) as [Ur [r0 _]]. set (r := mv x y 0%nat) in *. set (u := mv x y 4%nat) in *. assert (L0: 0<Sv/2*(y-T)) by (apply Rmult_lt_0_compat; lra). assert (U: 0<=u<=/(Sv/2*(y-T))). { assert (Eu: u = /r) by (apply Rmult_eq_reg_l with r; [rewrite Ur; field; lra|lra]). rewrite Eu. split. apply Rlt_le,Rinv_0_lt_compat; auto. now apply Rinv_le_contravar. }
   assert (u^2<=(/(Sv/2*(y-T)))^2) by now apply pow_incr. replace ((/(Sv/2*(y-T)))^2) with (c*/(y-T)^2) in H0 by (unfold c; field; lra). lra. }
 replace (T+1-T) with 1 in R by ring. rewrite Rinv_1 in R. assert (0<c*/(t-T)) by (apply Rmult_lt_0_compat; [auto|apply Rinv_0_lt_compat; lra]). lra. Qed.
End E.
