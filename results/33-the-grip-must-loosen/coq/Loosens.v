(* Des equations de Newton au theoreme en unites reduites. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Premier Visitor Once Serrage Arrivee Ineg Sortie Etreinte Grip. Open Scope R_scope.
Lemma sys_sg sg m r p z w u k : sg = 1 \/ sg = -1 -> sys m r p z w u k -> sys m r p (fun t => sg*z t) (fun t => sg*w t) u k.
Proof. intros Hs [D1 D2 D3 D4 D5 D6 E]. assert (s2: sg*sg = 1) by (destruct Hs as [->| ->]; ring). split; intro t; auto.
 - apply (is_derive_scal z t sg _ (D3 t)).
 - evar_last. apply (is_derive_scal w t sg _ (D4 t)). ring.
 - evar_last. apply D6. replace (sg*z t*(sg*w t)) with (sg*sg*(z t*w t)) by ring. rewrite s2. ring.
 - destruct (E t) as [E1 [E2 [E3 E4]]]. repeat split; auto. rewrite <- E4. replace ((sg*z t)^2) with (sg*sg*z t^2) by ring. rewrite s2. ring. Qed.
(* une egalite de nombres reels, prouvee en reduisant les fractions *)
Ltac nom := match goal with |- ?x = ?y => change (@eq R x y) end; repeat match goal with q:motion |- context [?f q (?s/cw ?M ?a)] => let v := fresh "v" in set (v := f q (s/cw M a)) in *; clearbody v end;
 repeat match goal with |- context [cw ?M ?a] => let v := fresh "cc" in set (v := cw M a) in *; clearbody v end.
Ltac fr := nom; field; lra.
Lemma dro' (g:R->R) (A c s l:R) : is_derive g (s/c) l -> is_derive (fun s:R => A*g (s/c)) s (A*(l/c)). Proof. exact (dro_ g A c s l). Qed.
Section N.
Variables (M mu a:R)(q:motion).
Hypotheses (HM:0<M)(Hmu:0<mu)(Ha:0<a)(N:newton M M mu q)(C:no_collision q)(I:isosceles q)(J0:joins_circle M a q (-1)).
Notation c := (cw M a).
Definition rr s := /a*Ra q (s/c). Definition pp s := /(a*c)*Pr q (s/c). Definition zz s := /a*height q (s/c). Definition ww s := /(a*c)*climb q (s/c). Definition uu s := a*/Ra q (s/c). Definition kk s := a*/ro q (s/c).
Lemma nsys : sys (mu/M) rr pp zz ww uu kk.
Proof. pose proof (cw0 M a HM Ha) as c0. pose proof (cw2 M a HM Ha) as C2. destruct (lims M mu a q HM Ha N C I J0) as [L1 [L2 L3]]. assert (ac: 0<a*c) by now apply Rmult_lt_0_compat. assert (a3: 0<a^3) by now apply pow_lt.
 split; intro s; pose proof (R0 q C I (s/c)) as r0; pose proof (ro0 q C (s/c)) as h0; unfold rr,pp,zz,ww,uu,kk.
 - evar_last. apply (dro' (Ra q) (/a) c s _ (dR M mu q N C I (s/c))). unfold Pr. fr.
 - evar_last. apply (dro' (Pr q) (/(a*c)) c s _ (dP M mu q N C I (s/c))). rewrite (Jc M mu q N C I),L3. nom. rewrite <- C2. field. lra.
 - destruct (dXY M mu q N C I (s/c)) as [_ [_ [_ [_ [D5 _]]]]]. evar_last. apply (dro' (height q) (/a) c s _ D5). fr.
 - destruct (dXY M mu q N C I (s/c)) as [_ [_ [_ [_ [_ D6]]]]]. evar_last. apply (dro' (climb q) (/(a*c)) c s _ D6). nom. rewrite <- C2. field. lra.
 - evar_last. apply (dro' (fun t => /Ra q t) a c s _ (is_derive_inv (Ra q) (s/c) _ (dR M mu q N C I (s/c)) (Rgt_not_eq _ _ r0))). unfold Pr. fr.
 - evar_last. apply (dro' (fun t => /ro q t) a c s _ (is_derive_inv (ro q) (s/c) _ (drho M mu q N C I (s/c)) (Rgt_not_eq _ _ h0))). unfold Pr. fr.
 - split. field; lra. split. apply Rmult_lt_0_compat; auto. now apply Rinv_0_lt_compat. split. apply Rmult_lt_0_compat; auto. now apply Rinv_0_lt_compat.
   replace ((a*/ro q (s/c))^2*((/a*Ra q (s/c))^2+(/a*height q (s/c))^2)) with ((Ra q (s/c)*Ra q (s/c)+height q (s/c)^2)/(ro q (s/c)*ro q (s/c))) by (field; lra). rewrite RR,<- (ro2 q I). field. lra. Qed.
Lemma nLu : nul (fun s => uu s-1).
Proof. pose proof (cw0 M a HM Ha) as c0. destruct (limi M mu a q HM Ha N C I J0) as [Si Hi]. apply (nul_s (fun t => a*/Ra q t-1) c c0). apply (nul_e (fun t => -(Ra q t-a)*/Ra q t)). intro t. pose proof (R0 q C I t). field. lra. apply (nul_b _ _ (2/a) Si); auto. apply (nul_o (fun t => Ra q t-a)). exact (limR M mu a q HM Ha N C I J0). Qed.
Lemma nLp : nul pp.
Proof. pose proof (cw0 M a HM Ha) as c0. destruct (limi M mu a q HM Ha N C I J0) as [Si Hi]. destruct (lims M mu a q HM Ha N C I J0) as [_ [L2 _]]. apply (nul_s (fun t => /(a*c)*Pr q t) c c0). apply (nul_c (Pr q)). unfold Pr. apply (nul_b (Sc q) (fun t => /Ra q t) (2/a) Si); auto. Qed.
(* le potentiel *)
Lemma nU : (forall t, M^2/(2*a)<=potential M M mu q t) -> forall s, 0<=uu s-1+4*(mu/M)*kk s.
Proof. intros H s. specialize (H (s/c)). unfold potential in H. rewrite (d01 q I),(d12 q I) in H. fold (ro q (s/c)) in H. pose proof (R0 q C I (s/c)) as r0. pose proof (ro0 q C (s/c)) as h0. unfold uu,kk. set (R := Ra q (s/c)) in *. set (h := ro q (s/c)) in *.
 replace (a*/R-1+4*(mu/M)*(a*/h)) with (2*a/M^2*(M*M/(2*R)+M*mu/h+M*mu/h-M^2/(2*a))) by (field; lra). apply Rmult_le_pos; [|lra]. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. now apply pow_lt. Qed.
End N.
(* le film a l'envers et la tete en bas *)
Lemma eRa q t : Ra (env q) t = Ra q (-t). Proof. unfold Ra. f_equal. unfold N2,X_,Y_. cbn [env pos]. ring. Qed.
Lemma eSc q t : Sc (env q) t = -Sc q (-t). Proof. unfold Sc,X_,Y_,Xv,Yv. cbn [env pos vel]. ring. Qed.
Lemma ePr q t : Pr (env q) t = -Pr q (-t). Proof. unfold Pr. rewrite eRa,eSc. unfold Rdiv. ring. Qed.
Lemma eJm q t : Jm (env q) t = Jm q (-t). Proof. unfold Jm,X_,Y_,Xv,Yv. cbn [env pos vel]. ring. Qed.
Lemma eh q t : height (env q) t = -height q (-t). Proof. unfold height. cbn [env pos]. ring. Qed.
Lemma ec q t : climb (env q) t = climb q (-t). Proof. unfold climb. cbn [env vel]. ring. Qed.
Lemma env_c q : no_collision q -> no_collision (env q). Proof. intros C t. rewrite !env_d. apply C. Qed.
Lemma env_i q : isosceles q -> isosceles (env q). Proof. intros I t. destruct (I (-t)) as [E1 [E2 [E3 [E4 E5]]]]. cbn [env pos]. rewrite E1,E2,E3,E4,E5. repeat split; ring. Qed.
Lemma env_j M b q : joins_circle M b q 1 -> joins_circle M b (env q) (-1).
Proof. intros [ph H]. exists (-ph). intros eps E. destruct (H eps E) as [T HT]. exists T. intros t Ht. specialize (HT t Ht). cbv zeta in *. cbn [env pos vel]. set (w := sqrt (M/(4*b^3))) in *. replace (- (-1*t)) with (1*t) by ring. replace (w*(-1*t)+-ph) with (-(w*(1*t)+ph)) by ring. rewrite cos_neg,sin_neg. set (A := w*(1*t)+ph) in *. destruct HT as [Q1 [Q2 [Q3 Q4]]]. split; auto. split. rewrite <- Rabs_Ropp. replace (-(-pos q 0 (1*t) 1%nat-b*-sin A)) with (pos q 0 (1*t) 1%nat-b*sin A) by ring. exact Q2.
 split. rewrite <- Rabs_Ropp. replace (-(-vel q 0 (1*t) 0%nat+b*w*-sin A)) with (vel q 0 (1*t) 0%nat+b*w*sin A) by ring. exact Q3. exact Q4. Qed.
Lemma env_u M mu q t : potential M M mu (env q) t = potential M M mu q (-t). Proof. unfold potential. now rewrite !env_d. Qed.
(* le cercle d'arrivee a le meme rayon que le cercle de depart *)
Lemma meme_rayon M mu a b q : 0<M -> 0<a -> 0<b -> newton M M mu q -> no_collision q -> isosceles q -> joins_circle M a q (-1) -> joins_circle M b q 1 -> a = b.
Proof. intros HM Ha Hb N C I J1 J2. destruct (lims M mu a q HM Ha N C I J1) as [_ [_ L1]]. destruct (lims M mu b (env q) HM Hb (env_n _ _ _ N) (env_c _ C) (env_i _ I) (env_j _ _ _ J2)) as [_ [_ L2]]. rewrite eJm,Ropp_0,L1 in L2.
 assert (E: forall x, 0<x -> 4*(x^2*cw M x)^2 = M*x). { intros x x0. rewrite <- (cw2 M x HM x0) at 2. ring. } assert (M*a = M*b) by (rewrite <- (E a Ha),<- (E b Hb),L2; reflexivity). apply Rmult_eq_reg_l with M; lra. Qed.
Lemma far_n M a q sg s : 0<M -> 0<a -> (sg = 1 /\ far_below q s \/ sg = -1 /\ far_above q s) -> s = -1 -> bas_ (fun t => sg*zz M a q t).
Proof. intros HM Ha H -> K. pose proof (cw0 M a HM Ha) as c0. assert (Q: exists T, forall t, T<=t -> sg*height q (-1*t)<=-(a*K)).
 { destruct H as [[-> F]|[-> F]]; destruct (F (a*K)) as [T HT]; exists T; intros t Ht; specialize (HT t Ht); lra. }
 destruct Q as [T HT]. exists (cw M a*-T). intros t Ht. assert (L: T<=-(t/cw M a)). { apply Rmult_le_reg_l with (cw M a); auto. replace (cw M a*-(t/cw M a)) with (-t) by (field; lra). lra. } specialize (HT _ L). replace (-1*-(t/cw M a)) with (t/cw M a) in HT by ring.
 unfold zz. apply Rmult_le_reg_l with a; auto. replace (a*(sg*(/a*height q (t/cw M a)))) with (sg*height q (t/cw M a)) by (field; lra). lra. Qed.
Theorem the_grip_must_loosen : grip_statement.
Proof. intros M mu a b q HM Hmu Ha Hb N C I J1 J2 F1 F2. pose proof (meme_rayon M mu a b q HM Ha Hb N C I J1 J2) as E. subst b. apply NNPP. intro G.
 assert (U: forall t, M^2/(2*a)<=potential M M mu q t) by (intro t; apply Rnot_lt_le; intro L; apply G; now exists t).
 assert (U': forall t, M^2/(2*a)<=potential M M mu (env q) t) by (intro t; rewrite env_u; apply U).
 assert (m0: 0<mu/M) by now apply Rdiv_lt_0_compat. pose proof (cw0 M a HM Ha) as c0. assert (Eq: forall t, -t/cw M a = -(t/cw M a)) by (intro t; field; lra).
 assert (S1: exists sg, (sg = 1 \/ sg = -1) /\ bas_ (fun t => sg*zz M a q t)). { destruct F1 as [F|F]; [exists 1|exists (-1)]; (split; [auto|apply (far_n M a q _ (-1)); auto]). }
 assert (S2: exists sg, (sg = 1 \/ sg = -1) /\ bas_ (fun t => sg*zz M a (env q) t)).
 { destruct F2 as [F|F]; [exists (-1)|exists 1]; (split; [auto|apply (far_n M a (env q) _ (-1)); auto]).
   right. split; auto. intro K. destruct (F K) as [T HT]. exists T. intros t Ht. specialize (HT t Ht). rewrite eh. replace (- (-1*t)) with (1*t) by ring. lra.
   left. split; auto. intro K. destruct (F K) as [T HT]. exists T. intros t Ht. specialize (HT t Ht). rewrite eh. replace (- (-1*t)) with (1*t) by ring. lra. }
 destruct S1 as [sg [Hs B1]]. destruct S2 as [sg' [Hs' B2]]. assert (s1: sg <> 0) by (destruct Hs; lra). assert (s2: sg' <> 0) by (destruct Hs'; lra).
 assert (Ez: forall t, zz M a (env q) t = -zz M a q (-t)) by (intro t; unfold zz; rewrite eh,Eq; ring). assert (Ew: forall t, ww M a (env q) t = ww M a q (-t)) by (intro t; unfold ww; rewrite ec,Eq; ring).
 pose proof (nsys M mu a q HM Ha N C I J1) as Y1. pose proof (nsys M mu a (env q) HM Ha (env_n _ _ _ N) (env_c _ C) (env_i _ I) (env_j _ _ _ J2)) as Y2.
 assert (X1: exists t, 0<=sg*zz M a q t).
 { destruct (Req_dec sg' sg) as [E|E].
   - destruct (B2 0) as [S HS]. exists (-S). specialize (HS S ltac:(lra)). cbv beta in HS. rewrite Ez,E in HS. lra.
   - apply (traverse (mu/M) _ _ _ _ _ _ m0 (sys_sg sg _ _ _ _ _ _ _ Hs Y1) B1). intro K. destruct (B2 K) as [S HS]. exists S. intros t Ht. specialize (HS t Ht). cbv beta in HS. rewrite Ez in HS. replace sg' with (-sg) in HS by (destruct Hs; destruct Hs'; lra). lra. }
 assert (X2: exists t, 0<=sg'*zz M a (env q) t).
 { destruct (Req_dec sg' sg) as [E|E].
   - destruct (B1 0) as [S HS]. exists (-S). specialize (HS S ltac:(lra)). cbv beta in HS. rewrite Ez,Ropp_involutive,E. lra.
   - destruct X1 as [t Ht]. exists (-t). rewrite Ez,Ropp_involutive. replace sg' with (-sg) by (destruct Hs; destruct Hs'; lra). lra. }
 apply (deux_films (mu/M) (rr M a q) (pp M a q) (fun t => sg*zz M a q t) (fun t => sg*ww M a q t) (uu M a q) (kk M a q) (rr M a (env q)) (pp M a (env q)) (fun t => sg'*zz M a (env q) t) (fun t => sg'*ww M a (env q) t) (uu M a (env q)) (kk M a (env q))); auto.
 - now apply sys_sg.
 - now apply sys_sg.
 - intro t. unfold rr. now rewrite eRa,Eq.
 - intro t. unfold pp. rewrite ePr,Eq. ring.
 - intros t Z. rewrite Ez,Ropp_involutive. apply Rmult_integral in Z. destruct Z as [Z|Z]; [lra|]. rewrite Z. ring.
 - intros t Z. rewrite Ez in Z. apply Rmult_integral in Z. destruct Z as [Z|Z]; [lra|]. replace (zz M a q (-t)) with 0 by lra. ring.
 - intros t Z. rewrite Ew,Ropp_involutive. apply Rmult_integral in Z. destruct Z as [Z|Z]; [lra|]. rewrite Z. ring.
 - intros t Z. rewrite Ew in Z. apply Rmult_integral in Z. destruct Z as [Z|Z]; [lra|]. rewrite Z. ring.
 - exact (nLu M mu a q HM Ha N C I J1).
 - exact (nLp M mu a q HM Ha N C I J1).
 - exact (nLu M mu a (env q) HM Ha (env_n _ _ _ N) (env_c _ C) (env_i _ I) (env_j _ _ _ J2)).
 - exact (nLp M mu a (env q) HM Ha (env_n _ _ _ N) (env_c _ C) (env_i _ I) (env_j _ _ _ J2)).
 - exact (nU M mu a q HM Ha C I U).
 - exact (nU M mu a (env q) HM Ha (env_c _ C) (env_i _ I) U'). Qed.
