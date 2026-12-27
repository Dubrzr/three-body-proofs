(* Un seul passage ne suffit jamais : des equations de Newton au lemme premier_passage. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Premier Visitor. Open Scope R_scope.
Lemma dro_ (g:R->R) A c s l : is_derive g (s/c) l -> is_derive (fun s => A*g (s/c)) s (A*(l/c)).
Proof. intro D. apply (is_derive_scal (fun s => g (s/c)) s A). evar_last. apply (is_derive_comp g (fun s => s/c) s l (/c) D). evar_last. unfold Rdiv. apply (is_derive_scal_l (fun s:R => s) s 1 (/c)). apply (is_derive_id s). unfold scal; simpl; unfold mult; simpl. ring. unfold scal; simpl; unfold mult; simpl. unfold Rdiv. ring. Qed.
Section Q.
Variables (M mu a:R)(q:motion)(t0:R).
Hypotheses (HM:0<M)(Hmu:0<mu)(Ha:0<a)(N:newton M M mu q)(C:no_collision q)(I:isosceles q)(J0:joins_circle M a q (-1))(B:far_below q (-1))(Hn:forall t, t<t0 -> height q t<0)(H0:height q t0 = 0).
Definition X_ t := pos q 0 t 0%nat. Definition Y_ t := pos q 0 t 1%nat. Definition Xv t := vel q 0 t 0%nat. Definition Yv t := vel q 0 t 1%nat.
Definition N2 t := X_ t^2+Y_ t^2. Definition Ra t := sqrt (N2 t). Definition ro t := dist (pos q 0 t) (pos q 2 t). Definition Sc t := X_ t*Xv t+Y_ t*Yv t. Definition Jm t := X_ t*Yv t-Y_ t*Xv t.
Definition cw := sqrt (M/(4*a^3)).
Lemma cw0 : 0<cw. Proof. unfold cw. apply sqrt_lt_R0. apply Rmult_lt_0_compat; auto. apply Rinv_0_lt_compat. assert (0<a^3) by now apply pow_lt. lra. Qed.
Lemma cw2 : 4*a^3*cw^2 = M. Proof. assert (0<a^3) by now apply pow_lt. unfold cw. replace (sqrt (M/(4*a^3))^2) with (sqrt (M/(4*a^3))*sqrt (M/(4*a^3))) by ring. rewrite sqrt_sqrt. field. lra. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. lra. Qed.
Lemma N20 t : 0<=N2 t. Proof. unfold N2. pose proof (pow2_ge_0 (X_ t)). pose proof (pow2_ge_0 (Y_ t)). lra. Qed.
Lemma d01 t : dist (pos q 0 t) (pos q 1 t) = 2*Ra t.
Proof. destruct (I t) as [E1 [E2 [E3 _]]]. unfold dist. rewrite E1,E2,E3. fold (X_ t) (Y_ t). unfold Ra. rewrite <- (sqrt_Rsqr 2) by lra. rewrite <- sqrt_mult. f_equal. unfold N2,Rsqr. ring. unfold Rsqr. lra. apply N20. Qed.
Lemma R0 t : 0<Ra t. Proof. destruct (C t) as [H _]. rewrite d01 in H. lra. Qed.
Lemma RR t : Ra t*Ra t = N2 t. Proof. apply sqrt_sqrt,N20. Qed.
Lemma ro0 t : 0<ro t. Proof. apply (C t). Qed.
Lemma ro2 t : ro t*ro t = N2 t+height q t^2.
Proof. destruct (I t) as [_ [_ [_ [E4 E5]]]]. unfold ro,dist. rewrite sqrt_sqrt. rewrite E4,E5. unfold N2,height,X_,Y_. ring. repeat apply Rplus_le_le_0_compat; apply pow2_ge_0. Qed.
Lemma d12 t : dist (pos q 1 t) (pos q 2 t) = ro t.
Proof. destruct (I t) as [E1 [E2 [E3 [E4 E5]]]]. unfold ro,dist. rewrite E1,E2,E3,E4,E5. f_equal. ring. Qed.
Lemma dsy p p' : dist p p' = dist p' p. Proof. unfold dist. f_equal. ring. Qed.
Definition ka t := M/(4*Ra t^3)+mu/ro t^3.
Lemma dXY t : is_derive X_ t (Xv t) /\ is_derive Y_ t (Yv t) /\ is_derive Xv t (-(X_ t*ka t)) /\ is_derive Yv t (-(Y_ t*ka t)) /\ is_derive (height q) t (climb q t) /\ is_derive (climb q) t (-(2*M+mu)*height q t/ro t^3).
Proof. pose proof (R0 t) as r0. pose proof (ro0 t) as h0. destruct (I t) as [E1 [E2 [E3 [E4 E5]]]].
 destruct (N t 0%nat ltac:(lia)) as [A1 [A2 _]]. destruct (N t 1%nat ltac:(lia)) as [B1 [B2 _]]. destruct (N t 2%nat ltac:(lia)) as [C1 [C2 [_ [_ [C5 C6]]]]]. unfold pull in A2,B2,C2,C6. rewrite (dsy (pos q 2 t) (pos q 0 t)),(dsy (pos q 2 t) (pos q 1 t)),d12 in C6. rewrite d01 in A2,B2,C2. fold (ro t) in A2,B2,C2,C6. rewrite E1,E4 in A2. rewrite E2,E5 in B2. rewrite E3 in C2,C6.
 split; [exact A1|]. split; [exact B1|]. split; [|split; [|split]].
 - evar_last. exact A2. unfold ka. fold (X_ t). field. lra. - evar_last. exact B2. unfold ka. fold (Y_ t). field. lra.
 - exact (is_derive_minus _ _ t _ _ C5 C1). - evar_last. exact (is_derive_minus _ _ t _ _ C6 C2). unfold minus,plus,opp; simpl. unfold height. field. lra. Qed.
Lemma dR t : is_derive Ra t (Sc t/Ra t).
Proof. destruct (dXY t) as [D1 [D2 _]]. pose proof (R0 t) as r0. assert (P: 0<N2 t) by (rewrite <- RR; now apply Rmult_lt_0_compat). evar_last. apply (is_derive_sqrt N2). unfold N2. auto_derive. split. eexists; exact D1. split. eexists; exact D2. auto. reflexivity. exact P.
 change (Derive (fun x => X_ x) t) with (Derive X_ t). change (Derive (fun x => Y_ x) t) with (Derive Y_ t). rewrite (is_derive_unique _ _ _ D1),(is_derive_unique _ _ _ D2). fold (Ra t). unfold Sc. field. lra. Qed.
Lemma dS t : is_derive Sc t (Xv t^2+Yv t^2-N2 t*ka t). Proof. destruct (dXY t) as [D1 [D2 [D3 [D4 _]]]]. unfold Sc,N2. dv. ring. Qed.
Lemma dJ t : is_derive Jm t 0. Proof. destruct (dXY t) as [D1 [D2 [D3 [D4 _]]]]. unfold Jm. dv. ring. Qed.
Lemma Jc t : Jm t = Jm 0. Proof. apply (cst0 Jm (-(Rabs t+1)) (Rabs t+1)). pose proof (Rabs_pos t). lra. intros x _. apply dJ. pose proof (Rle_abs t). pose proof (Rle_abs (-t)) as H'. rewrite Rabs_Ropp in H'. lra. Qed.
Definition Pr t := Sc t/Ra t.
Lemma dP t : is_derive Pr t (Jm t^2/Ra t^3-M/(4*Ra t^2)-mu*Ra t/ro t^3).
Proof. pose proof (R0 t) as r0. pose proof (ro0 t) as h0. pose proof (dS t) as D1. pose proof (dR t) as D2. unfold Pr. evar_last. apply (is_derive_div Sc Ra t _ _ D1 D2). lra. assert (E: Jm t^2 = (Xv t^2+Yv t^2)*(Ra t*Ra t)-Sc t^2) by (rewrite RR; unfold Jm,Sc,N2; ring). rewrite E,<- RR. unfold ka. field. lra. Qed.
Lemma drho t : is_derive ro t ((Sc t+height q t*climb q t)/ro t).
Proof. destruct (dXY t) as [D1 [D2 [_ [_ [D5 _]]]]]. pose proof (ro0 t) as h0. assert (P: 0<N2 t+height q t^2) by (rewrite <- ro2; now apply Rmult_lt_0_compat).
 apply (is_derive_ext (fun t => sqrt (N2 t+height q t^2))). intro x. rewrite <- ro2. apply sqrt_square. now apply Rlt_le,ro0.
 evar_last. apply (is_derive_sqrt (fun t => N2 t+height q t^2)). unfold N2. auto_derive. split. eexists; exact D1. split. eexists; exact D2. split. eexists; exact D5. auto. reflexivity. exact P.
 change (Derive (fun x => X_ x) t) with (Derive X_ t). change (Derive (fun x => Y_ x) t) with (Derive Y_ t). change (Derive (fun x => height q x) t) with (Derive (height q) t). rewrite (is_derive_unique _ _ _ D1),(is_derive_unique _ _ _ D2),(is_derive_unique _ _ _ D5). rewrite <- ro2. rewrite sqrt_square by lra. unfold Sc. field. lra. Qed.
(* le passe : la paire rejoint le cercle *)
Lemma cs_ v : cos v*cos v+sin v*sin v = 1. Proof. pose proof (sin2_cos2 v) as H. unfold Rsqr in H. lra. Qed.
Lemma passe : exists ph, nul (fun t => X_ t-a*cos (cw*t+ph)) /\ nul (fun t => Y_ t-a*sin (cw*t+ph)) /\ nul (fun t => Xv t+a*cw*sin (cw*t+ph)) /\ nul (fun t => Yv t-a*cw*cos (cw*t+ph)).
Proof. destruct J0 as [ph H]. exists ph. assert (K: forall eps, 0<eps -> exists S, forall t, t<=S -> Rabs (X_ t-a*cos (cw*t+ph))<=eps /\ Rabs (Y_ t-a*sin (cw*t+ph))<=eps /\ Rabs (Xv t+a*cw*sin (cw*t+ph))<=eps /\ Rabs (Yv t-a*cw*cos (cw*t+ph))<=eps).
 { intros eps E. destruct (H eps E) as [T HT]. exists (-T). intros t Ht. specialize (HT (-t) ltac:(lra)). cbv zeta in HT. fold cw in HT. replace (-1*-t) with t in HT by ring. exact HT. }
 repeat split; intros eps E; destruct (K eps E) as [S HS]; exists S; intros t Ht; apply (HS t Ht). Qed.
Lemma ab1 v : Rabs (cos v)<=1 /\ Rabs (sin v)<=1. Proof. pose proof (COS_bound v). pose proof (SIN_bound v). split; apply Rabs_le; lra. Qed.
Lemma prodn f g f0 g0 b1 b2 : nul (fun t => f t-f0 t) -> nul (fun t => g t-g0 t) -> (forall t, Rabs (f0 t)<=b1) -> (forall t, Rabs (g0 t)<=b2) -> nul (fun t => f t*g t-f0 t*g0 t).
Proof. intros F G HA HB. apply (nul_e (fun t => (f t-f0 t)*(g t-g0 t)+((f t-f0 t)*g0 t+(g t-g0 t)*f0 t))). intro; ring. apply nul_p. now apply nul_m. apply nul_p. now apply (nul_b _ _ b2 0). now apply (nul_b _ _ b1 0). Qed.
Lemma lims : nul (fun t => N2 t-a^2) /\ nul Sc /\ Jm 0 = a^2*cw.
Proof. destruct passe as [ph [H1 [H2 [H3 H4]]]]. pose proof cw0 as c0. set (A := fun t => cw*t+ph) in *.
 assert (B1: forall t, Rabs (a*cos (A t))<=a*1). { intro t. rewrite Rabs_mult,(Rabs_right a) by lra. apply Rmult_le_compat_l. lra. apply ab1. } assert (B2: forall t, Rabs (a*sin (A t))<=a*1). { intro t. rewrite Rabs_mult,(Rabs_right a) by lra. apply Rmult_le_compat_l. lra. apply ab1. }
 assert (ac: 0<a*cw) by now apply Rmult_lt_0_compat. assert (B3: forall t, Rabs (-(a*cw*sin (A t)))<=a*cw*1). { intro t. rewrite Rabs_Ropp,Rabs_mult,(Rabs_right (a*cw)) by lra. apply Rmult_le_compat_l. lra. apply ab1. } assert (B4: forall t, Rabs (a*cw*cos (A t))<=a*cw*1). { intro t. rewrite Rabs_mult,(Rabs_right (a*cw)) by lra. apply Rmult_le_compat_l. lra. apply ab1. }
 assert (H3': nul (fun t => Xv t- -(a*cw*sin (A t)))). { apply (nul_e _ _ (fun t => ltac:(ring) : Xv t+a*cw*sin (A t) = Xv t- -(a*cw*sin (A t))) H3). }
 split; [|split].
 - apply (nul_e (fun t => (X_ t*X_ t-a*cos (A t)*(a*cos (A t)))+(Y_ t*Y_ t-a*sin (A t)*(a*sin (A t))))). intro t. unfold N2. replace (a^2) with (a^2*(cos (A t)*cos (A t)+sin (A t)*sin (A t))) by (rewrite cs_; ring). ring. apply nul_p. now apply (prodn _ _ _ _ (a*1) (a*1)). now apply (prodn _ _ _ _ (a*1) (a*1)).
 - apply (nul_e (fun t => (X_ t*Xv t-a*cos (A t)*-(a*cw*sin (A t)))+(Y_ t*Yv t-a*sin (A t)*(a*cw*cos (A t))))). intro t. unfold Sc. ring. apply nul_p. now apply (prodn _ _ _ _ (a*1) (a*cw*1)). now apply (prodn _ _ _ _ (a*1) (a*cw*1)).
 - assert (K: nul (fun t => Jm t-a^2*cw)). { apply (nul_e (fun t => (X_ t*Yv t-a*cos (A t)*(a*cw*cos (A t)))+-(Y_ t*Xv t-a*sin (A t)*-(a*cw*sin (A t))))). intro t. unfold Jm. replace (a^2*cw) with (a^2*cw*(cos (A t)*cos (A t)+sin (A t)*sin (A t))) by (rewrite cs_; ring). ring. apply nul_p. now apply (prodn _ _ _ _ (a*1) (a*cw*1)). apply nul_o. now apply (prodn _ _ _ _ (a*1) (a*cw*1)). }
   apply Rminus_diag_uniq. destruct (Req_dec (Jm 0-a^2*cw) 0) as [|Z]; auto. exfalso. pose proof (Rabs_pos_lt _ Z) as Zp. destruct (K (Rabs (Jm 0-a^2*cw)/2) ltac:(lra)) as [S HS]. specialize (HS S ltac:(lra)). rewrite Jc in HS. lra. Qed.
Lemma limR : nul (fun t => Ra t-a).
Proof. destruct lims as [H _]. intros eps E. destruct (H (eps*a)) as [S HS]. now apply Rmult_lt_0_compat. exists S. intros t Ht. specialize (HS t Ht). pose proof (R0 t) as r0. replace (N2 t-a^2) with ((Ra t-a)*(Ra t+a)) in HS by (rewrite <- RR; ring). rewrite Rabs_mult,(Rabs_right (Ra t+a)) in HS by lra. pose proof (Rabs_pos (Ra t-a)). apply Rmult_le_reg_r with a; auto. apply Rle_trans with (Rabs (Ra t-a)*(Ra t+a)); auto. apply Rmult_le_compat_l; lra. Qed.
Lemma limi : exists S, forall t, t<=S -> Rabs (/Ra t)<=2/a.
Proof. destruct (limR (a/2) ltac:(lra)) as [S HS]. exists S. intros t Ht. specialize (HS t Ht). apply Rabs_le_between in HS. pose proof (R0 t) as r0. rewrite Rabs_right by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). replace (2/a) with (/(a/2)) by (field; lra). apply Rinv_le_contravar; lra. Qed.
Lemma nul_s f c : 0<c -> nul f -> nul (fun s => f (s/c)).
Proof. intros c0 F eps E. destruct (F eps E) as [S HS]. exists (c*S). intros s Hs. apply HS. apply Rmult_le_reg_l with c; auto. replace (c*(s/c)) with s by (field; lra). lra. Qed.
Theorem passage1 : Sc t0<0.
Proof. pose proof cw0 as c0. pose proof cw2 as C2. destruct lims as [L1 [L2 L3]]. destruct limi as [Si Hi]. assert (ac: 0<a*cw) by now apply Rmult_lt_0_compat. assert (a3: 0<a^3) by now apply pow_lt.
 pose proof (premier_passage (mu/M) (fun s => /a*Ra (s/cw)) (fun s => /(a*cw)*Pr (s/cw)) (fun s => /a*height q (s/cw)) (fun s => /(a*cw)*climb q (s/cw)) (fun s => a*/Ra (s/cw)) (fun s => a*/ro (s/cw)) (cw*t0)) as Q. cbv beta in Q. replace (cw*t0/cw) with t0 in Q by (field; lra).
 assert (Z: /(a*cw)*Pr t0<0).
 { apply Q; clear Q.
   - now apply Rdiv_lt_0_compat.
   - intro s. evar_last. apply (dro_ Ra (/a) cw s _ (dR (s/cw))). unfold Pr. field. pose proof (R0 (s/cw)). lra.
   - intro s. pose proof (R0 (s/cw)) as r0. pose proof (ro0 (s/cw)) as h0. evar_last. apply (dro_ Pr (/(a*cw)) cw s _ (dP (s/cw))). rewrite Jc,L3. rewrite <- C2. field. lra.
   - intro s. destruct (dXY (s/cw)) as [_ [_ [_ [_ [D5 _]]]]]. evar_last. apply (dro_ (height q) (/a) cw s _ D5). field. lra.
   - intro s. pose proof (ro0 (s/cw)) as h0. destruct (dXY (s/cw)) as [_ [_ [_ [_ [_ D6]]]]]. evar_last. apply (dro_ (climb q) (/(a*cw)) cw s _ D6). rewrite <- C2. field. lra.
   - intro s. pose proof (R0 (s/cw)) as r0. evar_last. apply (dro_ (fun t => /Ra t) a cw s _ (is_derive_inv Ra (s/cw) _ (dR (s/cw)) (Rgt_not_eq _ _ r0))). unfold Pr. field. lra.
   - intro s. pose proof (R0 (s/cw)) as r0. pose proof (ro0 (s/cw)) as h0. evar_last. apply (dro_ (fun t => /ro t) a cw s _ (is_derive_inv ro (s/cw) _ (drho (s/cw)) (Rgt_not_eq _ _ h0))). unfold Pr. field. lra.
   - intro s. pose proof (R0 (s/cw)) as r0. pose proof (ro0 (s/cw)) as h0. split. field; lra. split. apply Rmult_lt_0_compat; auto. now apply Rinv_0_lt_compat. split. apply Rmult_lt_0_compat; auto. now apply Rinv_0_lt_compat.
     replace ((a*/ro (s/cw))^2*((/a*Ra (s/cw))^2+(/a*height q (s/cw))^2)) with ((Ra (s/cw)*Ra (s/cw)+height q (s/cw)^2)/(ro (s/cw)*ro (s/cw))) by (field; lra). rewrite RR,<- ro2. field. lra.
   - rewrite H0. ring.
   - intros s Hs. assert (L: s/cw<t0). { apply Rmult_lt_reg_l with cw; auto. replace (cw*(s/cw)) with s by (field; lra). exact Hs. } pose proof (Hn _ L). assert (0< /a) by now apply Rinv_0_lt_compat. assert (0< /a*(-height q (s/cw))) by (apply Rmult_lt_0_compat; lra). lra.
   - apply (nul_s (fun t => a*/Ra t-1) cw c0). apply (nul_e (fun t => -(Ra t-a)*/Ra t)). intro t. pose proof (R0 t). field. lra. apply (nul_b _ _ (2/a) Si); auto. apply (nul_o (fun t => Ra t-a)). exact limR.
   - apply (nul_s (fun t => /(a*cw)*Pr t) cw c0). apply (nul_c Pr). unfold Pr. apply (nul_b Sc (fun t => /Ra t) (2/a) Si); auto.
   - intro K. destruct (B (a*K)) as [T HT]. exists (cw*-T). intros s Hs. assert (L: T<=-(s/cw)). { apply Rmult_le_reg_l with cw; auto. replace (cw*-(s/cw)) with (-s) by (field; lra). lra. } specialize (HT _ L). replace (-1*-(s/cw)) with (s/cw) in HT by ring. apply Rmult_le_reg_l with a; auto. replace (a*(/a*height q (s/cw))) with (height q (s/cw)) by (field; lra). lra. }
 assert (i0: 0< /(a*cw)) by now apply Rinv_0_lt_compat. pose proof (R0 t0) as r0. apply Rnot_le_lt. intro G. assert (0<=Pr t0). { unfold Pr. apply Rmult_le_pos; auto. now apply Rlt_le,Rinv_0_lt_compat. } assert (0<=/(a*cw)*Pr t0) by (apply Rmult_le_pos; lra). lra. Qed.
Theorem closing : exists l, l<0 /\ is_derive (fun t => dist (pos q 0 t) (pos q 1 t)) t0 l.
Proof. exists (2*(Sc t0/Ra t0)). pose proof passage1 as S0. pose proof (R0 t0) as r0. split. { assert (0< -Sc t0*/Ra t0) by (apply Rmult_lt_0_compat; [lra|now apply Rinv_0_lt_compat]). unfold Rdiv. lra. } apply (is_derive_ext (fun t => 2*Ra t)). intro t. now rewrite d01. apply (is_derive_scal Ra t0 2). apply dR. Qed.
End Q.
Theorem first_passage : first_passage_statement.
Proof. intros M mu a q t0 HM Hmu Ha N C I J B Hn H0. exact (closing M mu a q t0 HM Hmu Ha N C I J B Hn H0). Qed.
(* le film vu a l'envers et la tete en bas (rotation d'un demi-tour autour de l'axe 0) *)
Definition env (q:motion) : motion := Motion (fun i t j => match j with 0%nat => pos q i (-t) 0%nat | _ => -pos q i (-t) j end) (fun i t j => match j with 0%nat => -vel q i (-t) 0%nat | _ => vel q i (-t) j end).
Lemma dneg (g:R->R) t l : is_derive g (-t) l -> is_derive (fun t => g (-t)) t (-l).
Proof. intro D. evar_last. apply (is_derive_comp g (fun t => -t) t l (-1) D). auto_derive; auto. unfold scal; simpl; unfold mult; simpl. ring. Qed.
Lemma dneg2 (g:R->R) t l l' : is_derive g (-t) l -> l' = l -> is_derive (fun t => -g (-t)) t l'.
Proof. intros D ->. evar_last. apply (is_derive_opp (fun t => g (-t))). apply dneg. exact D. unfold opp; simpl. ring. Qed.
Lemma dneg1 (g:R->R) t l l' : is_derive g (-t) l -> l' = -l -> is_derive (fun t => g (-t)) t l'. Proof. intros D ->. now apply dneg. Qed.
Lemma env_d q i j t : dist (pos (env q) i t) (pos (env q) j t) = dist (pos q i (-t)) (pos q j (-t)). Proof. unfold dist. cbn [env pos]. f_equal. ring. Qed.
Lemma env_n M mu q : newton M M mu q -> newton M M mu (env q).
Proof. intros N t j Hj. destruct (N (-t) j Hj) as [A1 [A2 [A3 [A4 [A5 A6]]]]]. unfold pull in *. rewrite !env_d. destruct j as [|[|[|j]]]; [| | |lia]; cbn [env pos vel].
 - split. exact (dneg1 (fun t => pos q 0 t 0%nat) t _ _ A1 eq_refl). split. refine (dneg2 (fun t => vel q 0 t 0%nat) t _ _ A2 _). reflexivity. split. exact (dneg1 (fun t => pos q 1 t 0%nat) t _ _ A3 eq_refl). split. refine (dneg2 (fun t => vel q 1 t 0%nat) t _ _ A4 _). reflexivity. split. exact (dneg1 (fun t => pos q 2 t 0%nat) t _ _ A5 eq_refl). refine (dneg2 (fun t => vel q 2 t 0%nat) t _ _ A6 _). reflexivity.
 - split. exact (dneg2 (fun t => pos q 0 t 1%nat) t _ _ A1 eq_refl). split. refine (dneg1 (fun t => vel q 0 t 1%nat) t _ _ A2 _). unfold Rdiv. ring. split. exact (dneg2 (fun t => pos q 1 t 1%nat) t _ _ A3 eq_refl). split. refine (dneg1 (fun t => vel q 1 t 1%nat) t _ _ A4 _). unfold Rdiv. ring. split. exact (dneg2 (fun t => pos q 2 t 1%nat) t _ _ A5 eq_refl). refine (dneg1 (fun t => vel q 2 t 1%nat) t _ _ A6 _). unfold Rdiv. ring.
 - split. exact (dneg2 (fun t => pos q 0 t 2%nat) t _ _ A1 eq_refl). split. refine (dneg1 (fun t => vel q 0 t 2%nat) t _ _ A2 _). unfold Rdiv. ring. split. exact (dneg2 (fun t => pos q 1 t 2%nat) t _ _ A3 eq_refl). split. refine (dneg1 (fun t => vel q 1 t 2%nat) t _ _ A4 _). unfold Rdiv. ring. split. exact (dneg2 (fun t => pos q 2 t 2%nat) t _ _ A5 eq_refl). refine (dneg1 (fun t => vel q 2 t 2%nat) t _ _ A6 _). unfold Rdiv. ring. Qed.
Theorem one_passage_is_never_enough : once_statement.
Proof. intros M mu a b q HM Hmu Ha Hb N C I J1 J2 B1 B2 [t0 [L R]].
 assert (H0: height q t0 = 0). { destruct (N t0 2%nat ltac:(lia)) as [D0 [_ [_ [_ [D2 _]]]]]. assert (Cq: continuous (height q) t0) by (apply (ex_derive_continuous (height q)); eexists; exact (is_derive_minus _ _ t0 _ _ D2 D0)). apply Rle_antisym; apply Rnot_lt_le; intro G.
   - destruct (cont_ouv (height q) t0 0 Cq G) as [d [d0 Hd]]. specialize (Hd (t0-d/2)). specialize (L (t0-d/2) ltac:(lra)). assert (0<height q (t0-d/2)) by (apply Hd; rewrite Rabs_left; lra). lra.
   - destruct (cont_ouv (fun t => -height q t) t0 0 (continuous_opp _ _ Cq) ltac:(lra)) as [d [d0 Hd]]. specialize (Hd (t0+d/2)). specialize (R (t0+d/2) ltac:(lra)). assert (0< -height q (t0+d/2)) by (apply Hd; rewrite Rabs_right; lra). lra. }
 pose proof (passage1 M mu a q t0 HM Hmu Ha N C I J1 B1 L H0) as P1.
 assert (He: forall t, height (env q) t = -height q (-t)) by (intro t; unfold height; cbn [env pos]; ring).
 assert (P2: Sc (env q) (-t0)<0).
 { apply (passage1 M mu b (env q) (-t0) HM Hmu Hb); auto.
   - now apply env_n.
   - intro t. rewrite !env_d. apply C.
   - intro t. destruct (I (-t)) as [E1 [E2 [E3 [E4 E5]]]]. cbn [env pos]. rewrite E1,E2,E3,E4,E5. repeat split; ring.
   - destruct J2 as [ph H]. exists (-ph). intros eps E. destruct (H eps E) as [T HT]. exists T. intros t Ht. specialize (HT t Ht). cbv zeta in *. cbn [env pos vel]. set (w := sqrt (M/(4*b^3))) in *. replace (- (-1*t)) with (1*t) by ring. replace (w*(-1*t)+-ph) with (-(w*(1*t)+ph)) by ring. rewrite cos_neg,sin_neg. set (A := w*(1*t)+ph) in *. destruct HT as [Q1 [Q2 [Q3 Q4]]]. split; auto. split. rewrite <- Rabs_Ropp. replace (-(-pos q 0 (1*t) 1%nat-b*-sin A)) with (pos q 0 (1*t) 1%nat-b*sin A) by ring. exact Q2.
     split. rewrite <- Rabs_Ropp. replace (-(-vel q 0 (1*t) 0%nat+b*w*-sin A)) with (vel q 0 (1*t) 0%nat+b*w*sin A) by ring. exact Q3. exact Q4.
   - intro K. destruct (B2 K) as [T HT]. exists T. intros t Ht. specialize (HT t Ht). rewrite He. replace (- (-1*t)) with (1*t) by ring. lra.
   - intros t Ht. rewrite He. pose proof (R (-t) ltac:(lra)). lra.
   - rewrite He,Ropp_involutive,H0. ring. }
 unfold Sc,X_,Y_,Xv,Yv in P1,P2. cbn [env pos vel] in P2. rewrite Ropp_involutive in P2. lra. Qed.
