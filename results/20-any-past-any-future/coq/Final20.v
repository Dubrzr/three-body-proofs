(* Les seize combinaisons, pour les equations de Newton. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Outils Topo1 Phy Loin Orb Depart Passage Fen Chemin Orbite Absence Suites Seize Asym Horloge Fates. Open Scope R_scope.
Definition pE (x:vec) (i:nat) (E:R) : point := fun j => match i,j with
 | 0%nat,0%nat => cr x E*cos (cth x E) | 0%nat,1%nat => cr x E*sin (cth x E) | 0%nat,2%nat => -cz x E/3
 | 1%nat,0%nat => -(cr x E*cos (cth x E)) | 1%nat,1%nat => -(cr x E*sin (cth x E)) | 1%nat,2%nat => -cz x E/3 | 2%nat,2%nat => 2*cz x E/3 | _,_ => 0 end.
Definition vE (x:vec) (i:nat) (E:R) : point := fun j => match i,j with
 | 0%nat,0%nat => (cp_ x E*cos (cth x E)-cu x E*sin (cth x E))/2 | 0%nat,1%nat => (cp_ x E*sin (cth x E)+cu x E*cos (cth x E))/2 | 0%nat,2%nat => -cw x E/6
 | 1%nat,0%nat => -((cp_ x E*cos (cth x E)-cu x E*sin (cth x E))/2) | 1%nat,1%nat => -((cp_ x E*sin (cth x E)+cu x E*cos (cth x E))/2) | 1%nat,2%nat => -cw x E/6 | 2%nat,2%nat => cw x E/3 | _,_ => 0 end.
Definition mo_ (x:vec) : motion := Motion (fun i t => pE x i (ec x t)) (fun i t => vE x i (ec x t)).
Lemma dist_sym a b : dist a b = dist b a. Proof. unfold dist. f_equal. ring. Qed.
Ltac rr := let s := fresh "s" in intro s; match goal with |- ?a = ?b => change (@eq R a b) end; field.
Section M.
Variable x : vec. Hypothesis I : Inv x. Hypothesis X7 : x 7%nat = 0.
Lemma cs1 a : cos a*cos a+sin a*sin a = 1. Proof. pose proof (sin2_cos2 a) as H'. unfold Rsqr in H'. lra. Qed.
Lemma d01_ E : dist (pE x 0 E) (pE x 1 E) = 2*cr x E.
Proof. destruct (Iv_ x I E) as [_ [r0 _]]. unfold dist,pE. pose proof (cs1 (cth x E)) as C. replace ((cr x E*cos (cth x E)- -(cr x E*cos (cth x E)))^2+(cr x E*sin (cth x E)- -(cr x E*sin (cth x E)))^2+(-cz x E/3- -cz x E/3)^2) with (Rsqr (2*cr x E)*(cos (cth x E)*cos (cth x E)+sin (cth x E)*sin (cth x E))) by (unfold Rsqr; ring). rewrite C,Rmult_1_r. apply sqrt_Rsqr. lra. Qed.
Lemma dk E : sqrt (cr x E^2+cz x E^2) = /ck x E.
Proof. destruct (Iv_ x I E) as [_ [r0 [k0 [Q _]]]]. replace (cr x E^2+cz x E^2) with (Rsqr (/ck x E)). apply sqrt_Rsqr. apply Rlt_le,Rinv_0_lt_compat; auto. unfold Rsqr. apply Rmult_eq_reg_l with (ck x E^2); [|assert (0<ck x E^2) by (apply pow_lt; auto); lra]. rewrite Q. field. lra. Qed.
Lemma d02_ E : dist (pE x 0 E) (pE x 2 E) = /ck x E.
Proof. rewrite <- dk. unfold dist,pE. f_equal. pose proof (cs1 (cth x E)) as C. transitivity (cr x E^2*(cos (cth x E)*cos (cth x E)+sin (cth x E)*sin (cth x E))+cz x E^2). field. rewrite C. ring. Qed.
Lemma d12_ E : dist (pE x 1 E) (pE x 2 E) = /ck x E.
Proof. rewrite <- dk. unfold dist,pE. f_equal. pose proof (cs1 (cth x E)) as C. transitivity (cr x E^2*(cos (cth x E)*cos (cth x E)+sin (cth x E)*sin (cth x E))+cz x E^2). field. rewrite C. ring. Qed.
Lemma nc_ : no_collision (mo_ x).
Proof. intro t. cbn [mo_ pos]. rewrite d01_,d02_,d12_. destruct (Iv_ x I (ec x t)) as [_ [r0 [k0 _]]]. assert (0</ck x (ec x t)) by (apply Rinv_0_lt_compat; auto). lra. Qed.
Notation dt := (dt_ x I X7).
Lemma newton_ : newton (mo_ x).
Proof. intros t j Hj. cbn [mo_ pos vel]. set (E := ec x t). destruct (Iv_ x I E) as [Eu [r0 [k0 _]]]. assert (Uu: cu x E = /cr x E) by (apply Rmult_eq_reg_l with (cr x E); [rewrite Rinv_r by lra; exact Eu|lra]).
 unfold pull. rewrite (dist_sym (pE x 1 E) (pE x 0 E)),(dist_sym (pE x 2 E) (pE x 0 E)),(dist_sym (pE x 2 E) (pE x 1 E)),d01_,d02_,d12_.
 pose proof (dt (fun E => cr x E*cos (cth x E)) (fun E => 2*cr x E*cp_ x E*cos (cth x E)-cr x E*sin (cth x E)*(2*cu x E)) t) as A0. pose proof (dt (fun E => cr x E*sin (cth x E)) (fun E => 2*cr x E*cp_ x E*sin (cth x E)+cr x E*cos (cth x E)*(2*cu x E)) t) as A1.
 pose proof (dt (cz x) (fun E => 2*cr x E*cw x E) t (Dcz x I)) as A2. pose proof (dt (cw x) (fun E => -24*cr x E*cz x E*ck x E^3) t (Dcw x I)) as A3.
 pose proof (dt (fun E => (cp_ x E*cos (cth x E)-cu x E*sin (cth x E))/2) (fun E => -(cu x E+4*cr x E^2*ck x E^3)*cos (cth x E)) t) as A4. pose proof (dt (fun E => (cp_ x E*sin (cth x E)+cu x E*cos (cth x E))/2) (fun E => -(cu x E+4*cr x E^2*ck x E^3)*sin (cth x E)) t) as A5.
 specialize (A0 ltac:(intro s; pose proof (Dcr x I s) as D1; pose proof (Dcth x I s) as D2; dv; ring)). specialize (A1 ltac:(intro s; pose proof (Dcr x I s) as D1; pose proof (Dcth x I s) as D2; dv; ring)).
 specialize (A4 ltac:(intro s; pose proof (Dcp x I s) as D1; pose proof (Dcth x I s) as D2; pose proof (Dcu x I s) as D3; dv; field)). specialize (A5 ltac:(intro s; pose proof (Dcp x I s) as D1; pose proof (Dcth x I s) as D2; pose proof (Dcu x I s) as D3; dv; field)).
 cbv beta in A0,A1,A2,A3,A4,A5. fold E in A0,A1,A2,A3,A4,A5. assert (Z0: is_derive (fun _:R => 0) t 0) by apply (is_derive_const (V:=R_NormedModule)).
 assert (Sc: forall (g:R->R) l a l', is_derive g t l -> l' = a*l -> is_derive (fun t => a*g t) t l') by (intros g l a l' D ->; apply (is_derive_scal g t a l D)).
 destruct j as [|[|[|j]]]; [| | |lia]; cbn [pE vE]; (split; [|split; [|split; [|split; [|split]]]]).
 - evar_last. exact A0. field. lra.
 - evar_last. exact A4. rewrite Uu. field. lra.
 - apply (is_derive_ext (fun t => -1*(cr x (ec x t)*cos (cth x (ec x t))))). rr. eapply Sc. exact A0. field. lra.
 - apply (is_derive_ext (fun t => -1*((cp_ x (ec x t)*cos (cth x (ec x t))-cu x (ec x t)*sin (cth x (ec x t)))/2))). rr. eapply Sc. exact A4. rewrite Uu. field. lra.
 - exact Z0. - evar_last. exact Z0. match goal with |- ?a = ?b => change (@eq R a b) end. field. lra.
 - evar_last. exact A1. field. lra.
 - evar_last. exact A5. rewrite Uu. field. lra.
 - apply (is_derive_ext (fun t => -1*(cr x (ec x t)*sin (cth x (ec x t))))). rr. eapply Sc. exact A1. field. lra.
 - apply (is_derive_ext (fun t => -1*((cp_ x (ec x t)*sin (cth x (ec x t))+cu x (ec x t)*cos (cth x (ec x t)))/2))). rr. eapply Sc. exact A5. rewrite Uu. field. lra.
 - exact Z0. - evar_last. exact Z0. match goal with |- ?a = ?b => change (@eq R a b) end. field. lra.
 - apply (is_derive_ext (fun t => -1/3*cz x (ec x t))). rr. eapply Sc. exact A2. field. lra.
 - apply (is_derive_ext (fun t => -1/6*cw x (ec x t))). rr. eapply Sc. exact A3. field. lra.
 - apply (is_derive_ext (fun t => -1/3*cz x (ec x t))). rr. eapply Sc. exact A2. field. lra.
 - apply (is_derive_ext (fun t => -1/6*cw x (ec x t))). rr. eapply Sc. exact A3. field. lra.
 - apply (is_derive_ext (fun t => 2/3*cz x (ec x t))). rr. eapply Sc. exact A2. field. lra.
 - apply (is_derive_ext (fun t => 1/3*cw x (ec x t))). rr. eapply Sc. exact A3. field. lra. Qed.
Lemma mom_ t : momentum (mo_ x) 0 1 t = 1.
Proof. unfold momentum. cbn [mo_ pos vel pE vE]. set (E := ec x t). destruct (Iv_ x I E) as [Eu _]. pose proof (cs1 (cth x E)) as C. transitivity (cr x E*cu x E*(cos (cth x E)*cos (cth x E)+sin (cth x E)*sin (cth x E))). field. rewrite C,Eu. ring. Qed.
Lemma ener_ t : energy (mo_ x) t = -1/16.
Proof. unfold energy,speed2. cbn [mo_ pos vel]. set (E := ec x t). rewrite d01_,d02_,d12_. cbn [vE]. destruct (Iv_ x I E) as [Eu [r0 [k0 [_ J]]]]. assert (Uu: /(2*cr x E) = cu x E/2) by (apply Rmult_eq_reg_l with (2*cr x E); [rewrite Rinv_r by lra; lra|lra]). rewrite Uu,!Rinv_inv. pose proof (cs1 (cth x E)) as C.
 transitivity ((cp_ x E^2+cu x E^2)/4*(cos (cth x E)*cos (cth x E)+sin (cth x E)*sin (cth x E))+cw x E^2/12-cu x E/2-2*ck x E). field. rewrite C. lra. Qed.
Lemma dk_b E : Rabs (cz x E)<=/ck x E<=40+Rabs (cz x E).
Proof. rewrite <- dk. destruct (Bn_ x I E) as [_ [Rb _]]. pose proof (Rabs_pos (cz x E)) as A0. pose proof (pow2_abs (cz x E)) as A2. split. rewrite <- (sqrt_Rsqr (Rabs (cz x E))) by auto. apply sqrt_le_1_alt. unfold Rsqr. nra. rewrite <- (sqrt_Rsqr (40+Rabs (cz x E))) by lra. apply sqrt_le_1_alt. unfold Rsqr. nra. Qed.
Definition fof (f:fate) : sort := match f with Bounded => Bo | Parabolic => Pa | Hyperbolic => Hy | Oscillating => Os end.
Definition Res (z w:R->R) (f:fate) : Prop := match f with
 | Bounded => exists M, forall E, 0<=E -> Rabs (z E)<=M
 | Parabolic => (forall M, exists t1, forall t, t1<=t -> M<=z t) /\ (forall e, 0<e -> exists t1, forall t, t1<=t -> Rabs (w t)<=e)
 | Hyperbolic => (forall M, exists t1, forall t, t1<=t -> M<=z t) /\ exists v, 0<v /\ forall e, 0<e -> exists t1, forall t, t1<=t -> Rabs (w t-v)<=e
 | Oscillating => forall j:nat, (exists E, INR j<=E /\ INR j-1<=Rabs (z E)) /\ (exists E, INR j<=E /\ Rabs (z E)<=143) end.
Lemma fate_gen s (z w c:R->R) f : (forall t, 0<=t -> t/160<=c t) -> (forall E, 0<=E -> exists t, 2/5*E<=t /\ c t = E) -> (forall t, 0<=t -> Rabs (cz x (ec x (s*t))) = Rabs (z (c t)) /\ cw x (ec x (s*t)) = w (c t)) -> Res z w f -> has_fate (mo_ x) s f.
Proof. intros C1 C2 C3 Q. assert (Pb: exists M, forall t, 0<=t -> dist (pos (mo_ x) 0 (s*t)) (pos (mo_ x) 1 (s*t))<=M) by (exists 80; intros t _; cbn [mo_ pos]; rewrite d01_; destruct (Bn_ x I (ec x (s*t))) as [_ [Rb _]]; lra).
 assert (Dz: forall t, 0<=t -> Rabs (z (c t))<=dist (pos (mo_ x) 0 (s*t)) (pos (mo_ x) 2 (s*t))<=40+Rabs (z (c t)) /\ dist (pos (mo_ x) 1 (s*t)) (pos (mo_ x) 2 (s*t)) = dist (pos (mo_ x) 0 (s*t)) (pos (mo_ x) 2 (s*t))) by (intros t Ht; cbn [mo_ pos]; rewrite d02_,d12_; destruct (C3 t Ht) as [<- _]; split; auto; apply dk_b).
 assert (Es: (forall M, exists t1, forall t, t1<=t -> M<=z t) -> forall M, exists T, forall t, T<=t -> M<=dist (pos (mo_ x) 0 (s*t)) (pos (mo_ x) 2 (s*t)) /\ M<=dist (pos (mo_ x) 1 (s*t)) (pos (mo_ x) 2 (s*t))).
 { intros G M. destruct (G M) as [t1 H1]. exists (160*Rabs t1). intros t Ht. pose proof (Rabs_pos t1). pose proof (Rle_abs t1). pose proof (C1 t ltac:(lra)). destruct (Dz t ltac:(lra)) as [D1 ->]. specialize (H1 (c t) ltac:(lra)). pose proof (Rle_abs (z (c t))). lra. }
 destruct f; cbn [Res] in Q; unfold has_fate; cbv zeta.
 - destruct Q as [M HM]. destruct Pb as [M1 H1]. exists (M1+40+M). intros t Ht. pose proof (C1 t Ht). specialize (HM (c t) ltac:(lra)). destruct (Dz t Ht) as [D1 ->]. pose proof (H1 t Ht).
   assert (M1p: 0<=M1) by (eapply Rle_trans; [apply sqrt_pos|exact (H1 0 ltac:(lra))]). pose proof (Rabs_pos (z (c t))). lra.
 - destruct Q as [Q1 Q2]. split; auto. split. now apply Es. intros e He. destruct (Q2 e He) as [t1 H1]. exists (160*Rabs t1). intros t Ht j Hj. pose proof (Rabs_pos t1). pose proof (Rle_abs t1). pose proof (C1 t ltac:(lra)). destruct (C3 t ltac:(lra)) as [_ D]. specialize (H1 (c t) ltac:(lra)). cbn [mo_ vel]. destruct j as [|[|[|j]]]; [| | |lia]; cbn [vE]; try (rewrite Rabs_R0; lra). rewrite D. unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/3)) by lra. pose proof (Rabs_pos (w (c t))). lra.
 - destruct Q as [Q1 [v [v0 Q2]]]. split; auto. split. now apply Es. exists (fun j => match j with 2%nat => v/3 | _ => 0 end). split. lra. intros e He. destruct (Q2 e He) as [t1 H1]. exists (160*Rabs t1). intros t Ht j Hj. pose proof (Rabs_pos t1). pose proof (Rle_abs t1). pose proof (C1 t ltac:(lra)). destruct (C3 t ltac:(lra)) as [_ D]. specialize (H1 (c t) ltac:(lra)). cbn [mo_ vel].
   destruct j as [|[|[|j]]]; [| | |lia]; cbn [vE]; try (replace (0-0) with 0 by ring; rewrite Rabs_R0; lra). rewrite D. replace (w (c t)/3-v/3) with ((w (c t)-v)*/3) by field. rewrite Rabs_mult,(Rabs_right (/3)) by lra. pose proof (Rabs_pos (w (c t)-v)). lra.
 - assert (Nk: forall y, exists k:nat, y<=INR k). { intro y. destruct (nfloor_ex (Rabs y) (Rabs_pos y)) as [n [_ Hn]]. exists (S n). rewrite S_INR. pose proof (Rle_abs y). lra. } split.
   + intros M T. destruct (Nk (Rabs M+5/2*Rabs T+1)) as [k Hk]. destruct (Q k) as [[E [H1 H2]] _]. pose proof (pos_INR k). destruct (C2 E ltac:(lra)) as [t [Ht Ct]]. pose proof (Rle_abs M). pose proof (Rle_abs T). pose proof (Rabs_pos M). pose proof (Rabs_pos T). exists t. split. lra. destruct (Dz t ltac:(lra)) as [D1 ->]. rewrite Ct in D1. lra.
   + exists 183. intro T. destruct (Nk (5/2*Rabs T)) as [k Hk]. destruct (Q k) as [_ [E [H1 H2]]]. pose proof (pos_INR k). destruct (C2 E ltac:(lra)) as [t [Ht Ct]]. pose proof (Rle_abs T). pose proof (Rabs_pos T). exists t. split. lra. destruct (Dz t ltac:(lra)) as [D1 ->]. rewrite Ct in D1. cbn [mo_ pos]. rewrite d01_. destruct (Bn_ x I (ec x (s*t))) as [_ [Rb _]]. cbn [mo_ pos] in D1. lra. Qed.
End M.
