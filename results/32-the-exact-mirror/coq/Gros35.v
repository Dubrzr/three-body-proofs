(* Le chemin le moins cher depuis la droite : le moment d'inertie est convexe et part a plat, donc les trois astres s'ecartent toujours ; bornes sur les cotes, la duree, et translation dans le temps. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot FlotH Topo1 Vis Prog26 Outil26 Flot26 Mini30 Base30 Chaine30 Conc30 Exis30 Lisse30 Euler30 Flot30 Conv30 Etat30 Limite30 Minim30 Rot30 Donnee30 Taille30 Triple30 Lcb30 Paire30 Corde30 Bornes30 Debut30 Relev35 Cout35 Equi35 Depart35 Pres35 Petit35 Depmin35 Var35 Essai35. Require Import Prog30 Demi35 Corde35 Demic35 Loin35 Paires35. Open Scope R_scope.
Lemma decale t t0 : t- -t0 = t0+t. Proof. ring. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation atteint := (atteint m1 m2 m3). Notation mv := (mv m1 m2 m3). Notation Dm := (Dm m1 m2 m3). Notation Rr := (Rr m1 m2 m3). Notation Uu := (Uu m1 m2 m3). Notation Dl := (Dl m1 m2 m3). Notation smu := (mu 0+mu 1+mu 2).
Section V.
Variables (h dl:R) (Y:vec) (f:R->vec) (A B T:R) (S:R->R). Hypotheses (h0:0<h) (Hd:0<dl<=1) (HD : Dm h dl Y f A B T S).
Lemma Dm_st X b c : Dep X -> 0<b<=T -> atteint dl h X (f b) c -> S b-S 0<=c.
Proof. intros DX Hb At. pose proof HD as [H [HT [Dp [EY [En [DS Mi]]]]]]. destruct (Req_dec b T) as [E|N]. - rewrite E in At. rewrite E. apply (Mi X); auto. apply (atteint_ext m1 m2 m3 dl h X (f T)); auto. intros i Hi; reflexivity. - assert (Q: S T-S 0<=c+(S T-S b)); [|lra]. apply (Mi X); auto. apply (atteint_tr m1 m2 m3 dl h X (f b)); auto. apply (atteint_ext m1 m2 m3 dl h (f b) (f T)); auto. intros i Hi; reflexivity. apply (Dm_m m1 m2 m3 M1 M2 M3 h dl Y f A B T S h0 Hd HD); lra. Qed.
Lemma Dm_Fl : Fl_ m1 m2 m3 h dl f T S.
Proof. intros s a b c Hs Ha Hb At. pose proof HD as [H [HT [Dp _]]]. pose proof (Dep_fl s _ Hs Dp) as D'. destruct (Req_dec a 0) as [E|N]. - rewrite E in At. rewrite E. apply (Dm_st _ b c D'); auto. lra. - assert (Q: S b-S 0<=(S a-S 0)+c); [|lra]. apply (Dm_st _ b _ D'). lra. apply (atteint_tr m1 m2 m3 dl h _ (fl s (f a))); auto. apply atteint_fl; auto. apply (Dm_m m1 m2 m3 M1 M2 M3 h dl Y f A B T S h0 Hd HD); lra. Qed.
Lemma Dm_plat : plat (f 0) /\ droit_ (vt (f 0)).
Proof. pose proof HD as [H [HT [[_ [Dp _]] _]]]. split; auto. destruct (depart_droit m1 m2 m3 M1 M2 M3 h dl Y f A B T S h0 Hd HD) as [a b]. unfold droit_. apply t3; cbn [s1]; lra. Qed.
Lemma eK_ t : A<t<B -> Kq (vt (f t)) = Uu (f t)+Dl dl (f t)+h.
Proof. intro Ht. pose proof HD as [H [_ [_ [_ [En _]]]]]. rewrite (En t Ht),W_UD. reflexivity. Qed.
Lemma UD0 t : A<t<B -> 0<Uu (f t) /\ 0<=Dl dl (f t).
Proof. intro Ht. pose proof (Dm_rel m1 m2 m3 h dl Y f A B T S HD t Ht) as R. split. - pose proof (U_R m1 m2 m3 M1 M2 M3 _ R) as U. pose proof (u00 m1 m2 m3 M1 M2 M3). pose proof (sqrt_pos (Rr (f t))). apply Rnot_le_lt. intro N. assert (Uu (f t)*sqrt (Rr (f t))<=0) by (apply Rmult_le_0_r; auto). lra. - apply tr_pos. intros e He. pose proof (rel_n _ R e He). apply Rmult_le_pos. apply Rlt_le,mu0; auto. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. now apply pow_lt. Qed.
Definition Qd t := Dq (f t) (vt (f t)).
Lemma dRd t : A<t<B -> is_derive (fun t => Rr (f t)) t (2*Qd t).
Proof. intro Ht. pose proof HD as [H _]. unfold Taille30.Rr,Qd. apply dsc. apply (dK_ m1 m2 m3 M1 M2 M3 f (vt (f t))). intros i Hi. now apply (mv_x m1 m2 m3 dl f A B H). Qed.
Lemma dQd t : A<t<B -> is_derive Qd t (Uu (f t)+2*h).
Proof. intro Ht. pose proof HD as [H _]. unfold Qd. evar_last. apply (dDq m1 m2 m3 M1 M2 M3 f (fun t => vt (f t)) (vt (f t)) (acc m1 m2 m3 dl (f t)) t). intros i Hi. now apply (mv_x m1 m2 m3 dl f A B H). intros i Hi. now apply (mv_v m1 m2 m3 dl f A B H). eqR. rewrite Dq_xx by auto. rewrite (Dq_sy m1 m2 m3 M1 M2 M3 (f t)),Dacc by auto.
 rewrite (eK_ t Ht). assert (Q: dW m1 m2 m3 dl (f t) (f t) = -(Uu (f t)+2*Dl dl (f t))). { unfold Base30.dW,Donnee30.Uu,Donnee30.Dl,tr. pose proof (rel_n _ (Dm_rel m1 m2 m3 h dl Y f A B T S HD t Ht)) as N. assert (P: forall e, (e<3)%nat -> phi dl (ns e (f t))*(s1 e (f t)*s1 e (f t)+s2 e (f t)*s2 e (f t)) = /ns e (f t)+2*(dl*/ns e (f t)^2)). { intros e He. pose proof (N e He) as n0. replace (s1 e (f t)*s1 e (f t)+s2 e (f t)*s2 e (f t)) with (ns e (f t)*ns e (f t)) by (rewrite ns2; ring). unfold phi. field. lra. } rewrite !P by lia. ring. } rewrite Q. ring. Qed.
Lemma Qd0 : Qd 0 = 0.
Proof. destruct Dm_plat as [a b]. pose proof (a 0%nat ltac:(lia)) as a0. pose proof (a 1%nat ltac:(lia)) as a1. pose proof (b 0%nat ltac:(lia)) as b0. pose proof (b 1%nat ltac:(lia)) as b1. cbn [s1 s2] in a0,a1,b0,b1. unfold Qd,Base30.Dq,tr. cbn [s1 s2]. rewrite a0,a1,b0,b1. field. pose proof (Ms0 m1 m2 m3 M1 M2 M3). lra. Qed.
Lemma Qd_b t : 0<=t<=T -> 2*h*t<=Qd t.
Proof. intro Ht. pose proof HD as [_ [AB _]]. assert (q: 2*h*(t-0)<=Qd t-Qd 0) by (apply (accb Qd (fun t => Uu (f t)+2*h)); [lra|intros s Hs; apply dQd; lra|intros s Hs; cbv beta; destruct (UD0 s ltac:(lra)); lra]). rewrite Qd0 in q. lra. Qed.
Lemma Rd_inc s t : 0<=s<=t -> t<=T -> Rr (f s)<=Rr (f t).
Proof. intros Hs Ht. pose proof HD as [_ [AB _]]. apply (mono_d (fun t => Rr (f t)) (fun t => 2*Qd t)). lra. intros u Hu. apply dRd. lra. intros u Hu. cbv beta. pose proof (Qd_b u ltac:(lra)). assert (0<=2*h*u) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma Rd_b t : 0<=t<=T -> Rr (f 0)+2*h*t^2<=Rr (f t).
Proof. intro Ht. pose proof HD as [_ [AB _]]. assert (q: 0*(t-0)<=(Rr (f t)-2*h*t^2)-(Rr (f 0)-2*h*0^2)). { apply (accb (fun t => Rr (f t)-2*h*t^2) (fun t => 2*Qd t-2*h*(2*t))). lra. intros u Hu. apply dmo. apply dRd. lra. auto_derive; auto; ring. intros u Hu. cbv beta. pose proof (Qd_b u ltac:(lra)). lra. } lra. Qed.
Lemma Rd0 t : A<t<B -> 0<Rr (f t). Proof. intro Ht. apply Rr0; auto. now apply (Dm_rel m1 m2 m3 h dl Y f A B T S HD). Qed.
Lemma croit t k : 0<=t<=T -> 0<k -> sqrt (Rr (f t))<=sqrt (Rr (f 0))+k*(S t-S 0)+t/(4*k).
Proof. intros Ht k0. pose proof HD as [H [AB [_ [_ [En [DS _]]]]]]. assert (q: 0*(t-0)<=(k*S t+t/(4*k)-sqrt (Rr (f t)))-(k*S 0+0/(4*k)-sqrt (Rr (f 0)))).
 { apply (accb (fun t => k*S t+t/(4*k)-sqrt (Rr (f t))) (fun t => k*(2*Kq (vt (f t)))+/(4*k)-2*Qd t/(2*sqrt (Rr (f t))))). lra.
   - intros u Hu. apply dmo. apply dso. apply dsc. apply DS. lra. auto_derive; auto; field; lra. apply (dsq (fun t => Rr (f t))). apply dRd. lra. apply Rd0. lra.
   - intros u Hu. cbv beta. pose proof (Rd0 u ltac:(lra)) as r0. set (r := sqrt (Rr (f u))). assert (rp: 0<r) by now apply sqrt_lt_R0. assert (r2: r*r = Rr (f u)) by (apply sqrt_sqrt; lra). pose proof (cs_Dq m1 m2 m3 M1 M2 M3 (f u) (vt (f u))) as cs. fold (Qd u) in cs. assert (cs': Qd u^2<=2*Kq (vt (f u))*(r*r)) by (rewrite r2; unfold Taille30.Rr; lra). set (V := 2*Kq (vt (f u))) in *. replace (2*Qd u/(2*r)) with (Qd u/r) by (field; lra). set (w := Qd u/r). assert (ew: Qd u = w*r) by (unfold w; field; lra). rewrite ew in cs'. assert (w2: w^2<=V). { apply (Rmult_le_reg_r (r*r)). now apply Rmult_lt_0_compat. replace (w^2*(r*r)) with ((w*r)^2) by ring. exact cs'. }
     pose proof (ag k w k0) as a. pose proof (Rle_abs w). assert (k*w^2<=k*V) by (apply Rmult_le_compat_l; lra). lra. }
 replace (0/(4*k)) with 0 in q by (field; lra). lra. Qed.
End V.
(* cotes et moment d'inertie *)
Lemma cote_R x r : 0<r -> r<=Rr x -> exists e, (e<3)%nat /\ sqrt (Ms*r/smu)<=ns e x.
Proof. intros r0 H. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. pose proof (smu0 m1 m2 m3 M1 M2 M3) as s0. pose proof (mu0 m1 m2 m3 M1 M2 M3) as mp. set (q := sqrt (Ms*r/smu)). assert (p: 0<Ms*r/smu) by (apply Rdiv_lt_0_compat; [now apply Rmult_lt_0_compat|auto]). assert (q0: 0<q) by now apply sqrt_lt_R0. assert (q2: q*q = Ms*r/smu) by (apply sqrt_sqrt; lra). apply NNPP. intro N. assert (L: forall e, (e<3)%nat -> ns e x<q) by (intros e He; apply Rnot_le_lt; intro K; apply N; now exists e).
 assert (E: mu 0*(ns 0 x*ns 0 x)+mu 1*(ns 1 x*ns 1 x)+mu 2*(ns 2 x*ns 2 x) = Ms*Rr x) by (unfold Taille30.Rr,Base30.Kq,tr; rewrite !ns2; field; lra). assert (Q: forall e, (e<3)%nat -> mu e*(ns e x*ns e x)<mu e*(q*q)). { intros e He. apply Rmult_lt_compat_l; auto. pose proof (ns0 e x). pose proof (L e He). apply Rmult_le_0_lt_compat; lra. } pose proof (Q 0%nat ltac:(lia)). pose proof (Q 1%nat ltac:(lia)). pose proof (Q 2%nat ltac:(lia)). assert (F: (mu 0+mu 1+mu 2)*(q*q) = Ms*r) by (rewrite q2; field; lra). assert (Ms*r<=Ms*Rr x) by (apply Rmult_le_compat_l; lra). lra. Qed.
Lemma cote_h x r : Rr x<=r -> forall e, (e<3)%nat -> ns e x<=1+(Ms/mu 0+Ms/mu 1+Ms/mu 2)*r.
Proof. intros H e He. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. pose proof (mu0 m1 m2 m3 M1 M2 M3) as mp. assert (kp: forall e, 0<Ms/mu e) by (intro e'; now apply Rdiv_lt_0_compat). assert (r0: 0<=Rr x) by (unfold Taille30.Rr; pose proof (Kq0 m1 m2 m3 M1 M2 M3 x); lra). pose proof (Kq_n m1 m2 m3 M1 M2 M3 e x He) as k. assert (k': ns e x^2<=Ms/mu e*r). { eapply Rle_trans; [exact k|]. replace (2*Ms/mu e*Kq x) with (Ms/mu e*Rr x) by (unfold Taille30.Rr; field; apply Rgt_not_eq,mp). apply Rmult_le_compat_l; auto. apply Rlt_le,kp. }
 assert (Ms/mu e*r<=(Ms/mu 0+Ms/mu 1+Ms/mu 2)*r). { apply Rmult_le_compat_r. lra. pose proof (kp 0%nat). pose proof (kp 1%nat). pose proof (kp 2%nat). revert e He k k'. intros e He _ _. revert e He. apply t3; lra. } pose proof (ns0 e x). simpl in k'. nra. Qed.
(* le chemin, vu a partir de l'instant t0, a toutes les bornes voulues *)
Section N.
Variables (z1:vec) (n:R). Hypotheses (R1 : rel z1) (Hn : 1<=n). Notation h := (Kq z1).
Definition Bq := 1+(Ms/mu 0+Ms/mu 1+Ms/mu 2)*(2*h*n^2).
Definition sq r := Rmin (sqrt (Ms*r/smu)) (Rmin (ns 0 z1) (Rmin (ns 1 z1) (ns 2 z1))).
Lemma sq0 r : 0<r -> 0<sq r.
Proof. intro r0. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. pose proof (smu0 m1 m2 m3 M1 M2 M3) as s0. unfold sq. repeat apply Rmin_glb_lt; try (apply R1; lia). apply sqrt_lt_R0. apply Rdiv_lt_0_compat; [now apply Rmult_lt_0_compat|auto]. Qed.
Lemma Bq0 : 0<=Bq. Proof. pose proof (Donnee30.h0 m1 m2 m3 M1 M2 M3 z1 R1) as h0. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. pose proof (mu0 m1 m2 m3 M1 M2 M3) as mp. assert (kp: forall e, 0<Ms/mu e) by (intro e'; now apply Rdiv_lt_0_compat). pose proof (kp 0%nat). pose proof (kp 1%nat). pose proof (kp 2%nat). unfold Bq. assert (0<=(Ms/mu 0+Ms/mu 1+Ms/mu 2)*(2*h*n^2)) by (apply Rmult_le_pos; [lra|apply Rmult_le_pos; [lra|apply pow2_ge_0]]). lra. Qed.
Lemma fin_R dl f A B T S : Dm h dl (ech n z1) f A B T S -> Rr (f T) = 2*h*n^2.
Proof. intros HD. pose proof HD as [_ [_ [_ [E _]]]]. unfold Taille30.Rr. rewrite (Kq_ext m1 m2 m3 _ _ (ext10_4 _ _ E)),Kq_ech by auto. ring. Qed.
Lemma duree dl f A B T S : 0<dl<=1 -> Dm h dl (ech n z1) f A B T S -> T<=n.
Proof. intros Hd HD. pose proof (Donnee30.h0 m1 m2 m3 M1 M2 M3 z1 R1) as h0. pose proof HD as [_ [AB _]]. pose proof (Rd_b h dl _ f A B T S h0 Hd HD T ltac:(lra)) as r. rewrite (fin_R _ _ _ _ _ _ HD) in r. pose proof (Rd0 h dl _ f A B T S HD 0 ltac:(lra)) as r0. apply Rnot_lt_le. intro L. assert (n^2<T^2) by (simpl; rewrite !Rmult_1_r; apply Rmult_le_0_lt_compat; lra). assert (2*h*n^2<2*h*T^2) by (apply Rmult_lt_compat_l; lra). lra. Qed.
Theorem Dm_Dn dl f A B T S t0 r : 0<dl<=1 -> Dm h dl (ech n z1) f A B T S -> 0<=t0<T -> 0<r -> r<=Rr (f t0) -> Dn m1 m2 m3 h (sq r) n Bq dl (fun t => f (t- -t0)) (A+ -t0) (B+ -t0) (T-t0) (fun t => S (t- -t0)) /\ Fl_ m1 m2 m3 h dl (fun t => f (t- -t0)) (T-t0) (fun t => S (t- -t0)).
Proof. intros Hd HD Ht r0 Hr. pose proof (Donnee30.h0 m1 m2 m3 M1 M2 M3 z1 R1) as h0. pose proof HD as [H [AB [Dp [EY [En [DS Mi]]]]]]. pose proof (Dm_Fl h dl _ f A B T S h0 Hd HD) as HF. pose proof (duree dl f A B T S Hd HD) as TT.
 assert (HF': Fl_ m1 m2 m3 h dl (fun t => f (t- -t0)) (T-t0) (fun t => S (t- -t0))). { intros s a b c Hs Ha Hb At. cbv beta in At. apply (HF s (a- -t0) (b- -t0) c); auto; lra. } split; auto.
 split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
 - pose proof H as [Sv _]. split. apply (sv_dec 21 p30 oq Pu30 f A B (-t0) Sv). split. lra. rewrite decale,Rplus_0_r. split. apply (mv_coh m1 m2 m3 dl f A B H). lra. apply (mv_m m1 m2 m3 dl f A B H). lra.
 - lra. - lra. - intros t Ht'. apply En. lra.
 - intros t Ht'. evar_last. apply (is_derive_comp S (fun t => t- -t0)). apply DS. lra. instantiate (1:=1). auto_derive; auto; ring. unfold scal; simpl; unfold mult; simpl. eqR. ring.
 - intros a b c Ha Hb At. apply (HF' (fun _ => 1) a b c); auto. intros e He. ring. apply (atteint_ext m1 m2 m3 dl h _ _ _ _ c) with (3:=At); intros i Hi; [|reflexivity]. revert i Hi. apply i10; cbn [fl]; ring.
 - intros t Ht'. destruct (cote_R (f (t- -t0)) r r0) as [e [He q]]. pose proof (Rd_inc h dl _ f A B T S h0 Hd HD t0 (t- -t0) ltac:(lra) ltac:(lra)). lra. exists e. split; auto. eapply Rle_trans; [apply Rmin_l|exact q].
 - intros e He. replace (T-t0- -t0) with T by ring. destruct (s_ext e _ _ (ext10_4 _ _ EY)) as [_ [_ ->]]. rewrite ech_n by lra. assert (q: sq r<=ns e z1). { unfold sq. eapply Rle_trans; [apply Rmin_r|]. pose proof (Rmin_l (ns 0 z1) (Rmin (ns 1 z1) (ns 2 z1))). pose proof (Rmin_r (ns 0 z1) (Rmin (ns 1 z1) (ns 2 z1))). pose proof (Rmin_l (ns 1 z1) (ns 2 z1)). pose proof (Rmin_r (ns 1 z1) (ns 2 z1)). revert e He. apply t3; lra. } pose proof (ns0 e z1). assert (1*ns e z1<=n*ns e z1) by (apply Rmult_le_compat_r; lra). lra.
 - intros t Ht' e He. unfold Bq. apply cote_h; auto. rewrite <- (fin_R dl f A B T S HD). apply (Rd_inc h dl _ f A B T S h0 Hd HD); lra. Qed.
End N.
End C.
