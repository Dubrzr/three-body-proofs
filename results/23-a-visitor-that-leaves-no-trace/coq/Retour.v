(* Juste au-dessus de la masse seuil, la paire fait autant de tours qu'on veut avant l'arret du visiteur ; pour une infinite de masses, la paire est elle aussi a l'arret radial au meme instant. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Speciale Limite23 Famille Contin Depuis Faible Seuil. Open Scope R_scope.
Definition Ra (x:vec) := (x 4%nat-1)*cos (x 7%nat)+x 1%nat*sin (x 7%nat).
Definition Rb (x:vec) := x 1%nat*cos (x 7%nat)-(x 4%nat-1)*sin (x 7%nat).
Lemma cs1 a : cos a*cos a+sin a*sin a = 1. Proof. pose proof (sin2_cos2 a) as H. unfold Rsqr in H. lra. Qed.
Lemma p_rot x : x 1%nat = Ra x*sin (x 7%nat)+Rb x*cos (x 7%nat).
Proof. unfold Ra,Rb. pose proof (cs1 (x 7%nat)) as H. replace (((x 4%nat-1)*cos (x 7%nat)+x 1%nat*sin (x 7%nat))*sin (x 7%nat)+(x 1%nat*cos (x 7%nat)-(x 4%nat-1)*sin (x 7%nat))*cos (x 7%nat)) with (x 1%nat*(cos (x 7%nat)*cos (x 7%nat)+sin (x 7%nat)*sin (x 7%nat))) by ring. rewrite H. ring. Qed.
Lemma n_rot x : Ra x^2+Rb x^2 = Bb x.
Proof. unfold Ra,Rb,Bb. pose proof (cs1 (x 7%nat)) as H. replace (((x 4%nat-1)*cos (x 7%nat)+x 1%nat*sin (x 7%nat))^2+(x 1%nat*cos (x 7%nat)-(x 4%nat-1)*sin (x 7%nat))^2) with (((x 4%nat-1)^2+x 1%nat^2)*(cos (x 7%nat)*cos (x 7%nat)+sin (x 7%nat)*sin (x 7%nat))) by ring. rewrite H. ring. Qed.
Lemma dRa_ (p u r k m h:R->R) t : is_derive p t (u t^3-u t^2-4*m t*r t*k t^3) -> is_derive u t (-p t*u t^2) -> is_derive h t (u t^2) -> is_derive (fun t => (u t-1)*cos (h t)+p t*sin (h t)) t (-(4*m t*r t*k t^3)*sin (h t)).
Proof. intros H1 H2 H3. dv. ring. Qed.
Lemma dRb_ (p u r k m h:R->R) t : is_derive p t (u t^3-u t^2-4*m t*r t*k t^3) -> is_derive u t (-p t*u t^2) -> is_derive h t (u t^2) -> is_derive (fun t => p t*cos (h t)-(u t-1)*sin (h t)) t (-(4*m t*r t*k t^3)*cos (h t)).
Proof. intros H1 H2 H3. dv. ring. Qed.
Lemma dcomb (A w:R->R) c s t dA dw' : is_derive A t dA -> is_derive w t dw' -> is_derive (fun t => s*A t-c*w t) t (s*dA-c*dw'). Proof. intros H K. dv. ring. Qed.
Lemma cos_l a b : Rabs (cos a-cos b)<=Rabs (a-b).
Proof. destruct (MVT_gen cos b a (fun x => -sin x)) as [c [_ E]]. intros x _. apply is_derive_Reals. apply derivable_pt_lim_cos. intros x _. apply continuity_cos. rewrite E,Rabs_mult,Rabs_Ropp. rewrite <- (Rmult_1_l (Rabs (a-b))) at 2. apply Rmult_le_compat_r. apply Rabs_pos. apply Rabs_le. pose proof (SIN_bound c). lra. Qed.
Lemma sin_l a b : Rabs (sin a-sin b)<=Rabs (a-b).
Proof. destruct (MVT_gen sin b a cos) as [c [_ E]]. intros x _. apply is_derive_Reals. apply derivable_pt_lim_sin. intros x _. apply continuity_sin. rewrite E,Rabs_mult. rewrite <- (Rmult_1_l (Rabs (a-b))) at 2. apply Rmult_le_compat_r. apply Rabs_pos. apply Rabs_le. pose proof (COS_bound c). lra. Qed.
Lemma ab1 x : Rabs (cos x)<=1 /\ Rabs (sin x)<=1. Proof. pose proof (SIN_bound x). pose proof (COS_bound x). split; apply Rabs_le; lra. Qed.
Lemma rot_l x y h : 0<=h -> Rabs (x 1%nat-y 1%nat)<=h -> Rabs (x 4%nat-y 4%nat)<=h -> Rabs (x 7%nat-y 7%nat)<=h -> Rabs (y 1%nat)<=20 -> Rabs (y 4%nat-1)<=20 -> Rabs (Ra x-Ra y)<=42*h /\ Rabs (Rb x-Rb y)<=42*h.
Proof. intros h0 H1 H4 H7 B1 B4. pose proof (ab1 (x 7%nat)) as [C1 S1]. pose proof (Rle_trans _ _ _ (cos_l (x 7%nat) (y 7%nat)) H7) as C. pose proof (Rle_trans _ _ _ (sin_l (x 7%nat) (y 7%nat)) H7) as S. unfold Ra,Rb. split.
 - replace ((x 4%nat-1)*cos (x 7%nat)+x 1%nat*sin (x 7%nat)-((y 4%nat-1)*cos (y 7%nat)+y 1%nat*sin (y 7%nat))) with (((x 4%nat-y 4%nat)*cos (x 7%nat)+(y 4%nat-1)*(cos (x 7%nat)-cos (y 7%nat)))+((x 1%nat-y 1%nat)*sin (x 7%nat)+y 1%nat*(sin (x 7%nat)-sin (y 7%nat)))) by ring.
   replace (42*h) with ((h*1+20*h)+(h*1+20*h)) by ring. repeat apply ab_p; apply ab_m; auto.
 - replace (x 1%nat*cos (x 7%nat)-(x 4%nat-1)*sin (x 7%nat)-(y 1%nat*cos (y 7%nat)-(y 4%nat-1)*sin (y 7%nat))) with (((x 1%nat-y 1%nat)*cos (x 7%nat)+y 1%nat*(cos (x 7%nat)-cos (y 7%nat)))-((x 4%nat-y 4%nat)*sin (x 7%nat)+(y 4%nat-1)*(sin (x 7%nat)-sin (y 7%nat)))) by ring.
   replace (42*h) with ((h*1+20*h)+(h*1+20*h)) by ring. apply ab_s; apply ab_p; apply ab_m; auto. Qed.
Section E.
Variable e : R. Hypothesis He : 0<e<1/2.
Notation Inv := (Inv e). Notation sg := (sg e). Notation Y := (Y e). Notation capt := (capt e).
Lemma dRa x t : Inv x -> is_derive (fun t => Ra (mv x t)) t (-(4*mv x t 6%nat*mv x t 0%nat*mv x t 5%nat^3)*sin (mv x t 7%nat)).
Proof. intro J. exact (dRa_ (fun t => mv x t 1%nat) (fun t => mv x t 4%nat) (fun t => mv x t 0%nat) (fun t => mv x t 5%nat) (fun t => mv x t 6%nat) (fun t => mv x t 7%nat) t (mv_d e He x t 1 J ltac:(lia)) (mv_d e He x t 4 J ltac:(lia)) (mv_d e He x t 7 J ltac:(lia))). Qed.
Lemma dRb x t : Inv x -> is_derive (fun t => Rb (mv x t)) t (-(4*mv x t 6%nat*mv x t 0%nat*mv x t 5%nat^3)*cos (mv x t 7%nat)).
Proof. intro J. exact (dRb_ (fun t => mv x t 1%nat) (fun t => mv x t 4%nat) (fun t => mv x t 0%nat) (fun t => mv x t 5%nat) (fun t => mv x t 6%nat) (fun t => mv x t 7%nat) t (mv_d e He x t 1 J ltac:(lia)) (mv_d e He x t 4 J ltac:(lia)) (mv_d e He x t 7 J ltac:(lia))). Qed.
(* loin du visiteur, la paire tourne sans se deformer *)
Lemma peu x t1 T Z1 : Inv x -> t1<=T -> 0<Z1 -> (forall s, t1<=s<=T -> Z1<=mv x s 2%nat) -> 
 Rabs (Ra (mv x T)-Ra (mv x t1))<=/u_ e/(2*Z1)*(mv x t1 3%nat-mv x T 3%nat) /\ Rabs (Rb (mv x T)-Rb (mv x t1))<=/u_ e/(2*Z1)*(mv x t1 3%nat-mv x T 3%nat).
Proof. intros J H Z0 HZ. pose proof (u_0 e He) as U0. set (c := /u_ e/(2*Z1)). assert (R1: 0</u_ e) by (apply Rinv_0_lt_compat; lra). assert (c0: 0<c) by (unfold c; apply Rmult_lt_0_compat; [auto|apply Rinv_0_lt_compat; lra]).
 assert (G: forall (A:R->R) q, (forall t, is_derive A t (-(4*mv x t 6%nat*mv x t 0%nat*mv x t 5%nat^3)*q t)) -> (forall t, Rabs (q t)<=1) -> forall s, s = 1 \/ s = -1 -> s*A t1-c*mv x t1 3%nat<=s*A T-c*mv x T 3%nat).
 { intros A q DA Q1 s Hs. apply (croit (fun t => s*A t-c*mv x t 3%nat) (fun t => s*(-(4*mv x t 6%nat*mv x t 0%nat*mv x t 5%nat^3)*q t)-c*(-4*(2+mv x t 6%nat)*mv x t 2%nat*mv x t 5%nat^3)) t1 T H).
   - intros t _. apply (dcomb A (fun t => mv x t 3%nat)). apply DA. now apply (dw e He).
   - intros t Ht. cbv beta. specialize (HZ t ltac:(lra)). pose proof (mv_I e He x t J) as Jt. pose proof (bornes e He _ Jt) as [_ [[_ Rm] _]]. destruct Jt as [_ [r0 [k0 [_ [M _]]]]]. specialize (Q1 t). set (m := mv x t 6%nat) in *. set (r := mv x t 0%nat) in *. set (k := mv x t 5%nat) in *. set (z := mv x t 2%nat) in *.
     assert (K3: 0<k^3) by now apply pow_lt. assert (A1: Rabs (s*(-(4*m*r*k^3)*q t))<=1*(4*m*/u_ e*k^3*1)). { apply ab_m. destruct Hs as [-> | ->]; apply Rabs_le; lra. replace (-(4*m*r*k^3)*q t) with (-((4*m*r*k^3)*q t)) by ring. rewrite Rabs_Ropp. apply ab_m; auto. rewrite Rabs_right. apply Rmult_le_compat_r. lra. apply Rmult_le_compat_l; lra. apply Rle_ge. repeat apply Rmult_le_pos; lra. }
     apply Rabs_le_between in A1. assert (A2: 4*m*/u_ e*k^3<=c*(4*(2+m)*z*k^3)). { unfold c. replace (/u_ e/(2*Z1)*(4*(2+m)*z*k^3)) with (/u_ e*k^3*(2*(2+m)*(z/Z1))) by (field; lra). replace (4*m*/u_ e*k^3) with (/u_ e*k^3*(4*m)) by ring. apply Rmult_le_compat_l. apply Rmult_le_pos; lra. assert (1<=z/Z1) by (apply Rmult_le_reg_r with Z1; auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l by lra; lra). nra. }
     replace (-4*(2+m)*z*k^3) with (-(4*(2+m)*z*k^3)) by ring. lra. }
 split; apply Rabs_le.
 - pose proof (G (fun t => Ra (mv x t)) _ (fun t => dRa x t J) (fun t => proj2 (ab1 _)) 1 (or_introl eq_refl)). pose proof (G (fun t => Ra (mv x t)) _ (fun t => dRa x t J) (fun t => proj2 (ab1 _)) (-1) (or_intror eq_refl)). cbv beta in *. lra.
 - pose proof (G (fun t => Rb (mv x t)) _ (fun t => dRb x t J) (fun t => proj1 (ab1 _)) 1 (or_introl eq_refl)). pose proof (G (fun t => Rb (mv x t)) _ (fun t => dRb x t J) (fun t => proj1 (ab1 _)) (-1) (or_intror eq_refl)). cbv beta in *. lra. Qed.
(* premier arret *)
Definition arr m T := 0<T /\ mv (Y m) T 3%nat = 0 /\ (forall t, 0<=t<T -> 0<mv (Y m) t 3%nat).
Definition Ts m := iota (arr m).
Lemma arr_u m T T' : arr m T -> arr m T' -> T = T'.
Proof. intros [A1 [A2 A3]] [B1 [B2 B3]]. destruct (Rtotal_order T T') as [L|[L|L]]; auto; exfalso. specialize (B3 T ltac:(lra)). lra. specialize (A3 T' ltac:(lra)). lra. Qed.
Lemma Ts_ok m : 0<m<=2 -> capt m -> arr m (Ts m) /\ 0<mv (Y m) (Ts m) 2%nat.
Proof. intros M C. destruct (arret e He m M C) as [T [T0 [ET [PT ZT]]]]. assert (A: arr m T) by (split; auto). assert (B: arr m (Ts m)). { unfold Ts. apply (iota_correct (V:=R_CompleteNormedModule) (arr m)). exists T. split; auto. intros T' H'. now apply (arr_u m). } split; auto. now rewrite (arr_u m _ _ B A). Qed.
Section Alpha.
Variable a : R. Hypotheses (Ha:0<a<2)(Pa:forall t, 0<=t -> 0<mv (Y a) t 3%nat)(Ca:forall m, a<m<=2 -> capt m).
Let Ma : 0<a<=2. Proof. lra. Qed.
Let Ja : Inv (Y a) := Y_inv e He a Ma.
Lemma loin B : 0<=B -> exists d, 0<d /\ d<=2-a /\ forall m, a<m<a+d -> B<Ts m.
Proof. intro B0. destruct (mini (fun s => mv (Y a) s 3%nat) 0 B B0 (cz e He _ _ _ 3 Ja ltac:(lia)) (fun s Hs => Pa s (proj1 Hs))) as [c [c0 Hc]]. destruct (flot_cf e He Y a Ma (Y_inv e He) (Y_cf e He a Ma) (B+1) (c/2) ltac:(lra) ltac:(lra)) as [d [d0 Hd]].
 exists (Rmin d (2-a)). pose proof (Rmin_l d (2-a)). pose proof (Rmin_r d (2-a)). split. apply Rmin_pos; lra. split; auto. intros m Hm. destruct (Ts_ok m ltac:(lra) (Ca m ltac:(lra))) as [[T0 [T1 _]] _]. apply Rnot_le_lt. intro G. specialize (Hd m ltac:(lra) ltac:(rewrite Rabs_right; lra) (Ts m) ltac:(lra) 3%nat ltac:(lia)). specialize (Hc (Ts m) ltac:(lra)). apply Rabs_le_between in Hd. lra. Qed.
Lemma Ts_c m1 h : a<m1<2 -> 0<h -> exists d, 0<d /\ forall m, Rabs (m-m1)<d -> a<m<2 /\ Rabs (Ts m-Ts m1)<h.
Proof. intros H1 h0. assert (M1: 0<m1<=2) by lra. pose proof (Y_inv e He m1 M1) as J1. destruct (Ts_ok m1 M1 (Ca m1 ltac:(lra))) as [[T0 [T1 T2]] Z1]. set (T := Ts m1) in *.
 destruct (desc (fun t => mv (Y m1) t 3%nat) T _ h (dw e He _ T J1) (Wn e He _ T J1 Z1) T1 h0) as [t2 [Ht2 G2]]. set (s := Rmax 0 (T-h/2)). assert (S0: 0<=s<T /\ T-h/2<=s) by (unfold s; split; [split; [apply Rmax_l|apply Rmax_lub_lt; lra]|apply Rmax_r]).
 destruct (mini (fun q => mv (Y m1) q 3%nat) 0 s ltac:(lra) (cz e He _ _ _ 3 J1 ltac:(lia)) (fun q Hq => T2 q ltac:(lra))) as [c [c0 Hc]]. set (k := Rmin (c/2) (-mv (Y m1) t2 3%nat/2)). assert (k0: 0<k /\ k<=c/2 /\ k<=-mv (Y m1) t2 3%nat/2) by (unfold k; split; [apply Rmin_pos; lra|split; [apply Rmin_l|apply Rmin_r]]).
 destruct (flot_cf e He Y m1 M1 (Y_inv e He) (Y_cf e He m1 M1) t2 k ltac:(lra) (proj1 k0)) as [d [d0 Hd]]. exists (Rmin d (Rmin (m1-a) (2-m1))). pose proof (Rmin_l d (Rmin (m1-a) (2-m1))). pose proof (Rmin_r d (Rmin (m1-a) (2-m1))). pose proof (Rmin_l (m1-a) (2-m1)). pose proof (Rmin_r (m1-a) (2-m1)). split. repeat apply Rmin_pos; lra.
 intros m Hm. assert (Hm': a<m<2) by (apply Rabs_lt_between in Hm; lra). split; auto. specialize (Hd m ltac:(lra) ltac:(lra)). destruct (Ts_ok m ltac:(lra) (Ca m ltac:(lra))) as [[A0 [A1 A2]] _].
 assert (U: Ts m<t2). { apply Rnot_le_lt. intro G. pose proof (Hd t2 ltac:(lra) 3%nat ltac:(lia)) as Q. apply Rabs_le_between in Q. destruct (Req_dec (Ts m) t2) as [E|N]. rewrite E in A1. lra. specialize (A2 t2 ltac:(lra)). lra. }
 assert (L: s<Ts m). { apply Rnot_le_lt. intro G. pose proof (Hd (Ts m) ltac:(lra) 3%nat ltac:(lia)) as Q. apply Rabs_le_between in Q. specialize (Hc (Ts m) ltac:(lra)). lra. } apply Rabs_def1; lra. Qed.
Theorem obs_c i m1 : (i<8)%nat -> a<m1<2 -> continuous (fun m => mv (Y m) (Ts m) i) m1.
Proof. intros Hi H1. assert (M1: 0<m1<=2) by lra. pose proof (Y_inv e He m1 M1) as J1. destruct (Ts_ok m1 M1 (Ca m1 ltac:(lra))) as [[T0 _] _]. set (T := Ts m1) in *. apply filterlim_locally. intros h. pose proof (cond_pos h) as h0.
 pose proof (mv_c e He (Y m1) T i J1 Hi) as Ct. destruct (proj1 (filterlim_locally _ _) Ct (mkposreal (h/2) ltac:(lra))) as [d1 Hd1]. pose proof (cond_pos d1) as d10. destruct (Ts_c m1 (Rmin d1 1) H1 ltac:(apply Rmin_pos; lra)) as [d2 [d20 Hd2]]. pose proof (Rmin_l d1 1). pose proof (Rmin_r d1 1). fold T in Hd2.
 destruct (flot_cf e He Y m1 M1 (Y_inv e He) (Y_cf e He m1 M1) (T+1) (h/4) ltac:(lra) ltac:(lra)) as [d3 [d30 Hd3]]. exists (mkposreal (Rmin d2 d3) (Rmin_pos _ _ d20 d30)). intros m Hm. change (Rabs (m-m1)<Rmin d2 d3) in Hm. pose proof (Rmin_l d2 d3). pose proof (Rmin_r d2 d3). destruct (Hd2 m ltac:(lra)) as [Hm' Dt]. specialize (Hd3 m ltac:(lra) ltac:(lra)). change (Rabs (mv (Y m) (Ts m) i-mv (Y m1) T i)<h).
 pose proof (Rabs_lt_between' (Ts m) T (Rmin d1 1)) as [B _]. specialize (B Dt). destruct (Ts_ok m ltac:(lra) (Ca m ltac:(lra))) as [[A0 _] _]. specialize (Hd3 (Ts m) ltac:(lra) i Hi). assert (Q: Rabs (mv (Y m1) (Ts m) i-mv (Y m1) T i)<h/2) by (apply (Hd1 (Ts m)); change (Rabs (Ts m-T)<d1); lra).
 apply Rabs_le_between in Hd3. apply Rabs_lt_between in Q. apply Rabs_def1; lra. Qed.
(* l'angle parcouru avant l'arret devient aussi grand qu'on veut *)
Lemma tourne m t : 0<m<=2 -> 0<=t -> u_ e^2*t<=mv (Y m) t 7%nat.
Proof. intros M t0. pose proof (Y_inv e He m M) as J. pose proof (u_0 e He) as U0. assert (Q: mv (Y m) 0 7%nat-u_ e^2*0<=mv (Y m) t 7%nat-u_ e^2*t). { apply (croit (fun t => mv (Y m) t 7%nat-u_ e^2*t) (fun t => mv (Y m) t 4%nat^2-u_ e^2) 0 t t0). intros s _. exact (dlin (fun t => mv (Y m) t 7%nat) (u_ e^2) s _ (mv_d e He (Y m) s 7 J ltac:(lia))).
  intros s _. cbv beta. pose proof (bornes e He _ (mv_I e He _ s J)) as [[B _] _]. assert (u_ e^2<=mv (Y m) s 4%nat^2) by (apply pow_incr; lra). lra. } rewrite (Y0 e He m M) in Q by lia. change (Y m 7%nat) with 0 in Q. lra. Qed.
Lemma tous_angles mb Q : a<mb<2 -> mv (Y mb) (Ts mb) 7%nat<=Q -> 0<=Q -> exists m, a<m<=mb /\ mv (Y m) (Ts m) 7%nat = Q.
Proof. intros Hb HQ Q0. pose proof (u_0 e He) as U0. assert (U2: 0<u_ e^2) by (apply pow_lt; lra). destruct (loin (Q/u_ e^2)) as [d [d0 [d1 Hd]]]. apply Rmult_le_pos; auto. now apply Rlt_le,Rinv_0_lt_compat. set (ma := Rmin (a+d/2) mb). assert (A: a<ma /\ ma<=a+d/2 /\ ma<=mb) by (unfold ma; split; [apply Rmin_glb_lt; lra|split; [apply Rmin_l|apply Rmin_r]]).
 assert (B: Q<=mv (Y ma) (Ts ma) 7%nat). { specialize (Hd ma ltac:(lra)). apply Rle_trans with (u_ e^2*Ts ma). apply Rmult_lt_compat_l with (r := u_ e^2) in Hd; auto. replace (u_ e^2*(Q/u_ e^2)) with Q in Hd by (field; lra). lra. apply tourne. lra. assert (0<=Q/u_ e^2) by (apply Rmult_le_pos; auto; now apply Rlt_le,Rinv_0_lt_compat). lra. }
 destruct (ivt (fun m => mv (Y m) (Ts m) 7%nat) ma mb Q ltac:(lra)) as [m [Hm Em]]. intros m Hm. apply obs_c. lia. lra. right. split; auto. exists m. split; auto. lra. Qed.
Theorem zeros d0 : 0<d0 -> exists m, a<m<a+d0 /\ m<2 /\ mv (Y m) (Ts m) 1%nat = 0.
Proof. intro dp. pose proof (sg0 e He) as S0. pose proof (sg2 e He) as S2. pose proof (u_0 e He) as U0. set (R0 := /u_ e). assert (R1: 0<R0) by (apply Rinv_0_lt_compat; lra). set (Z1 := 16/e+32+8*R0/sg). assert (E1: 0<16/e) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]). assert (E2: 0<8*R0/sg) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]).
 destruct (haut e He a Ha Pa (Z1+1)) as [t1 [t10 Zt]]. pose proof (lente e He a Ha Pa Ca t1 t10 ltac:(unfold Z1 in *; lra)) as Lw. pose proof (Pa t1 t10) as W1. pose proof (mv_I e He _ t1 Ja) as Jt. set (y := mv (Y a) t1) in *.
 assert (W2: y 3%nat^2<=1). { apply Rnot_lt_le. intro G. assert (1*32<y 3%nat^2*y 2%nat) by (apply Rmult_gt_0_lt_compat; unfold Z1 in *; lra). lra. } assert (W3: y 3%nat<=1) by nra.
 (* l'energie de la paire ne s'annule pas *)
 assert (By: e<=Bb y). { pose proof (nrjw e y Jt) as N. assert (M6: y 6%nat = a) by (unfold y; rewrite (mu e He _ t1 Ja); reflexivity). rewrite M6 in N. destruct Jt as [_ [_ [k0 _]]]. assert (A: y 3%nat^2<=2*e). { assert (B: y 3%nat^2*(16/e)<=32). { apply Rle_trans with (y 3%nat^2*y 2%nat). apply Rmult_le_compat_l. apply pow2_ge_0. unfold Z1 in *; lra. lra. } apply Rmult_le_reg_r with (16/e); auto. replace (2*e*(16/e)) with 32 by (field; lra). exact B. }
   assert (C: 4*(e+4*a*y 5%nat-Bb y/2)<=2*e). { apply Rle_trans with (y 3%nat^2); auto. destruct (Rle_dec 0 (e+4*a*y 5%nat-Bb y/2)) as [P|P]. rewrite N. apply Rmult_le_compat_r; auto. now apply cm_. pose proof (pow2_ge_0 (y 3%nat)). lra. } assert (0<=a*y 5%nat) by (apply Rmult_le_pos; lra). lra. }
 rewrite <- n_rot in By.
 (* pour m proche de a *)
 set (h := sg/400). destruct (flot_cf e He Y a Ma (Y_inv e He) (Y_cf e He a Ma) (t1+1) h ltac:(lra) ltac:(unfold h; lra)) as [d1 [d10 Hd1]]. destruct (loin t1 t10) as [d2 [d20 [d21 Hd2]]].
 set (d := Rmin d0 (Rmin d1 d2)). assert (D: 0<d /\ d<=d0 /\ d<=d1 /\ d<=d2). { unfold d. pose proof (Rmin_l d0 (Rmin d1 d2)). pose proof (Rmin_r d0 (Rmin d1 d2)). pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2). split; [repeat apply Rmin_pos; lra|lra]. }
 assert (Pr: forall m, a<m<a+d -> Rabs (Ra (mv (Y m) (Ts m))-Ra y)<=sg/4 /\ Rabs (Rb (mv (Y m) (Ts m))-Rb y)<=sg/4).
 { intros m Hm. assert (M: 0<m<=2) by lra. pose proof (Y_inv e He m M) as Jm. specialize (Hd1 m M ltac:(rewrite Rabs_right; lra) t1 ltac:(lra)). specialize (Hd2 m ltac:(lra)). destruct (Ts_ok m M (Ca m ltac:(lra))) as [[T0 [T1 T2]] _]. fold y in Hd1.
   pose proof (bornes e He _ Jt) as [Bu [_ [Bp _]]]. destruct (rot_l (mv (Y m) t1) y h ltac:(unfold h; lra) (Hd1 1%nat ltac:(lia)) (Hd1 4%nat ltac:(lia)) (Hd1 7%nat ltac:(lia)) ltac:(apply Rabs_le; lra) ltac:(apply Rabs_le; lra)) as [Q1 Q2].
   pose proof (Hd1 2%nat ltac:(lia)) as Q3. pose proof (Hd1 3%nat ltac:(lia)) as Q4. apply Rabs_le_between in Q3,Q4. assert (Zs: forall s, t1<=s<=Ts m -> Z1<=mv (Y m) s 2%nat). { intros s Hs. apply Rle_trans with (mv (Y m) t1 2%nat). unfold h in *; lra. apply (croit (fun t => mv (Y m) t 2%nat) _ t1 s (proj1 Hs) (fun t _ => dz e He _ t Jm)). intros q Hq. cbv beta. apply Rlt_le,T2. lra. }
   destruct (peu (Y m) t1 (Ts m) Z1 Jm ltac:(lra) ltac:(unfold Z1; lra) Zs) as [P1 P2]. rewrite T1,Rminus_0_r in P1,P2. fold R0 in P1,P2. assert (F: R0/(2*Z1)*mv (Y m) t1 3%nat<=sg/8). { apply Rle_trans with (R0/(2*Z1)*2). apply Rmult_le_compat_l. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat; unfold Z1; lra. unfold h in *; lra.
     apply Rmult_le_reg_r with Z1. unfold Z1; lra. replace (R0/(2*Z1)*2*Z1) with R0 by (field; unfold Z1; lra). apply Rle_trans with (sg/8*(8*R0/sg)). right. field. lra. apply Rmult_le_compat_l. lra. unfold Z1; lra. }
   split; [apply (Rle_trans _ (sg/8+42*h))|apply (Rle_trans _ (sg/8+42*h))]; try (unfold h; lra). apply (tri _ (Ra (mv (Y m) t1))); lra. apply (tri _ (Rb (mv (Y m) t1))); lra. }
 (* deux angles ou la vitesse radiale a des signes opposes *)
 assert (Ph: exists f V, 0<=f<=2 /\ 7/10*sg<=Rabs V /\ forall m, a<m<a+d -> (forall n, mv (Y m) (Ts m) 7%nat = f+2*INR n*PI -> Rabs (mv (Y m) (Ts m) 1%nat-V)<=sg/4) /\ (forall n, mv (Y m) (Ts m) 7%nat = f+PI+2*INR n*PI -> Rabs (mv (Y m) (Ts m) 1%nat--V)<=sg/4)).
 { assert (G: forall v, e/2<=v^2 -> 7/10*sg<=Rabs v). { intros v Hv. apply Rnot_lt_le. intro G. rewrite <- (pow2_abs v) in Hv. pose proof (Rabs_pos v). assert (Rabs v*Rabs v<7/10*sg*(7/10*sg)) by (apply Rmult_le_0_lt_compat; lra). nra. }
   pose proof PI_4 as P4. pose proof PI_RGT_0 as P0. destruct (Rle_dec (e/2) (Rb y^2)) as [C|C].
   - exists 0,(Rb y). split. lra. split. now apply G. intros m Hm. destruct (Pr m Hm) as [_ Q]. split; intros n En; rewrite (p_rot (mv (Y m) (Ts m))),En,sin_period,cos_period. rewrite sin_0,cos_0. now replace (Ra (mv (Y m) (Ts m))*0+Rb (mv (Y m) (Ts m))*1-Rb y) with (Rb (mv (Y m) (Ts m))-Rb y) by ring.
     rewrite Rplus_0_l,sin_PI,cos_PI. replace (Ra (mv (Y m) (Ts m))*0+Rb (mv (Y m) (Ts m))*-1--Rb y) with (-(Rb (mv (Y m) (Ts m))-Rb y)) by ring. now rewrite Rabs_Ropp.
   - exists (PI/2),(Ra y). split. lra. split. apply G. lra. intros m Hm. destruct (Pr m Hm) as [Q _]. split; intros n En; rewrite (p_rot (mv (Y m) (Ts m))),En,sin_period,cos_period. rewrite sin_PI2,cos_PI2. now replace (Ra (mv (Y m) (Ts m))*1+Rb (mv (Y m) (Ts m))*0-Ra y) with (Ra (mv (Y m) (Ts m))-Ra y) by ring.
     rewrite neg_sin,neg_cos,sin_PI2,cos_PI2. replace (Ra (mv (Y m) (Ts m))*-(1)+Rb (mv (Y m) (Ts m))*-0--Ra y) with (-(Ra (mv (Y m) (Ts m))-Ra y)) by ring. now rewrite Rabs_Ropp. }
 destruct Ph as [f [V [Hf [HV Hp]]]]. set (mb := a+d/2). assert (Hb: a<mb<2) by (unfold mb; lra). set (Tb := mv (Y mb) (Ts mb) 7%nat). pose proof PI_RGT_0 as P0. destruct (archimed (Tb/(2*PI))) as [Ar _]. set (n := Z.to_nat (up (Tb/(2*PI)))).
 assert (Tb0: 0<=Tb). { unfold Tb. destruct (Ts_ok mb ltac:(lra) (Ca mb ltac:(lra))) as [[T0 _] _]. apply Rle_trans with (u_ e^2*Ts mb). apply Rmult_le_pos. apply pow2_ge_0. lra. apply tourne; lra. }
 assert (Hn: Tb<=2*INR n*PI). { assert (Q: Tb/(2*PI)<INR n). { unfold n. rewrite INR_IZR_INZ,Z2Nat.id. lra. apply le_IZR. assert (0<=Tb/(2*PI)) by (apply Rmult_le_pos; auto; apply Rlt_le,Rinv_0_lt_compat; lra). lra. } apply Rmult_lt_compat_r with (r := 2*PI) in Q; [|lra]. replace (Tb/(2*PI)*(2*PI)) with Tb in Q by (field; lra). lra. }
 destruct (tous_angles mb (f+2*INR n*PI) Hb ltac:(fold Tb; lra) ltac:(lra)) as [m1 [Hm1 E3]]. destruct (tous_angles mb (f+PI+2*INR n*PI) Hb ltac:(fold Tb; lra) ltac:(lra)) as [m2 [Hm2 E4]].
 pose proof (proj1 (Hp m1 ltac:(unfold mb in *; lra)) n E3) as V1. pose proof (proj2 (Hp m2 ltac:(unfold mb in *; lra)) n E4) as V2. apply Rabs_le_between in V1,V2. set (g := fun m => mv (Y m) (Ts m) 1%nat).
 assert (Sg: (0<=g m1 /\ g m2<=0) \/ (g m1<=0 /\ 0<=g m2)). { unfold g. unfold Rabs in HV. destruct (Rcase_abs V). right. lra. left. lra. }
 assert (Cg: forall u v, a<u -> v<2 -> ctn g u v) by (intros u v Hu Hv m Hm; apply obs_c; [lia|lra]).
 assert (R: exists m, a<m<=mb /\ g m = 0). { destruct (Rle_dec m1 m2) as [L|L]. destruct (ivt g m1 m2 0 L (Cg m1 m2 ltac:(lra) ltac:(lra)) ltac:(lra)) as [m [Hm Em]]. exists m. split; auto. lra. destruct (ivt g m2 m1 0 ltac:(lra) (Cg m2 m1 ltac:(lra) ltac:(lra)) ltac:(lra)) as [m [Hm Em]]. exists m. split; auto. lra. }
 destruct R as [m [Hm Em]]. exists m. split. unfold mb in *; lra. split; auto. unfold mb in *; lra. Qed.
End Alpha.
End E.
