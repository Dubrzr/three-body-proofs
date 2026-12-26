(* Loin de la paire : ce que fait le troisieme astre pendant une longue absence. Aucun calcul numerique ici. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Outils Topo1 Phy. Open Scope R_scope.
Section Orb.
Variables r p z w u k th : R->R.
Hypothesis Dr : forall t, is_derive r t (2*r t*p t). Hypothesis Dp : forall t, is_derive p t (2*u t^2-2*u t-8*r t^2*k t^3). Hypothesis Dz : forall t, is_derive z t (2*r t*w t).
Hypothesis Dw : forall t, is_derive w t (-24*r t*z t*k t^3). Hypothesis Du : forall t, is_derive u t (-2*p t*u t). Hypothesis Dth : forall t, is_derive th t (2*u t).
Hypothesis Iv : forall t, r t*u t = 1 /\ 0<r t /\ 0<k t /\ k t^2*(r t^2+z t^2) = 1 /\ p t^2/2+u t^2/2-u t+w t^2/6-4*k t = -1/8.
Hypothesis Bn : forall t, 1/40<=u t<=10 /\ 1/10<=r t<=40 /\ -5<=p t<=5 /\ -9<=w t<=9 /\ 0<k t<=u t.
Lemma ct (g:R->R) dg : (forall t, is_derive g t (dg t)) -> forall a b, ctn g a b. Proof. intros D a b t _. apply (ex_derive_continuous g). eexists. apply D. Qed.
Definition H t := w t^2/6-4/z t.
Lemma kz t : 0<z t -> k t*z t<=1. Proof. intro Z. destruct (Iv t) as [_ [R0 [K0 [E _]]]]. assert ((k t*z t)^2<=1) by (pose proof (pow2_ge_0 (k t*r t)); nra). assert (0<k t*z t) by nra. nra. Qed.
Lemma kinf t : 0<z t -> k t<=/z t. Proof. intro Z. apply Rmult_le_reg_r with (z t); auto. rewrite Rinv_l by lra. now apply kz. Qed.
Lemma uH t : 0<z t -> 1/8+H t<=u t. Proof. intro Z. destruct (Iv t) as [_ [_ [_ [_ J]]]]. pose proof (kinf t Z). unfold H. unfold Rdiv at 3. pose proof (pow2_ge_0 (p t)). pose proof (pow2_ge_0 (u t)). lra. Qed.
Lemma rH t c : 0<z t -> 0<c -> c<=1/8+H t -> r t<=/c. Proof. intros Z C0 Hc. pose proof (uH t Z). destruct (Iv t) as [E [R0 _]]. apply Rmult_le_reg_r with c; auto. rewrite Rinv_l by lra. rewrite <- E. apply Rmult_le_compat_l; lra. Qed.
Lemma r12 t : 95<=z t -> r t<=12.07. Proof. intro Z. assert (Q: /z t<=/95) by (apply Rinv_le_contravar; lra). apply Rle_trans with (/(1/8-4/95)); [|lra]. apply rH; try lra. unfold H. pose proof (pow2_ge_0 (w t)). unfold Rdiv at 4. lra. Qed.
Lemma dH t : 0<z t -> is_derive H t (8*r t*w t*(/z t^2-z t*k t^3)).
Proof. intro Z. pose proof (Dz t) as D1. pose proof (Dw t) as D2. unfold H. dv. lra. field. lra. Qed.
Lemma yk t : 0<z t -> 0<=/z t^2-z t*k t^3<=3/2*r t^2/z t^4.
Proof. intro Z. destruct (Iv t) as [_ [R0 [K0 [E _]]]]. pose proof (kz t Z) as Y1. set (y := k t*z t) in *. assert (Y0: 0<y) by (unfold y; nra). assert (Z2: 0<z t^2) by nra. assert (Z4: 0<z t^4) by (replace (z t^4) with (z t^2*z t^2) by ring; nra).
 replace (/z t^2-z t*k t^3) with ((1-y^3)/z t^2) by (unfold y; field; lra). assert (Y2: y^2+(k t*r t)^2 = 1) by (unfold y; rewrite <- E; ring). assert (Kr: (k t*r t)^2<=r t^2/z t^2). { apply Rmult_le_reg_r with (z t^2); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. replace ((k t*r t)^2*z t^2) with (y^2*r t^2) by (unfold y; ring). pose proof (pow2_ge_0 (r t)). assert (y^2<=1) by nra. nra. }
 assert (Q1: 0<=1-y^3) by nra. assert (Q2: 1-y^3<=3/2*(1-y^2)). { assert (0<=(1-y)^2*(1+2*y)) by (apply Rmult_le_pos; [apply pow2_ge_0|lra]). nra. }
 split. apply Rmult_le_pos; auto. apply Rlt_le,Rinv_0_lt_compat; auto. replace (3/2*r t^2/z t^4) with ((3/2*(r t^2/z t^2))/z t^2) by (field; lra). apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat; auto. lra. Qed.
Definition GK K t := H t+K/z t^3.
Lemma dGK K t : 0<z t -> is_derive (GK K) t (8*r t*w t*((/z t^2-z t*k t^3)-3/4*K/z t^4)).
Proof. intro Z. pose proof (Dz t) as D1. pose proof (dH t Z) as D2. unfold GK. dv. assert (0<z t^3) by (apply pow_lt; auto). lra. field. lra. Qed.
Lemma sgK K t : 95<=z t -> r t^2<=K/2 -> (/z t^2-z t*k t^3)-3/4*K/z t^4<=0.
Proof. intros Z R2. pose proof (yk t ltac:(lra)) as [_ Y]. assert (Z4: 0</z t^4) by (apply Rinv_0_lt_compat,pow_lt; lra). unfold Rdiv in *. assert (r t^2*/z t^4<=K*/2*/z t^4) by (apply Rmult_le_compat_r; lra). lra. Qed.
Lemma h_out a b : a<=b -> (forall t, a<=t<=b -> 95<=z t /\ 0<=w t) -> H a<=H b.
Proof. intros ab Hy. apply (croit H (fun t => 8*r t*w t*(/z t^2-z t*k t^3))); auto. intros t Ht. apply dH. pose proof (Hy t Ht). lra. intros t Ht. destruct (Hy t ltac:(lra)) as [Z W]. pose proof (yk t ltac:(lra)) as [Y _]. destruct (Iv t) as [_ [R0 _]]. apply Rmult_le_pos; auto. apply Rmult_le_pos; auto. lra. Qed.
Lemma h_in a b : a<=b -> (forall t, a<=t<=b -> 95<=z t /\ w t<=0) -> H b<=H a.
Proof. intros ab Hy. assert (Q: -H a<=-H b); [|lra]. apply (croit (fun t => -H t) (fun t => -(8*r t*w t*(/z t^2-z t*k t^3)))); auto. intros t Ht. apply (is_derive_opp H). apply dH. pose proof (Hy t Ht). lra. intros t Ht. destruct (Hy t ltac:(lra)) as [Z W]. pose proof (yk t ltac:(lra)) as [Y _]. destruct (Iv t) as [_ [R0 _]]. replace (-(8*r t*w t*(/z t^2-z t*k t^3))) with (8*r t*-w t*(/z t^2-z t*k t^3)) by ring. apply Rmult_le_pos; auto. apply Rmult_le_pos; lra. Qed.
Lemma g_out K a b : a<=b -> (forall t, a<=t<=b -> 95<=z t /\ 0<=w t /\ r t^2<=K/2) -> GK K b<=GK K a.
Proof. intros ab Hy. assert (Q: -GK K a<=-GK K b); [|lra]. apply (croit (fun t => -GK K t) (fun t => -(8*r t*w t*((/z t^2-z t*k t^3)-3/4*K/z t^4)))); auto. intros t Ht. apply (is_derive_opp (GK K)). apply dGK. pose proof (Hy t Ht). lra. intros t Ht. destruct (Hy t ltac:(lra)) as [Z [W R2]]. pose proof (sgK K t Z R2). destruct (Iv t) as [_ [R0 _]].
 replace (-(8*r t*w t*((/z t^2-z t*k t^3)-3/4*K/z t^4))) with (8*r t*w t*-((/z t^2-z t*k t^3)-3/4*K/z t^4)) by ring. apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; lra. Qed.
Lemma g_in K a b : a<=b -> (forall t, a<=t<=b -> 95<=z t /\ w t<=0 /\ r t^2<=K/2) -> GK K a<=GK K b.
Proof. intros ab Hy. apply (croit (GK K) (fun t => 8*r t*w t*((/z t^2-z t*k t^3)-3/4*K/z t^4))); auto. intros t Ht. apply dGK. pose proof (Hy t Ht). lra. intros t Ht. destruct (Hy t ltac:(lra)) as [Z [W R2]]. pose proof (sgK K t Z R2). destruct (Iv t) as [_ [R0 _]].
 replace (8*r t*w t*((/z t^2-z t*k t^3)-3/4*K/z t^4)) with (8*r t*-w t*-((/z t^2-z t*k t^3)-3/4*K/z t^4)) by ring. apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; lra. Qed.
(* la vitesse baisse tant que l'astre est du meme cote *)
Lemma w_dec a b : a<=b -> (forall t, a<=t<=b -> 0<=z t) -> w b<=w a.
Proof. intros ab Hy. assert (Q: -w a<=-w b); [|lra]. apply (croit (fun t => -w t) (fun t => -(-24*r t*z t*k t^3))); auto. intros t Ht. apply (is_derive_opp w). apply Dw. intros t Ht. specialize (Hy t ltac:(lra)). destruct (Iv t) as [_ [R0 [K0 _]]]. replace (-(-24*r t*z t*k t^3)) with (24*r t*z t*k t^3) by ring. apply Rmult_le_pos. apply Rmult_le_pos; auto. lra. apply Rlt_le,pow_lt; auto. Qed.
Lemma z_cr a b : a<=b -> (forall t, a<=t<=b -> 0<=w t) -> z a<=z b.
Proof. intros ab Hy. apply (croit z (fun t => 2*r t*w t)); auto. intros t Ht. specialize (Hy t ltac:(lra)). destruct (Iv t) as [_ [R0 _]]. apply Rmult_le_pos; lra. Qed.
Lemma z_dec a b : a<=b -> (forall t, a<=t<=b -> w t<=0) -> z b<=z a.
Proof. intros ab Hy. assert (Q: -z a<=-z b); [|lra]. apply (croit (fun t => -z t) (fun t => -(2*r t*w t))); auto. intros t Ht. apply (is_derive_opp z). apply Dz. intros t Ht. specialize (Hy t ltac:(lra)). destruct (Iv t) as [_ [R0 _]]. replace (-(2*r t*w t)) with (2*r t*-w t) by ring. apply Rmult_le_pos; lra. Qed.
(* absence : tant que l'astre n'est pas revenu a la hauteur 142 *)
Variable a0 : R.
Definition G t := Rmax (z t-142) (w t).
Lemma cG a b : ctn G a b.
Proof. intros t _. unfold G. apply (continuous_ext (fun t => (z t-142+w t+Rabs (z t-142-w t))/2)). intro s. unfold Rmax. destruct (Rle_dec (z s-142) (w s)). rewrite Rabs_left1; lra. rewrite Rabs_right; lra.
 assert (Cz: continuous z t) by (apply (ex_derive_continuous z); eexists; apply Dz). assert (Cw: continuous w t) by (apply (ex_derive_continuous w); eexists; apply Dw).
 assert (Cz': continuous (fun t => z t-142) t) by (apply (continuous_minus z (fun _ => 142)); auto; apply continuous_const). unfold Rdiv. apply (continuous_mult (fun t => z t-142+w t+Rabs (z t-142-w t)) (fun _ => /2)); [|apply continuous_const].
 apply (continuous_plus (fun t => z t-142+w t) (fun t => Rabs (z t-142-w t))). apply (continuous_plus (fun t => z t-142) w); auto. apply (continuous_comp (fun t => z t-142-w t) Rabs). apply (continuous_minus (fun t => z t-142) w); auto. apply continuous_Rabs. Qed.
Definition Ab b := a0<=b /\ forall s, a0<=s<=b -> 0<=G s.
Lemma Gc s : 0<=G s -> z s<142 -> 0<=w s. Proof. unfold G,Rmax. destruct (Rle_dec (z s-142) (w s)); lra. Qed.
Lemma Gc2 s : 0<=G s -> w s<0 -> 142<=z s. Proof. unfold G,Rmax. destruct (Rle_dec (z s-142) (w s)); lra. Qed.
Hypothesis Z0 : 95.8<=z a0.
Lemma loin b : Ab b -> forall s, a0<=s<=b -> 95<=z s.
Proof. intros [ab A] s Hs. apply Rnot_lt_le. intro N. destruct (premier (fun t => 1*z t+-95) a0 s) as [c [Hc [E P]]]; try lra. apply (ctn_af z). exact (ct z _ Dz _ _). assert (Zc: z c = 95) by lra. pose proof (Gc c (A c ltac:(lra)) ltac:(lra)) as Wc.
 assert (Zp: forall t, a0<=t<=c -> 95<=z t). { intros t Ht. destruct (Req_dec t c) as [->|n]. lra. specialize (P t ltac:(lra)). lra. }
 assert (Wp: forall t, a0<=t<=c -> 0<=w t). { intros t Ht. apply Rle_trans with (w c); auto. apply w_dec. lra. intros q Hq. pose proof (Zp q ltac:(lra)). lra. }
 pose proof (z_cr a0 c ltac:(lra) Wp). lra. Qed.
Lemma w_mon b : Ab b -> forall s t, a0<=s<=t -> t<=b -> w t<=w s.
Proof. intros A s t Hs Ht. apply w_dec. lra. intros q Hq. pose proof (loin b A q ltac:(lra)). lra. Qed.
Lemma Ab_inc b b' : Ab b -> a0<=b'<=b -> Ab b'. Proof. intros [_ A] Hb. split. lra. intros s Hs. apply A. lra. Qed.
(* une absence qui reste sous la hauteur m dure un temps borne *)
Definition cst_c m := 24*(1/10)*95*(/(40+m))^3.
Lemma cst_c0 m : 0<=m -> 0<cst_c m. Proof. intro M. unfold cst_c. apply Rmult_lt_0_compat. lra. apply pow_lt,Rinv_0_lt_compat. lra. Qed.
Lemma chute m t : 95<=z t<=m -> cst_c m<=24*r t*z t*k t^3.
Proof. intros Zt. destruct (Iv t) as [_ [R0 [K0 [E _]]]]. destruct (Bn t) as [_ [Rb _]]. assert (Km: /(40+m)<=k t). { apply Rmult_le_reg_r with (40+m). lra. rewrite Rinv_l by lra. assert (Q: r t^2+z t^2<=(40+m)^2) by nra. assert (0<k t*(40+m)) by (apply Rmult_lt_0_compat; lra). assert (1<=(k t*(40+m))^2). { rewrite <- E. replace ((k t*(40+m))^2) with (k t^2*(40+m)^2) by ring. apply Rmult_le_compat_l; auto. apply pow2_ge_0. } nra. }
 assert (Ki: 0</(40+m)) by (apply Rinv_0_lt_compat; lra). unfold cst_c. apply Rmult_le_compat; [lra|apply Rlt_le,pow_lt; exact Ki| |apply pow_incr; lra]. apply Rmult_le_compat; lra. Qed.
Lemma duree_b m b : Ab b -> (forall s, a0<=s<=b -> z s<=m) -> b-a0<=18/cst_c m.
Proof. intros A Zm. pose proof (loin b A) as Lo. destruct A as [ab _]. assert (m0: 0<=m) by (pose proof (Lo a0 ltac:(lra)); pose proof (Zm a0 ltac:(lra)); lra). pose proof (cst_c0 m m0) as C0.
 assert (Q: -w a0-cst_c m*a0<=-w b-cst_c m*b). { apply (croit (fun t => -w t-cst_c m*t) (fun t => 24*r t*z t*k t^3-cst_c m)); auto. intros t Ht. pose proof (Dw t) as D1. generalize (cst_c m); intro C. dv. ring. intros t Ht. pose proof (chute m t (conj (Lo t ltac:(lra)) (Zm t ltac:(lra)))). lra. }
 pose proof (Bn a0) as [_ [_ [_ [W1 _]]]]. pose proof (Bn b) as [_ [_ [_ [W2 _]]]]. apply Rmult_le_reg_r with (cst_c m); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. Qed.
Lemma w_str a b : a<b -> (forall t, a<=t<=b -> 95<=z t) -> w b<w a.
Proof. intros ab Hy. destruct (MVT_cor2 w (fun t => -24*r t*z t*k t^3) a b ab) as [c [E Hc]]. intros c Hc. apply is_derive_Reals. apply Dw. specialize (Hy c ltac:(lra)). destruct (Iv c) as [_ [R0 [K0 _]]]. assert (0<24*r c*z c*k c^3) by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra|apply pow_lt; auto]). assert (0<24*r c*z c*k c^3*(b-a)) by (apply Rmult_lt_0_compat; lra). lra. Qed.
Hypothesis W0 : 0<w a0.
Definition Rev b := Ab b /\ G b = 0.
Lemma r8 t e : 95<=z t -> e<=5/10000 -> -e<=H t -> r t^2<=65.
Proof. intros Z E0 Hh. assert (Q: r t<=/(1/8-5/10000)) by (apply rH; lra). destruct (Iv t) as [_ [R0 _]]. assert (r t<=8.0322) by lra. nra. Qed.
Lemma r146 t : 95<=z t -> r t^2<=146. Proof. intro Z. pose proof (r12 t Z). destruct (Iv t) as [_ [R0 _]]. nra. Qed.
Lemma hz c : w c = 0 -> H c = -(4/z c). Proof. intro E. unfold H. rewrite E. unfold Rdiv. ring. Qed.
Lemma retour b : Rev b -> -46/100000<=H a0 -> exists c, a0<c<b /\ w c = 0 /\ z b = 142 /\ w b<0 /\ (forall t, a0<=t<=c -> 0<=w t) /\ (forall t, c<=t<=b -> w t<=0) /\ (forall t, a0<=t<=b -> z t<=z c) /\ 8600<=z c.
Proof. intros [A Gb] H0. pose proof (loin b A) as Lo. pose proof (w_mon b A) as Wm. assert (ab: a0<=b) by apply A. assert (Wb: w b<=0) by (pose proof (Rmax_r (z b-142) (w b)); unfold G in Gb; lra). assert (Zb: z b<=142) by (pose proof (Rmax_l (z b-142) (w b)); unfold G in Gb; lra).
 destruct (premier w a0 b ab (ct w _ Dw _ _) W0 Wb) as [c [Hc [Ec Pc]]]. assert (Wp: forall t, a0<=t<=c -> 0<=w t). { intros t Ht. destruct (Req_dec t c) as [->|n]. lra. specialize (Pc t ltac:(lra)). lra. }
 pose proof (h_out a0 c ltac:(lra) ltac:(intros t Ht; split; [apply Lo; lra|now apply Wp])) as Hh. rewrite (hz c Ec) in Hh. pose proof (Lo c ltac:(lra)) as Zc. assert (Z8: 8600<=z c). { assert (Q: 4/z c<=46/100000) by lra. apply Rmult_le_compat_r with (r := z c) in Q; [|lra]. unfold Rdiv in Q at 1. rewrite Rmult_assoc,Rinv_l in Q by lra. lra. }
 assert (cb: c<b) by (destruct (Req_dec c b) as [e|n]; [rewrite <- e in Zb; lra|lra]). pose proof (w_str c b cb ltac:(intros t Ht; apply Lo; lra)) as Ws. exists c. assert (Wn: forall t, c<=t<=b -> w t<=0) by (intros t Ht; rewrite <- Ec; apply Wm; lra).
 split. lra. split; auto. split. apply Rle_antisym; auto. apply Gc2; [apply A|]; lra. split. lra. split; auto. split; auto. split; auto. intros t Ht. destruct (Rle_dec t c). apply z_cr; auto. intros q Hq. apply Wp. lra. apply z_dec. lra. intros q Hq. apply Wn. lra. Qed.
Lemma jamais : 0<=H a0 -> forall t, a0<=t -> 0<w t /\ z a0<=z t /\ H a0<=H t.
Proof. intros H0 t Ht. assert (Wp: forall s, a0<=s -> 0<w s). { intros s Hs. apply Rnot_le_lt. intro N. destruct (premier w a0 s Hs (ct w _ Dw _ _) W0 N) as [c [Hc [Ec Pc]]]. assert (Wp: forall t, a0<=t<=c -> 0<=w t). { intros q Hq. destruct (Req_dec q c) as [->|n]. lra. specialize (Pc q ltac:(lra)). lra. }
   assert (Zp: forall t, a0<=t<=c -> z a0<=z t) by (intros q Hq; apply z_cr; [lra|intros q' Hq'; apply Wp; lra]). pose proof (h_out a0 c ltac:(lra) ltac:(intros q Hq; split; [pose proof (Zp q Hq); lra|now apply Wp])) as Hh. rewrite (hz c Ec) in Hh. pose proof (Zp c ltac:(lra)). assert (0<4/z c) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]). lra. }
 split. now apply Wp. assert (Zp: forall s, a0<=s<=t -> z a0<=z s) by (intros q Hq; apply z_cr; [lra|intros q' Hq'; apply Rlt_le,Wp; lra]). split. apply Zp; lra. apply h_out; auto. intros q Hq. split. pose proof (Zp q Hq); lra. apply Rlt_le,Wp. lra. Qed.
Lemma jamais_G : 0<=H a0 -> forall t, a0<=t -> 0<G t. Proof. intros H0 t Ht. destruct (jamais H0 t Ht) as [W _]. unfold G. pose proof (Rmax_r (z t-142) (w t)). lra. Qed.
(* si l'energie de fuite est negative, l'astre revient en un temps borne *)
Lemma revient e b : 0<e -> -46/100000<=H a0 -> GK 130 a0<=-e -> Ab b -> b-a0<=18/cst_c (4/e).
Proof. intros e0 H0 Ge A. pose proof (loin b A) as Lo. pose proof (w_mon b A) as Wm. apply duree_b; auto.
 assert (P1: forall s, a0<=s<=b -> 0<=w s -> z s<=4/e). { intros s Hs Ws. assert (Wp: forall t, a0<=t<=s -> 0<=w t) by (intros t Ht; apply Rle_trans with (w s); auto; apply Wm; lra).
   assert (Hp: forall t, a0<=t<=s -> -46/100000<=H t). { intros t Ht. apply Rle_trans with (H a0); auto. apply h_out. lra. intros q Hq. split. apply Lo; lra. apply Wp; lra. }
   pose proof (g_out 130 a0 s ltac:(lra) ltac:(intros t Ht; split; [apply Lo; lra|split; [now apply Wp|]]; replace (130/2) with 65 by field; apply (r8 t (46/100000)); [apply Lo; lra|lra|pose proof (Hp t Ht); lra])) as Q.
   pose proof (Lo s Hs) as Zs. assert (Q2: 0<130/z s^3) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat,pow_lt; lra]). unfold GK in Q at 1. assert (Q3: e<=4/z s). { unfold H in Q. pose proof (pow2_ge_0 (w s)). lra. }
   apply Rmult_le_compat_r with (r := z s) in Q3; [|lra]. unfold Rdiv in Q3. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in Q3 by lra. apply Rmult_le_reg_r with e; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 intros s Hs. destruct (Rle_dec 0 (w s)) as [W|W]. now apply P1. destruct (premier w a0 s ltac:(lra) (ct w _ Dw _ _) W0 ltac:(lra)) as [c [Hc [Ec Pc]]]. apply Rle_trans with (z c). apply z_dec. lra. intros t Ht. rewrite <- Ec. apply Wm; lra. apply P1; lra. Qed.
(* une longue absence va loin, et le retour se fait presque a l'energie de fuite nulle *)
Lemma loin_ret m b : 1100000<=m -> -46/100000<=H a0 -> Rev b -> 18/cst_c m<b-a0 -> (exists c, a0<=c<=b /\ m<=z c) /\ -492/10000000<=H b<0 /\ z b = 142 /\ w b<0.
Proof. intros Hm H0 Rb L. destruct (retour b Rb H0) as [c [Hc [Ec [Zb [Wb [Wp [Wn [Zc Z8]]]]]]]]. destruct Rb as [A Gb]. pose proof (loin b A) as Lo. assert (Mz: m<z c). { apply Rnot_le_lt. intro N. assert (b-a0<=18/cst_c m); [|lra]. apply duree_b; auto. intros s Hs. apply Rle_trans with (z c); auto. }
 split. exists c. lra. assert (Z142: forall s, c<=s<=b -> 142<=z s). { intros s Hs. rewrite <- Zb. apply z_dec. lra. intros t Ht. apply Wn. lra. }
 assert (Ih: 4/z c<=4/1100000). { unfold Rdiv. apply Rmult_le_compat_l. lra. apply Rinv_le_contravar; lra. } assert (Pz: forall K s, 0<K -> c<=s<=b -> 0<K/z s^3<=K/142^3). { intros K s K0 Hs. pose proof (Z142 s Hs). assert (142^3<=z s^3) by (apply pow_incr; lra). split. apply Rmult_lt_0_compat; auto. apply Rinv_0_lt_compat. nra. unfold Rdiv. apply Rmult_le_compat_l. lra. apply Rinv_le_contravar; auto. lra. }
 assert (H1: forall s, c<=s<=b -> -11/100000<=H s). { intros s Hs. pose proof (g_in 292 c s ltac:(lra) ltac:(intros t Ht; split; [apply Lo; lra|split; [apply Wn; lra|]]; replace (292/2) with 146 by field; apply r146,Lo; lra)) as Q. unfold GK in Q. rewrite (hz c Ec) in Q. pose proof (Pz 292 s ltac:(lra) Hs). pose proof (Pz 292 c ltac:(lra) ltac:(lra)). lra. }
 split. split.
 - pose proof (g_in 130 c b ltac:(lra) ltac:(intros t Ht; split; [apply Lo; lra|split; [apply Wn; lra|]]; replace (130/2) with 65 by field; apply (r8 t (11/100000)); [apply Lo; lra|lra|pose proof (H1 t Ht); lra])) as Q. unfold GK in Q. rewrite (hz c Ec) in Q. pose proof (Pz 130 b ltac:(lra) ltac:(lra)). pose proof (Pz 130 c ltac:(lra) ltac:(lra)). lra.
 - pose proof (h_in c b ltac:(lra) ltac:(intros t Ht; split; [apply Lo; lra|apply Wn; lra])) as Q. rewrite (hz c Ec) in Q. assert (0<4/z c) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]). lra.
 - auto. Qed.
(* la phase de la paire derive tres peu *)
Definition ph t := th t-th a0. Definition Aa t := (u t-1)*cos (ph t)+p t*sin (ph t). Definition Bb t := (u t-1)*sin (ph t)-p t*cos (ph t).
Lemma dAa t : is_derive Aa t (-(8*r t^2*k t^3)*sin (ph t)).
Proof. pose proof (Dp t) as D1. pose proof (Du t) as D2. pose proof (Dth t) as D3. unfold Aa,ph. dv. unfold Rminus. ring. Qed.
Lemma dBb t : is_derive Bb t (8*r t^2*k t^3*cos (ph t)).
Proof. pose proof (Dp t) as D1. pose proof (Du t) as D2. pose proof (Dth t) as D3. unfold Bb,ph. dv. unfold Rminus. ring. Qed.
Lemma derive_b (g:R->R) (c:R->R) b : Ab b -> (forall t, is_derive g t (8*r t^2*k t^3*c t)) -> (forall t, -1<=c t<=1) -> Rabs (g b-g a0)<=424/10000*(w a0-w b).
Proof. intros A Dg C1. pose proof (loin b A) as Lo. assert (ab: a0<=b) by apply A.
 assert (Sg: forall t s, a0<=t<=b -> -1<=s<=1 -> 0<=8*r t^2*k t^3*s+424/10000*(24*r t*z t*k t^3)). { intros t s Ht Hs. pose proof (Lo t Ht) as Z. pose proof (r12 t Z) as Rt. destruct (Iv t) as [_ [R0 [K0 _]]]. replace (8*r t^2*k t^3*s+424/10000*(24*r t*z t*k t^3)) with (8*r t*k t^3*(r t*s+3*(424/10000)*z t)) by ring. apply Rmult_le_pos. apply Rmult_le_pos. lra. apply Rlt_le,pow_lt; auto. assert (-r t<=r t*s) by nra. lra. }
 assert (Q1: g a0-424/10000*w a0<=g b-424/10000*w b). { apply (croit (fun t => g t-424/10000*w t) (fun t => 8*r t^2*k t^3*c t+424/10000*(24*r t*z t*k t^3))); auto. intros t Ht. pose proof (Dg t) as D1. pose proof (Dw t) as D2. dv. field. intros t Ht. apply Sg; auto. lra. }
 assert (Q2: -g a0-424/10000*w a0<=-g b-424/10000*w b). { apply (croit (fun t => -g t-424/10000*w t) (fun t => 8*r t^2*k t^3*-c t+424/10000*(24*r t*z t*k t^3))); auto. intros t Ht. pose proof (Dg t) as D1. pose proof (Dw t) as D2. dv. field. intros t Ht. apply Sg. lra. pose proof (C1 t). lra. }
 apply Rabs_le. lra. Qed.
Lemma phase b : Ab b -> exists A B, Rabs (A-(u a0-1))<=424/10000*(w a0-w b) /\ Rabs (B+p a0)<=424/10000*(w a0-w b) /\ u b-1 = A*cos (ph b)+B*sin (ph b) /\ p b = A*sin (ph b)-B*cos (ph b).
Proof. intro A. exists (Aa b),(Bb b). assert (P0: ph a0 = 0) by (unfold ph; ring). assert (E1: Aa a0 = u a0-1) by (unfold Aa; rewrite P0,cos_0,sin_0; ring). assert (E2: Bb a0 = -p a0) by (unfold Bb; rewrite P0,cos_0,sin_0; ring).
 split. rewrite <- E1. apply (derive_b Aa (fun t => -sin (ph t)) b A). intro t. evar_last. apply dAa. ring. intro t. pose proof (SIN_bound (ph t)). lra. split. replace (Bb b+p a0) with (Bb b-Bb a0) by (rewrite E2; ring). apply (derive_b Bb (fun t => cos (ph t)) b A). intro t. apply dBb. intro t. apply COS_bound.
 pose proof (sin2_cos2 (ph b)) as SC. unfold Rsqr in SC. unfold Aa,Bb. split. replace (((u b-1)*cos (ph b)+p b*sin (ph b))*cos (ph b)+((u b-1)*sin (ph b)-p b*cos (ph b))*sin (ph b)) with ((u b-1)*(sin (ph b)*sin (ph b)+cos (ph b)*cos (ph b))) by ring. rewrite SC. ring.
 replace (((u b-1)*cos (ph b)+p b*sin (ph b))*sin (ph b)-((u b-1)*sin (ph b)-p b*cos (ph b))*cos (ph b)) with (p b*(sin (ph b)*sin (ph b)+cos (ph b)*cos (ph b))) by ring. rewrite SC. ring. Qed.
Lemma angle a b : a<=b -> (b-a)/20<=th b-th a<=20*(b-a).
Proof. intro ab. split.
 - assert (Q: th a-a/20<=th b-b/20); [|lra]. apply (croit (fun t => th t-t/20) (fun t => 2*u t-1/20)); auto. intros t Ht. pose proof (Dth t) as D1. dv. field. intros t Ht. destruct (Bn t) as [B1 _]. lra.
 - assert (Q: 20*a-th a<=20*b-th b); [|lra]. apply (croit (fun t => 20*t-th t) (fun t => 20-2*u t)); auto. intros t Ht. pose proof (Dth t) as D1. dv. ring. intros t Ht. destruct (Bn t) as [B1 _]. lra. Qed.
End Orb.
