(* La masse seuil : au-dessus, le visiteur finit par s'arreter ; a cette masse exactement, il part a l'infini en ralentissant jusqu'a l'arret. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Speciale Limite23 Famille Contin Depuis Faible. Open Scope R_scope.
Lemma ouv3 (f:U3->R) a b c : continuous f (a,(b,c)) -> 0<f (a,(b,c)) -> exists d, 0<d /\ forall a' b' c', Rabs (a'-a)<d -> Rabs (b'-b)<d -> Rabs (c'-c)<d -> 0<f (a',(b',c')).
Proof. intros C P. destruct (proj1 (filterlim_locally f (f (a,(b,c)))) C (mkposreal _ P)) as [d Hd]. exists d. split. apply cond_pos. intros a' b' c' Ha Hb Hc. specialize (Hd (a',(b',c'))). assert (B: ball (a,(b,c)) d (a',(b',c'))) by (split; [exact Ha|split; [exact Hb|exact Hc]]). specialize (Hd B). change (Rabs (f (a',(b',c'))-f (a,(b,c)))<f (a,(b,c))) in Hd. apply Rabs_lt_between in Hd. lra. Qed.
Lemma desc (g:R->R) T l h : is_derive g T l -> l<0 -> g T = 0 -> 0<h -> exists t, T<t<T+h /\ g t<0.
Proof. intros D L G h0. apply is_derive_Reals in D. destruct (D (-l/2) ltac:(lra)) as [d Hd]. set (k := Rmin (d/2) (h/2)). pose proof (cond_pos d) as d0. assert (K: 0<k /\ k<=d/2 /\ k<=h/2) by (unfold k; split; [apply Rmin_pos; lra|split; [apply Rmin_l|apply Rmin_r]]).
 exists (T+k). split. lra. specialize (Hd k ltac:(lra)). rewrite Rabs_right in Hd at 1 by lra. specialize (Hd ltac:(lra)). rewrite G in Hd. apply Rabs_lt_between in Hd. assert (Q: (g (T+k)-0)/k<l/2) by lra. apply Rmult_lt_compat_r with (r := k) in Q; [|lra]. unfold Rdiv in Q at 1. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in Q by lra. assert (l/2*k<0) by nra. lra. Qed.
Section E.
Variable e : R. Hypothesis He : 0<e<1/2.
Notation Inv := (Inv e). Notation sg := (sg e). Notation Y := (Y e).
Notation W := (fun m t => mv (Y m) t 3%nat). Notation Z := (fun m t => mv (Y m) t 2%nat).
Definition capt m := exists t, 0<=t /\ mv (Y m) t 3%nat<=0.
Lemma dz x t : Inv x -> is_derive (fun t => mv x t 2%nat) t (mv x t 3%nat). Proof. intro J. exact (mv_d e He x t 2 J ltac:(lia)). Qed.
Lemma dw x t : Inv x -> is_derive (fun t => mv x t 3%nat) t (-4*(2+mv x t 6%nat)*mv x t 2%nat*mv x t 5%nat^3). Proof. intro J. exact (mv_d e He x t 3 J ltac:(lia)). Qed.
Lemma cz x a b i : Inv x -> (i<8)%nat -> ctn (fun t => mv x t i) a b. Proof. intros J Hi t _. now apply (mv_c e He). Qed.
Lemma Wm x t : Inv x -> 0<=mv x t 2%nat -> -4*(2+mv x t 6%nat)*mv x t 2%nat*mv x t 5%nat^3<=0.
Proof. intros J H. destruct (mv_I e He x t J) as [_ [_ [k0 [_ [M _]]]]]. assert (0<=mv x t 5%nat^3) by (apply pow_le; lra). assert (0<=(2+mv x t 6%nat)*(mv x t 2%nat*mv x t 5%nat^3)) by (apply Rmult_le_pos; [lra|now apply Rmult_le_pos]). lra. Qed.
Lemma Wp x t : Inv x -> mv x t 2%nat<=0 -> 0<= -4*(2+mv x t 6%nat)*mv x t 2%nat*mv x t 5%nat^3.
Proof. intros J H. destruct (mv_I e He x t J) as [_ [_ [k0 [_ [M _]]]]]. assert (0<=mv x t 5%nat^3) by (apply pow_le; lra). assert (0<=(2+mv x t 6%nat)*(-mv x t 2%nat*mv x t 5%nat^3)) by (apply Rmult_le_pos; [lra|apply Rmult_le_pos; lra]). lra. Qed.
Lemma Wn x t : Inv x -> 0<mv x t 2%nat -> -4*(2+mv x t 6%nat)*mv x t 2%nat*mv x t 5%nat^3<0.
Proof. intros J H. destruct (mv_I e He x t J) as [_ [_ [k0 [_ [M _]]]]]. assert (0<mv x t 5%nat^3) by (apply pow_lt; lra). assert (0<(2+mv x t 6%nat)*(mv x t 2%nat*mv x t 5%nat^3)) by (apply Rmult_lt_0_compat; [lra|now apply Rmult_lt_0_compat]). lra. Qed.
Lemma W0 m : 0<m<=2 -> 0<mv (Y m) 0 3%nat. Proof. intro M. rewrite (Y0 e He m M) by lia. pose proof (Y_ap e He m M) as [H _]. pose proof (sg0 e He). lra. Qed.
Lemma Z0 m : 0<m<=2 -> mv (Y m) 0 2%nat = -8. Proof. intro M. now rewrite (Y0 e He m M) by lia. Qed.
Theorem arret m : 0<m<=2 -> capt m -> exists T, 0<T /\ mv (Y m) T 3%nat = 0 /\ (forall t, 0<=t<T -> 0<mv (Y m) t 3%nat) /\ 0<mv (Y m) T 2%nat.
Proof. intros M [t [t0 Wt]]. pose proof (Y_inv e He m M) as J. destruct (premier (fun t => mv (Y m) t 3%nat) 0 t t0 (cz _ _ _ 3 J ltac:(lia)) (W0 m M) Wt) as [T [HT [ET PT]]]. exists T. split. lra. split; auto. split; auto. apply Rnot_le_lt. intro G.
 assert (P: forall s, 0<=s<=T -> 0<=mv (Y m) s 3%nat) by (intros s Hs; destruct (Req_dec s T) as [->|]; [lra|apply Rlt_le,PT; lra]).
 assert (A: mv (Y m) 0 3%nat<=mv (Y m) T 3%nat). { apply (croit (fun t => mv (Y m) t 3%nat) _ 0 T ltac:(lra) (fun t _ => dw _ t J)). intros s Hs. cbv beta. apply Wp; auto. apply Rle_trans with (mv (Y m) T 2%nat); auto. apply (croit (fun t => mv (Y m) t 2%nat) _ s T ltac:(lra) (fun t _ => dz _ t J)). intros a Ha. cbv beta. apply P. lra. }
 pose proof (W0 m M). lra. Qed.
Theorem ouvert m1 : 0<m1<=2 -> capt m1 -> exists d, 0<d /\ forall m, 0<m<=2 -> Rabs (m-m1)<d -> capt m.
Proof. intros M1 C. destruct (arret m1 M1 C) as [T [T0 [ET [_ ZT]]]]. pose proof (Y_inv e He m1 M1) as J. destruct (desc (fun t => mv (Y m1) t 3%nat) T _ 1 (dw _ T J) (Wn _ T J ZT) ET ltac:(lra)) as [t2 [Ht2 G]].
 destruct (flot_cf e He Y m1 M1 (Y_inv e He) (Y_cf e He m1 M1) t2 (-mv (Y m1) t2 3%nat) ltac:(lra) ltac:(lra)) as [d [d0 Hd]]. exists d. split; auto. intros m Hm Hmm. exists t2. split. lra. specialize (Hd m Hm Hmm t2 ltac:(lra) 3%nat ltac:(lia)). apply Rabs_le_between in Hd. lra. Qed.
Theorem seuil : capt 2 -> exists a, e/20<=a<2 /\ (forall t, 0<=t -> 0<mv (Y a) t 3%nat) /\ forall m, a<m<=2 -> capt m.
Proof. intro C2. set (E := fun x => e/20<=-x<=2 /\ forall m, -x<=m<=2 -> capt m). destruct (completeness E) as [s [U L]].
 { exists (-(e/20)). intros x [Hx _]. lra. } { exists (-2). split. lra. intros m Hm. replace m with 2 by lra. exact C2. }
 assert (S1: -2<=s). { apply U. split. lra. intros m Hm. replace m with 2 by lra. exact C2. } assert (S2: s<=-(e/20)) by (apply L; intros x [Hx _]; lra).
 assert (Up: forall m, -s<m<=2 -> capt m). { intros m Hm. apply NNPP. intro N. assert (s<=-m); [|lra]. apply L. intros x [Hx Px]. apply Rnot_lt_le. intro G. apply N,Px. lra. }
 assert (Na: ~capt (-s)). { intro C. destruct (ouvert (-s) ltac:(lra) C) as [d [d0 Hd]]. set (a' := Rmax (e/20) (-s-d/2)). assert (A1: e/20<=a' /\ -s-d/2<=a') by (split; [apply Rmax_l|apply Rmax_r]). assert (A2: a'<=2) by (apply Rmax_lub; lra).
   assert (Ea: E (-a')). { split. lra. intros m Hm. destruct (Rlt_dec (-s) m). apply Up. lra. apply Hd. lra. rewrite Rabs_left1; lra. } apply U in Ea. unfold a',Rmax in *. destruct (Rle_dec (e/20) (-s-d/2)). lra.
   assert (Es: -s = e/20) by lra. rewrite Es in C. destruct C as [t [t0 Wt]]. pose proof (faible e He (e/20) t eq_refl t0). lra. }
 exists (-s). split. split. lra. destruct (Req_dec (-s) 2) as [E2|]. exfalso. apply Na. now rewrite E2. lra. split; auto. intros t t0. apply Rnot_le_lt. intro G. apply Na. now exists t. Qed.
(* une fois assez rapide et assez loin, il ne revient plus *)
Lemma dE_ (w z:R->R) c t dw' : 0<z t -> is_derive w t dw' -> is_derive z t (w t) -> is_derive (fun t => w t^2/2-c/z t) t (w t*dw'+c*w t/z t^2).
Proof. intros H1 H2 H3. dv. lra. field. lra. Qed.
Theorem fuite x : Inv x -> 0<x 2%nat -> 0<x 3%nat -> 8*(2+x 6%nat)<x 3%nat^2*x 2%nat -> forall t, 0<=t -> 0<mv x t 3%nat.
Proof. intros J Z1 W1 H t t0. apply Rnot_le_lt. intro G. assert (E0: forall i, (i<8)%nat -> mv x 0 i = x i) by (intros; now apply (mv_0 e He)). destruct (premier (fun t => mv x t 3%nat) 0 t t0 (cz _ _ _ 3 J ltac:(lia))) as [T [HT [ET PT]]]; auto. rewrite E0 by lia. exact W1.
 assert (P: forall s, 0<=s<=T -> 0<=mv x s 3%nat) by (intros s Hs; destruct (Req_dec s T) as [->|]; [lra|apply Rlt_le,PT; lra]).
 assert (Pz: forall s, 0<=s<=T -> 0<mv x s 2%nat). { intros s Hs. apply Rlt_le_trans with (x 2%nat); auto. rewrite <- (E0 2%nat) by lia. apply (croit (fun t => mv x t 2%nat) _ 0 s (proj1 Hs) (fun t _ => dz _ t J)). intros a Ha. cbv beta. apply P. lra. }
 set (c := 4*(2+x 6%nat)). assert (c0: 0<c) by (unfold c; destruct J as [_ [_ [_ [_ [M _]]]]]; lra).
 assert (Q: mv x 0 3%nat^2/2-c/mv x 0 2%nat<=mv x T 3%nat^2/2-c/mv x T 2%nat).
 { apply (croit (fun t => mv x t 3%nat^2/2-c/mv x t 2%nat) (fun t => mv x t 3%nat*(-4*(2+mv x t 6%nat)*mv x t 2%nat*mv x t 5%nat^3)+c*mv x t 3%nat/mv x t 2%nat^2) 0 T ltac:(lra)).
   - intros s Hs. apply (dE_ (fun t => mv x t 3%nat) (fun t => mv x t 2%nat) c s). apply Pz. lra. now apply dw. now apply dz.
   - intros s Hs. cbv beta. specialize (P s ltac:(lra)). specialize (Pz s ltac:(lra)). rewrite (mu e He x s J). pose proof (kz e He _ (mv_I e He x s J)) as K. rewrite Rabs_right in K by lra. destruct (mv_I e He x s J) as [_ [_ [k0 _]]]. set (w := mv x s 3%nat) in *. set (z := mv x s 2%nat) in *. set (k := mv x s 5%nat) in *.
     replace (w*(-4*(2+x 6%nat)*z*k^3)+c*w/z^2) with ((c*w)*((1-(k*z)^3)/z^2)) by (unfold c; field; lra). apply Rmult_le_pos. apply Rmult_le_pos; lra. apply Rmult_le_pos; [|apply Rlt_le,Rinv_0_lt_compat,pow_lt; auto]. assert ((k*z)^3<=1^3) by (apply pow_incr; split; [apply Rmult_le_pos; lra|auto]). lra. }
 rewrite ET,!E0 in Q by lia. pose proof (Pz T ltac:(lra)) as ZT. assert (0<c/mv x T 2%nat) by (apply Rmult_lt_0_compat; auto; now apply Rinv_0_lt_compat). assert (c/x 2%nat<x 3%nat^2/2). { apply Rmult_lt_reg_r with (x 2%nat); auto. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. unfold c. lra. } lra. Qed.
Section Alpha.
Variable a : R. Hypotheses (Ha:0<a<2)(Pa:forall t, 0<=t -> 0<mv (Y a) t 3%nat)(Ca:forall m, a<m<=2 -> capt m).
Let Ma : 0<a<=2. Proof. lra. Qed.
Let Ja : Inv (Y a) := Y_inv e He a Ma.
(* a la masse seuil, la vitesse tend vers zero *)
Theorem lente t : 0<=t -> 0<mv (Y a) t 2%nat -> mv (Y a) t 3%nat^2*mv (Y a) t 2%nat<=8*(2+a).
Proof. intros t0 Zt. apply Rnot_lt_le. intro G. set (f := fun q:U3 => fst q^2*fst (snd q)-8*(2+snd (snd q))). assert (Cf0: forall q, continuous f q).
 { intro q. unfold f. apply cmo. apply cmu. simpl. apply cmu. apply c_p. apply cmu. apply c_p. apply cco. apply c_v. apply cmu. apply cco. apply cpl. apply cco. apply c_m. }
 destruct (ouv3 f (mv (Y a) t 3%nat) (mv (Y a) t 2%nat) a (Cf0 _)) as [d1 [d10 Hd1]]. unfold f. simpl fst. simpl snd. lra.
 destruct (mini (fun s => mv (Y a) s 3%nat) 0 t t0 (cz _ _ _ 3 Ja ltac:(lia)) (fun s Hs => Pa s (proj1 Hs))) as [c [c0 Hc]].
 set (h := Rmin (d1/2) (Rmin (c/2) (mv (Y a) t 2%nat/2))). assert (h0: 0<h /\ h<=d1/2 /\ h<=c/2 /\ h<=mv (Y a) t 2%nat/2). { unfold h. pose proof (Rmin_l (d1/2) (Rmin (c/2) (mv (Y a) t 2%nat/2))). pose proof (Rmin_r (d1/2) (Rmin (c/2) (mv (Y a) t 2%nat/2))). pose proof (Rmin_l (c/2) (mv (Y a) t 2%nat/2)). pose proof (Rmin_r (c/2) (mv (Y a) t 2%nat/2)). split; [repeat apply Rmin_pos; lra|lra]. }
 destruct (flot_cf e He Y a Ma (Y_inv e He) (Y_cf e He a Ma) (t+1) h ltac:(lra) (proj1 h0)) as [d2 [d20 Hd2]]. set (d := Rmin (Rmin d1 d2) (2-a)). assert (D: 0<d /\ d<=d1 /\ d<=d2 /\ d<=2-a). { unfold d. pose proof (Rmin_l (Rmin d1 d2) (2-a)). pose proof (Rmin_r (Rmin d1 d2) (2-a)). pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2). split; [repeat apply Rmin_pos; lra|lra]. }
 set (m := a+d/2). assert (Mm: 0<m<=2) by (unfold m; lra). assert (Dm: Rabs (m-a)<d) by (unfold m; rewrite Rabs_right; lra). specialize (Hd2 m Mm ltac:(lra)). pose proof (Y_inv e He m Mm) as Jm. destruct (Ca m ltac:(unfold m; lra)) as [s [s0 Ws]].
 assert (P1: forall s, 0<=s<=t -> 0<mv (Y m) s 3%nat). { intros q Hq. specialize (Hd2 q ltac:(lra) 3%nat ltac:(lia)). specialize (Hc q Hq). apply Rabs_le_between in Hd2. lra. }
 destruct (Rle_dec s t) as [L|L]. specialize (P1 s ltac:(lra)). lra. pose proof (Hd2 t ltac:(lra) 3%nat ltac:(lia)) as A3. pose proof (Hd2 t ltac:(lra) 2%nat ltac:(lia)) as A2. assert (Zm: 0<mv (Y m) t 2%nat) by (apply Rabs_le_between in A2; lra).
 pose proof (Hd1 (mv (Y m) t 3%nat) (mv (Y m) t 2%nat) m ltac:(lra) ltac:(lra) ltac:(lra)) as F1. unfold f in F1. simpl fst in F1. simpl snd in F1.
 assert (F2: 0<mv (mv (Y m) t) (s-t) 3%nat). { apply (fuite (mv (Y m) t)); [now apply (mv_I e He)|auto|apply P1; lra| |lra]. rewrite (mu e He _ t Jm). change (Y m 6%nat) with m. lra. } rewrite (mv_mv e He) in F2 by (auto; lia). replace (t+(s-t)) with s in F2 by ring. lra. Qed.
Lemma monter s t : 0<=s<=t -> mv (Y a) s 2%nat<=mv (Y a) t 2%nat.
Proof. intro H. apply (croit (fun t => mv (Y a) t 2%nat) _ s t (proj2 H) (fun t _ => dz _ t Ja)). intros q Hq. cbv beta. apply Rlt_le,Pa. lra. Qed.
Lemma positif : exists t, 0<=t /\ 0<mv (Y a) t 2%nat.
Proof. apply NNPP. intro N. assert (H: forall t, 0<=t -> mv (Y a) t 2%nat<=0) by (intros t t0; apply Rnot_lt_le; intro G; apply N; now exists t). pose proof (sg0 e He) as S0. pose proof (Y_ap e He a Ma) as [V0 _].
 assert (V: forall t, 0<=t -> 2*sg<=mv (Y a) t 3%nat). { intros t t0. apply Rle_trans with (mv (Y a) 0 3%nat). now rewrite (Y0 e He a Ma) by lia. apply (croit (fun t => mv (Y a) t 3%nat) _ 0 t t0 (fun t _ => dw _ t Ja)). intros q Hq. cbv beta. apply Wp; auto. apply H. lra. }
 set (b := 5/sg). assert (b0: 0<b) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]). assert (Q: mv (Y a) 0 2%nat-2*sg*0<=mv (Y a) b 2%nat-2*sg*b).
 { apply (croit (fun t => mv (Y a) t 2%nat-2*sg*t) (fun t => mv (Y a) t 3%nat-2*sg) 0 b ltac:(lra)). intros t _. exact (dlin (fun t => mv (Y a) t 2%nat) (2*sg) t _ (dz _ t Ja)). intros t Ht. specialize (V t ltac:(lra)). lra. }
 rewrite (Z0 a Ma) in Q. replace (2*sg*b) with 10 in Q by (unfold b; field; lra). specialize (H b ltac:(lra)). lra. Qed.
Theorem haut Q : exists t, 0<=t /\ Q<=mv (Y a) t 2%nat.
Proof. apply NNPP. intro N. assert (H: forall t, 0<=t -> mv (Y a) t 2%nat<Q) by (intros t t0; apply Rnot_le_lt; intro G; apply N; now exists t). destruct positif as [t1 [t10 Z1]]. set (z1 := mv (Y a) t1 2%nat) in *.
 set (R0 := /u_ e). pose proof (u_0 e He) as U0. assert (R1: 0<R0) by (apply Rinv_0_lt_compat; lra). set (S := R0^2+Q^2+1). assert (S1: 1<=S) by (unfold S; pose proof (pow2_ge_0 R0); pose proof (pow2_ge_0 Q); lra).
 (* k reste minore *)
 assert (K: forall t, t1<=t -> /S<=mv (Y a) t 5%nat). { intros t Ht. pose proof (mv_I e He (Y a) t Ja) as Jt. pose proof (bornes e He _ Jt) as [_ [[_ Rb] _]]. fold R0 in Rb. destruct Jt as [_ [r0 [k0 [Ek _]]]]. pose proof (monter t1 t ltac:(lra)) as M1. fold z1 in M1. specialize (H t ltac:(lra)).
   set (k := mv (Y a) t 5%nat) in *. set (r := mv (Y a) t 0%nat) in *. set (z := mv (Y a) t 2%nat) in *. assert (A: r^2+z^2<=S) by (unfold S; assert (r^2<=R0^2) by (apply pow_incr; lra); assert (z^2<=Q^2) by (apply pow_incr; lra); lra). apply Rnot_lt_le. intro G. assert (k*S<1) by (apply Rmult_lt_reg_r with (/S); [apply Rinv_0_lt_compat; lra|]; rewrite Rmult_assoc,Rinv_r,Rmult_1_r,Rmult_1_l by lra; exact G).
   assert (k<1) by nra. assert (k^2*(r^2+z^2)<=k*(k*S)) by (replace (k*(k*S)) with (k^2*S) by ring; apply Rmult_le_compat_l; [apply pow2_ge_0|auto]). nra. }
 set (c := 8*z1*(/S)^3). assert (c0: 0<c) by (unfold c; apply Rmult_lt_0_compat; [lra|apply pow_lt,Rinv_0_lt_compat; lra]).
 set (b := t1+(mv (Y a) t1 3%nat+1)/c). pose proof (Pa t1 t10) as W1. assert (b1: t1<b) by (unfold b; assert (0<(mv (Y a) t1 3%nat+1)/c) by (apply Rmult_lt_0_compat; [lra|now apply Rinv_0_lt_compat]); lra).
 assert (Q1: -mv (Y a) t1 3%nat-c*t1<=-mv (Y a) b 3%nat-c*b). { apply (croit (fun t => -mv (Y a) t 3%nat-c*t) (fun t => -(-4*(2+mv (Y a) t 6%nat)*mv (Y a) t 2%nat*mv (Y a) t 5%nat^3)-c) t1 b ltac:(lra)).
   - intros t _. apply (dlin (fun t => -mv (Y a) t 3%nat) c t). apply (is_derive_opp (V:=R_NormedModule) (fun t => mv (Y a) t 3%nat)). now apply dw.
   - intros t Ht. cbv beta. specialize (K t ltac:(lra)). pose proof (monter t1 t ltac:(lra)) as M1. fold z1 in M1. rewrite (mu e He _ t Ja). change (Y a 6%nat) with a. set (k := mv (Y a) t 5%nat) in *. set (z := mv (Y a) t 2%nat) in *. assert (S0: 0</S) by (apply Rinv_0_lt_compat; lra). assert (A: (/S)^3<=k^3) by (apply pow_incr; lra). assert (A0: 0<(/S)^3) by now apply pow_lt.
     assert (B: z1*(/S)^3<=z*k^3) by (apply Rmult_le_compat; lra). unfold c. assert (0<=a*(z*k^3)) by (apply Rmult_le_pos; [lra|]; assert (0<z1*(/S)^3) by (now apply Rmult_lt_0_compat); lra). lra. }
 pose proof (Pa b ltac:(lra)) as Wb. unfold b in Q1 at 2. replace (c*(t1+(mv (Y a) t1 3%nat+1)/c)) with (c*t1+mv (Y a) t1 3%nat+1) in Q1 by (field; lra). lra. Qed.
End Alpha.
End E.
