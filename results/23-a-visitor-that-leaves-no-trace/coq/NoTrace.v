(* The theorem: a visitor that leaves no trace. The statement is in Visitor.v. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Speciale Limite23 Famille Contin Depuis Faible Seuil Retour Symetrie Fin23 Visitor Newton23. Open Scope R_scope.
Lemma ab3 x y z v a b c : Rabs x<=v -> Rabs y<=v -> Rabs z<=v -> Rabs a<=1 -> Rabs b<=1 -> Rabs c<=1 -> Rabs (x*a+y*b+z*c)<=3*v.
Proof. intros. replace (3*v) with (v*1+v*1+v*1) by ring. repeat apply ab_p; apply ab_m; auto. Qed.
Section Q.
Variables (M a m T e:R). Hypotheses (HM:0<M)(Ha:0<a)(He:0<e<1/2)(Mm:0<m<=2)(P0:mv (Y e m) T 1%nat = 0)(W0:mv (Y e m) T 3%nat = 0)(ZT:0<mv (Y e m) T 2%nat)(WT:forall t, 0<=t<T -> 0<mv (Y e m) t 3%nat).
Notation x := (Y e m). Notation c := (cad M a). Notation q := (mo M a m T x). Notation X := (X_ M a T x).
Let J : Vis.Inv e x := Y_inv e He m Mm.
Let c0 : 0<c := cad0 M a HM Ha.
(* le futur est le passe rejoue a l'envers *)
Lemma mir t i : (i<8)%nat -> X i t = ret (fun i => X i (-t)) (mv x T 7%nat) i.
Proof. intro Hi. unfold X_. pose proof (mv_I e He x T J) as JT. pose proof (retour e He (mv x T) JT P0 W0 (c*-t) i Hi) as R. replace (-(c*-t)) with (c*t) in R by ring. rewrite (mv_mv e He x T _ i J Hi) in R. rewrite R. clear R.
 assert (E: forall j, (j<8)%nat -> mv (mv x T) (c*-t) j = mv x (T+c*-t) j) by (intros j Hj; now apply (mv_mv e He)). revert i Hi. apply c8; cbn [ret]; now rewrite E by lia. Qed.
Lemma prod2 r h A v : Rabs (r-1)<=v -> Rabs (h-A)<=v -> Rabs (a*(r*cos h)-a*cos A)<=2*a*v /\ Rabs (a*(r*sin h)-a*sin A)<=2*a*v.
Proof. intros H K. pose proof (ab1 h) as [C S]. pose proof (Rle_trans _ _ _ (cos_l h A) K) as C'. pose proof (Rle_trans _ _ _ (sin_l h A) K) as S'. split.
 - replace (a*(r*cos h)-a*cos A) with (a*((r-1)*cos h+(cos h-cos A))) by ring. replace (2*a*v) with (a*(v*1+v)) by ring. apply ab_m. rewrite Rabs_right; lra. apply ab_p; auto. now apply ab_m.
 - replace (a*(r*sin h)-a*sin A) with (a*((r-1)*sin h+(sin h-sin A))) by ring. replace (2*a*v) with (a*(v*1+v)) by ring. apply ab_m. rewrite Rabs_right; lra. apply ab_p; auto. now apply ab_m. Qed.
Lemma prod3 p u h A v : Rabs p<=v -> Rabs (u-1)<=v -> Rabs (h-A)<=v -> Rabs (c*(a*(p*cos h-u*sin h))+a*c*sin A)<=3*(a*c)*v /\ Rabs (c*(a*(p*sin h+u*cos h))-a*c*cos A)<=3*(a*c)*v.
Proof. intros H K L. pose proof (ab1 h) as [C S]. pose proof (Rle_trans _ _ _ (cos_l h A) L) as C'. pose proof (Rle_trans _ _ _ (sin_l h A) L) as S'. assert (ac: 0<a*c) by now apply Rmult_lt_0_compat. split.
 - replace (c*(a*(p*cos h-u*sin h))+a*c*sin A) with ((a*c)*((p*cos h-(u-1)*sin h)-(sin h-sin A))) by ring. replace (3*(a*c)*v) with ((a*c)*((v*1+v*1)+v)) by ring. apply ab_m. rewrite Rabs_right; lra. apply ab_s; auto. apply ab_s; now apply ab_m.
 - replace (c*(a*(p*sin h+u*cos h))-a*c*cos A) with ((a*c)*((p*sin h+(u-1)*cos h)+(cos h-cos A))) by ring. replace (3*(a*c)*v) with ((a*c)*((v*1+v*1)+v)) by ring. apply ab_m. rewrite Rabs_right; lra. apply ab_p; auto. apply ab_p; now apply ab_m. Qed.
(* le passe : etats voisins du mouvement circulaire *)
Lemma past v : 0<v -> forall f, (forall eps, 0<eps -> exists S, S<=0 /\ forall s, s<=S -> Rabs (mv x s 0%nat-1)<=eps /\ Rabs (mv x s 1%nat)<=eps /\ Rabs (mv x s 4%nat-1)<=eps /\ Rabs (mv x s 7%nat-s-f)<=eps /\ Rabs (mv x s 3%nat-Wi e m)<=eps /\ mv x s 2%nat<=-/eps) ->
 exists T1, forall t, T1<=t -> Rabs (X 0 (-t)-1)<=v /\ Rabs (X 1 (-t))<=v /\ Rabs (X 4 (-t)-1)<=v /\ Rabs (X 7 (-t)-(T+c*-t)-f)<=v /\ Rabs (X 3 (-t)-Wi e m)<=v /\ X 2 (-t)<=-/v.
Proof. intros v0 f H. destruct (H v v0) as [S [S0 HS]]. exists ((T-S)/c). intros t Ht. unfold X_. apply HS. apply Rmult_le_compat_l with (r := c) in Ht; [|lra]. replace (c*((T-S)/c)) with (T-S) in Ht by (field; lra). lra. Qed.
Lemma mb : 0<m/(2+m)<1 /\ 0<2/(2+m)<=1. Proof. split; split; try (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]). apply Rmult_lt_reg_r with (2+m). lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. apply Rmult_le_reg_r with (2+m). lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. Qed.
Lemma haut_ t : height q t = a*X 2 t. Proof. unfold height. cbn [mo pos]. field. lra. Qed.
Lemma vite_ t : climb q t = c*(a*X 3 t). Proof. unfold climb. cbn [mo vel]. field. lra. Qed.
Lemma wn t : t<T -> 0<mv x t 3%nat.
Proof. intro Ht. destruct (Rle_dec t 0) as [H|H]. destruct (passe e He m t Mm H) as [_ [W _]]. pose proof (Speciale.sg0 e He). lra. apply WT. lra. Qed.
Lemma zz s t : s<t<=T -> mv x s 2%nat<mv x t 2%nat.
Proof. intros [H H']. set (d := (s+t)/2). assert (D: forall u v, u<=v -> exists c, u<=c<=v /\ mv x v 2%nat-mv x u 2%nat = mv x c 3%nat*(v-u)).
 { intros u v uv. destruct (MVT_gen (fun t => mv x t 2%nat) u v (fun t => mv x t 3%nat)) as [c [Hc Ec]]. intros y _. exact (mv_d e He x y 2 J ltac:(lia)). intros y _. apply continuity_pt_filterlim. apply (mv_c e He x y 2 J ltac:(lia)). rewrite Rmin_left,Rmax_right in Hc by lra. now exists c. }
 destruct (D s d) as [c1 [H1 E1]]. unfold d; lra. destruct (D d t) as [c2 [H2 E2]]. unfold d; lra. pose proof (wn c1 ltac:(unfold d in *; lra)) as W1. assert (W2: 0<=mv x c2 3%nat). { destruct (Rlt_dec c2 T). apply Rlt_le,wn; auto. replace c2 with T by lra. lra. }
 assert (0<mv x c1 3%nat*(d-s)) by (apply Rmult_lt_0_compat; unfold d; lra). assert (0<=mv x c2 3%nat*(t-d)) by (apply Rmult_le_pos; unfold d; lra). lra. Qed.
Theorem circles : joins_circle M a q (-1) /\ joins_circle M a q 1.
Proof. destruct (passe_lim e He m Mm) as [f Hf]. assert (ac: 0<a*c) by now apply Rmult_lt_0_compat. assert (Pv: forall eps, 0<eps -> let v := eps/(2*a+3*(a*c)) in 0<v /\ 2*a*v<=eps /\ 3*(a*c)*v<=eps).
 { intros eps E0 v. assert (D: 0<2*a+3*(a*c)) by lra. assert (v0: 0<v) by (apply Rmult_lt_0_compat; auto; now apply Rinv_0_lt_compat). assert (E: (2*a+3*(a*c))*v = eps) by (unfold v; field; lra). assert (0<2*a*v) by (apply Rmult_lt_0_compat; lra). assert (0<3*(a*c)*v) by (apply Rmult_lt_0_compat; lra). split; auto. lra. }
 split.
 - exists (T+f). intros eps E0. destruct (Pv eps E0) as [v0 [V1 V2]]. set (v := eps/(2*a+3*(a*c))) in *. destruct (past v v0 f Hf) as [T1 H1]. exists T1. intros t Ht. cbv zeta. fold (cad M a). destruct (H1 t Ht) as [A0 [A1 [A4 [A7 _]]]]. replace (-1*t) with (-t) by ring. replace (X 7 (-t)-(T+c*-t)-f) with (X 7 (-t)-(c*-t+(T+f))) in A7 by ring.
   destruct (prod2 _ _ _ v A0 A7) as [B1 B2]. destruct (prod3 _ _ _ _ v A1 A4 A7) as [B3 B4]. cbn [mo pos vel]. repeat split; lra.
 - exists (2*mv x T 7%nat-T-f). intros eps E0. destruct (Pv eps E0) as [v0 [V1 V2]]. set (v := eps/(2*a+3*(a*c))) in *. destruct (past v v0 f Hf) as [T1 H1]. exists T1. intros t Ht. cbv zeta. fold (cad M a). destruct (H1 t Ht) as [A0 [A1 [A4 [A7 _]]]]. rewrite !Rmult_1_l. pose proof (mir t 0 ltac:(lia)) as M0. pose proof (mir t 1 ltac:(lia)) as M1. pose proof (mir t 4 ltac:(lia)) as M4. pose proof (mir t 7 ltac:(lia)) as M7. cbn [ret] in M0,M1,M4,M7.
   rewrite <- M0 in A0. rewrite <- M4 in A4. assert (A1': Rabs (X 1 t)<=v) by (rewrite M1,Rabs_Ropp; exact A1). assert (A7': Rabs (X 7 t-(c*t+(2*mv x T 7%nat-T-f)))<=v). { rewrite M7. replace (2*mv x T 7%nat-X 7 (-t)-(c*t+(2*mv x T 7%nat-T-f))) with (-(X 7 (-t)-(T+c*-t)-f)) by ring. now rewrite Rabs_Ropp. }
   destruct (prod2 _ _ _ v A0 A7') as [B1 B2]. destruct (prod3 _ _ _ _ v A1' A4 A7') as [B3 B4]. cbn [mo pos vel]. repeat split; lra. Qed.
Lemma Heven t : height q (-t) = height q t. Proof. rewrite !haut_,(mir t 2) by lia. reflexivity. Qed.
Lemma Codd t : climb q (-t) = -climb q t. Proof. rewrite !vite_,(mir t 3) by lia. cbn [ret]. ring. Qed.
Lemma Hdec s t : 0<=s<t -> height q t<height q s.
Proof. intros [H H']. rewrite <- (Heven t),<- (Heven s),!haut_. apply Rmult_lt_compat_l; auto. unfold X_. apply zz. assert (0<c*(t-s)) by (apply Rmult_lt_0_compat; lra). assert (0<=c*s) by (apply Rmult_le_pos; lra). split; lra. Qed.
Theorem depths : far_below q (-1) /\ far_below q 1 /\ keeps_speed q (-1) /\ keeps_speed q 1.
Proof. destruct (passe_lim e He m Mm) as [f Hf]. assert (ac: 0<a*c) by now apply Rmult_lt_0_compat. pose proof (Wi0 e He m Mm) as Wp. pose proof (Speciale.sg0 e He) as S0. set (V := (a*c)*Wi e m). assert (V0: 0<V) by (unfold V; apply Rmult_lt_0_compat; lra).
 assert (K1: forall K, exists T1, forall t, T1<=t -> height q (-t)<=-K). { intro K. set (v := a/(Rabs K+1)). pose proof (Rabs_pos K) as K0. assert (v0: 0<v) by (unfold v; apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]). destruct (past v v0 f Hf) as [T1 H1]. exists T1. intros t Ht. destruct (H1 t Ht) as [_ [_ [_ [_ [_ Z]]]]]. rewrite haut_. apply Rle_trans with (a*-/v). apply Rmult_le_compat_l; lra. replace (a*-/v) with (-(Rabs K+1)) by (unfold v; field; lra). pose proof (Rle_abs K). lra. }
 assert (K2: forall eps, 0<eps -> exists T1, forall t, T1<=t -> Rabs (climb q (-t)-V)<=eps). { intros eps E0. set (v := eps/(a*c)). assert (v0: 0<v) by (unfold v; apply Rmult_lt_0_compat; [lra|now apply Rinv_0_lt_compat]). destruct (past v v0 f Hf) as [T1 H1]. exists T1. intros t Ht. destruct (H1 t Ht) as [_ [_ [_ [_ [W _]]]]].
   rewrite vite_. unfold V. replace (c*(a*X 3 (-t))-(a*c)*Wi e m) with ((a*c)*(X 3 (-t)-Wi e m)) by ring. replace eps with ((a*c)*v) by (unfold v; field; lra). apply ab_m; auto. rewrite Rabs_right; lra. }
 assert (K3: forall y eps, Rabs (y-V)<=eps -> Rabs (Rabs y-V)<=eps). { intros y eps H. rewrite <- (Rabs_right V) at 1 by lra. eapply Rle_trans. apply Rabs_triang_inv2. exact H. }
 split; [|split; [|split]].
 - intro K. destruct (K1 K) as [T1 H1]. exists T1. intros t Ht. replace (-1*t) with (-t) by ring. now apply H1.
 - intro K. destruct (K1 K) as [T1 H1]. exists T1. intros t Ht. rewrite Rmult_1_l,<- Heven. now apply H1.
 - exists V. split; auto. intros eps E0. destruct (K2 eps E0) as [T1 H1]. exists T1. intros t Ht. replace (-1*t) with (-t) by ring. apply K3. now apply H1.
 - exists V. split; auto. intros eps E0. destruct (K2 eps E0) as [T1 H1]. exists T1. intros t Ht. rewrite Rmult_1_l. specialize (K3 _ _ (H1 t Ht)). now rewrite Codd,Rabs_Ropp in K3. Qed.
Lemma even t i j : (i<3)%nat -> (j<3)%nat -> dist (pos q i (-t)) (pos q j (-t)) = dist (pos q i t) (pos q j t).
Proof. intros Hi Hj. pose proof (mir t 0 ltac:(lia)) as M0. pose proof (mir t 5 ltac:(lia)) as M5. cbn [ret] in M0,M5. assert (M6: x 6%nat = m) by reflexivity. assert (D0: forall p, dist p p = 0) by (intro p; unfold dist; replace ((p 0%nat-p 0%nat)^2+(p 1%nat-p 1%nat)^2+(p 2%nat-p 2%nat)^2) with 0 by ring; apply sqrt_0).
 pose proof (d01 M a m T e x Ha He J M6) as D1. pose proof (d02 M a m T e x Ha He J M6) as D2. pose proof (d12 M a m T e x Ha He J M6) as D3. destruct i as [|[|[|i]]]; [| | |lia]; destruct j as [|[|[|j]]]; try lia; rewrite ?D0; auto.
 - now rewrite !D1,M0. - now rewrite !D2,M5. - now rewrite !(dsym (pos q 1 _)),!D1,M0. - now rewrite !D3,M5. - now rewrite !(dsym (pos q 2 _)),!D2,M5. - now rewrite !(dsym (pos q 2 _)),!D3,M5. Qed.
End Q.
Theorem two_passages_are_enough : visitor_statement.
Proof. intros M a h HM Ha [h0 h1]. assert (M2: 0<M^2) by now apply pow_lt. assert (Q: 0<4*a*h<M^2). { split. repeat apply Rmult_lt_0_compat; lra. apply Rmult_lt_compat_r with (r := 4*a) in h1; [|lra]. replace (M^2/(4*a)*(4*a)) with (M^2) in h1 by (field; lra). lra. }
 set (e := (1-4*a*h/M^2)/2). assert (He: 0<e<1/2). { assert (0<4*a*h/M^2<1). { split. apply Rmult_lt_0_compat. lra. now apply Rinv_0_lt_compat. apply Rmult_lt_reg_r with (M^2); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. } unfold e. lra. }
 destruct (visiteur e He) as [mc [Hc V]]. exists (mc*M). split. split. apply Rmult_lt_0_compat; lra. apply Rmult_lt_compat_r; lra. intros eps E0. destruct (V (eps/M)) as [m [T [Hm [Hm2 [T0 [P0 [W0 [ZT WT]]]]]]]]. apply Rmult_lt_0_compat; auto. now apply Rinv_0_lt_compat.
 assert (Mm: 0<m<=2) by lra. exists (m*M). split. { split. apply Rmult_lt_compat_r; lra. replace (mc*M+eps) with ((mc+eps/M)*M) by (field; lra). apply Rmult_lt_compat_r; lra. }
 pose proof (Y_inv e He m Mm) as J. assert (M6: Y e m 6%nat = m) by reflexivity. exists (mo M a m T (Y e m)). split. now apply (mo_newton M a m T e). split. now apply (mo_nc M a m T e). split. now apply mo_iso.
 split. { intro t. rewrite (mo_energy M a m T e (Y e m) HM Ha He J M6 t). unfold e. field. lra. } destruct (circles M a m T e HM Ha He Mm P0 W0) as [C1 C2]. split; auto. split; auto. destruct (depths M a m T e HM Ha He Mm P0 W0) as [D1 [D2 [D3 D4]]]. repeat (split; [assumption|]).
 split. { rewrite (haut_ M a m T e He Mm). unfold X_. rewrite Rmult_0_r,Rplus_0_r. now apply Rmult_lt_0_compat. } split. { intro t. now apply (Heven M a m T e). } split. { intros s t Hs. now apply (Hdec M a m T e). } intros t i j Hi Hj. now apply (even M a m T e). Qed.
