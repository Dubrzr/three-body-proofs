(* Le triangle equilateral lache de l'arret s'effondre sans jamais s'aligner : un exemple explicite pour la question 7. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Bloc4 Horl Mot Trois Mono. Import ListNotations. Open Scope R_scope.
Definition s6 := sqrt 6. Definition ta (q:R) := (q+sin q*cos q)/s6.
Lemma s6p : 0<s6. Proof. apply sqrt_lt_R0. lra. Qed.
Lemma s62 : s6*s6 = 6. Proof. apply sqrt_sqrt. lra. Qed.
Lemma cs q : sin q*sin q+cos q*cos q = 1. Proof. pose proof (sin2_cos2 q) as H. unfold Rsqr in H. lra. Qed.
Lemma d_sin q : is_derive sin q (cos q). Proof. apply is_derive_Reals. apply derivable_pt_lim_sin. Qed.
Lemma d_cos q : is_derive cos q (-sin q). Proof. apply is_derive_Reals. apply derivable_pt_lim_cos. Qed.
Lemma dta q : is_derive ta q (2*(cos q*cos q)/s6).
Proof. pose proof s6p. unfold ta. eapply dval. apply (ddiv (fun q => q+sin q*cos q) q (1+(cos q*cos q+sin q*(-sin q))) s6). apply (dadd (fun q => q) (fun q => sin q*cos q)). apply (is_derive_id (K:=R_AbsRing)). apply (dmul sin cos). apply d_sin. apply d_cos. pose proof (cs q). replace (1+(cos q*cos q+sin q*-sin q)) with (2*(cos q*cos q)) by lra. reflexivity. Qed.
Definition H2 := PI/2. Definition Tf := H2/s6.
Lemma ta_H2 : ta H2 = Tf. Proof. unfold ta,Tf,H2. rewrite cos_PI2. f_equal. ring. Qed.
Lemma ta_nH2 : ta (-H2) = -Tf. Proof. pose proof s6p. unfold ta,Tf,H2. rewrite cos_neg,cos_PI2. field. lra. Qed.
Lemma ta_0 : ta 0 = 0. Proof. unfold ta. rewrite sin_0. unfold Rdiv. ring. Qed.
Lemma cosp q : -H2<q<H2 -> 0<cos q. Proof. intro H. apply cos_gt_0; unfold H2 in *; lra. Qed.
Lemma ta_strict u v : -H2<=u -> u<v -> v<=H2 -> ta u<ta v.
Proof. intros Hu H Hv. pose proof s6p as S. set (a := (2*u+v)/3). set (b := (u+2*v)/3). assert (A: u<a /\ a<b /\ b<v) by (unfold a,b; lra).
 assert (G: forall x y, x<=y -> ta x<=ta y). { intros x y L. apply (mono ta (fun q => 2*(cos q*cos q)/s6)); auto. intros; apply dta. intros q _. apply Rmult_le_pos; [pose proof (Rle_0_sqr (cos q)) as K; unfold Rsqr in K; lra|apply Rlt_le,Rinv_0_lt_compat; auto]. }
 apply Rle_lt_trans with (ta a). apply G. lra. apply Rlt_le_trans with (ta b); [|apply G; lra]. apply (monos ta (fun q => 2*(cos q*cos q)/s6)). lra. intros; apply dta. intros q Hq. pose proof (cosp q ltac:(lra)). apply Rdiv_lt_0_compat; auto. nra. Qed.
Definition te := inv ta (-H2) H2.
Lemma te_ta q : -H2<=q<=H2 -> te (ta q) = q.
Proof. intro Hq. unfold te,inv. rewrite (is_lub_Rbar_unique _ (Finite q)); [reflexivity|]. split. - intros u [Hu Hh]. simpl. destruct (Rle_lt_dec u q) as [|K]; auto. pose proof (ta_strict q u ltac:(lra) K ltac:(lra)). lra. - intros m Hm. apply (Hm q). split; lra. Qed.
Lemma ta_sur t : -Tf<t<Tf -> exists q, -H2<q<H2 /\ ta q = t.
Proof. intro Ht. assert (P: 0<H2) by (unfold H2; pose proof PI_RGT_0; lra). destruct (tvi ta (-H2) H2 t ltac:(lra)) as [q [Hq Eq]]. intros q _. eapply cont_der. apply dta. rewrite ta_H2,ta_nH2. lra. exists q. split; auto. assert (N1: q<>H2) by (intro Z; rewrite Z,ta_H2 in Eq; lra). assert (N2: q<>-H2) by (intro Z; rewrite Z,ta_nH2 in Eq; lra). lra. Qed.
Lemma dte q : -H2<q<H2 -> is_derive te (ta q) (s6/(2*(cos q*cos q))).
Proof. intro Hq. pose proof s6p as S. set (b := (Rabs q+H2)/2). assert (B: -b<q<b /\ 0<b<H2). { unfold b. assert (Rabs q<H2) by (apply Rabs_def1; lra). pose proof (Rle_abs q). pose proof (Rle_abs (-q)) as K. rewrite Rabs_Ropp in K. pose proof (Rabs_pos q). lra. } destruct B as [B1 B2].
 assert (cb: 0<cos b) by (apply cosp; lra). set (M := s6/(2*(cos b*cos b))). assert (Mp: 0<M) by (apply Rdiv_lt_0_compat; nra).
 assert (L: forall t, -b<=t<=b -> /M<=2*(cos t*cos t)/s6). { intros t Ht. assert (C: cos b<=cos t). { rewrite <- (Rabs_right b) by lra. assert (E: cos t = cos (Rabs t)) by (unfold Rabs; destruct (Rcase_abs t); [now rewrite cos_neg|reflexivity]). rewrite E,(Rabs_right b) by lra. apply cos_decr_1; try (unfold H2 in *; lra). apply Rabs_pos. pose proof (Rabs_le t b ltac:(lra)). unfold H2 in *. lra. apply Rabs_le. lra. }
   unfold M. replace (/(s6/(2*(cos b*cos b)))) with (2*(cos b*cos b)/s6) by (field; split; lra). apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat; auto. nra. }
 pose proof (d_inv ta (fun q => 2*(cos q*cos q)/s6) (-b) b M ltac:(lra) Mp (fun t _ => dta t) L q ltac:(lra)) as D. pose proof (cosp q Hq) as cq. cbv beta in D. replace (/(2*(cos q*cos q)/s6)) with (s6/(2*(cos q*cos q))) in D by (field; split; lra).
 eapply is_derive_ext_loc; [|exact D]. pose proof (ta_strict (-b) q ltac:(lra) ltac:(lra) ltac:(lra)) as e1. pose proof (ta_strict q b ltac:(lra) ltac:(lra) ltac:(lra)) as e2. assert (Dp: 0<Rmin (ta q-ta (-b)) (ta b-ta q)) by (apply Rmin_glb_lt; lra). exists (mkposreal _ Dp). intros t Ht. change (Rabs (t-ta q)<Rmin (ta q-ta (-b)) (ta b-ta q)) in Ht. pose proof (Rmin_l (ta q-ta (-b)) (ta b-ta q)). pose proof (Rmin_r (ta q-ta (-b)) (ta b-ta q)). apply Rabs_def2 in Ht.
 destruct (tvi ta (-b) b t ltac:(lra)) as [w [Hw Ew]]. intros w _. eapply cont_der. apply dta. lra. rewrite <- Ew. rewrite te_ta by lra. apply (inv_h ta (fun q => 2*(cos q*cos q)/s6) (-b) b M Mp (fun t _ => dta t) L w Hw). Qed.
(* la taille r = cos^2, la vitesse w = - s6 tan *)
Definition ra (t:R) := cos (te t)*cos (te t). Definition wa (t:R) := -s6*(sin (te t)/cos (te t)).
Lemma ra_q t : -Tf<t<Tf -> exists q, -H2<q<H2 /\ ta q = t /\ te t = q /\ 0<cos q.
Proof. intro Ht. destruct (ta_sur t Ht) as [q [Hq Eq]]. exists q. split; auto. split; auto. split. rewrite <- Eq. apply te_ta. lra. now apply cosp. Qed.
Lemma ra_p t : -Tf<t<Tf -> 0<ra t. Proof. intro Ht. destruct (ra_q t Ht) as [q [_ [_ [E C]]]]. unfold ra. rewrite E. nra. Qed.
Lemma d_ra t : -Tf<t<Tf -> is_derive ra t (wa t).
Proof. intro Ht. destruct (ra_q t Ht) as [q [Hq [Eq [E C]]]]. pose proof s6p as S. pose proof (dte q Hq) as D. rewrite Eq in D. unfold ra,wa. eapply dval. apply (is_derive_comp (fun q => cos q*cos q) te t (-sin (te t)*cos (te t)+cos (te t)*(-sin (te t))) (s6/(2*(cos q*cos q)))). apply (dmul cos cos); apply d_cos. exact D. rewrite E. unfold scal; simpl; unfold mult; simpl. field. lra. Qed.
Lemma d_wa t : -Tf<t<Tf -> is_derive wa t (-3/(ra t*ra t)).
Proof. intro Ht. destruct (ra_q t Ht) as [q [Hq [Eq [E C]]]]. pose proof s6p as S. pose proof (dte q Hq) as D. rewrite Eq in D. unfold ra,wa. eapply dval. apply (is_derive_comp (fun q => -s6*(sin q/cos q)) te t (-s6*(/(cos (te t)*cos (te t)))) (s6/(2*(cos q*cos q)))). apply (dsca (fun q => sin q/cos q)). eapply dval. apply (dmul sin (fun q => /cos q)). apply d_sin. apply (dinv cos). apply d_cos. rewrite E. lra. rewrite E. pose proof (cs q) as K. replace (/(cos q*cos q)) with ((sin q*sin q+cos q*cos q)/(cos q*cos q)) by (rewrite K; field; lra). field. lra. exact D.
 rewrite E. unfold scal; simpl; unfold mult; simpl. replace (s6/(2*(cos q*cos q))*(-s6*/(cos q*cos q))) with (-(s6*s6)/(2*(cos q*cos q)*(cos q*cos q))) by (field; lra). rewrite s62. field. lra. Qed.
(* le triangle : cotes 1 au depart *)
Definition s3 := sqrt 3/6.
Lemma s32 : s3*s3 = 1/12. Proof. unfold s3. replace (sqrt 3/6*(sqrt 3/6)) with (sqrt 3*sqrt 3/36) by field. rewrite sqrt_sqrt by lra. lra. Qed.
Definition cx (i:nat) := match i with 1%nat => 0 | 2%nat => -(1/2) | _ => 1/2 end. Definition cy (i:nat) := match i with 1%nat => 2*s3 | _ => -s3 end.
Definition equi : mouvement := Mv (fun i t => cx i*ra t) (fun i t => cy i*ra t) (fun i t => cx i*wa t) (fun i t => cy i*wa t).
Lemma eq_ec i j t : -Tf<t<Tf -> corps i -> corps j -> i<>j -> ecart equi i j t = ra t.
Proof. intros Ht Hi Hj ij. pose proof (ra_p t Ht) as r0. pose proof s32 as S. unfold ecart. cbn [X Y equi]. rewrite <- (sqrt_square (ra t)) at 5 by lra. f_equal. destruct Hi as [->|[->| ->]]; destruct Hj as [->|[->| ->]]; try (exfalso; now apply ij); cbn [cx cy]; cbn [pow]; nra. Qed.
Lemma eq_ec' i j t : -Tf<t<Tf -> corps i -> corps j -> i<>j -> ecart equi i j t = ra t. Proof. exact (eq_ec i j t). Qed.
Lemma equi_newton : newton equi (-Tf) Tf.
Proof. intros t Ht. pose proof (ra_p t Ht) as r0. split. intros i j Hi Hj ij. rewrite eq_ec by auto. lra. intros i Hi. split. apply (dsca ra). now apply d_ra. split. apply (dsca ra). now apply d_ra.
 assert (E: forall i j, corps i -> corps j -> i<>j -> ecart equi i j t = ra t) by (intros; now apply eq_ec). assert (c1: corps 1) by (left; auto). assert (c2: corps 2) by (right; left; auto). assert (c3: corps 3) by (right; right; auto).
 split; (eapply dval; [apply (dsca wa); now apply d_wa|]); destruct Hi as [->|[->| ->]]; cbn [acc]; unfold attr; rewrite !E by auto; cbn [X Y equi cx cy]; field; lra. Qed.
Lemma te_0 : te 0 = 0. Proof. rewrite <- ta_0 at 1. apply te_ta. unfold H2. pose proof PI_RGT_0. lra. Qed.
Lemma Tf_p : 0<Tf. Proof. unfold Tf,H2. pose proof PI_RGT_0. pose proof s6p. apply Rdiv_lt_0_compat; lra. Qed.
Lemma equi_arret : arret equi 0. Proof. intros i _. cbn [U V equi]. unfold wa. rewrite te_0,sin_0. unfold Rdiv. rewrite Rmult_0_l,!Rmult_0_r. auto. Qed.
Lemma equi_naligne t : -Tf<t<Tf -> ~aligne equi t.
Proof. intros Ht H. pose proof (ra_p t Ht) as r0. unfold aligne in H. cbn [X Y equi cx cy] in H. assert (S: 0<s3) by (unfold s3; assert (0<sqrt 3) by (apply sqrt_lt_R0; lra); lra). assert (K: 3*s3*(ra t*ra t) = 0) by lra. assert (0<ra t*ra t) by nra. nra. Qed.
Lemma equi_effondre : forall e, 0<e -> exists d, 0<=d<Tf /\ forall t, d<=t<Tf -> ecart equi 1 2 t+ecart equi 1 3 t+ecart equi 2 3 t<e.
Proof. intros e e0. pose proof Tf_p as T0. assert (P: 0<H2) by (unfold H2; pose proof PI_RGT_0; lra). destruct (eps_cont cos H2 (Rmin 1 (e/3)) (continuous_cos H2)) as [d [d0 Hd]]. apply Rmin_glb_lt; lra. set (q := Rmax 0 (H2-d/2)). assert (Q: 0<=q<H2 /\ H2-d/2<=q) by (unfold q; split; [split; [apply Rmax_l|apply Rmax_lub_lt; lra]|apply Rmax_r]). exists (ta q). pose proof (ta_strict q H2 ltac:(lra) ltac:(lra) ltac:(lra)) as L. rewrite ta_H2 in L.
 assert (L0: 0<=ta q). { destruct (Req_dec q 0) as [->|n]. rewrite ta_0. lra. pose proof (ta_strict 0 q ltac:(lra) ltac:(lra) ltac:(lra)) as K. rewrite ta_0 in K. lra. } split. lra. intros t Ht. rewrite !eq_ec by (try lra; unfold corps; auto). destruct (ra_q t ltac:(lra)) as [w [Hw [Ew [E C]]]]. unfold ra. rewrite E. assert (qw: q<=w). { apply Rnot_lt_le. intro K. pose proof (ta_strict w q ltac:(lra) K ltac:(lra)). lra. }
 specialize (Hd w ltac:(apply Rabs_def1; lra)). assert (CH: cos H2 = 0) by exact cos_PI2. rewrite CH in Hd. rewrite Rminus_0_r,Rabs_right in Hd by lra. pose proof (Rmin_l 1 (e/3)). pose proof (Rmin_r 1 (e/3)). nra. Qed.
