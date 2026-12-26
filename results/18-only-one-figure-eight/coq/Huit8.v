(* Un douzieme de huit : la derivee de l'aire ne redevient pas positive, et le sommet est symetrique au sens du calcul. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Bloc4 Lien2 Lien4 Trois Aire Mono Ricc Croit Nouv Libre ProgH Huit3 Huit5 Huit6 Huit7. Require Statement9. Import ListNotations. Open Scope R_scope.
Lemma der_neg (f:R->R) c l u : is_derive f c l -> l<0 -> u<c -> exists x, u<x<c /\ f c<f x.
Proof. intros D L U. apply is_derive_Reals in D. destruct (D (-l/2) ltac:(lra)) as [d Hd]. pose proof (cond_pos d) as d0. set (h := Rmin (d/2) ((c-u)/2)). assert (h0: 0<h) by (unfold h; apply Rmin_glb_lt; lra). assert (h1: h<=d/2) by apply Rmin_l. assert (h2: h<=(c-u)/2) by apply Rmin_r.
 exists (c+-h). split. lra. specialize (Hd (-h) ltac:(lra) ltac:(rewrite Rabs_Ropp,Rabs_right; lra)). apply Rabs_def2 in Hd as [Hd _]. assert (Q: (f (c+-h)-f c)/-h<l/2) by lra. assert (E: f (c+-h)-f c = (f (c+-h)-f c)/-h*-h) by (field; lra). assert (0<(f (c+-h)-f c)/-h*-h) by (replace ((f (c+-h)-f c)/-h*-h) with (-((f (c+-h)-f c)/-h)*h) by ring; apply Rmult_lt_0_compat; lra). lra. Qed.
Section Arc.
Variables (m:Statement9.motion)(A B T:R). Hypothesis H : Statement9.eight_arc m A B T.
Notation y := (Yn (fr m)). Notation r := (rA m). Notation sr := (srA m). Notation q := (qA m). Notation RR := (RA m).
Notation z := (zz y r sr (cA m) (sA m) q).
Lemma aT : A<0 /\ 0<T /\ T<B. Proof. destruct H as [a [b [c _]]]. auto. Qed.
Lemma aNA t : 0<t<=T -> Dy (y t)<>0. Proof. intros Ht Z. destruct H as [_ [_ [_ [_ [_ [_ K]]]]]]. apply (K t Ht). exact (proj2 (aligne_D (fr m) t) Z). Qed.
Lemma RR0 : 0<RR. Proof. pose proof (rA0 m A B T H). pose proof (srA0 m A B T H). unfold RA,rr. now apply Rmult_lt_0_compat. Qed.
Definition ka := -(sr/(r*q)).
Lemma ka2 : 0<ka*ka. Proof. pose proof (rA0 m A B T H). pose proof (srA0 m A B T H). pose proof (ar_q m A B T H). assert (ka<>0). { unfold ka. apply Ropp_neq_0_compat. unfold Rdiv. apply Rmult_integral_contrapositive_currified. lra. apply Rinv_neq_0_compat,Rmult_integral_contrapositive_currified; lra. } pose proof (Rsqr_pos_lt _ H3). exact H4. Qed.
Lemma gz t : dpR (z t) = ka*D1y (y (RR*t)). Proof. pose proof (rA0 m A B T H). pose proof (srA0 m A B T H). pose proof (ar_q m A B T H). rewrite (z_dp y r sr (cA m) (sA m) q (srA0 m A B T H) (srA2 m A B T H) (ar_cs m A B T H) (ar_q m A B T H)). unfold ka,RA. field. split; lra. Qed.
Lemma g0 : ka*D1y (y 0) = 6.
Proof. pose proof (gz 0) as Q. rewrite Rmult_0_r in Q. rewrite <- Q. unfold dpR,a1R,b1R,c1R,d1R. rewrite !(ar_z0 m A B T H) by lia. cbn [nth depart]. ring. Qed.
Definition l1 t := ka*(2*(vp (y t)*vs (y t)-vq (y t)*vr (y t))-2*S3y (y t)*Dy (y t)).
Lemma dg t : A<t<B -> is_derive (fun t => ka*D1y (y t)) t (l1 t). Proof. intro Ht. apply dsca. apply dD1y. now apply (ar_D m A B T H). Qed.
Lemma dd t : A<t<B -> is_derive (fun t => ka*Dy (y t)) t (ka*D1y (y t)). Proof. intro Ht. apply dsca. apply dDy. now apply (ar_D m A B T H). Qed.
Lemma dpos t : 0<t<=T -> 0<ka*Dy (y t).
Proof. intro Ht. destruct aT as [a0 [t0 tb]]. pose proof ka2 as k2. assert (k0: ka<>0) by (intro Z; rewrite Z in k2; lra). apply Rnot_le_lt. intro L.
 destruct (eps_cont (fun t => ka*D1y (y t)) 0 6) as [d [d0 Hd]]. eapply cont_der. apply dg. lra. lra. set (w := Rmin (d/2) (t/2)). assert (w0: 0<w) by (unfold w; apply Rmin_glb_lt; lra). assert (w1: w<=d/2) by apply Rmin_l. assert (w2: w<=t/2) by apply Rmin_r.
 assert (P: ka*Dy (y 0)<ka*Dy (y w)). { apply (monos (fun t => ka*Dy (y t)) (fun t => ka*D1y (y t)) 0 w w0). intros u Hu. apply dd. lra. intros u Hu. specialize (Hd u ltac:(rewrite Rminus_0_r,Rabs_right; lra)). cbv beta in Hd. rewrite g0 in Hd. apply Rabs_def2 in Hd. lra. } rewrite (ar_D0 m A B T H),Rmult_0_r in P.
 destruct (premier (fun t => -(ka*Dy (y t))) w t 0) as [u [Hu [E _]]]; try lra. { intros u Hu. apply (continuous_opp (fun t => ka*Dy (y t))). eapply cont_der. apply dd. lra. }
 apply (aNA u); [lra|]. assert (ka*Dy (y u) = 0) by lra. apply Rmult_integral in H0. tauto. Qed.
Lemma l1_neg t : 0<t<=T -> D1y (y t) = 0 -> l1 t<0.
Proof. intros Ht Z. destruct aT as [a0 [t0 tb]]. pose proof (dpos t Ht) as P. pose proof (ar_C m A B T H t ltac:(lra)) as C. pose proof (Wpos _ C) as W0. pose proof (id_aire (y t) (ar_J m A B T H t ltac:(lra))) as I. rewrite Z,Rmult_0_r in I. pose proof (T_ge (y t)) as Tp. destruct C as [p1 [p2 [p3 _]]].
 assert (S0: 0<S3y (y t)) by (unfold S3y; repeat apply Rplus_lt_0_compat; now apply pow_lt). assert (E: vp (y t)*vs (y t)-vq (y t)*vr (y t) = -(T6y (y t)/Wy (y t)*Dy (y t))) by (apply (Rmult_eq_reg_l (2*Wy (y t))); [rewrite I; field; lra|lra]).
 unfold l1. rewrite E. replace (ka*(2*-(T6y (y t)/Wy (y t)*Dy (y t))-2*S3y (y t)*Dy (y t))) with (-((2*(T6y (y t)/Wy (y t))+2*S3y (y t))*(ka*Dy (y t)))) by ring. assert (0<=T6y (y t)/Wy (y t)) by (apply Rle_mult_inv_pos; lra). assert (0<(2*(T6y (y t)/Wy (y t))+2*S3y (y t))*(ka*Dy (y t))) by (apply Rmult_lt_0_compat; lra). lra. Qed.
Lemma tr t : 0<=t<T/RR -> 0<=RR*t<T. Proof. intro Ht. pose proof RR0 as R0. split. apply Rmult_le_pos; lra. replace T with (RR*(T/RR)) by (field; lra). apply Rmult_lt_compat_l; lra. Qed.
Theorem ar_neg t : 0<=t<T/RR -> ~dpR (z t)<0.
Proof. intros Ht L. rewrite gz in L. apply tr in Ht. set (u := RR*t) in *. destruct aT as [a0 [t0 tb]]. assert (u0: 0<u). { destruct (Req_dec u 0) as [E|]; [|lra]. rewrite E,g0 in L. lra. }
 destruct (premier (fun t => ka*D1y (y t)) u T 0) as [c [Hc [E K]]]; try lra. { intros v Hv. eapply cont_der. apply dg. lra. } { destruct (ar_T m A B T H) as [_ [Z _]]. rewrite Z. lra. }
 pose proof ka2 as k2. assert (Z: D1y (y c) = 0) by (apply Rmult_integral in E; destruct E as [E|E]; auto; rewrite E in k2; lra).
 destruct (der_neg _ c _ u (dg c ltac:(lra)) (l1_neg c ltac:(lra) Z) ltac:(lra)) as [x [Hx Px]]. specialize (K x ltac:(lra)). cbv beta in Px. rewrite E in Px. lra. Qed.
Lemma RT : RR*(T/RR) = T. Proof. pose proof RR0. field. lra. Qed.
Theorem ar_dpT : dpR (z (T/RR)) = 0. Proof. rewrite gz,RT. destruct (ar_T m A B T H) as [_ [Z _]]. rewrite Z. ring. Qed.
Theorem ar_sym : cotesym (z (T/RR)).
Proof. pose proof (srA0 m A B T H) as s0. pose proof (srA2 m A B T H) as s2. pose proof (ar_cs m A B T H) as cs. pose proof (ar_q m A B T H) as q0. destruct (ar_T m A B T H) as [W [_ K]]. split. rewrite z_w1 by auto. fold RR. rewrite RT,W. field. pose proof (rA0 m A B T H). lra.
 destruct K as [[I O]|[[I O]|[I O]]]; [left|right; left|right; right]; (split; [unfold is1R,is2R,is3R; cbn [zz]; fold RR; rewrite RT,I; ring|]); [rewrite z_op1 by auto|rewrite z_op2 by auto|rewrite z_op3 by auto]; fold RR; rewrite RT,O; ring. Qed.
End Arc.
