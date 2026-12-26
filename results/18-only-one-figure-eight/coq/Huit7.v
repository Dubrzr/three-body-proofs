(* Un douzieme de huit devient une solution normalisee : depart a deux parametres (p,q^2), sommet symetrique, une seule bosse de l'aire. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Bloc4 Lien2 Lien4 Trois Aire Mono Ricc Croit Nouv Libre ProgH Huit3 Huit5 Huit6. Require Statement9. Import ListNotations. Open Scope R_scope.
Definition depart (p la:R) := [-1;0;-1;0;p;1;-2*p;-2;1;1;1/2;la].
Section Arc.
Variables (m:Statement9.motion)(A B T:R). Hypothesis H : Statement9.eight_arc m A B T.
Notation y := (Yn (fr m)).
Let A0 : A<0. Proof. apply H. Qed. Let T0 : 0<T. Proof. apply H. Qed. Let TB : T<B. Proof. apply H. Qed.
Let N : newton (fr m) A B. Proof. exact (proj1 (proj2 (proj2 (proj2 H)))). Qed.
Let Cr : Statement9.crossing m 0. Proof. apply H. Qed.
Let NA : forall t, 0<t<=T -> Dy (y t)<>0. Proof. intros t Ht Z. destruct H as [_ [_ [_ [_ [_ [_ K]]]]]]. apply (K t Ht). exact (proj2 (aligne_D (fr m) t) Z). Qed.
Lemma ar_D t : A<t<B -> forall i, (i<11)%nat -> is_derive (fun t => y t i) t (Gn 1 (y t) i).
Proof. intros Ht i Hi. destruct Cr as [_ [_ [e1 [e2 [e3 e4]]]]]. apply (lib_Y (fr m) A B 0 N ltac:(lra) e3 e4); auto. Qed.
Lemma ar_C t : A<t<B -> cotes (y t). Proof. exact (cotesN (fr m) A B N t). Qed.
(* l'instant 0 *)
Lemma ar_0 : y 0 2%nat = y 0 0%nat /\ y 0 3%nat = y 0 1%nat /\ y 0 6%nat = -2*y 0 4%nat /\ y 0 7%nat = -2*y 0 5%nat.
Proof. destruct Cr as [g1 [g2 [e1 [e2 [e3 e4]]]]]. cbn [Yn fr X Y U V]. repeat split; lra. Qed.
Lemma ar_J t : A<t<B -> J3y (y t) = 0.
Proof. intro Ht. rewrite (cste (fun t => J3y (y t)) A B) with (y := 0); auto; try lra. destruct ar_0 as [e1 [e2 [e3 e4]]]. unfold J3y,vp,vq,vr,vs. rewrite e1,e2,e3,e4. ring. intros u Hu. apply dJ3. now apply ar_D. Qed.
Definition hA := Uy (y 0)-T6y (y 0)/6.
Lemma ar_E t : A<t<B -> T6y (y t) = 6*(Uy (y t)-hA).
Proof. intro Ht. assert (E: T6y (y t)/6-Uy (y t) = T6y (y 0)/6-Uy (y 0)). { apply (cste (fun t => T6y (y t)/6-Uy (y t)) A B); auto; try lra. intros u Hu. apply dE. now apply ar_D. } unfold hA. lra. Qed.
Lemma ar_M a b : A<a -> b<B -> Mv7 y hA a b.
Proof. intros Ha Hb t Ht. split. apply ar_D. lra. split. apply ar_C. lra. split. apply ar_J. lra. apply ar_E. lra. Qed.
(* l'instant T *)
Lemma ar_T : W1y (y T) = 0 /\ D1y (y T) = 0 /\ ((y T 10%nat = y T 9%nat /\ y T 0%nat*vp (y T)+y T 1%nat*vq (y T) = 0) \/ (y T 10%nat = y T 8%nat /\ y T 2%nat*vr (y T)+y T 3%nat*vs (y T) = 0) \/ (y T 9%nat = y T 8%nat /\ (y T 0%nat+y T 2%nat)*(vp (y T)+vr (y T))+(y T 1%nat+y T 3%nat)*(vq (y T)+vs (y T)) = 0)).
Proof. assert (HT: A<T<B) by lra. pose proof (ar_C T HT) as C. pose proof (NA T ltac:(lra)) as D0. destruct Cr as [_ [_ [e1 [e2 [e3 e4]]]]]. pose proof (lib_U (fr m) A B 0 N ltac:(lra) e3 T HT) as MU. pose proof (lib_V (fr m) A B 0 N ltac:(lra) e4 T HT) as MV. cbn [fr U V] in MU,MV.
 assert (E1: Statement9.vx m 1 T = -(Statement9.vx m 2 T+Statement9.vx m 3 T)) by lra. assert (E2: Statement9.vy m 1 T = -(Statement9.vy m 2 T+Statement9.vy m 3 T)) by lra.
 destruct H as [_ [_ [_ [_ [_ [S _]]]]]]. destruct S as [[i1 [i2 i3]]|[[i1 [i2 i3]]|[i1 [i2 i3]]]].
 - assert (K1: y T 10%nat = y T 9%nat) by (cbn [Yn]; f_equal; exact i1). assert (K2: y T 0%nat*vp (y T)+y T 1%nat*vq (y T) = 0) by (unfold vp,vq; cbn [Yn fr X Y U V]; lra).
   destruct (ap1 (y T) C D0 K1 K2) as [R1 R2]. { rewrite E1,E2 in i2. cbn [Yn fr X Y U V]. lra. } split; [|split]; auto.
 - assert (K1: y T 10%nat = y T 8%nat) by (cbn [Yn]; f_equal; rewrite (ec_sym (fr m) 1 2); exact i1). assert (K2: y T 2%nat*vr (y T)+y T 3%nat*vs (y T) = 0) by (rewrite E1,E2 in i3; unfold vr,vs; cbn [Yn fr X Y U V]; lra).
   destruct (ap2 (y T) C D0 K1 K2) as [R1 R2]. { cbn [Yn fr X Y U V]. lra. } split; [|split]; auto.
 - assert (K1: y T 9%nat = y T 8%nat) by (cbn [Yn]; f_equal; rewrite (ec_sym (fr m) 1 3),(ec_sym (fr m) 2 3); exact i1). assert (K2: (y T 0%nat+y T 2%nat)*(vp (y T)+vr (y T))+(y T 1%nat+y T 3%nat)*(vq (y T)+vs (y T)) = 0) by (rewrite E1,E2 in i3; unfold vp,vq,vr,vs; cbn [Yn fr X Y U V]; lra).
   destruct (ap3 (y T) C D0 K1 K2) as [R1 R2]. { cbn [Yn fr X Y U V]. lra. } split; [|split]; auto. Qed.
(* l'energie est negative *)
Lemma ar_W0 : W1y (y 0) = 0. Proof. destruct ar_0 as [e1 [e2 [e3 e4]]]. unfold W1y,vp,vq,vr,vs. rewrite e1,e2,e3,e4. ring. Qed.
Lemma ar_h : 0<hA.
Proof. apply Rnot_le_lt. intro h0. assert (Q: W1y (y 0)<W1y (y T)). { apply (monos (fun t => W1y (y t)) (fun t => 2*T6y (y t)-6*Uy (y t)) 0 T T0). intros t Ht. apply dW1y. apply ar_D. lra. apply ar_C. lra. intros t Ht. rewrite ar_E by lra. destruct (ar_C t ltac:(lra)) as [p1 [p2 [p3 _]]]. unfold Uy. lra. }
 rewrite ar_W0,(proj1 ar_T) in Q. lra. Qed.
(* l'aire part de zero avec une derivee non nulle *)
Lemma ar_D0 : Dy (y 0) = 0. Proof. destruct ar_0 as [e1 [e2 _]]. unfold Dy. rewrite e1,e2. ring. Qed.
Lemma ar_D1 : D1y (y 0)<>0.
Proof. intro Z. apply (NA T); [lra|]. apply (simple y hA 0 T 0 T); try lra; auto. apply Rlt_le,ar_h. apply ar_M; lra. exact ar_D0. Qed.
(* unites et axe *)
Definition rA := ecart (fr m) 2 3 0. Definition srA := sqrt rA. Definition cA := -(y 0 0%nat)/rA. Definition sA := -(y 0 1%nat)/rA.
Definition pA := srA*(cA*y 0 4%nat+sA*y 0 5%nat). Definition qA := srA*(-sA*y 0 4%nat+cA*y 0 5%nat). Definition RA := rr rA srA.
Lemma rA0 : 0<rA. Proof. apply (ecp (fr m) A B N); auto using Lien4.c2,Lien4.c3. lra. Qed.
Lemma srA0 : 0<srA. Proof. apply sqrt_lt_R0,rA0. Qed.
Lemma srA2 : srA*srA = rA. Proof. apply sqrt_sqrt. pose proof rA0. lra. Qed.
Lemma ar_n : y 0 0%nat*y 0 0%nat+y 0 1%nat*y 0 1%nat = rA*rA. Proof. unfold rA. rewrite ec2. cbn [Yn]. ring. Qed.
Lemma ar_cs : cA*cA+sA*sA = 1. Proof. pose proof rA0 as r0. unfold cA,sA. replace (-y 0 0%nat/rA*(-y 0 0%nat/rA)+-y 0 1%nat/rA*(-y 0 1%nat/rA)) with ((y 0 0%nat*y 0 0%nat+y 0 1%nat*y 0 1%nat)/(rA*rA)) by (field; lra). rewrite ar_n. field. lra. Qed.
Lemma ar_q : qA<>0.
Proof. intro Z. apply ar_D1. pose proof rA0 as r0. pose proof srA0 as s0. destruct ar_0 as [e1 [e2 [e3 e4]]]. assert (Q: D1y (y 0) = -(6*rA/srA*qA)). { unfold D1y,vp,vq,vr,vs,qA,cA,sA. rewrite e1,e2,e3,e4. field. lra. } rewrite Q,Z. ring. Qed.
Notation z := (zz y rA srA cA sA qA).
Lemma ar_sol : solh z (A/RA) (B/RA). Proof. exact (zz_sol y A B rA srA cA sA qA ar_D srA0 srA2 ar_cs ar_q). Qed.
Lemma ar_y8 : y 0 8%nat = /rA. Proof. reflexivity. Qed.
Lemma ar_y9 : y 0 9%nat = /rA. Proof. destruct (ar_C 0 ltac:(lra)) as [p1 [p2 [_ [k1 [k2 _]]]]]. destruct ar_0 as [e1 [e2 _]]. rewrite <- ar_y8. apply (inv_eg _ _ _ _ p2 p1 k2 k1). now rewrite e1,e2. Qed.
Lemma ar_y10 : y 0 10%nat = /(2*rA). Proof. pose proof rA0 as r0. destruct (ar_C 0 ltac:(lra)) as [p1 [p2 [p3 [k1 [k2 k3]]]]]. destruct ar_0 as [e1 [e2 _]]. rewrite e1,e2 in k3. assert (K4: 4*(rA*rA)*(/(2*rA)*/(2*rA)) = 1) by (field; lra). assert (i2: 0</(2*rA)) by (apply Rinv_0_lt_compat; lra). apply (inv_eg _ _ _ _ p3 i2 k3 K4). rewrite <- ar_n. ring. Qed.
Lemma ar_z0 i : (i<12)%nat -> z 0 i = nth i (depart pA (qA*qA)) 0.
Proof. intro Hi. pose proof rA0 as r0. pose proof srA0 as s0. pose proof ar_q as q0. destruct ar_0 as [e1 [e2 [e3 e4]]]. pose proof ar_n as n0. pose proof ar_cs as cs. unfold zz. cbv zeta. replace (rr rA srA*0) with 0 by ring. unfold depart.
 assert (F1: cA*y 0 0%nat+sA*y 0 1%nat = -rA). { unfold cA,sA. replace (-y 0 0%nat/rA*y 0 0%nat+-y 0 1%nat/rA*y 0 1%nat) with (-((y 0 0%nat*y 0 0%nat+y 0 1%nat*y 0 1%nat)/rA)) by (field; lra). rewrite n0. field. lra. }
 assert (F2: -sA*y 0 0%nat+cA*y 0 1%nat = 0) by (unfold cA,sA; field; lra).
 cas i 12%nat; try lia; cbn [nth].
 - rewrite F1. field. lra. - rewrite F2. field. split; lra. - rewrite e1,e2,F1. field. lra. - rewrite e1,e2,F2. field. split; lra.
 - reflexivity. - change (qA/qA = 1). field. exact q0. - rewrite e3,e4. unfold pA. ring. - rewrite e3,e4. replace (srA*(-sA*(-2*y 0 4%nat)+cA*(-2*y 0 5%nat))) with (-2*qA) by (unfold qA; ring). field. exact q0.
 - rewrite ar_y8. field. lra. - rewrite ar_y9. field. lra. - rewrite ar_y10. field. lra. - reflexivity. Qed.
(* le domaine *)
Lemma ar_dom : 3*(pA*pA+qA*qA)<5/2.
Proof. pose proof ar_h as h0. pose proof rA0 as r0. pose proof srA2 as s2. pose proof ar_cs as cs. destruct ar_0 as [e1 [e2 [e3 e4]]]. unfold hA in h0. assert (EU: Uy (y 0) = 5/2/rA) by (unfold Uy; rewrite ar_y8,ar_y9,ar_y10; field; lra).
 assert (ET: T6y (y 0) = 18*(y 0 4%nat*y 0 4%nat+y 0 5%nat*y 0 5%nat)) by (unfold T6y,vp,vq,vr,vs; rewrite e3,e4; ring). assert (EV: pA*pA+qA*qA = rA*(y 0 4%nat*y 0 4%nat+y 0 5%nat*y 0 5%nat)). { unfold pA,qA. transitivity (srA*srA*(cA*cA+sA*sA)*(y 0 4%nat*y 0 4%nat+y 0 5%nat*y 0 5%nat)). ring. rewrite s2,cs. ring. }
 rewrite EU,ET in h0. rewrite EV. set (w := y 0 4%nat*y 0 4%nat+y 0 5%nat*y 0 5%nat) in *. assert (3*w<5/2/rA) by lra. apply (Rmult_lt_compat_r rA) in H0; auto. replace (5/2/rA*rA) with (5/2) in H0 by (field; lra). lra. Qed.
End Arc.
