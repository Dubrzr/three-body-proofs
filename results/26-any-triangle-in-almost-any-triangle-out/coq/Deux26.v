(* Deux rencontres successives, pour trois masses quelconques. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Fam26 Milieu Exact Carrefour Triangles Absolu. Open Scope R_scope.
Theorem two_encounters : two_encounters_statement.
Proof. intros m1 m2 m3 h M1 M2 M3 Hh A U B [TA1 [TA2 _]] [TU1 [TU2 _]] [TB1 [TB2 _]] HA HB C0 C1 C2 C3 C4 C5 C6. unfold parallel in *.
 pose proof (TA1 0%nat ltac:(lia)) as a0. pose proof (TA1 1%nat ltac:(lia)) as a1. pose proof (TB1 0%nat ltac:(lia)) as b0. pose proof (TB1 1%nat ltac:(lia)) as b1. pose proof (TU1 0%nat ltac:(lia)) as u0. pose proof (TU1 1%nat ltac:(lia)) as u1.
 rewrite (HA 0%nat ltac:(lia)),(HB 0%nat ltac:(lia)) in *. rewrite (HA 1%nat ltac:(lia)),(HB 1%nat ltac:(lia)) in *.
 assert (Ta: m1*(A 0%nat 0%nat^2+A 0%nat 1%nat^2)+m2*(A 1%nat 0%nat^2+A 1%nat 1%nat^2)+m3*(A 2%nat 0%nat^2+A 2%nat 1%nat^2) = 2*h) by (unfold square in TA2; lra). assert (Tb: m1*(B 0%nat 0%nat^2+B 0%nat 1%nat^2)+m2*(B 1%nat 0%nat^2+B 1%nat 1%nat^2)+m3*(B 2%nat 0%nat^2+B 2%nat 1%nat^2) = 2*h) by (unfold square in TB2; lra).
 assert (Tu: m1*(B 0%nat 0%nat^2+B 0%nat 1%nat^2)+m2*(U 1%nat 0%nat^2+U 1%nat 1%nat^2)+m3*(A 2%nat 0%nat^2+A 2%nat 1%nat^2) = 2*h). { unfold square in TU2. rewrite (HA 0%nat ltac:(lia)),(HB 0%nat ltac:(lia)),(HA 1%nat ltac:(lia)),(HB 1%nat ltac:(lia)) in TU2. lra. }
 clear TA1 TA2 TB1 TB2 TU1 TU2 HA HB. set (E := 2*h) in *. assert (E0: 0<E) by (unfold E; lra).
 set (A00 := A 0%nat 0%nat) in *. set (A01 := A 0%nat 1%nat) in *. set (A10 := A 1%nat 0%nat) in *. set (A11 := A 1%nat 1%nat) in *. set (A20 := A 2%nat 0%nat) in *. set (A21 := A 2%nat 1%nat) in *.
 set (B00 := B 0%nat 0%nat) in *. set (B01 := B 0%nat 1%nat) in *. set (B10 := B 1%nat 0%nat) in *. set (B11 := B 1%nat 1%nat) in *. set (B20 := B 2%nat 0%nat) in *. set (B21 := B 2%nat 1%nat) in *. set (U10 := U 1%nat 0%nat) in *. set (U11 := U 1%nat 1%nat) in *.
 assert (Sl: forall x y z, m1*x+m2*y+m3*z = 0 -> y = -(m1*x+m3*z)/m2) by (intros x y z H; apply Rmult_eq_reg_l with m2; [|lra]; replace (m2*(-(m1*x+m3*z)/m2)) with (-(m1*x+m3*z)) by (field; lra); lra).
 pose proof (Sl _ _ _ a0) as eA1. pose proof (Sl _ _ _ a1) as eA2. pose proof (Sl _ _ _ b0) as eB1. pose proof (Sl _ _ _ b1) as eB2. pose proof (Sl _ _ _ u0) as eU1. pose proof (Sl _ _ _ u1) as eU2.
 set (e := sqrt E). assert (e0: 0<e) by now apply sqrt_lt_R0. assert (ee: e*e = E) by (apply sqrt_sqrt; lra). assert (ie: 0</e) by now apply Rinv_0_lt_compat. set (MM := m1+m2+m3). assert (HM: 0<MM) by (unfold MM; lra).
 assert (Nz: forall x y t k, x<>y -> 0<k -> t = k*(x-y)*(/e*/e) -> t<>0). { intros x y t k Hx Hk -> F. apply Rmult_integral in F. assert (0</e*/e) by now apply Rmult_lt_0_compat. destruct F as [F|F]; [|lra]. apply Rmult_integral in F. destruct F; lra. }
 assert (Nz': forall x y t k, x<>y -> 0<k -> t = k*(y-x)*(/e*/e) -> t<>0) by (intros x y t k Hx Hk Ht; apply (Nz y x t k); auto).
 (* l'energie, vue des paires *)
 assert (Pa: forall x1 x2 y1 y2 z1 z2, m1*x1+m2*y1+m3*z1 = 0 -> m1*x2+m2*y2+m3*z2 = 0 -> m1*(x1^2+x2^2)+m2*(y1^2+y2^2)+m3*(z1^2+z2^2) = E -> (x1-y1)^2+(x2-y2)^2 = (m1+m2)/(m1*m2)*(E-m3*MM/(m1+m2)*(z1^2+z2^2)) /\ (z1-y1)^2+(z2-y2)^2 = (m2+m3)/(m2*m3)*(E-m1*MM/(m2+m3)*(x1^2+x2^2))).
 { intros x1 x2 y1 y2 z1 z2 H1 H2 H3. split.
   - assert (x1 = -(m2*y1+m3*z1)/m1) by (apply Rmult_eq_reg_l with m1; [|lra]; replace (m1*(-(m2*y1+m3*z1)/m1)) with (-(m2*y1+m3*z1)) by (field; lra); lra). assert (x2 = -(m2*y2+m3*z2)/m1) by (apply Rmult_eq_reg_l with m1; [|lra]; replace (m1*(-(m2*y2+m3*z2)/m1)) with (-(m2*y2+m3*z2)) by (field; lra); lra). rewrite <- H3,H,H0. unfold MM. field. repeat split; lra.
   - assert (z1 = -(m1*x1+m2*y1)/m3) by (apply Rmult_eq_reg_l with m3; [|lra]; replace (m3*(-(m1*x1+m2*y1)/m3)) with (-(m1*x1+m2*y1)) by (field; lra); lra). assert (z2 = -(m1*x2+m2*y2)/m3) by (apply Rmult_eq_reg_l with m3; [|lra]; replace (m3*(-(m1*x2+m2*y2)/m3)) with (-(m1*x2+m2*y2)) by (field; lra); lra). rewrite <- H3,H,H0. unfold MM. field. repeat split; lra. }
 destruct (Pa _ _ _ _ _ _ a0 a1 Ta) as [qA _]. destruct (Pa _ _ _ _ _ _ b0 b1 Tb) as [_ qB]. destruct (Pa _ _ _ _ _ _ u0 u1 Tu) as [qU1 qU2]. clear Pa.
 assert (EP1: mP m1 m2 m3 (B00/e) (A20/e) = (A20-U10)/e) by (unfold mP; rewrite eU1; field; lra). assert (EP2: mP m1 m2 m3 (B01/e) (A21/e) = (A21-U11)/e) by (unfold mP; rewrite eU2; field; lra).
 assert (EW1: mW m1 m2 m3 (B00/e) (A20/e) = (B00-U10)/e) by (unfold mW; rewrite eU1; field; lra). assert (EW2: mW m1 m2 m3 (B01/e) (A21/e) = (B01-U11)/e) by (unfold mW; rewrite eU2; field; lra).
 assert (ew1: wB m1 m2 m3 (B00/e) ((B20-B10)/e) = (B00-B10)/e) by (unfold wB; rewrite eB1; field; lra). assert (ew2: wB m1 m2 m3 (B01/e) ((B21-B11)/e) = (B01-B11)/e) by (unfold wB; rewrite eB2; field; lra).
 assert (eu1: uA m1 m2 m3 (A20/e) ((A00-A10)/e) = (A20-A10)/e) by (unfold uA; rewrite eA1; field; lra). assert (eu2: uA m1 m2 m3 (A21/e) ((A01-A11)/e) = (A21-A11)/e) by (unfold uA; rewrite eA2; field; lra).
 destruct (carrefour m1 m2 m3 (B00/e) (B01/e) (A20/e) (A21/e) ((A00-A10)/e) ((A01-A11)/e) ((B20-B10)/e) ((B21-B11)/e) M1 M2 M3) with (g:=1) (E:=E) as [c [t [f1 [f2 [g1 [g2 [f1' [f2' [g1' [g2' [Hc [Gl [[T1 [T2 [T3 T4]]] [T5 [T6 [T7 T8]]]]]]]]]]]]]]]]; rewrite ?EP1,?EP2,?EW1,?EW2,?ew1,?ew2,?eu1,?eu2 in *; try lra.
 - unfold dd. rewrite eU1,eU2 in Tu.
   assert (Q: 2*m1*m3*(B00*A20+B01*A21) = m2*(E-m1*(B00^2+B01^2)-m3*(A20^2+A21^2))-m1^2*(B00^2+B01^2)-m3^2*(A20^2+A21^2)). { rewrite <- Tu. field. lra. }
   transitivity ((2*m1*m3*(B00*A20+B01*A21))/(2*m1*m3*(e*e))). field. repeat split; lra. rewrite Q,<- ee. field. repeat split; lra.
 - apply (Nz _ _ _ (m2/MM) C0). apply Rdiv_lt_0_compat; auto. rewrite eU1,eU2. unfold MM. field. repeat split; lra.
 - transitivity (((A00-A10)^2+(A01-A11)^2)/(e*e)). field. lra. rewrite qA,<- qU1. field. lra.
 - apply (Nz _ _ _ 1 C1). lra. field. lra.
 - transitivity (((B20-B10)^2+(B21-B11)^2)/(e*e)). field. lra. rewrite qB,<- qU2. field. lra.
 - apply (Nz _ _ _ 1 C4). lra. field. lra.
 - apply (Nz _ _ _ 1 C5). lra. field. lra.
 - apply (Nz _ _ _ 1 C6). lra. field. lra.
 - apply (Nz _ _ _ 1 C2). lra. field. lra.
 - apply (Nz _ _ _ 1 C3). lra. field. lra.
 - fold e in T1,T2,T3,T4,T5,T6,T7,T8. destruct (phi_ c t Hc) as [phi [Ec Es]].
   destruct (newton_abs m1 m2 m3 1 E M1 M2 M3 f1 f2 g1 g2 f1' f2' g1' g2' Gl) as [N1 [N2 N3]]. rewrite !Rmult_1_l in N1,N3.
   assert (Ti: forall g g' s l l', l = l' -> Tend g g' s l -> Tend g g' s l') by (intros g1_ g2_ s1 l l' ->; auto).
   exists (mvt m1 m2 m3 f1 f2 g1 g2 f1' f2' g1' g2'),phi. split. exact N1. split. exact N2. split. intro r. rewrite N3. unfold E. field. split.
   + apply (draws_abs m1 m2 m3 M1 M2 M3 f1 f2 g1 g2 f1' f2' g1' g2' (-1) A (or_intror eq_refl)).
     * intros [|[|j]] Hj; [exact a0|exact a1|lia].
     * eapply Ti; [|exact T1]. fold A00 A10. field. lra. * eapply Ti; [|exact T2]. fold A01 A11. field. lra. * eapply Ti; [|exact T3]. fold A20 A10. field. lra. * eapply Ti; [|exact T4]. fold A21 A11. field. lra.
   + apply (draws_abs m1 m2 m3 M1 M2 M3 f1 f2 g1 g2 f1' f2' g1' g2' 1 (turned phi B) (or_introl eq_refl)).
     * intros [|[|j]] Hj; [| |lia]; unfold turned; fold B00 B10 B20 B01 B11 B21. transitivity (cos phi*(m1*B00+m2*B10+m3*B20)-sin phi*(m1*B01+m2*B11+m3*B21)). ring. rewrite b0,b1. ring. transitivity (sin phi*(m1*B00+m2*B10+m3*B20)+cos phi*(m1*B01+m2*B11+m3*B21)). ring. rewrite b0,b1. ring.
     * unfold turned. fold B00 B10 B01 B11. rewrite Ec,Es. eapply Ti; [|exact T5]. field. lra. * unfold turned. fold B00 B10 B01 B11. rewrite Ec,Es. eapply Ti; [|exact T6]. field. lra.
     * unfold turned. fold B20 B10 B21 B11. rewrite Ec,Es. eapply Ti; [|exact T7]. field. lra. * unfold turned. fold B20 B10 B21 B11. rewrite Ec,Es. eapply Ti; [|exact T8]. field. lra. Qed.
