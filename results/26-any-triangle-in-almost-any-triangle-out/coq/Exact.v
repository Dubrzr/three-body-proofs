(* Un mouvement pour tous les temps, qui arrive et repart avec exactement les vitesses voulues, a une rotation et un agrandissement pres.
   a = q1-q2, b = q3-q2, w = a', u = b' ; eps est la taille de l'attraction. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot Prog26 Outil26 Kep Passage26 Demi Flot26 Fam26 Milieu Cote Cote2 Miranda Croix Croix2. Import ListNotations. Open Scope R_scope.
Definition Glob (m1 m2 m3 eps E:R) (a1 a2 b1 b2 w1 w2 u1 u2:R->R) := forall t,
 (0<nr (a1 t) (a2 t) /\ 0<nr (b1 t) (b2 t) /\ 0<nr (a1 t-b1 t) (a2 t-b2 t)) /\
 (is_derive a1 t (w1 t) /\ is_derive a2 t (w2 t) /\ is_derive b1 t (u1 t) /\ is_derive b2 t (u2 t)) /\
 (is_derive w1 t (eps*(-(m1+m2)*(a1 t/nr (a1 t) (a2 t)^3)-m3*((a1 t-b1 t)/nr (a1 t-b1 t) (a2 t-b2 t)^3)-m3*(b1 t/nr (b1 t) (b2 t)^3))) /\
  is_derive w2 t (eps*(-(m1+m2)*(a2 t/nr (a1 t) (a2 t)^3)-m3*((a2 t-b2 t)/nr (a1 t-b1 t) (a2 t-b2 t)^3)-m3*(b2 t/nr (b1 t) (b2 t)^3))) /\
  is_derive u1 t (eps*(-(m2+m3)*(b1 t/nr (b1 t) (b2 t)^3)+(m1*((a1 t-b1 t)/nr (a1 t-b1 t) (a2 t-b2 t)^3)-m1*(a1 t/nr (a1 t) (a2 t)^3)))) /\
  is_derive u2 t (eps*(-(m2+m3)*(b2 t/nr (b1 t) (b2 t)^3)+(m1*((a2 t-b2 t)/nr (a1 t-b1 t) (a2 t-b2 t)^3)-m1*(a2 t/nr (a1 t) (a2 t)^3))))) /\
 kin m1 m2 m3 (w1 t) (w2 t) (u1 t) (u2 t)-2*eps*(m1*m2/nr (a1 t) (a2 t)+m2*m3/nr (b1 t) (b2 t)+m1*m3/nr (a1 t-b1 t) (a2 t-b2 t)) = E.
(* s = 1 : l'avenir ; s = -1 : le passe *)
Definition Tend (g g':R->R) s l := forall h, 0<h -> exists T, forall t, T<=t -> Rabs (g' (s*t)-l)<=h /\ Rabs (g (s*t)/(s*t)-l)<=h.
Section Fl.
Variables m1 m2 m3 eps c K : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3) (He : 0<eps) (Hc : 0<c) (HK : 0<=K).
Variable Fam : R->R->R->R->R->R->Prop.
Hypothesis No : forall P1 P2 W1 W2 be be', Fam P1 P2 W1 W2 be be' -> 0<nr (W1-eps*be'*W2) (W2+eps*be'*W1) /\ 0<nr (-P1-eps*be*P2) (-P2+eps*be*P1) /\ 0<nr (W1-eps*be'*W2-(-P1-eps*be*P2)) (W2+eps*be'*W1-(-P2+eps*be*P1)).
Hypothesis Av : forall P1 P2 W1 W2 be be', Fam P1 P2 W1 W2 be be' -> forall T0 a1 a2 b1 b2 w1 w2 u1 u2, Sol m1 m2 m3 eps T0 a1 a2 b1 b2 w1 w2 u1 u2 -> Dep eps P1 P2 W1 W2 be be' a1 a2 b1 b2 w1 w2 u1 u2 -> Borne c K T0 a1 a2 b1 b2 w1 w2 u1 u2 /\ Taux K T0 w1 w2 u1 u2.
Hypothesis Pa : forall P1 P2 W1 W2 be be', Fam P1 P2 W1 W2 be be' -> forall T0 a1 a2 b1 b2 w1 w2 u1 u2, Sol m3 m2 m1 eps T0 a1 a2 b1 b2 w1 w2 u1 u2 -> Dep eps (-W1) (-W2) (-P1) (-P2) (-be') (-be) a1 a2 b1 b2 w1 w2 u1 u2 -> Borne c K T0 a1 a2 b1 b2 w1 w2 u1 u2 /\ Taux K T0 w1 w2 u1 u2.
Notation InvF := (Inv m1 m2 m3 eps Fam).
Lemma glob x : InvF x -> Glob m1 m2 m3 eps (Hq m1 m2 m3 eps x) (fun t => mo x t 0%nat) (fun t => mo x t 1%nat) (fun t => mo x t 2%nat) (fun t => mo x t 3%nat) (fun t => mo x t 4%nat) (fun t => mo x t 5%nat) (fun t => mo x t 6%nat) (fun t => mo x t 7%nat).
Proof. intros I t. destruct (mo_dist m1 m2 m3 eps c K Hc HK Fam No Av Pa x t I) as [N1 [N2 [N3 _]]]. destruct (mo_k m1 m2 m3 eps c K Hc HK Fam No Av Pa x t I) as [k8 [k9 [k10 [g1 [g2 g3]]]]]. pose proof (fun i Hi => mo_d m1 m2 m3 eps c K Hc HK Fam No Av Pa x t i I Hi) as D.
 assert (p1: 0<nr (mo x t 0%nat) (mo x t 1%nat)) by lra. assert (p2: 0<nr (mo x t 2%nat) (mo x t 3%nat)) by lra. assert (p3: 0<nr (mo x t 0%nat-mo x t 2%nat) (mo x t 1%nat-mo x t 3%nat)) by lra.
 split. auto. split. { split; [|split; [|split]]. exact (D 0%nat ltac:(lia)). exact (D 1%nat ltac:(lia)). exact (D 2%nat ltac:(lia)). exact (D 3%nat ltac:(lia)). } split.
 - pose proof (D 4%nat ltac:(lia)) as D4. pose proof (D 5%nat ltac:(lia)) as D5. pose proof (D 6%nat ltac:(lia)) as D6. pose proof (D 7%nat ltac:(lia)) as D7. cbn [dq] in D4,D5,D6,D7. rewrite g1,g2,g3 in D4,D5,D6,D7. repeat rewrite (cub _ _ _ p1 k8) in D4,D5,D6,D7. repeat rewrite (cub _ _ _ p2 k9) in D4,D5,D6,D7. repeat rewrite (cub _ _ _ p3 k10) in D4,D5,D6,D7.
   assert (Ev: forall (g:R->R) s (l l':R), l = l' -> is_derive g s l -> is_derive g s l') by (intros; subst; auto).
   split; [|split; [|split]]; [eapply Ev; [|exact D4]|eapply Ev; [|exact D5]|eapply Ev; [|exact D6]|eapply Ev; [|exact D7]]; unfold Rdiv; ring.
 - rewrite <- (Hq_c m1 m2 m3 eps c K M1 M2 M3 Hc HK Fam No Av Pa x t I). unfold Hq. rewrite k8,k9,k10. unfold Rdiv. ring. Qed.
Lemma tend x i : InvF x -> (i<4)%nat -> Tend (fun t => mo x t i) (fun t => mo x t (i+4)%nat) 1 (vf x (i+4)%nat) /\ Tend (fun t => mo x t i) (fun t => mo x t (i+4)%nat) (-1) (vp x (i+4)%nat).
Proof. intros I Hi. assert (Dc: forall h, 0<h -> exists T, 2<=T /\ forall t, T<=t -> K/t<=h). { intros h Hh. exists (2+K/h). assert (0<=K/h) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; auto]). split. lra. intros t Ht. apply Rmult_le_reg_r with t. lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. apply Rle_trans with (h*(2+K/h)). replace (h*(2+K/h)) with (2*h+K) by (field; lra). lra. apply Rmult_le_compat_l; lra. }
 split; intros h Hh; destruct (Dc h Hh) as [T1 [T2 H1]].
 - destruct (pos_f m1 m2 m3 eps c K Hc HK Fam No Av Pa x i I Hi h Hh) as [T3 [T4 H2]]. exists (Rmax T1 T3). intros t Ht. pose proof (Rmax_l T1 T3). pose proof (Rmax_r T1 T3). rewrite Rmult_1_l. split; [|apply H2; lra]. rewrite Rabs_minus_sym. eapply Rle_trans; [|apply (H1 t); lra]. apply (vf_ m1 m2 m3 eps c K Hc HK Fam No Av Pa x t); auto. lra. lia.
 - destruct (pos_p m1 m2 m3 eps c K Hc HK Fam No Av Pa x i I Hi h Hh) as [T3 [T4 H2]]. exists (Rmax T1 T3). intros t Ht. pose proof (Rmax_l T1 T3). pose proof (Rmax_r T1 T3). replace (-1*t) with (-t) by ring. split; [|apply H2; lra]. rewrite Rabs_minus_sym. eapply Rle_trans; [|apply (H1 t); lra]. apply (vp_ m1 m2 m3 eps c K Hc HK Fam No Av Pa x t); auto. lra. lia. Qed.
End Fl.
Section Ex.
Variables m1 m2 m3 sg X0 Y0 l1 l2 D0 : R.
Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3) (Hsg : sg = 1 \/ sg = -1) (Hb : bon m1 m2 m3 X0 Y0) (L1 : l1<>0) (L2 : l2<>0) (HD : 0<D0).
Notation MM := (m1+m2+m3).
Notation P10 := (Px m1 m2 m3 X0 Y0). Notation P20 := (Py m1 m2 m3 sg X0 Y0). Notation W10 := (Wx m1 m2 m3 X0 Y0). Notation W20 := (Wy m1 m2 m3 sg X0 Y0). Notation r10 := (r1 m1 m2 m3 X0 Y0). Notation r20 := (r2 m1 m2 m3 sg X0 Y0).
Hypothesis GeoF : forall t, 0<=t -> 8*D0*(1+t)<=nr (al1 m2 m3 P10 P20 W10 l2 t) (al2 m2 m3 P10 P20 W20 l2 t) /\ 8*D0*(1+t)<=nr (al1 m2 m3 P10 P20 W10 l2 t-bl1 m2 m3 P10 P20 l2 t) (al2 m2 m3 P10 P20 W20 l2 t-bl2 m2 m3 P10 P20 l2 t).
Hypothesis GeoP : forall t, 0<=t -> 8*D0*(1+t)<=nr (al1 m2 m1 (-W10) (-W20) (-P10) l1 t) (al2 m2 m1 (-W10) (-W20) (-P20) l1 t) /\ 8*D0*(1+t)<=nr (al1 m2 m1 (-W10) (-W20) (-P10) l1 t-bl1 m2 m1 (-W10) (-W20) l1 t) (al2 m2 m1 (-W10) (-W20) (-P20) l1 t-bl2 m2 m1 (-W10) (-W20) l1 t).
Notation aF1 := (Z1 (m2+m3) P10 P20 l2). Notation aF2 := (Z2 (m2+m3) P10 P20 l2). Notation aP1 := (Z1 (m2+m1) (-W10) (-W20) l1). Notation aP2 := (Z2 (m2+m1) (-W10) (-W20) l1).
Notation kPF := (m2*m3/(m2+m3)). Notation kVF := (m1*MM/(m2+m3)). Notation kPP := (m1*m2/(m2+m1)). Notation kVP := (m3*MM/(m2+m1)).
Definition wB1 := MM/(m2+m3)*sqrt Y0+m3/(m2+m3)*aF1. Definition wB2 := m3/(m2+m3)*aF2. Definition uB1 := aF1. Definition uB2 := aF2.
Definition wA1 := -aP1. Definition wA2 := -aP2. Definition uA1 := MM/(m2+m1)*r10-m1/(m2+m1)*aP1. Definition uA2 := MM/(m2+m1)*r20-m1/(m2+m1)*aP2.
Theorem exact_rel : exists eps E c s c' s' a1 a2 b1 b2 w1 w2 u1 u2, (0<eps /\ 0<E /\ c^2+s^2 = 1 /\ c'^2+s'^2 = 1) /\ Glob m1 m2 m3 eps E a1 a2 b1 b2 w1 w2 u1 u2 /\
 (Tend a1 w1 1 (sqrt E*(c*wB1-s*wB2)) /\ Tend a2 w2 1 (sqrt E*(s*wB1+c*wB2)) /\ Tend b1 u1 1 (sqrt E*(c*uB1-s*uB2)) /\ Tend b2 u2 1 (sqrt E*(s*uB1+c*uB2))) /\
 (Tend a1 w1 (-1) (sqrt E*(c'*wA1-s'*wA2)) /\ Tend a2 w2 (-1) (sqrt E*(s'*wA1+c'*wA2)) /\ Tend b1 u1 (-1) (sqrt E*(c'*uA1-s'*uA2)) /\ Tend b2 u2 (-1) (sqrt E*(s'*uA1+c'*uA2))).
Proof. destruct (reglage m1 m2 m3 sg X0 Y0 l1 l2 D0 M1 M2 M3 Hsg Hb L1 L2 HD GeoF GeoP) as [S1 [S2 [k [db [de [CF [CP [et [eps [c0 [K [[k0 [db0 [de0 [CF0 [CP0 [et0 [ep0 [Hc HK]]]]]]]] [[et1 [et2 et3]] [[BF BP] [Bo [No [Av [Pa [Av2 Pa2]]]]]]]]]]]]]]]]]]].
 destruct (annule m1 m2 m3 sg X0 Y0 l1 l2 M1 M2 M3 Hsg Hb S1 S2 k db de CF CP et eps c0 K k0 db0 de0 et0 Hc HK et1 et2 et3 BF BP Bo No Av Pa Av2 Pa2) as [x [I [[EF [IF RF]] [EP [IP RP]]]]].
 set (Fam := FamB m1 m2 m3 sg X0 Y0 l1 l2 S1 S2 db k) in *. destruct (energie m1 m2 m3 eps c0 K M1 M2 M3 ep0 Hc HK Fam No Av Pa x I) as [En1 En2]. set (E := Hq m1 m2 m3 eps x) in *.
 rewrite (kin_f m1 m2 m3 M1 M2 M3) in En1. rewrite (kin_p m1 m2 m3 M1 M2 M3) in En2. fold (Vf1 m1 m2 m3 x) (Vf2 m1 m2 m3 x) in En1. fold (Vp1 m1 m2 m3 x) (Vp2 m1 m2 m3 x) in En2.
 destruct (rr m1 m2 m3 sg Hsg _ _ Hb) as [Rq [Sq [sq0 _]]]. assert (Hb' := Hb). destruct Hb' as [HX0 [HY0 _]]. assert (p23: 0<m2*m3) by now apply Rmult_lt_0_compat. assert (p12: 0<m1*m2) by now apply Rmult_lt_0_compat. assert (p1M: 0<m1*MM) by (apply Rmult_lt_0_compat; lra). assert (p3M: 0<m3*MM) by (apply Rmult_lt_0_compat; lra).
 assert (q3_: 0<kPF) by (apply Rdiv_lt_0_compat; lra). assert (q4_: 0<kVF) by (apply Rdiv_lt_0_compat; lra). assert (q5_: 0<kPP) by (apply Rdiv_lt_0_compat; lra). assert (q6_: 0<kVP) by (apply Rdiv_lt_0_compat; lra).
 assert (B1: sqrt Y0^2+0^2 = Y0) by (rewrite <- Sq at 2; ring). assert (B2: (-r10)^2+(-r20)^2 = X0) by (rewrite <- Rq at 3; ring).
 (* l'energie est strictement positive *)
 assert (E0: 0<E). { destruct (Rle_or_lt E 0) as [G|G]; auto. exfalso. rewrite <- En1 in G. pose proof (pow2_ge_0 (vf x 6%nat)). pose proof (pow2_ge_0 (vf x 7%nat)). pose proof (pow2_ge_0 (Vf1 m1 m2 m3 x)). pose proof (pow2_ge_0 (Vf2 m1 m2 m3 x)). assert (0<=kPF*(vf x 6%nat^2+vf x 7%nat^2)) by (apply Rmult_le_pos; lra). assert (0<=kVF*(Vf1 m1 m2 m3 x^2+Vf2 m1 m2 m3 x^2)) by (apply Rmult_le_pos; lra).
   assert (Vz: Vf1 m1 m2 m3 x^2+Vf2 m1 m2 m3 x^2 = 0). { apply Rmult_eq_reg_l with kVF; lra. } assert (V1z: Vf1 m1 m2 m3 x = 0) by (apply Rsqr_0_uniq; unfold Rsqr; lra). assert (V2z: Vf2 m1 m2 m3 x = 0) by (apply Rsqr_0_uniq; unfold Rsqr; lra). unfold rF,re_ in RF. rewrite V1z,V2z in RF. lra. }
 (* les deux formes *)
 assert (nF: kPF*(aF1^2+aF2^2)+kVF*(sqrt Y0^2+0^2) = 1). { rewrite Zn' by lra. rewrite B1. now apply (cote_f m1 m2 m3 sg). }
 assert (nP: kPP*(aP1^2+aP2^2)+kVP*((-r10)^2+(-r20)^2) = 1). { rewrite Zn' by lra. rewrite B2. replace ((-W10)^2+(-W20)^2) with (W10^2+W20^2) by ring. rewrite (Rplus_comm m2 m1). now apply (cote_p m1 m2 m3 sg). }
 unfold eF,ecart in EF. unfold eP,ecart in EP. rewrite En1 in EF. rewrite En2 in EP.
 destruct (forme aF1 aF2 (sqrt Y0) 0 kPF kVF E (vf x 6%nat) (vf x 7%nat) (Vf1 m1 m2 m3 x) (Vf2 m1 m2 m3 x)) as [c [s [Cs [[U1 U2] [V1 V2]]]]]; auto; try lra.
 destruct (forme aP1 aP2 (-r10) (-r20) kPP kVP E (-vp x 4%nat) (-vp x 5%nat) (Vp1 m1 m2 m3 x) (Vp2 m1 m2 m3 x)) as [c' [s' [Cs' [[U1' U2'] [V1' V2']]]]]; auto; try lra.
 exists eps,E,c,s,c',s',(fun t => mo x t 0%nat),(fun t => mo x t 1%nat),(fun t => mo x t 2%nat),(fun t => mo x t 3%nat),(fun t => mo x t 4%nat),(fun t => mo x t 5%nat),(fun t => mo x t 6%nat),(fun t => mo x t 7%nat).
 split. auto. split. now apply (glob m1 m2 m3 eps c0 K M1 M2 M3 Hc HK Fam No Av Pa).
 pose proof (fun i Hi => tend m1 m2 m3 eps c0 K Hc HK Fam No Av Pa x i I Hi) as T. pose proof (T 0%nat ltac:(lia)) as [F0 Q0]. pose proof (T 1%nat ltac:(lia)) as [F1 Q1]. pose proof (T 2%nat ltac:(lia)) as [F2 Q2]. pose proof (T 3%nat ltac:(lia)) as [F3 Q3]. cbn [Nat.add] in *. clear T.
 assert (Ti: forall g g' s l l', l = l' -> Tend g g' s l -> Tend g g' s l') by (intros g g' s0 l l' ->; auto).
 set (sE := sqrt E) in *. unfold Vf1 in V1. unfold Vf2 in V2. unfold Vp1 in V1'. unfold Vp2 in V2'.
 assert (Iv: forall a b v, 0<a -> 0<b -> a/b*v = a/b*v) by reflexivity.
 assert (R1: forall d v u nn X, 0<d -> d/MM*(v-nn*u) = X -> v = MM/d*X+nn*u) by (intros d v u nn X Hd <-; field; lra).
 apply R1 in V1; [|lra]. apply R1 in V2; [|lra]. apply R1 in V1'; [|lra]. apply R1 in V2'; [|lra].
 split; (split; [|split; [|split]]); (eapply Ti; [|eassumption]); unfold wB1,wB2,uB1,uB2,wA1,wA2,uA1,uA2.
 - rewrite V1,U1. ring. - rewrite V2,U2. ring. - rewrite U1. ring. - rewrite U2. ring.
 - lra. - lra. - rewrite U1' in V1'. replace (vp x 6%nat) with (--vp x 6%nat) by ring. rewrite V1'. ring. - rewrite U2' in V2'. replace (vp x 7%nat) with (--vp x 7%nat) by ring. rewrite V2'. ring. Qed.
End Ex.
