(* Tout triangle equilateral, a toute echelle, et les trois faces voisines. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Relie31 Coupe31 Deck31 RotS31 Seg31 Tour31 Cert31 Iso31 Hopf31 Signe31 Pli31 Data31 Lagr31 Angle31 Equi31 Ech31 Choc31 Comp31 Classe31 Lagr33 Angle33 Choc33. Open Scope R_scope.
Definition Lg (m:R) (s:nat->R) (E:vec) := relS E /\ forall k, (k<3)%nat -> nio k E = m*s k.
Definition CL (sY:nat->R) (D:Prop) := exists Mc, 0<=Mc /\ forall dl h m E E2, 0<=dl -> 0<=h -> 0<m -> Lg m s0_ E -> Lg m sY E2 ->
 aS dl h E E2 (kap*(4*xi E E)+Mc*(dl/m+h*m^3)) \/ (D /\ aS dl h E (neg E2) (kap*(4*xi E E)+Mc*(dl/m+h*m^3))).
Lemma nio_echS k c z : 0<=c -> nio k (echS c z) = sqrt c*nio k z. Proof. intro Hc. destruct (echS_nio c z Hc) as [a [b d]]. destruct k as [|[|k]]; auto. Qed.
Lemma hopf3 x y : relS x -> relS y -> (forall k, (k<3)%nat -> nio k x = nio k y) -> exists phi, exS x (rotS phi y).
Proof. intros Rx Ry H. apply hopf; auto; [exact (H 0%nat ltac:(lia))|exact (H 1%nat ltac:(lia))|exact (H 2%nat ltac:(lia))]. Qed.
(* du triangle LL a tous les autres *)
Lemma general GG sY (D:Prop) : relS GG -> (forall k, (k<3)%nat -> nio k GG = mL*sY k) ->
 (exists Mc, 0<=Mc /\ forall dl h psi, 0<=dl -> 0<=h -> aS dl h LL (rotS psi GG) (kap*(4*xi LL LL)+Mc*(dl+h)) \/ (D /\ aS dl h LL (neg (rotS psi GG)) (kap*(4*xi LL LL)+Mc*(dl+h)))) -> CL sY D.
Proof. intros RG NG [m0_ [p K]]. pose proof mL0 as l0. pose proof LL_relS as RL. exists (m0_*(mL+/mL^3)). assert (il: 0</mL^3) by (apply Rinv_0_lt_compat; now apply pow_lt). split. apply Rmult_le_pos; lra. intros dl h m E E2 d0 h0 Hm [RE NE] [RE2 NE2].
 set (g := m/mL). assert (g0: 0<g) by now apply Rdiv_lt_0_compat. set (c := g^2). assert (c0: 0<c) by now apply pow_lt. assert (Sc: sqrt c = g) by (unfold c; apply sqrt_pow2; lra). assert (G: g*mL = m) by (unfold g; field; lra).
 assert (RcL: relS (echS c LL)) by now apply echS_relS. assert (RcG: relS (echS c GG)) by now apply echS_relS.
 destruct (hopf3 E (echS c LL) RE RcL) as [phi Ep]. { intros k Hk. rewrite nio_echS by lra. rewrite Sc,LL_nio,NE by auto. rewrite <- G. ring. }
 destruct (hopf3 E2 (echS c GG) RE2 RcG) as [ph2 Ep2]. { intros k Hk. rewrite nio_echS by lra. rewrite Sc,NG,NE2 by auto. rewrite <- G. ring. }
 set (psi := ph2-phi). assert (XE: xi E E = g*xi LL LL). { rewrite (xi_ext E E (rotS phi (echS c LL)) (rotS phi (echS c LL)) (proj2 Ep) (proj2 Ep)). rewrite rotS_xi,echS_xi,Sc. reflexivity. }
 assert (Rp: relS (rotS psi GG)) by now apply rotS_relS.
 (* le but, tourne et agrandi *)
 assert (But: exS (rotS phi (echS c (rotS psi GG))) E2). { eapply exS_t; [|apply exS_s; exact Ep2]. eapply exS_t. apply rotS_ext. apply (relS_w _ (rotS psi (echS c GG))). now apply echS_relS. now apply rotS_relS. unfold exw. destruct (echS_w c (rotS psi GG)) as [-> [-> [-> ->]]]. destruct (rotS_w psi GG) as [-> [-> [-> ->]]]. destruct (rotS_w psi (echS c GG)) as [-> [-> [-> ->]]]. destruct (echS_w c GG) as [-> [-> [-> ->]]]. repeat split; ring. eapply exS_t. apply rotS_rotS. unfold psi. replace (phi+(ph2-phi)) with ph2 by ring. apply exS_r. }
 assert (Cout: forall C, C = kap*(4*xi LL LL)+m0_*(dl/c+h*c) -> sqrt c*C<=kap*(4*xi E E)+m0_*(mL+/mL^3)*(dl/m+h*m^3)).
 { intros C ->. rewrite Sc,XE. replace (g*(kap*(4*xi LL LL)+m0_*(dl/c+h*c))) with (kap*(4*(g*xi LL LL))+m0_*(g*(dl/c)+h*(g*c))) by ring. apply Rplus_le_compat_l. rewrite Rmult_assoc. apply Rmult_le_compat_l; auto.
   replace (g*(dl/c)) with (mL*(dl/m)). 2:{ unfold c. rewrite <- G. field. split; lra. } replace (g*c) with (/mL^3*m^3). 2:{ unfold c. rewrite <- G. field. lra. }
   assert (Y1: 0<=dl/m) by (apply Rmult_le_pos; [auto|left; now apply Rinv_0_lt_compat]). assert (Y2: 0<=h*m^3) by (apply Rmult_le_pos; [auto|left; now apply pow_lt]). assert (0<=mL*(h*m^3)) by (apply Rmult_le_pos; lra). assert (0<=/mL^3*(dl/m)) by (apply Rmult_le_pos; lra). lra. }
 assert (d1: 0<=dl/c) by (apply Rmult_le_pos; [auto|left; now apply Rinv_0_lt_compat]). assert (h1: 0<=h*c) by (apply Rmult_le_pos; lra).
 assert (Tr: forall Z C, relS Z -> C = kap*(4*xi LL LL)+m0_*(dl/c+h*c) -> aS (dl/c) (h*c) LL Z C -> aS dl h E (rotS phi (echS c Z)) (kap*(4*xi E E)+m0_*(mL+/mL^3)*(dl/m+h*m^3))).
 { intros Z C RZ HC Q. apply (aS_ech c) in Q; auto. replace (c*(dl/c)) with dl in Q by (field; lra). replace (h*c/c) with h in Q by (field; lra). apply (aS_rotS 1 1 1 phi) in Q. eapply aS_ext; [apply exS_s; exact Ep|apply exS_r|]. eapply aS_le; [|exact Q]. now apply Cout. }
 destruct (K (dl/c) (h*c) psi d1 h1) as [Q|[HD Q]].
 - left. eapply aS_ext; [apply exS_r|exact But|]. now apply (Tr _ _ Rp eq_refl).
 - right. split; auto. eapply aS_ext; [apply exS_r| |now apply (Tr _ _ (neg_relS _ Rp) eq_refl)]. eapply exS_t. apply rotS_ext. now apply neg_ech. eapply exS_t; [|apply neg_ext; exact But]. apply relS_w. apply rotS_relS,neg_relS. now apply echS_relS. apply neg_relS,rotS_relS. now apply echS_relS. set (z := echS c (rotS psi GG)). unfold exw. destruct (rotS_w phi (neg z)) as [-> [-> [-> ->]]]. destruct (neg_w z) as [-> [-> [-> ->]]]. destruct (neg_w (rotS phi z)) as [-> [-> [-> ->]]]. destruct (rotS_w phi z) as [-> [-> [-> ->]]]. repeat split; ring. Qed.
Theorem CLa : CL (fun k => -s0_ k) False.
Proof. apply (general (an LL)). apply an_relS,LL_relS. intros k Hk. rewrite an_nio,LL_nio by auto. ring. destruct T2A as [m [p K]]. exists m. split; auto. Qed.
Lemma CLv2 : CL (flip 2 s0_) True.
Proof. apply (general (mi LL)). apply mi_relS,LL_relS. intros k Hk. destruct (mi_nio LL) as [a [b c]]. pose proof (LL_nio k Hk) as l. destruct k as [|[|[|k]]]; [| | |lia]; cbn [nio] in *; unfold flip; cbn [Nat.eqb]; rewrite ?a,?b,?c,l; ring.
 destruct T2V as [m [p K]]. exists m. split; auto. intros dl h psi d0 h0. destruct (K dl h psi d0 h0); [now left|right; auto]. Qed.
(* les autres faces, par la permutation circulaire des etoiles *)
Lemma cyc_Lg m s E : Lg m s E -> Lg m (fun k => match k with 0%nat => s 2%nat | 1%nat => -s 0%nat | _ => -s 1%nat end) (cyc E).
Proof. intros [RE N]. split. now apply cyc_relS. destruct (cyc_nio E) as [a [b c]]. intros k Hk. pose proof (N 0%nat ltac:(lia)) as n0. pose proof (N 1%nat ltac:(lia)) as n1. pose proof (N 2%nat ltac:(lia)) as n2. cbn [nio] in n0,n1,n2. destruct k as [|[|[|k]]]; [| | |lia]; cbn [nio]; rewrite ?a,?b,?c,?n0,?n1,?n2; ring. Qed.
Lemma Lg_ext m s s' E : (forall k, (k<3)%nat -> s k = s' k) -> Lg m s E -> Lg m s' E. Proof. intros H [R N]. split; auto. intros k Hk. rewrite N,H by auto. reflexivity. Qed.
Lemma cyc_xi z : relS z -> xi (cyc z) (cyc z) = xi z z. Proof. intro R. destruct iso_cyc as [_ [_ [H _]]]. now apply H. Qed.
Lemma CLcyc f g : (f<3)%nat -> (forall k, (k<3)%nat -> (fun k => match k with 0%nat => flip g s0_ 2%nat | 1%nat => -flip g s0_ 0%nat | _ => -flip g s0_ 1%nat end) k = flip f s0_ k) -> CL (flip f s0_) True -> CL (flip g s0_) True.
Proof. intros Hf Hs [Mc [M0 K]].
 (* on applique le resultat connu aux images, puis on revient en faisant deux pas de plus *)
 exists Mc. split; auto. intros dl h m E E2 d0 h0 Hm LE LE2. pose proof (proj1 LE) as RE. pose proof (proj1 LE2) as RE2. pose proof (cyc_relS _ RE) as RcE. pose proof (cyc_relS _ RE2) as RcE2.
 assert (L1: Lg m s0_ (cyc E)). { refine (Lg_ext m _ s0_ _ _ (cyc_Lg m s0_ E LE)). intros k Hk. destruct k as [|[|[|k]]]; [| | |lia]; cbn; ring. }
 pose proof (Lg_ext m _ _ _ Hs (cyc_Lg m _ E2 LE2)) as L2. pose proof (K dl h m (cyc E) (cyc E2) d0 h0 Hm L1 L2) as Q. rewrite (cyc_xi E RE) in Q.
 assert (Retour: forall Z c, relS Z -> aS dl h (cyc E) (cyc Z) c -> aS dl h E Z c).
 { intros Z c RZ P. apply (aS_isoS (fun z => cyc (cyc z)) dl h) in P. 2:{ apply (isoS_c cyc cyc); apply iso_cyc. } apply (aS_isoS neg dl h) in P; [|apply iso_neg]. eapply aS_ext; [| |exact P]; (eapply exS_t; [apply neg_ext; now apply cyc3|now apply neg_neg]). }
 destruct Q as [Q|[_ Q]]; [left; now apply Retour|right; split; auto]. apply Retour. now apply neg_relS. eapply aS_ext; [apply exS_r|apply exS_s; now apply neg_cyc|exact Q]. Qed.
Theorem CLv f : (f<3)%nat -> CL (flip f s0_) True.
Proof. intro Hf. assert (C1: CL (flip 1 s0_) True). { apply (CLcyc 2 1); [lia| |exact CLv2]. intros [|[|[|k]]] Hk; [| | |lia]; unfold flip; cbn [Nat.eqb s0_]; ring. } assert (C0: CL (flip 0 s0_) True). { apply (CLcyc 1 0); [lia| |exact C1]. intros [|[|[|k]]] Hk; [| | |lia]; unfold flip; cbn [Nat.eqb s0_]; ring. }
 destruct f as [|[|[|f]]]; [exact C0|exact C1|exact CLv2|lia]. Qed.
