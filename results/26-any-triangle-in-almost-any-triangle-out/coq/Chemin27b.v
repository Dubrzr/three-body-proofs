(* L'assemblage : d'un etat du milieu dont la derniere longueur est la bonne, on tire une arrivee exacte et un depart exact pour toutes les formes d'un petit ouvert tout pres de la forme voulue. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Kep Couvre Fam26 Cote2 Milieu Vol27 Leg27 Reg27 Fut27 Outil27 Rebond27 Pas27 Pas27b Base27 Suite27 Chaine27 Vise27 Joint27 Viser27 Chemin27. Import ListNotations. Open Scope R_scope.
Lemma ct_el k : forall C P Q z, ct C z -> ct P z -> ct Q z -> ct (fun z => el (C z) (P z) (Q z) k) z.
Proof. induction k as [|k IH]; intros C P Q z HC HP HQ. exact HP. cbn [el]. apply (IH C Q (fun z => 2*C z*Q z-P z)); auto. apply ct_minus; auto. apply ct_mult; auto. apply ct_mult; auto. apply ct_c. Qed.
Lemma ct_tous (g:nat->(nat->R)->R) z N : (forall k, (k<=N)%nat -> ct (g k) z /\ 0<g k z) -> exists r, 0<r /\ forall z', (forall i, (i<4)%nat -> Rabs (z' i-z i)<=r) -> forall k, (k<=N)%nat -> 0<g k z'.
Proof. induction N as [|N IH]; intro H.
 - destruct (H 0%nat (le_n 0)) as [C P]. destruct (C (g 0%nat z/2) ltac:(lra)) as [r [r0 Hr]]. exists r. split; auto. intros z' Hz k Hk. assert (k=0%nat) by lia. subst. specialize (Hr z' Hz). apply ab_ in Hr. lra.
 - destruct IH as [r1 [R1 H1]]. intros k Hk. apply H. lia. destruct (H (S N) (le_n _)) as [C P]. destruct (C (g (S N) z/2) ltac:(lra)) as [r2 [R2 H2]]. exists (Rmin r1 r2). pose proof (Rmin_l r1 r2). pose proof (Rmin_r r1 r2). split. now apply Rmin_glb_lt. intros z' Hz k Hk. destruct (Nat.eq_dec k (S N)) as [->|Nk].
   + specialize (H2 z' ltac:(intros i Hi; specialize (Hz i Hi); lra)). apply ab_ in H2. lra. + apply (H1 z'). intros i Hi. specialize (Hz i Hi). lra. lia. Qed.
Lemma voisin I a b0 n e : 0<a -> 0<b0 -> pos (cq I a b0) a b0 (S n) -> ((0<n)%nat -> 0<cq I a b0) -> 0<e -> exists r, 0<r /\ forall b, Rabs (b-b0)<=r -> 0<b /\ pos (cq I a b) a b (S n) /\ ((0<n)%nat -> 0<cq I a b) /\ Rabs (el (cq I a b) a b (S n)^2-el (cq I a b0) a b0 (S n)^2)<=e.
Proof. intros a0 b00 P Hc He. set (z0 := fun _:nat => b0). assert (CB: ct (fun z => z 0%nat) z0) by (apply ct_p; lia). assert (CC: ct (fun z => cq I a (z 0%nat)) z0). { unfold cq. apply (ct_div (fun z => a^2+z 0%nat^2-I) (fun z => 2*a*z 0%nat)). unfold z0. apply Rmult_integral_contrapositive_currified; lra. apply ct_minus; [|apply ct_c]. apply ct_plus; [apply ct_c|]. now apply (ct_sq (fun z => z 0%nat)). apply ct_mult; auto. apply ct_c. }
 assert (CE: forall k, ct (fun z => el (cq I a (z 0%nat)) a (z 0%nat) k) z0) by (intro k; apply (ct_el k (fun z => cq I a (z 0%nat)) (fun _ => a) (fun z => z 0%nat)); auto; apply ct_c).
 destruct (ct_tous (fun k z => el (cq I a (z 0%nat)) a (z 0%nat) k) z0 (S n)) as [r1 [R1 H1]]. { intros k Hk. split. apply CE. apply P. auto. }
 assert (C2: exists r2, 0<r2 /\ forall b, Rabs (b-b0)<=r2 -> (0<n)%nat -> 0<cq I a b). { destruct (Nat.eq_dec n 0) as [->|N]. exists 1. split. lra. intros; lia. specialize (Hc ltac:(lia)). destruct (CC (cq I a b0/2) ltac:(lra)) as [r2 [R2 H2]]. exists r2. split; auto. intros b Hb _. specialize (H2 (fun _ => b) (fun i _ => Hb)). unfold z0 in H2. apply ab_ in H2. lra. } destruct C2 as [r2 [R2 H2]].
 destruct (ct_sq _ _ (CE (S n)) e He) as [r3 [R3 H3]]. exists (Rmin r1 (Rmin r2 r3)). pose proof (Rmin_l r1 (Rmin r2 r3)). pose proof (Rmin_r r1 (Rmin r2 r3)). pose proof (Rmin_l r2 r3). pose proof (Rmin_r r2 r3). split. repeat apply Rmin_glb_lt; auto. intros b Hb.
 assert (P': pos (cq I a b) a b (S n)) by (intros k Hk; apply (H1 (fun _ => b)); auto; intros i _; unfold z0; lra). split. apply (P' 1%nat). lia. split; auto. split. apply H2. lra. apply (H3 (fun _ => b)). intros i _. unfold z0. lra. Qed.
Section Lem.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation MM := (m1+m2+m3). Notation I0 := (MM/(m1*m3)).
Lemma I00 : 0<m1*m3 /\ 0<I0. Proof. assert (0<m1*m3) by now apply Rmult_lt_0_compat. split; auto. apply Rdiv_lt_0_compat; lra. Qed.
Lemma abc_of w1 w2 p1 p2 a b : kin m1 m2 m3 w1 w2 p1 p2 = 1 -> (w1^2+w2^2)*(m2+m3) = m3*a^2 -> (p1^2+p2^2)*(m1+m2) = m1*b^2 -> 0<a -> 0<b -> abc m1 m2 m3 w1 w2 p1 p2 a b (cq I0 a b).
Proof. intros K A B a0 b0. destruct I00 as [i0 _]. split; auto. split; auto. transitivity ((a^2+b^2-I0)/2). 2: { unfold cq. field. repeat split; lra. }
 assert (E: kin m1 m2 m3 w1 w2 p1 p2 = (m1*((w1^2+w2^2)*(m2+m3))+m3*((p1^2+p2^2)*(m1+m2))-2*m1*m3*(w1*p1+w2*p2))/MM) by (unfold kin; field; lra). rewrite K,A,B in E.
 assert (E': MM = m1*(m3*a^2)+m3*(m1*b^2)-2*m1*m3*(w1*p1+w2*p2)) by (apply Rmult_eq_reg_r with (/MM); [|assert (0</MM) by (apply Rinv_0_lt_compat; lra); lra]; rewrite Rinv_r by lra; exact E). apply Rmult_eq_reg_l with (2*(m1*m3)); [|lra]. transitivity (m1*(m3*a^2)+m3*(m1*b^2)-MM). lra. field. lra. Qed.
Lemma abc_I w1 w2 p1 p2 a b c : kin m1 m2 m3 w1 w2 p1 p2 = 1 -> abc m1 m2 m3 w1 w2 p1 p2 a b c -> a^2+b^2-2*c*a*b = I0.
Proof. intros K H. pose proof (kin_abc _ _ _ _ _ _ _ _ _ _ M1 M2 M3 H) as E. rewrite K in E. destruct I00 as [i0 _]. apply Rmult_eq_reg_l with (m1*m3/MM). rewrite <- E. field. repeat split; lra. assert (0<m1*m3/MM) by (apply Rdiv_lt_0_compat; lra). lra. Qed.
Lemma abc_c w1 w2 p1 p2 a b c : 0<a -> 0<b -> abc m1 m2 m3 w1 w2 p1 p2 a b c -> c<1.
Proof. intros a0 b0 [A [B C]]. assert (ab0: 0<a*b) by now apply Rmult_lt_0_compat. destruct I00 as [i0 _]. assert (S: (w1*p1+w2*p2)^2<=(w1^2+w2^2)*(p1^2+p2^2)) by (pose proof (pow2_ge_0 (w1*p2-w2*p1)); lra). assert (S2: (w1^2+w2^2)*(p1^2+p2^2)*((m2+m3)*(m1+m2)) = m1*m3*(a*b)^2) by (transitivity (((w1^2+w2^2)*(m2+m3))*((p1^2+p2^2)*(m1+m2))); [ring|rewrite A,B; ring]). rewrite C in S.
 apply Rnot_le_lt. intro G. assert (G1: a*b<=a*b*c) by (rewrite <- (Rmult_1_r (a*b)) at 1; apply Rmult_le_compat_l; lra). assert (G2: (a*b)^2<=(a*b*c)^2) by (apply pow_incr; lra). assert (P: 0<(a*b)^2) by now apply pow_lt. assert (Q: 0<(m2+m3)*(m1+m2)) by (apply Rmult_lt_0_compat; lra). assert (L: (a*b)^2*((m2+m3)*(m1+m2))<=m1*m3*(a*b)^2) by (rewrite <- S2; apply Rmult_le_compat_r; lra). assert (0<(a*b)^2*(m2*MM)) by (apply Rmult_lt_0_compat; auto; apply Rmult_lt_0_compat; lra). lra. Qed.
(* les vitesses de l'etat st, en fonction de X et de Y *)
Lemma st_kin sg X Y : (sg=1\/sg=-1) -> bon m1 m2 m3 X Y -> kin m1 m2 m3 (Wx m1 m2 m3 X Y) (Wy m1 m2 m3 sg X Y) (Px m1 m2 m3 X Y) (Py m1 m2 m3 sg X Y) = 1 /\ n2 m3 m2 m1 (fin (rev (st m1 m2 m3 sg X Y))) = X /\ kT m3 m2 m1 (fin (rev (st m1 m2 m3 sg X Y))) = 1.
Proof. intros Hs Hb. destruct (rr m1 m2 m3 sg Hs X Y Hb) as [R1 [R2 [R3 R4]]]. destruct (centre_f m1 m2 m3 sg M1 M2 M3 X Y) as [F1 F2]. destruct (centre_p m1 m2 m3 sg M1 M2 M3 X Y) as [G1 G2]. pose proof (cote_f m1 m2 m3 sg M1 M2 M3 Hs X Y Hb) as E1. pose proof (cote_p m1 m2 m3 sg M1 M2 M3 Hs X Y Hb) as E2.
 set (v := fun i:nat => match i with 0%nat => Wx m1 m2 m3 X Y | 1%nat => Wy m1 m2 m3 sg X Y | 2%nat => Px m1 m2 m3 X Y | _ => Py m1 m2 m3 sg X Y end).
 assert (N: n2 m3 m2 m1 (fin (rev (st m1 m2 m3 sg X Y))) = X). { unfold n2,va,fin,st. cbn [Nat.add rev ide]. transitivity (r1 m1 m2 m3 X Y^2+r2 m1 m2 m3 sg X Y^2); [|exact R1]. rewrite <- G1,<- G2. field. lra. } split; [|split; auto].
 - change (kin m1 m2 m3 (Wx m1 m2 m3 X Y) (Wy m1 m2 m3 sg X Y) (Px m1 m2 m3 X Y) (Py m1 m2 m3 sg X Y)) with (kT m1 m2 m3 v). rewrite (kin_n m1 m2 m3 M1 M2 M3). assert (Nv: n2 m1 m2 m3 v = Y). { unfold n2,va,v. rewrite F1,F2. transitivity (sqrt Y*sqrt Y); [ring|exact R2]. } rewrite Nv. exact E1.
 - rewrite (kin_n m3 m2 m1 M3 M2 M1),N. unfold fin,st. cbn [Nat.add rev ide]. eapply eq_trans; [|exact E2]. field. lra. Qed.
End Lem.
