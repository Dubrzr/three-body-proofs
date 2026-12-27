(* Theoreme : le long du chemin le moins couteux, les trois etoiles ne sont jamais toutes proches (borne qui ne depend que de n). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Euler30 Exis30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Choix30. Open Scope R_scope.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation Dl := (Dl m1 m2 m3). Notation Rr := (Rr m1 m2 m3). Notation Pp := (Pp m1 m2 m3). Notation Mi := (Mi m1 m2 m3).
Lemma Rr_rv x : Rr (rv x) = Rr x. Proof. unfold Taille30.Rr. now rewrite (Kq_ext m1 m2 m3 _ _ (ext10_4 _ _ (rv_10 x))). Qed.
Lemma Pp_rv x : Pp (rv x) = -Pp x. Proof. unfold Taille30.Pp,Base30.Dq,tr. cbn [s1 s2]. unfold vt. simpl Nat.add. cbn [rv]. field. pose proof (Ms0 m1 m2 m3 M1 M2 M3). lra. Qed.
Lemma Dl_rv dl x : Dl dl (rv x) = Dl dl x. Proof. unfold Donnee30.Dl,tr. destruct (s_ext 0 _ _ (ext10_4 _ _ (rv_10 x))) as [_ [_ ->]]. destruct (s_ext 1 _ _ (ext10_4 _ _ (rv_10 x))) as [_ [_ ->]]. now destruct (s_ext 2 _ _ (ext10_4 _ _ (rv_10 x))) as [_ [_ ->]]. Qed.
Lemma sin_nz w : 0<Rabs w<PI -> sin w<>0. Proof. intros [H K] E. unfold Rabs in *. destruct (Rcase_abs w). assert (0<sin (-w)) by (apply sin_gt_0; lra). rewrite sin_neg in H0. lra. assert (0<sin w) by (apply sin_gt_0; lra). lra. Qed.
Theorem pas_triple z1 Th n : rel z1 -> 1<=n -> 0<Rabs (Th/2)<PI -> exists r0 d0, 0<r0 /\ 0<d0<=1 /\ forall dl f A B T S, 0<dl<=d0 -> Mi z1 Th n dl f A B T S -> forall t, 0<=t<=T -> r0<=Rr (f t).
Proof. intros R1 Hn Hw. destruct (demi_faux m1 m2 m3 M1 M2 M3 z1 Th n R1 Hn Hw) as [r1 [e1 [r10 [e10 [r1X H1]]]]]. assert (Hw': 0<Rabs (-Th/2)<PI) by (replace (-Th/2) with (-(Th/2)) by field; now rewrite Rabs_Ropp). destruct (demi_faux m1 m2 m3 M1 M2 M3 (rot Th z1) (-Th) n (rot_rel Th z1 R1) Hn Hw') as [r2 [e2 [r20 [e20 [r2X H2]]]]]. rewrite Kq_rot in r2X by auto.
 destruct (forte_petite m1 m2 m3 M1 M2 M3 z1 Th n (Rmin e1 e2) R1 (sin_nz _ Hw) Hn ltac:(now apply Rmin_glb_lt)) as [d0 [Hd0 Fp]]. exists (Rmin (r1*r1) (r2*r2)),d0. split. apply Rmin_glb_lt; now apply Rmult_lt_0_compat. split; auto. pose proof (Rmin_l (r1*r1) (r2*r2)) as a1. pose proof (Rmin_r (r1*r1) (r2*r2)) as a2. pose proof (Rmin_l e1 e2) as b1. pose proof (Rmin_r e1 e2) as b2.
 intros dl f A B T S Hd H t Ht. apply Rnot_lt_le. intro Neg. assert (Hd1: 0<dl<=1) by lra. pose proof (ABT m1 m2 m3 z1 Th n dl f A B T S H) as AB. assert (dR: forall t, 0<=t<=T -> is_derive (fun t => Rr (f t)) t (-(2*Pp (f t)))) by (intros s Hs; apply (dRr m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S H); lra).
 destruct (continuity_ab_min (fun t => Rr (f t)) 0 T ltac:(lra)) as [ts [Hmin Hts]]. intros s Hs. apply continuity_pt_filterlim. eapply cont_d. now apply dR. pose proof (Hmin t Ht) as mt. cbv beta in mt. pose proof (R_debut m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S H) as r0. pose proof (R_fin m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S H) as rT.
 assert (ts0: 0<ts<T). { split. destruct (Req_dec ts 0) as [z|z]; [rewrite z in mt; lra|lra]. destruct (Req_dec ts T) as [z|z]; [rewrite z in mt; lra|lra]. }
 assert (Pts: Pp (f ts) = 0). { pose proof (fermat (fun t => Rr (f t)) ts _ (Rmin ts (T-ts)) ltac:(apply Rmin_glb_lt; lra) (dR ts ltac:(lra))) as F. assert (-(2*Pp (f ts)) = 0); [|lra]. apply F. intros s Hs. pose proof (Rmin_l ts (T-ts)). pose proof (Rmin_r ts (T-ts)). apply Rabs_lt_between in Hs. apply Hmin. lra. }
 destruct (primL (fun t => Dl dl (f t)) T ltac:(lra)) as [E DE]. { intros s Hs. unfold Donnee30.Dl,tr. assert (Cn: forall e, (e<3)%nat -> continuous (fun t => mu m1 m2 m3 e*(dl*/ns e (f t)^2)) s). { intros e He. destruct (mv_s m1 m2 m3 dl f A B (proj1 H) s e ltac:(lra)) as [D1 D2]. pose proof (mv_n m1 m2 m3 dl f A B s e (proj1 H) ltac:(lra) He) as n0. pose proof (dnr _ _ s _ _ D1 D2 n0) as Dn. fold (ns e (f s)) in Dn. apply ctm. apply continuous_const. apply ctm. apply continuous_const. apply (cti (fun t => ns e (f t)^2)). apply pow_nonzero. lra. apply (continuous_ext (fun t => ns e (f t)*ns e (f t))). intro; eqR; ring. apply ctm; eapply cont_d; exact Dn. } apply ctp; [apply ctp|]; apply Cn; lia. }
 pose proof (Fp dl f A B T S E Hd H DE) as Ee. destruct (Rle_dec (S ts-S 0) (S T-S ts)) as [L|L].
 - pose proof (H1 dl f A B T S ts E Hd1 H ts0 Pts DE ltac:(lra) L). lra.
 - destruct (Mi_rev m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S R1 Hn Hd1 H) as [S' [HR HS]]. pose proof (H2 dl _ _ _ T S' (T-ts) (fun t => -E (T-t)) Hd1 HR ltac:(lra)) as Q. cbv beta in Q. replace (T-(T-ts)) with ts in Q by ring. rewrite Rr_rv in Q. assert (r2*r2<=Rr (f ts)); [|lra]. apply Q.
   + rewrite Pp_rv,Pts. ring.
   + intros s Hs. rewrite Dl_rv. evar_last. apply (is_derive_opp (fun t => E (T-t))). apply (is_derive_comp E (fun t => T-t)). apply DE. lra. auto_derive; auto. unfold opp,scal; simpl; unfold mult; simpl. eqR. ring.
   + replace (T-T) with 0 by ring. rewrite Rminus_0_r. lra.
   + rewrite !HS. replace (T-(T-ts)) with ts by ring. replace (T-T) with 0 by ring. rewrite Rminus_0_r. lra. Qed.
End C.
