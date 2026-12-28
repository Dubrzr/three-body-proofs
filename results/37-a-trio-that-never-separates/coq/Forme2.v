(* Assemblage des etapes d'ordre 2 et 3 : la torsion b est donnee par les formules de Norm. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Subst Subst2 Norm Mots Grando Etape Etape2 Lineaire Base Forme. Import ListNotations. Open Scope C_scope.
Section A.
Variable v : nat->nat->nat->R. Variable P : vec->vec.
Hypotheses (dA:detr (lA v)<>0%R)(dD:detr (lD v)<>0%R)(dAU:detr (mmr (lA v) (UU v))<>0%R)(dCU:detr (mmr (lC v) (UU v))<>0%R)(p1:(0<L1 v)%R)(p2:(0<L2 v)%R)(ps:(0<=dsc Rplus Rminus Rmult IZR (gr v))%R).
Hypothesis HPr : forall i, (i<4)%nat -> EQ 4 (fun X => lr (P X) i) (fun X => lr (lp v X) i+pw 2 (cq2 v i) (lr X)+pw 3 (cq3 v i) (lr X)).
Notation u := (uR v).
Definition nr (k:nat) := forall j w, (j<2)%nat -> length w = k -> let4 w -> reso j w = false -> snd (Cconj (u j)*uwc u w)%C<>0%R.
Hypotheses (N2:nr 2)(N3:nr 3)(N4:nr 4).
Lemma Uc : forall i, (i<2)%nat -> u (2+i)%nat = Cconj (u i). Proof. exact (uR_cj v). Qed.
Lemma U1 : forall i, (i<2)%nat -> Cconj (u i)*u i = 1.
Proof. destruct (cs1 v p1 p2) as [e1 [e2 _]]. intros i Hi. destruct i as [|[|i]]; try lia; unfold uR,u_,Cconj; apply injective_projections; cbn [fst snd Cmult RtoC].
 change (c1 R Rplus Rminus Rmult Rinv sqrt IZR v) with (C1 v). change (s1 R Rplus Rminus Rmult Rinv sqrt IZR v) with (Lineaire.S1 v). lra. ring. change (c2 R Rplus Rminus Rmult Rinv sqrt IZR v) with (C2 v). change (s2 R Rplus Rminus Rmult Rinv sqrt IZR v) with (Lineaire.S2 v). lra. ring. Qed.
Definition F2 := F_ R Rplus Rminus Rmult Rinv sqrt IZR v. Definition G2_ := G_ R Rplus Rminus Rmult Rinv sqrt IZR v. Definition G2 := cx4 (fun j w => RtoC (G2_ j w)).
Definition d1R := d1 R Rplus Rminus Rmult Rinv sqrt IZR v.
Lemma cmcj j c : cm Rplus Rminus Rmult (cj Rminus IZR (u j)) c = Cconj (u j)*c. Proof. now rewrite cj_c. Qed.
Lemma F2_e j w : (j<2)%nat -> F2 j w = RtoC (fst (Cconj (u j)*uwc u w)%C*(snd (Cconj (u j)*hR v j w)%C*/snd (Cconj (u j)*uwc u w)%C)-fst (Cconj (u j)*hR v j w)%C) /\ G2 j w = RtoC (snd (Cconj (u j)*hR v j w)%C*/snd (Cconj (u j)*uwc u w)%C).
Proof. intro Hj. rewrite <- !cmcj. destruct j as [|[|j]]; try lia; split; reflexivity. Qed.
Lemma F2_cj : cjF F2. Proof. intros i w Hi. destruct i as [|[|i]]; try lia; unfold F2,F_,cr,Cconj; cbn [Nat.add fst snd]; f_equal; ring. Qed.
Lemma q0 j w : (j<2)%nat -> length w = 2%nat -> let4 w -> hR v j w+u j*F2 j w-uwc u w*G2 j w = 0.
Proof. intros Hj L W. destruct (F2_e j w Hj) as [-> ->]. assert (R: reso j w = false). { destruct w as [|a [|b [|]]]; try discriminate. inversion W as [|? ? Ha H1]; subst. inversion H1 as [|? ? Hb _]; subst. destruct j as [|[|j]]; try lia; cs4 a; cs4 b; reflexivity. }
 pose proof (homol (u j) (uwc u w) (hR v j w) (U1 j Hj) (N2 j w Hj L W R)) as Q. cbv zeta in Q. exact Q. Qed.
Definition Pa (X:vec) : vec := S1 v (P (S0 v X)). Definition Pb (X:vec) : vec := Ph 2 (fun i w => -G2 i w) (Pa (Ph 2 F2 X)).
Lemma pas2 j : (j<2)%nat -> EQ 4 (fun X => zz (Pb X) j) (fun X => u j*zz X j+pw 3 (d1R j) (zz X)).
Proof. intro Hj. eapply EQ_trans; [exact (etape2 u (hR v) (dR v) F2 G2 Pa F2_cj (cx4_cj _) (base v dA dD dAU dCU p1 p2 ps P HPr) j ltac:(lia))|].
 match goal with |- EQ 4 ?f _ => apply (EQ_ext 4 f f); [auto| |apply EQ_refl] end. intro X. rewrite (pw_ext 2 _ (fun _ => 0) (zz X) (zz X)); [|intros w L W; now apply q0|auto]. rewrite pw_0. replace (u j*zz X j+0) with (u j*zz X j) by ring. f_equal. apply pw_ext'. intro w. destruct j as [|[|j]]; try lia; reflexivity. Qed.
(* etape d'ordre 3 *)
Definition Pc := tour u 3 d1R Pb.
Definition ro3 := ro u d1R.
Lemma pas3 j : (j<2)%nat -> EQ 4 (fun X => zz (Pc X) j) (fun X => u j*zz X j+pw 3 (ro3 j) (zz X)).
Proof. intro Hj. pose proof (etape_r u Uc U1 3 Pb (fun _ _ => 0) d1R ltac:(lia) N3) as T. eapply EQ_trans; [apply T; auto|]. - intros k Hk. eapply EQ_trans; [apply (pas2 k Hk)|]. match goal with |- EQ 4 ?f _ => apply (EQ_ext 4 f f); [auto| |apply EQ_refl] end. intro X. rewrite (pw_0 3). ring.
 - match goal with |- EQ 4 ?f _ => apply (EQ_ext 4 f f); [auto| |apply EQ_refl] end. intro X. rewrite (pw_0 3). unfold ro3. ring. Qed.
Definition bR := b_ R Rplus Rminus Rmult Rinv sqrt IZR v.
Lemma ro3_b j X : (j<2)%nat -> pw 3 (ro3 j) (zz X) = u j*Ci*RtoC (bR j 0%nat*(X 0%nat*X 0%nat+X 2%nat*X 2%nat)+bR j 1%nat*(X 1%nat*X 1%nat+X 3%nat*X 3%nat))*zz X j.
Proof. intro Hj. unfold ro3,ro. rewrite pw_reso by auto. assert (E0: zz X 0%nat*zz X 2%nat = RtoC (X 0%nat*X 0%nat+X 2%nat*X 2%nat)) by (unfold zz; apply injective_projections; cbn; ring). assert (E1: zz X 1%nat*zz X 3%nat = RtoC (X 1%nat*X 1%nat+X 3%nat*X 3%nat)) by (unfold zz; apply injective_projections; cbn; ring). rewrite E0,E1.
 assert (I: forall w, snd (Cconj (u j)*d1R j w) = im R Rplus Rminus Rmult Rinv sqrt IZR v j w) by (intro w; unfold im; rewrite <- cmcj; reflexivity).
 assert (S: forall k, (k<2)%nat -> som3 j k (fun w => u j*(Ci*RtoC (snd (Cconj (u j)*d1R j w)%C))) = u j*(Ci*RtoC (bR j k))). { intros k Hk. unfold som3,bR,b_. destruct (Nat.eqb j k); rewrite !I,!RtoC_plus; ring. }
 rewrite !S by lia. rewrite (RtoC_plus (bR j 0%nat*_) (bR j 1%nat*_)),(RtoC_mult (bR j 0%nat)),(RtoC_mult (bR j 1%nat)). ring. Qed.
End A.
