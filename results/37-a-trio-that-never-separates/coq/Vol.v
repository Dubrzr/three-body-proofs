(* Pres de l'orbite connue, la position a l'arrivee depend analytiquement du depart. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Long2 Orb2 Geo2 Nomb2 Exist2 Dep2 Etats2 Inv2 Rel2 Prog3 Champ3 Fin3 Serie Alg Subst Subst2 An Germ FlotA FlotB Racine Arr Arr2 Depart3. Import ListNotations. Open Scope R_scope.
Lemma Eo_an i : An (fun X => Eo X i). Proof. unfold Eo. repeat apply An_plus; apply An_scal,An_var. Qed.
Lemma st_an p i : An (fun X => st p X i).
Proof. pose proof Eo_an as H. unfold st,depE. cas i 8%nat; try apply An_cst; [| | | |]; repeat first [apply An_cst|apply H|apply An_mult|apply An_minus|apply An_plus]. Qed.
Lemma Eo_z0 i : Eo z0 i = 0. Proof. unfold Eo,z0. ring. Qed.
Lemma st_z0 p i : p 3%nat = 0 -> (forall i, (4<=i<8)%nat -> p i = 0) -> (i<8)%nat -> st p z0 i = p i.
Proof. intros H3 H Hi. pose proof (H 4%nat ltac:(lia)) as h4. pose proof (H 5%nat ltac:(lia)) as h5. pose proof (H 6%nat ltac:(lia)) as h6. pose proof (H 7%nat ltac:(lia)) as h7. cas i 8%nat; try lia; unfold st,depE; rewrite ?Eo_z0,?H3,?h4,?h5,?h6,?h7; ring. Qed.
Section V.
Variables (Q:R->vec)(T:R)(p pT:vec). Hypothesis O : orbite etat_0 Q T p pT.
Notation p3 := (oy _ _ _ _ _ O). Notation pr := (oRp _ _ _ _ _ O). Notation Np := (oN _ _ _ _ _ O).
Lemma sts i : (i<8)%nat -> st p z0 i = p i. Proof. apply st_z0. exact p3. exact pr. Qed.
Lemma full_an i : (i<11)%nat -> An (fun X => full (st p X) i).
Proof. intro Hi. pose proof (st_an p) as H. destruct Np as [n3 [n2 n1]]. destruct (Nat.lt_ge_cases i 8) as [h|h]. apply (An_ext' (fun X => st p X i)). intro X. now rewrite full_lt. apply H.
 cas i 11%nat; try lia; cbn [full]; apply An_isq.
 - unfold r3. apply An_plus; apply An_mult; apply H. - unfold r3 in *. rewrite !sts by lia. exact n3.
 - unfold r2. apply An_plus; apply An_mult; apply H. - unfold r2 in *. rewrite !sts by lia. exact n2.
 - unfold r1,X1,Y1. apply An_plus; apply An_mult; apply An_plus; apply H. - unfold r1,X1,Y1 in *. rewrite !sts by lia. exact n1. Qed.
Lemma full_z0 i : (i<11)%nat -> full (st p z0) i = full p i. Proof. intro Hi. apply full_ext; auto. exact sts. Qed.
Theorem vol ep : 0<ep -> exists r (z:vec->R->vec) (y:vec->vec) eta, 0<r /\ 0<eta /\ (forall i, (i<11)%nat -> An (fun X => y X i)) /\ (forall i, (i<11)%nat -> y z0 i = full pT i) /\ forall X, bv X r -> solB (z X) (-eta) (T+eta) /\ (forall i, (i<11)%nat -> z X 0 i = full (st p X) i) /\ (forall i, (i<11)%nat -> z X T i = y X i) /\ forall u i, 0<=u<=T -> (i<11)%nat -> Rabs (z X u i-Q u i)<=ep.
Proof. intro Hep. pose proof (oT0 _ _ _ _ _ O) as T0. destruct (flot_an 11 p_base (oo o_base) opB ooB (fun t i _ => Q t i) T 1 (fun X i _ => full (st p X) i) ep) as [r [z [y [eta [r0 [e0 [Hy [Hy0 H]]]]]]]]; auto; try lra.
 - intros t Ht i s Hi. rewrite champ_base by auto. apply (oS _ _ _ _ _ O (-1) (T+1) t Ht i Hi).
 - intros i s Hi. now apply full_an.
 - intros i s Hi. cbv beta. rewrite full_z0 by auto. symmetry. now apply (o0 _ _ _ _ _ O).
 - exists r,(fun X t i => z X t i false),(fun X i => y X i false),eta. split; auto. split; auto. split. intros i Hi. now apply Hy. split. intros i Hi. rewrite (Hy0 i false Hi). now apply (oT _ _ _ _ _ O).
   intros X B. destruct (H X B) as [a1 [a2 [a3 a4]]]. split. now apply sol_comp. split. intros i Hi. exact (a2 i false Hi). split. intros i Hi. exact (a3 i false Hi). intros u i Hu Hi. exact (a4 u i false Hu Hi). Qed.
End V.
