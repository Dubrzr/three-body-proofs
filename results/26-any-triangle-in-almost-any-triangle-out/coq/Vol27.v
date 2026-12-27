(* Le mouvement issu d'un etat x (huit nombres), comme fonction : vol x t i. Existence, unicite, dependance continue, tant que les solutions restent bien separees. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot Prog26 Outil26 Kep Demi Flot26 FlotH Leg27. Import ListNotations. Open Scope R_scope.
Definition x14 (eps m1 m2 m3:R) (x:vec) : vec := fun i => match i with 8%nat => /nr (x 0%nat) (x 1%nat) | 9%nat => /nr (x 2%nat) (x 3%nat) | 10%nat => /nr (x 0%nat-x 2%nat) (x 1%nat-x 3%nat) | 11%nat => eps*m1 | 12%nat => eps*m2 | 13%nat => eps*m3 | _ => x i end.
Lemma x14_8 eps m1 m2 m3 x i : (i<8)%nat -> x14 eps m1 m2 m3 x i = x i. Proof. intro H. do 8 (destruct i as [|i]; [reflexivity|]). lia. Qed.
Definition sep3 (x:vec) := 0<nr (x 0%nat) (x 1%nat) /\ 0<nr (x 2%nat) (x 3%nat) /\ 0<nr (x 0%nat-x 2%nat) (x 1%nat-x 3%nat).
Lemma x14_coh eps m1 m2 m3 x : sep3 x -> Coh (x14 eps m1 m2 m3 x).
Proof. intros [N1 [N2 N3]]. unfold Coh. cbn [x14]. repeat split; now apply inverse'. Qed.
Section V.
Variables m1 m2 m3 eps : R.
Notation e14 := (x14 eps m1 m2 m3).
Definition vol (x:vec) (t:R) (i:nat) : R := iota (fun y => exists h B f, 0<h /\ t<B /\ svq f (-h) B /\ eqd 14 (f 0) (e14 x) /\ y = f t i).
Lemma vol_eq x f h B t i : 0<h -> 0<=t<B -> svq f (-h) B -> eqd 14 (f 0) (e14 x) -> (i<14)%nat -> vol x t i = f t i.
Proof. intros Hh Ht S E Hi. set (phi := fun y => exists h B f, 0<h /\ t<B /\ svq f (-h) B /\ eqd 14 (f 0) (e14 x) /\ y = f t i).
 assert (U: forall y y', phi y -> phi y' -> y = y'). { intros y y' [h1 [B1 [g [G1 [G2 [G3 [G4 ->]]]]]]] [h2 [B2 [g' [G1' [G2' [G3' [G4' ->]]]]]]]. set (hh := Rmin h1 h2). set (BB := Rmin B1 B2). assert (h0: 0<hh) by now apply Rmin_glb_lt. assert (b0: t<BB) by now apply Rmin_glb_lt. pose proof (Rmin_l h1 h2) as q1. pose proof (Rmin_r h1 h2) as q2. pose proof (Rmin_l B1 B2) as q3. pose proof (Rmin_r B1 B2) as q4. fold hh in q1,q2. fold BB in q3,q4. clearbody hh BB.
   apply (sv_u 14 p_pl oq_ Oq_ Oqo Pq_ g g' (-hh) BB 0); auto; try lra. eapply sv_inc; [| |exact G3]; lra. eapply sv_inc; [| |exact G3']; lra. intros j Hj. rewrite (G4 j Hj). symmetry. now apply G4'. }
 assert (P: phi (f t i)) by (exists h,B,f; split; [auto|split; [lra|split; [auto|split; [auto|reflexivity]]]]). apply (U (vol x t i) (f t i)); auto. change (phi (iota phi)). apply (iota_correct (V:=R_CompleteNormedModule) phi). exists (f t i). split. exact P. intros y Hy. now apply U. Qed.
Lemma sol_v f h B : 0<h -> 0<B -> svq f (-h) B -> Coh (f 0) -> (f 0 11%nat = eps*m1 /\ f 0 12%nat = eps*m2 /\ f 0 13%nat = eps*m3) -> SolV m1 m2 m3 eps B f.
Proof. intros Hh HB S C G. apply (av m1 m2 m3 eps f (-h) B); auto. lra. Qed.
Lemma e14_m x : e14 x 11%nat = eps*m1 /\ e14 x 12%nat = eps*m2 /\ e14 x 13%nat = eps*m3. Proof. repeat split. Qed.
Lemma dep_ x f : eqd 14 (f 0) (e14 x) -> sep3 x -> Coh (f 0) /\ (f 0 11%nat = eps*m1 /\ f 0 12%nat = eps*m2 /\ f 0 13%nat = eps*m3) /\ (forall i, (i<8)%nat -> f 0 i = x i).
Proof. intros E S. split; [|split]. pose proof (x14_coh eps m1 m2 m3 x S) as C. unfold Coh in *. rewrite !E by lia. exact C. rewrite !E by lia. apply e14_m. intros i Hi. rewrite E by lia. now apply x14_8. Qed.
(* un ensemble de departs dont les mouvements restent bien separes jusqu'au temps H *)
Section In.
Variables (c K H:R) (In:vec->Prop). Hypotheses (c0 : 0<c) (K0 : 0<=K) (H0 : 0<H) (e0 : 0<=eps) (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Hypothesis No : forall x, In x -> c<=nr (x 0%nat) (x 1%nat) /\ c<=nr (x 2%nat) (x 3%nat) /\ c<=nr (x 0%nat-x 2%nat) (x 1%nat-x 3%nat) /\ forall i, (i<8)%nat -> Rabs (x i)<=K.
Hypothesis Av : forall x, In x -> forall T0 f, T0<=H -> SolV m1 m2 m3 eps T0 f -> (forall i, (i<8)%nat -> f 0 i = x i) -> BorneV c K T0 f.
Definition Mv := K*(1+H)+K+/c+eps*(m1+m2+m3).
Lemma Mv0 : 0<=K*(1+H) /\ 0</c /\ 0<=eps*(m1+m2+m3) /\ 0<=Mv.
Proof. assert (0<=K*(1+H)) by (apply Rmult_le_pos; lra). assert (0</c) by now apply Rinv_0_lt_compat. assert (0<=eps*(m1+m2+m3)) by (apply Rmult_le_pos; lra). unfold Mv. lra. Qed.
Lemma in_sep x : In x -> sep3 x. Proof. intro I. destruct (No x I) as [N1 [N2 [N3 _]]]. unfold sep3. lra. Qed.
Lemma ic r : c<=r -> Rabs (/r)<=/c. Proof. intro Hr. rewrite Rabs_right. apply Rinv_le_contravar; auto. apply Rle_ge,Rlt_le,Rinv_0_lt_compat. lra. Qed.
Lemma em i : (11<=i<14)%nat -> forall x, Rabs (e14 x i)<=eps*(m1+m2+m3).
Proof. intros Hi x. assert (i=11\/i=12\/i=13)%nat as [->|[->| ->]] by lia; cbn [x14]; rewrite Rabs_right; try (apply Rle_ge,Rmult_le_pos; lra); apply Rmult_le_compat_l; lra. Qed.
Lemma e14_b x i : In x -> (i<14)%nat -> Rabs (e14 x i)<=Mv.
Proof. intros I Hi. destruct (No x I) as [N1 [N2 [N3 N4]]]. destruct Mv0 as [a [b [c' d]]]. unfold Mv. destruct (Nat.lt_ge_cases i 8) as [L|L]. rewrite x14_8 by auto. specialize (N4 i L). lra. destruct (Nat.lt_ge_cases i 11) as [L1|L1]. assert (Rabs (e14 x i)<=/c); [|lra]. assert (i=8\/i=9\/i=10)%nat as [->|[->| ->]] by lia; cbn [x14]; now apply ic. pose proof (em i ltac:(lia) x). lra. Qed.
Lemma apv x f h B : In x -> 0<h -> 0<B<=H -> svq f (-h) B -> eqd 14 (f 0) (e14 x) -> SolV m1 m2 m3 eps B f /\ BorneV c K B f /\ forall t, 0<=t<B -> forall i, (i<14)%nat -> Rabs (f t i)<=Mv.
Proof. intros I Hh HB S E. destruct (dep_ x f E (in_sep x I)) as [C [G D]]. assert (SO: SolV m1 m2 m3 eps B f) by (apply (sol_v f h B); auto; lra). split; auto. assert (BO: BorneV c K B f) by (apply (Av x I); auto; lra). split; auto.
 intros t Ht i Hi. destruct (BO t Ht) as [[b1 [b2 [b3 _]]] [b4 b5]]. destruct Mv0 as [a [b [c' d]]]. assert (Hab: -h<0<B) by lra. assert (Ht': -h<t<B) by lra. destruct (nq f (-h) B S Hab C t Ht') as [[Na Ka] [[Nb Kb] [Ns Ks]]]. assert (ct: c<=c*(1+t)) by nra. unfold Mv.
 destruct (Nat.lt_ge_cases i 4) as [L|L]. specialize (b4 i L). assert (K*(1+t)<=K*(1+H)) by (apply Rmult_le_compat_l; lra). lra. destruct (Nat.lt_ge_cases i 8) as [L1|L1]. specialize (b5 i ltac:(lia)). lra. destruct (Nat.lt_ge_cases i 11) as [L2|L2].
 - assert (Rabs (f t i)<=/c); [|lra]. assert (i=8\/i=9\/i=10)%nat as [->|[->| ->]] by lia; rewrite ?Ka,?Kb,?Ks; apply ic; lra.
 - rewrite (mst f (-h) B S Hab t i Ht') by lia. rewrite E by auto. pose proof (em i ltac:(lia) x). lra. Qed.
Theorem vol_ex : exists h, 0<h /\ forall x, In x -> exists f, svq f (-h) H /\ eqd 14 (f 0) (e14 x) /\ (forall t, 0<=t<H -> forall i, (i<14)%nat -> vol x t i = f t i).
Proof. destruct Mv0 as [_ [_ [_ Mp]]]. destruct (existe_H 14 p_pl oq_ Oq_ Oqo Pq_ Mv Mp) as [h [h0 Ex]]. exists h. split; auto. intros x I. destruct (Ex (e14 x) H H0) as [f [S E]]. intros i Hi. now apply e14_b.
 - intros f A B HAB HB S E t Ht i Hi. apply (apv x f (-A) B I); auto; try lra. now rewrite Ropp_involutive.
 - exists f. split; auto. split; auto. intros t Ht i Hi. now apply (vol_eq x f h H). Qed.
Theorem vol_lip T : 0<T<H -> exists L, 0<=L /\ forall x y D, In x -> In y -> 0<=D -> (forall i, (i<8)%nat -> Rabs (x i-y i)<=D) -> forall t, 0<=t<=T -> forall i, (i<14)%nat -> Rabs (vol x t i-vol y t i)<=L*D.
Proof. intro HT. destruct Mv0 as [_ [ic0 [_ Mp]]]. destruct (lip_H 14 p_pl oq_ Oq_ Oqo Mv T Mp ltac:(lra)) as [L [L0 HL]]. destruct vol_ex as [h [h0 Ex]]. set (C := 1+4*(/c*/c)). assert (icc: 0</c*/c) by now apply Rmult_lt_0_compat. exists (L*C). split. apply Rmult_le_pos; unfold C; lra. intros x y D Ix Iy D0 HD t Ht i Hi.
 destruct (Ex x Ix) as [f [Sf [Ef Vf]]]. destruct (Ex y Iy) as [g [Sg [Eg Vg]]]. rewrite Vf,Vg by (auto; lra). rewrite Rmult_assoc. apply (HL f g (-h) H (C*D)); auto; try lra. intros s Hs j Hj. split; [apply (apv x f h H)|apply (apv y g h H)]; auto; lra. apply Rmult_le_pos; unfold C; lra.
 intros j Hj. rewrite Ef,Eg by auto. assert (Cd: D<=C*D) by (unfold C; nra). destruct (No x Ix) as [X1 [X2 [X3 _]]]. destruct (No y Iy) as [Y1 [Y2 [Y3 _]]].
 assert (Iv: forall a b a' b' d, c<=nr a b -> c<=nr a' b' -> Rabs (a-a')<=d -> Rabs (b-b')<=d -> Rabs (/nr a b-/nr a' b')<=2*d*(/c*/c)). { intros a b a' b' d N1 N2 A1 A2. replace (/nr a b-/nr a' b') with (-(nr a b-nr a' b')*(/nr a b*/nr a' b')) by (field; lra). apply abm. rewrite Rabs_Ropp. eapply Rle_trans. apply nr_ec. eapply Rle_trans. apply nr_s. lra. apply abm; now apply ic. }
 destruct (Nat.lt_ge_cases j 8) as [L1|L1]. rewrite !x14_8 by auto. specialize (HD j L1). lra. pose proof (HD 0%nat ltac:(lia)) as D0_. pose proof (HD 1%nat ltac:(lia)) as D1_. pose proof (HD 2%nat ltac:(lia)) as D2_. pose proof (HD 3%nat ltac:(lia)) as D3_.
 destruct (Nat.lt_ge_cases j 11) as [L2|L2]. 2: { assert (j=11\/j=12\/j=13)%nat as [->|[->| ->]] by lia; cbn [x14]; rewrite Rminus_diag_eq,Rabs_R0 by auto; apply Rmult_le_pos; unfold C; lra. }
 assert (Dd: 0<=D*(/c*/c)) by (apply Rmult_le_pos; lra). assert (Cd2: C*D = D+4*(D*(/c*/c))) by (unfold C; ring). rewrite Cd2. assert (j=8\/j=9\/j=10)%nat as [->|[->| ->]] by lia; cbn [x14]. eapply Rle_trans. apply (Iv _ _ _ _ D); auto. lra. eapply Rle_trans. apply (Iv _ _ _ _ D); auto. lra.
 eapply Rle_trans. apply (Iv _ _ _ _ (2*D)); auto. replace (x 0%nat-x 2%nat-(y 0%nat-y 2%nat)) with ((x 0%nat-y 0%nat)+-(x 2%nat-y 2%nat)) by ring. replace (2*D) with (D+D) by ring. apply ab2; auto. now rewrite Rabs_Ropp. replace (x 1%nat-x 3%nat-(y 1%nat-y 3%nat)) with ((x 1%nat-y 1%nat)+-(x 3%nat-y 3%nat)) by ring. replace (2*D) with (D+D) by ring. apply ab2; auto. now rewrite Rabs_Ropp. lra. Qed.
End In.
End V.
