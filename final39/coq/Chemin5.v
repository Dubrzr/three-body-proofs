(* D'un depart ferme au mouvement des trois etoiles : apres un temps D > 0, les trois etoiles sont de nouveau a l'arret. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality ClassicalChoice. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Long2 Orb2 Geo2 Nomb2 Exist2 Dep2 Etats2 Inv2 Rel2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pas3b Pas3ok Chaine3 Fin3 Serie Alg Subst Subst2 Etat Kam1 Kam2 An Germ FlotA FlotB Racine Fin4 Kamap Reel Arr Arr2 Arr3 Depart3 Vol Temps Carte4 Carte5 Simi Semb Zero Arcm Demi. 
Require Import Chemin Kam5. Import ListNotations. Open Scope R_scope.
Section G.
Variables (Q:R->vec)(T:R)(p pT:vec). Hypothesis O : orbite etat_0 Q T p pT. Hypothesis Ap : 0<a1f (full pT).
Variables (r:R)(z:vec->R->vec)(y:vec->vec)(w:vec->R->vec)(b:vec->vec)(eta e':R).
Hypotheses (r0:0<r)(e0:0<eta)(e1:0<e')(Hy:forall i, (i<11)%nat -> An (fun X => y X i))(Hy0:forall i, (i<11)%nat -> y z0 i = full pT i)(Hb:forall i, (i<13)%nat -> An (fun X => b X i))(Hb0:forall i, (i<13)%nat -> b z0 i = bas pT i).
Hypothesis H : forall X, bv X r -> (solB (z X) (-eta) (T+eta) /\ (forall i, (i<11)%nat -> z X 0 i = full (st p X) i) /\ (forall i, (i<11)%nat -> z X T i = y X i) /\ forall u i, 0<=u<=T -> (i<11)%nat -> Rabs (z X u i-Q u i)<=1) /\
  (forall t, -e'<t<31/32+e' -> forall i, (i<13)%nat -> is_derive (fun t => w X t i) t (cfin (w X t) i)) /\ (forall i, (i<13)%nat -> w X 0 i = wi (y X) i) /\ (forall i, (i<13)%nat -> w X (31/32) i = b X i) /\ (forall u i, 0<=u<=31/32 -> (i<13)%nat -> Rabs (w X u i-bas pT i)<=1).
Hypothesis Nd : 23-15*out (b z0) 0%nat<>0.
Theorem chemin5 v e : bili (Phie v e) -> bili (Psie v e) -> exists eps0 Mf, 0<eps0 /\ forall zz_ eps, 0<eps<=eps0 -> perio (Pe v (Pp b) e) eps zz_ -> exists h D, (forall B, solB h (-B) B) /\ (forall i, (i<11)%nat -> h 0 i = full (st p (Phie v e (repos zz_))) i) /\ (forall t i, (i<11)%nat -> Rabs (h t i)<=Mf) /\ 0<D /\ forall i, (i<11)%nat -> h D i = trv (h D) i.
Proof. intros B1 B2. destruct (demi Q T p pT O Ap r z y w b eta e' r0 e0 e1 Hy Hy0 H) as [s0 [M [dl [s0p [M0 [dl0 HD]]]]]]. destruct (bili_b _ B1) as [K1 [q1 [K1p [q1p [_ BP]]]]]. destruct B2 as [_ [K2 [q2 [K2p [q2p LP]]]]].
 destruct (Pp_an Q T p pT O b Hb Hb0) as [PA _]. pose proof (E0n Q T p pT O) as En0. set (E0 := En (full p)) in *.
 destruct (min_n (fun j s => forall X, bv X s -> Rabs (Pp b X j)<=q2) 4) as [s1 [s1p PS]]. { intros k u u' Hu Hs X B. apply Hs. now apply (bv_le X u'). } { intros j Hj. destruct (PA j) as [A Z]. destruct (An_pet _ 0 A Z q2 q2p) as [u [u0 Hu]]. exists u. split; auto. intros X B. specialize (Hu X B). now rewrite Rminus_0_r in Hu. }
 set (nd := 23-15*out (b z0) 0%nat) in *. assert (ndp: 0<Rabs nd) by now apply Rabs_pos_lt.
 destruct (An_pet _ _ (out_an Q T p pT O b Hb Hb0 0%nat) eq_refl (Rabs nd/30) ltac:(lra)) as [s2 [s2p ND]].
 assert (Ez: En (full (st p z0)) = E0) by (apply En_ext; intros i Hi; now apply (full_z0 Q T p pT O)). destruct (An_pet _ E0 (En_an Q T p pT O) Ez (-E0/2) ltac:(lra)) as [s3 [s3p EN]].
 set (s := Rmin (Rmin s0 s1) (Rmin s2 s3)). assert (ls: s<=s0 /\ s<=s1 /\ s<=s2 /\ s<=s3). { unfold s. pose proof (Rmin_l (Rmin s0 s1) (Rmin s2 s3)). pose proof (Rmin_r (Rmin s0 s1) (Rmin s2 s3)). pose proof (Rmin_l s0 s1). pose proof (Rmin_r s0 s1). pose proof (Rmin_l s2 s3). pose proof (Rmin_r s2 s3). repeat split; lra. }
 assert (sp: 0<s) by (unfold s; repeat apply Rmin_glb_lt; auto). destruct ls as [l0 [l1 [l2 l3]]]. assert (sk: 0<s/K1) by (apply Rdiv_lt_0_compat; auto).
 exists (Rmin q1 (s/K1)),(16*M). split. now apply Rmin_glb_lt. intros zz_ eps [ep el] [N_ [Y [N1_ [Y0 [YN_ HY]]]]]. pose proof (Rmin_l q1 (s/K1)) as m1. pose proof (Rmin_r q1 (s/K1)) as m2.
 set (X := fun n => Phie v e (Y n)). assert (KE: K1*eps<=s). { apply Rle_trans with (K1*(s/K1)). apply Rmult_le_compat_l; lra. right. field. lra. }
 assert (BX: forall n, bv (X n) s). { intros n i. destruct (Nat.lt_ge_cases i 4) as [h|h]. eapply Rle_trans; [apply (BP (Y n) eps)|exact KE]; auto. lra. intros k Hk. exact (proj1 (HY n k Hk)). unfold X. rewrite Phie_4 by auto. rewrite Rabs_R0. lra. }
 assert (BX': forall n, bv (mir (X n)) s) by (intro n; apply mir_bv, BX). assert (BL: forall Z u, s<=u -> bv Z s -> bv Z u) by (intros Z u Hu HZ; now apply (bv_le Z s)).
 (* egalite des nombres d'arrivee *)
 assert (Oz: forall j, (2<=j<4)%nat -> out (b z0) j = 0). { intros j Hj. assert (V: forall i, (4<=i<8)%nat -> b z0 i = 0). { intros i Hi. rewrite Hb0 by lia. unfold bas. rewrite wi_lt by lia. rewrite full_lt by lia. exact (oRT _ _ _ _ _ O i Hi). } cas j 4%nat; try lia; unfold out; rewrite (V 4%nat),(V 5%nat) by lia; ring. }
 assert (EQ_: forall n j, (j<4)%nat -> out (b (mir (X (Datatypes.S n)))) j = out (trv (b (X n))) j).
 { intros n. assert (EP: forall i, (i<4)%nat -> Pp b (mir (X (Datatypes.S n))) i = mir (Pp b (X n)) i).
   { intros i Hi. apply Rminus_diag_uniq. assert (Q0: Rabs (Pp b (mir (X (Datatypes.S n))) i-mir (Pp b (X n)) i)<=K2*0).
     { apply (LP (Pp b (mir (X (Datatypes.S n)))) (mir (Pp b (X n))) 0); auto; try lra. - intros k Hk. apply PS; auto. - intros k Hk. unfold mir. rewrite Rabs_mult. replace (Rabs (sig k)) with 1. rewrite Rmult_1_l. apply PS; auto. unfold sig. destruct (k<?2)%nat; unfold Rabs; destruct (Rcase_abs _); lra.
       - intros k Hk. rewrite Psie_mir. pose proof (proj2 (HY n k Hk)) as h. unfold Pe in h. rewrite Phie_mir in h. fold (X (Datatypes.S n)) (X n) in h. rewrite h. unfold mir at 1. replace (sig k*Psie v e (Pp b (X n)) k-sig k*Psie v e (Pp b (X n)) k) with 0 by ring. rewrite Rabs_R0. lra. }
     rewrite Rmult_0_r in Q0. pose proof (Rabs_pos (Pp b (mir (X (Datatypes.S n))) i-mir (Pp b (X n)) i)). apply Rabs_eq_0. lra. }
   assert (T4: forall Z j, (j<4)%nat -> (forall i, (4<=i)%nat -> Z i = 0) -> Pp b Z j = out (b Z) j-out (b z0) j). { intros Z j Hj Z4. unfold Pp. replace (Nat.ltb j 4) with true by (symmetry; now apply Nat.ltb_lt). now rewrite tr_4. }
   assert (X4: forall m i, (4<=i)%nat -> X m i = 0) by (intros m i Hi; unfold X; now apply Phie_4). assert (X4': forall m i, (4<=i)%nat -> mir (X m) i = 0) by (intros m i Hi; unfold mir; rewrite X4 by auto; ring).
   intros j Hj. specialize (EP j Hj). unfold mir at 2 in EP. rewrite !T4 in EP by auto. rewrite out_trv by auto. destruct (Nat.lt_ge_cases j 2) as [h|h]. replace (Nat.ltb j 2) with true by (symmetry; now apply Nat.ltb_lt). unfold sig in EP. replace (j<?2)%nat with true in EP by (symmetry; now apply Nat.ltb_lt). lra.
   replace (Nat.ltb j 2) with false by (symmetry; now apply Nat.ltb_ge). unfold sig in EP. replace (j<?2)%nat with false in EP by (symmetry; now apply Nat.ltb_ge). rewrite Oz in EP by lia. lra. }
 (* les similitudes entre arrivees *)
 assert (SM: forall n, exists g:grp, okg g /\ forall i, (i<11)%nat -> b (mir (X (Datatypes.S n))) i = ag g (trv (b (X n))) i).
 { intro n. destruct (HD (X n) (BL _ _ l0 (BX n))) as [D1 [_ [_ [G1' [S1' [L1' _]]]]]]. destruct (HD (mir (X (Datatypes.S n))) (BL _ _ l0 (BX' (Datatypes.S n)))) as [D2 [_ [_ [G2' [S2' [L2' _]]]]]].
   assert (Z1: sgf (trv (b (X n))) = 0) by (rewrite sg_trv,S1'; ring). assert (Z2: Lq (trv (b (X n))) = 0) by (rewrite L_trv',L1'; ring). destruct (semblables (trv (b (X n))) (b (mir (X (Datatypes.S n)))) (bon_trv _ G1') G2' Z1 S2' Z2 L2') as [mu [c [sn [mup [cs HS]]]]]. intros j Hj. symmetry. now apply EQ_. { rewrite out_trv by lia. cbn [Nat.ltb Nat.leb]. rewrite Rmult_1_l. pose proof (ND (X n) (BL _ _ l2 (BX n))) as h. intro Z. apply Rabs_le_between in h. unfold nd in ndp,h. unfold Rabs in ndp,h. destruct (Rcase_abs (23-15*out (b z0) 0%nat)); lra. }
   exists (mu,c,sn). split. split; auto. exact HS. }
 apply choice in SM as [h Hh].
 assert (AA: forall n, exists D, dl<=D /\ Arcm M D (full (st p (X n))) (b (X n))). { intro n. destruct (HD (X n) (BL _ _ l0 (BX n))) as [D1 [a1 [a2 _]]]. now exists D1. }
 assert (AB: forall n, exists D, dl<=D /\ Arcm M D (ag (h n) (b (X n))) (full (st p (X (Datatypes.S n))))).
 { intro n. destruct (HD (mir (X (Datatypes.S n))) (BL _ _ l0 (BX' (Datatypes.S n)))) as [D1 [a1 [a2 _]]]. exists D1. split; auto. apply Arcm_trv in a2. eapply Arcm_ext; [| |exact a2].
   - intros i Hi. destruct (Hh n) as [ok Hs]. rewrite (trv_ext _ (ag (h n) (trv (b (X n)))) i Hs Hi). unfold ag. rewrite trv_sim. apply simi_ext. intros k Hk. apply trv_trv. - intros i Hi. rewrite (trv_ext _ (trv (full (st p (X (Datatypes.S n))))) i) by (auto; intros; now apply full_mir). apply trv_trv. }
 set (g := fix g (n:nat) : grp := match n with Datatypes.O => (1,1,0) | Datatypes.S n => compi (g n) (h n) end). assert (Gs: forall n, g (Datatypes.S n) = compi (g n) (h n)) by reflexivity.
 assert (OG: forall n, okg (g n)). { induction n as [|n IH]. unfold g,okg; cbn [fst snd]. split; lra. rewrite Gs. apply (compi_ok _ _ IH (proj1 (Hh n))). }
 set (U := fun n => ag (g n) (full (st p (X n)))). set (sc := fun n => fst (fst (g n))).
 assert (EE: forall n, En (U n) = En (U 0%nat)). { induction n as [|n IH]; auto. rewrite <- IH. destruct (AA n) as [D1 [_ a1]]. destruct (AB n) as [D2 [_ a2]]. apply Arcm_En in a1,a2. unfold U. rewrite (En_ag (g n)) by apply OG. rewrite a1. rewrite <- (En_ag (g n)) by apply OG. rewrite (En_ag (g (Datatypes.S n))) by apply OG. rewrite <- a2. rewrite <- En_ag by apply OG. apply En_ext. intros i Hi. rewrite Gs. apply compi_ok. apply OG. apply Hh. }
 assert (SC: forall n, 1/2<=sc n<=2). { intro n. pose proof (EE n) as E. unfold U in E. rewrite !En_ag in E by apply OG. pose proof (EN _ (BL _ _ l3 (BX n))) as h1. pose proof (EN _ (BL _ _ l3 (BX 0%nat))) as h2. apply Rabs_le_between in h1,h2. destruct (OG n) as [gp _]. fold (sc n) in E,gp. change (fst (fst (g 0%nat))) with 1 in E. replace (/(1*1)) with 1 in E by field. rewrite Rmult_1_l in E.
   set (a := En (full (st p (X n)))) in *. set (a0 := En (full (st p (X 0%nat)))) in *. assert (F1_: a = a0*(sc n*sc n)). { rewrite <- E. field. lra. } assert (a0n: a0<0) by lra. assert (H1_: sc n*sc n<=4). { apply Rnot_lt_le. intro N. assert (a0*(sc n*sc n)<=a0*4) by nra. lra. } assert (H2_: 1/4<=sc n*sc n). { apply Rnot_lt_le. intro N. assert (a0*(1/4)<=a0*(sc n*sc n)) by nra. lra. } split; nra. }
 assert (KS: forall n, Ks (sc n)*M<=16*M). { intro n. apply Rmult_le_compat_r; auto. destruct (SC n) as [a1 a2]. unfold Ks. assert (i1: /sc n<=2). { replace 2 with (/(1/2)) by field. apply Rinv_le_contravar; lra. } assert (i2: /(sc n*sc n)<=4). { replace 4 with (/(1/2*(1/2))) by field. apply Rinv_le_contravar. lra. apply Rmult_le_compat; lra. } assert (sc n*sc n<=2*2) by (apply Rmult_le_compat; lra). lra. }
 assert (CB: forall n, 1/8<=cub (sc n)). { intro n. destruct (SC n) as [a1 a2]. unfold cub. replace (1/8) with (1/2*(1/2*(1/2))) by field. apply Rmult_le_compat; try lra. apply Rmult_le_compat; lra. }
 assert (AU: forall n, exists D, dl/8<=D /\ Arcm (16*M) D (U n) (U (Datatypes.S n))).
 { intro n. destruct (AA n) as [D1 [d1 a1]]. destruct (AB n) as [D2 [d2 a2]]. destruct (OG n) as [gp gc]. destruct (OG (Datatypes.S n)) as [gp' gc']. exists (D1*cub (sc n)+D2*cub (sc (Datatypes.S n))). split.
   - pose proof (CB n). pose proof (CB (Datatypes.S n)). assert (dl*(1/8)<=D1*cub (sc n)) by (apply Rmult_le_compat; lra). assert (0<=D2*cub (sc (Datatypes.S n))) by (apply Rmult_le_pos; lra). lra.
   - apply (Arcm_app (16*M) _ _ (U n) (ag (g n) (b (X n)))). + apply (Arcm_le (Ks (sc n)*M)). apply KS. exact (Arcm_sim _ _ _ M D1 _ _ gp gc M0 a1).
     + apply (Arcm_le (Ks (sc (Datatypes.S n))*M)). apply KS. eapply Arcm_ext; [| |exact (Arcm_sim _ _ _ M D2 _ _ gp' gc' M0 a2)]. intros i Hi. fold (ag (g (Datatypes.S n)) (ag (h n) (b (X n))) i). rewrite Gs. apply compi_ok. apply OG. apply Hh. intros i Hi. reflexivity. }
 assert (AN: forall n, exists D, 0<D /\ Arcm (16*M) D (U 0%nat) (U (Datatypes.S n))). { induction n as [|n [D [D0_ HD_]]]. destruct (AU 0%nat) as [D [k1_ k2_]]. exists D. split; [lra|exact k2_]. destruct (AU (Datatypes.S n)) as [D' [k1_ k2_]]. exists (D+D'). split; [lra|]. exact (Arcm_app _ _ _ _ _ _ HD_ k2_). }
 assert (RN: forall i, (i<11)%nat -> U N_ i = trv (U N_) i). { assert (RXN: mir (X N_) = X N_). { unfold X. rewrite <- Phie_mir. f_equal. apply functional_extensionality. exact YN_. } intros i Hi. unfold U,ag. rewrite trv_sim. apply simi_ext. intros k Hk. rewrite <- full_mir by auto. now rewrite RXN. }
 apply choice in AU as [Du HDu]. destruct (infini (16*M) (dl/8) Du U ltac:(lra) HDu) as [f [ee [ee0 [Sf [F0 FB]]]]].
 (* le passe : au depart tout est au repos *)
 assert (RX: mir (X 0%nat) = X 0%nat). { unfold X. rewrite <- Phie_mir. apply functional_extensionality. intro k. unfold Phie. f_equal. assert (E: mir (Y 0%nat) = Y 0%nat). { apply functional_extensionality. intro i. unfold mir. rewrite Y0. destruct i as [|[|i]]; unfold sig,repos; cbn [Nat.ltb Nat.leb]; ring. } now rewrite E. }
 assert (RU: forall i, (i<11)%nat -> f 0 i = trv (f 0) i). { assert (E: forall i, (i<11)%nat -> U 0%nat i = trv (U 0%nat) i). { intros i Hi. unfold U,ag. rewrite trv_sim. apply simi_ext. intros k Hk. rewrite <- full_mir by auto. now rewrite RX. } intros i Hi. rewrite F0 by auto. rewrite E by auto. apply trv_ext; auto. intros k Hk. now rewrite F0. }
 destruct N_ as [|N_]; [lia|]. destruct (AN N_) as [Dn [Dn0 [_ [ga [ea [ea0 [Sa [Ga0 [GaD _]]]]]]]]].
 assert (FD: forall i, (i<11)%nat -> f Dn i = U (Datatypes.S N_) i). { intros i Hi. rewrite <- GaD by auto. set (e_ := Rmin ee ea). assert (e_p: 0<e_) by (unfold e_; now apply Rmin_glb_lt). pose proof (Rmin_l ee ea) as l1_. pose proof (Rmin_r ee ea) as l2_. fold e_ in l1_,l2_. apply (uniB f ga (-e_) (Dn+ea) 0); auto; try lra. eapply solB_inc; [| |exact (Sf (Dn+ea))]; lra. eapply solB_inc; [| |exact Sa]; lra. intros k Hk. rewrite F0,Ga0 by auto. reflexivity. }
 exists (fun t => if Rle_dec t 0 then trv (f (-t)) else f t),Dn. split; [|split; [|split; [|split; [exact Dn0|]]]].
 - intros B t Ht i Hi. set (B' := B+1). assert (Bp: 0<B) by lra. refine (colle_sol (fun t => trv (f (-t))) f 0 (-B) B ee ee0 ltac:(lra) _ _ _ t Ht i Hi). + eapply solB_inc; [| |exact (solB_trv f _ _ (Sf B))]; lra. + eapply solB_inc; [| |exact (Sf B)]; lra. + intros k Hk. rewrite Ropp_0. symmetry. now apply RU.
 - intros i Hi. destruct (Rle_dec 0 0); [|lra]. rewrite Ropp_0. rewrite <- RU by auto. rewrite F0 by auto. unfold U,ag. cbn [g fst snd]. rewrite simi_id by auto. unfold X. f_equal. f_equal. f_equal. apply functional_extensionality. exact Y0.
 - intros t i Hi. destruct (Rle_dec t 0). rewrite trv_abs. apply FB; auto. lra. apply FB; auto. lra.
 - intros i Hi. destruct (Rle_dec Dn 0); [lra|]. rewrite FD by auto. rewrite RN by auto. apply trv_ext; auto. intros k Hk. symmetry. now apply FD. Qed.
End G.
Print Assumptions chemin5.
