(* Le pas de Pas2 avec des ordres choisis : la preuve de Pasok2 ne depend pas des ordres. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2 Prog3 Pas3. Import ListNotations. Open Scope R_scope.
Section Un.
Variables (N0 N1 K:nat)(s s':etat2)(a:BigZ.t). Hypotheses (W:wf s)(HP2:pas2n N0 N1 K s a = Some s').
Lemma dedans_c : dedans s (vc s).
Proof. intros i Hi. rewrite (ap_ext (mC s) (mC s) _ (fun _ => 0)) by (intros; auto; ring). unfold ap. replace (som 8 (fun j => mC s i j*0)) with 0 by (cbn [som]; ring). rewrite Rabs_R0. apply (w1 s W). Qed.
Theorem pas2n_ok : wf s' /\ (0<zz a)%Z /\
  (forall x, dedans s x -> net x /\ net (Phi a x) /\ arcB (full x) (TT a) (full (Phi a x)) /\ dedans s' (Phi a x) /\ (serre s x -> serre s' (Phi a x))) /\
  (forall x x' v m, dedans s x -> dedans s x' -> suit s (fun k => x k-x' k) v m -> suit s' (fun k => Phi a x k-Phi a x' k) v m) /\
  (forall x d v m, dedans s x -> suit s d v m -> exists d', suit s' d' v m /\ arcU (full x) (ext x x d) (TT a) (full (Phi a x)) (ext (Phi a x) (Phi a x) d')).
Proof. revert HP2. unfold pas2n. cbv zeta. destruct (complet (map ex (cc s))) as [X0|] eqn:E0; [|discriminate]. destruct (runb p_base o_base N0 K a 48 X0) as [V0|] eqn:R0; [|discriminate].
 destruct (complet (boite s)) as [X1|] eqn:E1; [|discriminate]. destruct (bases (boite s) (skipn 8 X1)) as [D|] eqn:ED; [|discriminate]. destruct (runb p_plein o_plein N1 K a 48 (X1++D)) as [V1|] eqn:R1; [|discriminate].
 destruct (BigZ.ltb 0 a && Nat.eqb (length X1) 11 && Nat.eqb (length D) 88 && bonne (finpas s V0 V1)) eqn:T; [|discriminate]. intro Q. apply some_inj in Q. subst s'. rewrite !andb_true_iff in T. destruct T as [[[T1 T2] T3] T4]. apply q_lt0 in T1 as [_ Ha]. apply Nat.eqb_eq in T2,T3.
 pose proof (wf_fin s V0 V1 T4) as Wf'. split; [exact Wf'|]. split; [exact Ha|].
 pose proof (w1 s W) as [Lc _]. assert (Lb: length (boite s) = 8%nat). { unfold boite. rewrite map2_len; auto. rewrite ray_len. rewrite Lc. symmetry. apply forme_ok. apply (w1 s W). }
 assert (LX: length (X1++D) = 99%nat) by (rewrite app_length; lia).
 assert (CX: forall x, dedans s x -> net x /\ forall i, (i<11)%nat -> inb (full x i) (nb i X1)). { intros x Hx. destruct (complet_ok x (boite s) X1 (boite_ok s W x Hx) Lb E1) as [c1 [_ c2]]. auto. }
 assert (DX: forall x x', dedans s x -> dedans s x' -> dansX (X1++D) x x').
 { intros x x' Hx Hx'. destruct (CX x Hx) as [n1 c1]. destruct (CX x' Hx') as [n2 c2]. split; [auto|split; [auto|split]].
   - intros i Hi. rewrite app_nth1 by lia. split; [apply c1|apply c2]; auto. - destruct (bases_ok x x' (boite s) (skipn 8 X1) D) as [_ B]; auto. intros i Hi. split; now apply boite_ok.
     intros i Hi. unfold nb. rewrite <- (firstn_skipn 8 X1) in c1,c2. assert (Lf: length (firstn 8 X1) = 8%nat) by (rewrite firstn_length; lia). pose proof (c1 i ltac:(lia)) as d1. pose proof (c2 i ltac:(lia)) as d2. unfold nb in d1,d2. rewrite app_nth2 in d1,d2 by lia. rewrite Lf in d1,d2. auto.
     intros j k Hj Hk. rewrite app_nth2 by lia. rewrite T2. replace (11+11*j+k-11)%nat with (11*j+k)%nat by lia. now apply B. }
 assert (LV0: length V0 = 11%nat /\ forall i, (i<8)%nat -> inb (Phi a (vc s) i) (nth i V0 b0)).
 { pose proof (dedans_c) as Dc. pose proof (DX _ _ Dc Dc) as Xc. destruct okB as [O1 [O2 O3]]. set (x0 := fun (i:nat) (_:bool) => full (vc s) i).
   destruct (complet_ok (vc s) (map ex (cc s)) X0) as [_ [L0 C0]]; auto. { intros i Hi. unfold nb. rewrite (nth_indep _ b0 (ex 0%bigZ)) by (rewrite map_length; lia). rewrite map_nth. apply ex_ok. } now rewrite map_length.
   destruct (runb_ok p_base o_base 11 N0 K a X0 V0 x0 O1 O2 O3 Ha L0 (fun i t H => C0 i H) R0) as [B0 [L1 C1]]. split; auto. intros i Hi. rewrite <- (Phi_f a N1 K (X1++D) V1 Ha LX R1 _ _ Xc Xc) by lia. eapply inb_eq; [|apply (C1 i false); lia].
   pose proof (sol_Y 11 p_base (oo o_base) opB ooB (HH a) x0 B0 (HH0 a Ha)) as SY. pose proof (sol_comp _ _ _ false SY) as SB. cbv beta in SB. pose proof (HH0 a Ha) as h0.
   replace sig with (TT a/HH a) by (unfold TT; field; lra). apply (uniB _ _ _ _ 0 SB (sol_f a N1 K (X1++D) V1 Ha LX R1 _ _ Xc)); auto; try lia. apply (I0 a Ha). intros j Hj. rewrite (f0 a _ _) by auto. replace (0/HH a) with 0 by (unfold Rdiv; ring). rewrite Y0. reflexivity. apply (IT a Ha). }
 destruct LV0 as [LV0 CV0]. assert (L80: (8<=length V0)%nat) by lia.
 assert (ME: forall M:mat, (forall i j, (i<8)%nat -> (j<8)%nat -> inb (M i j) (nth (11+11*j+i) V1 b0)) -> matE M (colonnes V1)).
 { intros M H. now apply col_ok. }
 assert (AX: forall x x' (M:mat), (forall i, (i<8)%nat -> Phi a x i-Phi a x' i = som 8 (fun j => (x j-x' j)*M i j)) -> forall i, (i<8)%nat -> Phi a x i-Phi a x' i = ap M (fun k => x k-x' k) i). { intros x x' M H i Hi. rewrite H by auto. unfold ap. cbn [som]. ring. }
 split; [|split].
 - intros x Hx. pose proof (DX x x Hx Hx) as X. destruct (CX x Hx) as [Nx _]. split; auto. destruct (Phi_bon a N1 K (X1++D) V1 Ha LX R1 x X) as [Np _]. split; auto. split.
   + destruct (pas_vol a N1 K (X1++D) V1 Ha LX R1 x X) as [f [e [e1 [e2 [e3 e4]]]]]. pose proof (T0 a Ha) as t0. split. lra. exists (fun t => pe (f t) (f t)),e. split; auto. split. now apply pair_sol. split; intros i t Hi; unfold pe; destruct t; auto.
   + split.
     * destruct (pas_dif a N1 K (X1++D) V1 Ha LX R1 x (vc s) (DX _ _ Hx dedans_c) X (DX _ _ dedans_c dedans_c)) as [M [HM HD]]. pose proof (AX x (vc s) M HD) as HD'. intros i Hi.
     pose proof (ecart_ok s V0 V1 Wf' L80 (Phi a (vc s)) CV0 i Hi) as h2.
     rewrite (ap_ext _ (mC (finpas s V0 V1)) _ (fun k => ap M (fun k => x k-vc s k) k+(Phi a (vc s) k-vc (finpas s V0 V1) k))) by (auto; intros j Hj; rewrite <- HD' by auto; ring). rewrite ap_plus. eapply Rle_trans; [apply Rabs_triang|]. pose proof (dedans_d s V0 V1 W Wf' M (ME M HM) (fun k => x k-vc s k) Hx i Hi) as h1. lra.
     * intro Hs. destruct (pas_dif a N1 K (X1++D) V1 Ha LX R1 x (vc s) (DX _ _ Hx dedans_c) X (DX _ _ dedans_c dedans_c)) as [M [HM HD]]. pose proof (AX x (vc s) M HD) as HD'. intros i Hi.
     pose proof (ecart_ok s V0 V1 Wf' L80 (Phi a (vc s)) CV0 i Hi) as h2.
     rewrite (ap_ext _ (mC (finpas s V0 V1)) _ (fun k => ap M (fun k => x k-vc s k) k+(Phi a (vc s) k-vc (finpas s V0 V1) k))) by (auto; intros j Hj; rewrite <- HD' by auto; ring). rewrite ap_plus. eapply Rle_trans; [apply Rabs_triang|]. pose proof (serre_d' s V0 V1 W Wf' M (ME M HM) (fun k => x k-vc s k) Hs i Hi) as h1. lra.
 - intros x x' v m Hx Hx' S. destruct (pas_dif a N1 K (X1++D) V1 Ha LX R1 x x' (DX _ _ Hx Hx') (DX _ _ Hx Hx) (DX _ _ Hx' Hx')) as [M [HM HD]]. pose proof (AX x x' M HD) as HD'.
   destruct (suite_d s V0 V1 W Wf' M (ME M HM) _ v m S) as [m0 [v0 S']]. split; [auto|split; auto]. intros i Hi. rewrite (ap_ext _ (mC (finpas s V0 V1)) _ (ap M (fun k => x k-x' k))) by auto. now apply S'.
 - intros x d v m Hx S. destruct (pas_var a N1 K (X1++D) V1 x Ha LX R1 (DX x x Hx Hx)) as [M [HM [f [e [[e1 [e2 [e3 e4]]] VV]]]]]. destruct (VV d) as [dd [d1 [d2 d3]]]. exists (fun i => som 8 (fun j => d j*M i j)). split.
   + destruct (suite_d s V0 V1 W Wf' M (ME M HM) d v m S) as [m0 [v0 S']]. split; [auto|split; auto]. intros i Hi. rewrite (ap_ext _ (mC (finpas s V0 V1)) _ (ap M d)) by (auto; intros; unfold ap; cbn [som]; ring). now apply S'.
   + pose proof (T0 a Ha) as t0. split. lra. exists (fun t => pu (f t) (f t) (dd t)),e. split; auto. split. now apply sol_pu. split; intros i t Hi; destruct (Nat.lt_ge_cases i 11) as [h|h]; try (rewrite !pu_lt by auto; destruct t; auto); replace i with (11+(i-11))%nat by lia; rewrite !pu_ge; [apply d2|apply d3]; lia. Qed.
End Un.
