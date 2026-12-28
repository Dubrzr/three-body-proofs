(* Justesse d'un pas complet, puis de l'enchainement des pas. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2. Import ListNotations. Open Scope R_scope.
Definition suit (s:etat2) (d v:vec) (m:R) := 0<=m /\ (forall i, (i<8)%nat -> Rabs (v i)<=m) /\ forall i, (i<8)%nat -> Rabs (ap (mC s) d i-v i)<=q (cz s)*m.
Definition arcB x T y := arc 11 p_base (oo o_base) (pe x x) T (pe y y).
Definition arcU x d T y d' := arc 22 p_un (oo o_un) (pu x x d) T (pu y y d').
Lemma nb_first i V : (i<8)%nat -> (8<=length V)%nat -> nb i (firstn 8 V) = nth i V b0.
Proof. intros Hi L. unfold nb. rewrite <- (firstn_skipn 8 V) at 2. rewrite app_nth1; auto. rewrite firstn_length. lia. Qed.
Lemma prep_e c B X Y z : ce (prepare c B X Y z) = norme (moinsI (mm (exm B) (tr b0 8 (exm (cC (prepare c B X Y z)))))) /\ cn (prepare c B X Y z) = norme (exm B) /\ cc (prepare c B X Y z) = c /\ cB (prepare c B X Y z) = B /\ cY (prepare c B X Y z) = Y /\ cz (prepare c B X Y z) = z /\ cX (prepare c B X Y z) = X.
Proof. unfold prepare. cbv zeta. set (C := affine B (affine B (invs B))). cbn [ce cC cn cc cB cY cz cX]. auto 10. Qed.
Lemma col_ok V (M:mat) : (forall i j, (i<8)%nat -> (j<8)%nat -> inb (M i j) (nth (11+11*j+i) V b0)) -> matE M (colonnes V).
Proof. intro H. split. unfold colonnes. now rewrite map_length,seq_length. intros i Hi. unfold colonnes. rewrite nl_seq by auto. apply rowE_mk. now rewrite map_length,seq_length. intros j Hj. rewrite nb_seq by auto. now apply H. Qed.
Global Opaque prepare mm tr exm moinsI norme mulu colonnes BigZ.add BigZ.mul.
Definition cp (V0:list bo) := map bm (firstn 8 V0). Definition Bp (s:etat2) (V1:list bo) := map (map bm) (mm (colonnes V1) (tr b0 8 (exm (cB s)))).
Lemma fin_ch s V0 V1 : cc (finpas s V0 V1) = cp V0 /\ cB (finpas s V0 V1) = Bp s V1 /\ cC (finpas s V0 V1) = cC (prepare (cp V0) (Bp s V1) 0%bigZ 0%bigZ 0%bigZ) /\ ce (finpas s V0 V1) = ce (prepare (cp V0) (Bp s V1) 0%bigZ 0%bigZ 0%bigZ) /\ cn (finpas s V0 V1) = cn (prepare (cp V0) (Bp s V1) 0%bigZ 0%bigZ 0%bigZ).
Proof. unfold finpas. cbv zeta. cbn [ce cC cn cc cB cY cz]. unfold cp,Bp. auto 10. Qed.
Lemma wf_fin s V0 V1 : bonne (finpas s V0 V1) = true -> wf (finpas s V0 V1).
Proof. intro H. destruct (fin_ch s V0 V1) as [_ [e1 [e2 [e3 e4]]]]. destruct (prep_e (cp V0) (Bp s V1) 0%bigZ 0%bigZ 0%bigZ) as [p1 [p2 _]]. split; [exact H|]. rewrite e1,e2,e3,e4. auto. Qed.
Section Fin.
Variables (s:etat2)(V0 V1:list bo). Hypotheses (W:wf s)(W':wf (finpas s V0 V1))(L0:(8<=length V0)%nat).
Notation s' := (finpas s V0 V1). Notation Mb := (colonnes V1).
Definition CMb := mm (exm (cC s')) (tr b0 8 Mb). Definition Rb := moinsI (mm CMb (tr b0 8 (exm (cB s)))).
Definition gb := ecart (exm (cC s')) (firstn 8 V0) (map bm (firstn 8 V0)).
Lemma cY' : cY s' = (cY s+mulu (norme Rb) (cY s)+mulu (mulu (norme CMb) (ce s)) (2*mulu (cn s) (cY s))+gb)%bigZ. Proof. unfold gb,Rb,CMb. destruct (fin_ch s V0 V1) as [_ [_ [-> _]]]. unfold finpas. cbv zeta. cbn [cY]. reflexivity. Qed.
Lemma cX' : cX s' = (cX s+mulu (norme Rb) (cX s)+mulu (mulu (norme CMb) (ce s)) (2*mulu (cn s) (cX s))+gb)%bigZ. Proof. unfold gb,Rb,CMb. destruct (fin_ch s V0 V1) as [_ [_ [-> _]]]. unfold finpas. cbv zeta. cbn [cX]. reflexivity. Qed.
Lemma cz' : cz s' = (cz s+mulu (norme Rb) (Un+cz s)+mulu (mulu (norme CMb) (ce s)) (2*mulu (cn s) (Un+cz s)))%bigZ. Proof. unfold gb,Rb,CMb. destruct (fin_ch s V0 V1) as [_ [_ [-> _]]]. unfold finpas. cbv zeta. cbn [cz]. reflexivity. Qed.
Lemma cc' : cc s' = map bm (firstn 8 V0). Proof. apply (fin_ch s V0 V1). Qed.
Section M.
Variable M:mat. Hypothesis HM : matE M Mb.
Lemma ECM : matE (mul8 (mC s') M) CMb. Proof. exact (mm_ok _ _ _ _ (EC s' W') (tr_ok _ _ HM)). Qed.
Lemma ERb : matE (fun i j => mul8 (mul8 (mC s') M) (mB s) i j-(if Nat.eqb i j then 1 else 0)) Rb. Proof. apply moinsI_ok. exact (mm_ok _ _ _ _ ECM (tr_ok _ _ (EB s W))). Qed.
Lemma avance d mu : 0<=mu -> (forall i, (i<8)%nat -> Rabs (ap (mC s) d i)<=mu) -> forall i, (i<8)%nat -> Rabs (ap (mC s') (ap M d) i-ap (mC s) d i)<=(q (norme Rb)+q (norme CMb)*q (ce s)*(2*q (cn s)))*mu.
Proof. intros M0 H i Hi. destruct (decomp s W d mu M0 H) as [_ D]. set (y := ap (mC s) d) in *. set (e := fun k => d k-ap (mB s) y k).
 replace (ap (mC s') (ap M d) i-y i) with (ap (fun i j => mul8 (mul8 (mC s') M) (mB s) i j-(if Nat.eqb i j then 1 else 0)) y i+ap (mul8 (mC s') M) e i).
 - eapply Rle_trans; [apply Rabs_triang|]. pose proof (ap_b _ y mu (q (norme Rb)) i M0 (norme_ok _ _ i ERb Hi) H) as h1. pose proof (n00 s W) as c1. pose proof (e0 s W) as c2. assert (P: 0<=q (ce s)*(2*q (cn s)*mu)) by (apply Rmult_le_pos; auto; apply Rmult_le_pos; auto; lra).
   pose proof (ap_b _ e _ (q (norme CMb)) i P (norme_ok _ _ i ECM Hi) D) as h2. lra.
 - rewrite ap_mI by auto. rewrite <- !ap_comp.
   transitivity (ap (mC s') (fun k => ap M (ap (mB s) y) k+ap M e k) i-y i). rewrite ap_plus. ring. f_equal. apply ap_ext; auto. intros j Hj. rewrite <- ap_plus. apply ap_ext; auto. intros k Hk. unfold e. ring. Qed.
Lemma nR : 0<=q (norme Rb). Proof. eapply norme_pos,ERb. Qed. Lemma nCM : 0<=q (norme CMb). Proof. eapply norme_pos,ECM. Qed.
Lemma maj_mu a mu : 0<=q a -> mu = q a -> (q (norme Rb)+q (norme CMb)*q (ce s)*(2*q (cn s)))*mu<=q (mulu (norme Rb) a)+q (mulu (mulu (norme CMb) (ce s)) (2*mulu (cn s) a)%bigZ).
Proof. intros A0 ->. pose proof nR. pose proof nCM. pose proof (e0 s W). pose proof (n00 s W). pose proof (q_mulu (norme Rb) a) as h1. pose proof (q_mulu (norme CMb) (ce s)) as h2. pose proof (q_mulu (cn s) a) as h3.
 pose proof (q_mule (q (norme CMb)*q (ce s)) (2*(q (cn s)*q a)) (mulu (norme CMb) (ce s)) (2*mulu (cn s) a)%bigZ ltac:(apply Rmult_le_pos; auto) ltac:(apply Rmult_le_pos; [lra|apply Rmult_le_pos; auto]) h2 ltac:(rewrite q_2; lra)) as h4. lra. Qed.
Lemma suite_d d v m : suit s d v m -> suit s' (ap M d) v m.
Proof. intros [M0 [Hv H]]. destruct (w1 s W) as [_ [_ [_ [_ [_ [z0 _]]]]]]. assert (B: forall i, (i<8)%nat -> Rabs (ap (mC s) d i)<=(1+q (cz s))*m). { intros i Hi. replace (ap (mC s) d i) with ((ap (mC s) d i-v i)+v i) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (H i Hi). pose proof (Hv i Hi). lra. }
 split; [auto|split; auto]. intros i Hi. pose proof (avance d ((1+q (cz s))*m) ltac:(apply Rmult_le_pos; lra) B i Hi) as K. replace (ap (mC s') (ap M d) i-v i) with ((ap (mC s') (ap M d) i-ap (mC s) d i)+(ap (mC s) d i-v i)) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (H i Hi) as h.
 assert (E1: 1+q (cz s) = q (Un+cz s)%bigZ) by (rewrite q_add,q_Un; ring). pose proof (maj_mu (Un+cz s)%bigZ (1+q (cz s)) ltac:(rewrite <- E1; lra) E1) as J. rewrite cz',!q_add. set (A := q (norme Rb)+q (norme CMb)*q (ce s)*(2*q (cn s))) in *.
 replace (A*((1+q (cz s))*m)) with (A*(1+q (cz s))*m) in K by ring. pose proof (Rmult_le_compat_r m _ _ M0 J) as J'. rewrite !Rmult_plus_distr_r in *. lra. Qed.
Lemma avance_Y d Y : 0<=q Y -> (forall i, (i<8)%nat -> Rabs (ap (mC s) d i)<=q Y) -> forall i, (i<8)%nat -> Rabs (ap (mC s') (ap M d) i)<=q (Y+mulu (norme Rb) Y+mulu (mulu (norme CMb) (ce s)) (2*mulu (cn s) Y))%bigZ.
Proof. intros y0 H i Hi. pose proof (avance d (q Y) y0 H i Hi) as K. pose proof (maj_mu Y (q Y) y0 eq_refl) as J. replace (ap (mC s') (ap M d) i) with ((ap (mC s') (ap M d) i-ap (mC s) d i)+ap (mC s) d i) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (H i Hi) as h. rewrite !q_add. lra. Qed.
Lemma dedans_d d : (forall i, (i<8)%nat -> Rabs (ap (mC s) d i)<=q (cY s)) -> forall i, (i<8)%nat -> Rabs (ap (mC s') (ap M d) i)<=q (cY s')-q gb.
Proof. intros H i Hi. destruct (w1 s W) as [_ [_ [_ [_ [y0 _]]]]]. pose proof (avance_Y d (cY s) y0 H i Hi) as K. rewrite cY',!q_add. rewrite !q_add in K. lra. Qed.
Lemma serre_d' d : (forall i, (i<8)%nat -> Rabs (ap (mC s) d i)<=q (cX s)) -> forall i, (i<8)%nat -> Rabs (ap (mC s') (ap M d) i)<=q (cX s')-q gb.
Proof. intros H i Hi. destruct (w1 s W) as [_ [_ [_ [_ [_ [_ [y0 _]]]]]]]. pose proof (avance_Y d (cX s) y0 H i Hi) as K. rewrite cX',!q_add. rewrite !q_add in K. lra. Qed.
End M.
Lemma ecart_ok (p:vec) : (forall i, (i<8)%nat -> inb (p i) (nth i V0 b0)) -> forall i, (i<8)%nat -> Rabs (ap (mC s') (fun k => p k-vc s' k) i)<=q gb.
Proof. intros H i Hi. pose proof (EC s' W') as EC'. unfold gb,ecart. set (row := map2 (fun x c => moins Sc x (ex c)) (firstn 8 V0) (map bm (firstn 8 V0))).
 assert (L8: length (firstn 8 V0) = 8%nat) by (rewrite firstn_length; lia).
 assert (R: rowE (fun k => p k-vc s' k) row). { apply rowE_mk. unfold row. rewrite map2_len; rewrite ?map_length; auto. intros j Hj. unfold row,nb. rewrite (map2_nth _ (firstn 8 V0) (map bm (firstn 8 V0)) b0 0%bigZ) by (rewrite ?map_length; lia). apply b_moins. change (nth j (firstn 8 V0) b0) with (nb j (firstn 8 V0)). rewrite nb_first by auto. now apply H. unfold vc. rewrite cc'. apply ex_ok. }
 pose proof (fmax_ok (fun l => ma (dot P Sc l row)) (exm (cC s')) 0%bigZ) as [_ K]. eapply Rle_trans; [|apply (K (nl i (exm (cC s')))); apply nth_In; destruct EC'; lia]. apply ma_ok. apply dot8; auto. now apply EC'. Qed.
End Fin.
Section Un.
Variables (K:nat)(s s':etat2)(a:BigZ.t). Hypotheses (W:wf s)(HP2:pas2 K s a = Some s').
Lemma dedans_c : dedans s (vc s).
Proof. intros i Hi. rewrite (ap_ext (mC s) (mC s) _ (fun _ => 0)) by (intros; auto; ring). unfold ap. replace (som 8 (fun j => mC s i j*0)) with 0 by (cbn [som]; ring). rewrite Rabs_R0. apply (w1 s W). Qed.
Theorem pas2_ok : wf s' /\ (0<zz a)%Z /\
  (forall x, dedans s x -> net x /\ net (Phi a x) /\ arcB (full x) (TT a) (full (Phi a x)) /\ dedans s' (Phi a x) /\ (serre s x -> serre s' (Phi a x))) /\
  (forall x x' v m, dedans s x -> dedans s x' -> suit s (fun k => x k-x' k) v m -> suit s' (fun k => Phi a x k-Phi a x' k) v m) /\
  (forall x d v m, dedans s x -> suit s d v m -> exists d', suit s' d' v m /\ arcU (full x) (ext x x d) (TT a) (full (Phi a x)) (ext (Phi a x) (Phi a x) d')).
Proof. revert HP2. unfold pas2. cbv zeta. set (N0 := Z.to_nat (fst (ordres s))). set (N1 := Z.to_nat (snd (ordres s))). destruct (complet (map ex (cc s))) as [X0|] eqn:E0; [|discriminate]. destruct (runb p_base o_base N0 K a 48 X0) as [V0|] eqn:R0; [|discriminate].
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
