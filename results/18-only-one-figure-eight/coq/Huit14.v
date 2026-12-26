(* La matrice d'une petite boite : theoreme des accroissements, puis contraction. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Huit5 Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Val Ech Point2 Repere Pasok Pasok3 Coupe Depart ProgH Huit1 Huit2 Huit3 Huit4 Huit10 Huit11 Huit12 Huit13. Import ListNotations. Open Scope R_scope.
Lemma chp_ok U D x X : bor U -> etd U x X -> etd U (Fh x) (chp D X).
Proof. intros HU E i Hi. pose proof (fun i Hi => ex U x X i E Hi) as Q. pose proof (Q 0%nat ltac:(lia)); pose proof (Q 1%nat ltac:(lia)); pose proof (Q 2%nat ltac:(lia)); pose proof (Q 3%nat ltac:(lia)); pose proof (Q 4%nat ltac:(lia)); pose proof (Q 5%nat ltac:(lia)); pose proof (Q 6%nat ltac:(lia)); pose proof (Q 7%nat ltac:(lia)); pose proof (Q 8%nat ltac:(lia)); pose proof (Q 9%nat ltac:(lia)); pose proof (Q 10%nat ltac:(lia)); pose proof (Q 11%nat ltac:(lia)). clear Q.
 cas i 12%nat; try lia; unfold chp,f1T,f2T,f3T; cbn [nth]; (eapply (d_eq U); [repeat first [eassumption|apply (d_ad U)|apply (d_su U)|apply (dm_ U HU)|apply (d_sc U)|apply (d_cst U)]|]); change (IZR (Num.zz (-1)%bigZ)) with (-1); change (IZR (Num.zz 2%bigZ)) with 2; try (change (IZR (Num.zz 0%bigZ)) with 0); unfold Fh; try ring. field. pose proof u1p. lra. Qed.
Section K.
Variable k:boi.
Definition depv (p la:R) : vec := fun i => nth i [-1;0;-1;0;p;1;-2*p;-2;1;1;1/2;la] 0.
Definition pk u := (iz (bp k)+iz (bdp k)*u)/u1. Definition lk u := (iz (bl k)+iz (bdl k)*u)/u1.
Definition etB (u v:R) : vec := etl (bpas k) (depv (pk u) (lk v)).
Definition eB := iz (beps k)/u1.
Definition sB (u:R) := sgr (bfin k)+eB*u.
Definition yB (u:nat->R) : vec := et (bfin k) (etB (u 0%nat) (u 1%nat)) (sB (u 2%nat)).
Definition GB (u:nat->R) (i:nat) := Gv (yB u) i.
Definition cube (u:nat->R) := forall i, (i<3)%nat -> Rabs (u i)<=1.
Definition col1 : vec := fun i => nth i [0;0;0;0;1;0;-2;0;0;0;0;0] 0. Definition col2 : vec := fun i => nth i [0;0;0;0;0;0;0;0;0;0;0;1] 0.
Lemma RC0 : RC col0 col1 col2.
Proof. split. reflexivity. intros U HU i Hi. pose proof u1p as Up. assert (Eu: iz Un = u1) by reflexivity.
 assert (o1: Poly2.dans (n:=3) U 1 (cst Un)) by (eapply d_eq; [apply d_cst|rewrite Eu; field; lra]). assert (o0: Poly2.dans (n:=3) U 0 (cst 0%bigZ)) by (eapply d_eq; [apply d_cst|change (iz 0%bigZ) with 0; field; lra]).
 assert (o2: Poly2.dans (n:=3) U (-2) (tsc (-2) (cst Un))) by (eapply d_eq; [apply (d_sc _ (-2)%bigZ 1 _ o1)|change (iz (-2)%bigZ) with (-2); ring]). split; unfold col1,col2,col0; cas i 12%nat; try lia; cbn [nth app Nat.add]; assumption. Qed.
Lemma RX0 u v : Rabs u<=1 -> Rabs v<=1 -> RX (debut (bp k) (bdp k) (bl k) (bdl k)) u v (depv (pk u) (lk v)).
Proof. intros a b. exact (debut_ok (fun _ => depv (pk u) (lk v)) u v a b (bp k) (bdp k) (bl k) (bdl k) (fun i Hi => eq_refl)). Qed.
Lemma dep_dif u v u' v' i : (i<12)%nat -> depv (pk u) (lk v) i-depv (pk u') (lk v') i = (iz (bdp k)/u1*(u-u'))*col1 i+(iz (bdl k)/u1*(v-v'))*col2 i.
Proof. intro Hi. pose proof u1p as Up. unfold depv,col1,col2,pk,lk. cas i 12%nat; try lia; cbn [nth]; field; lra. Qed.
(* l'instant du dernier pas *)
Section W.
Hypotheses (Bp:bonpas (bfin k) = true)(Cs:constS (bfin k) = true)(Bm:bonS (tsu (fin (sS (bfin k)) 0%bigZ) (cst (beps k))) = true)(Bl:bonS (tad (fin (sS (bfin k)) 0%bigZ) (cst (beps k))) = true)(Ep:BigZ.ltb 0 (beps k) = true).
Lemma eB0 : 0<eB. Proof. pose proof Ep as E. rewrite BigZ.spec_ltb in E. apply Z.ltb_lt in E. apply IZR_lt in E. unfold eB. apply Rdiv_lt_0_compat. exact E. exact u1p. Qed.
Lemma sBm : 0<sgr (bfin k)-eB<1. Proof. apply (bonS_ok 0 0 z01 z01 _ _ Bm). apply d_su. now apply dsg. apply d_cst. Qed.
Lemma sBp : 0<sgr (bfin k)+eB<1. Proof. apply (bonS_ok 0 0 z01 z01 _ _ Bl). apply d_ad. now apply dsg. apply d_cst. Qed.
Lemma sB1 u : Rabs u<=1 -> 0<sB u<1. Proof. intro H. pose proof eB0. pose proof sBm. pose proof sBp. apply Rabs_le_between in H. unfold sB. assert (eB*-1<=eB*u<=eB*1) by (split; apply Rmult_le_compat_l; lra). lra. Qed.
Lemma sBd a b u2 : Rabs u2<=1 -> Poly2.dans (U3 a b u2) (sB u2) (fenS k).
Proof. intro H. unfold fenS,sB. apply d_ad. now apply dsg. eapply d_eq. apply d_fin. rewrite val_var by lia. unfold U3,eB. field. pose proof u1p. lra. Qed.
Lemma sB_inv s : Rabs ((s-sgr (bfin k))/eB)<=1 -> s = sB ((s-sgr (bfin k))/eB). Proof. intros _. unfold sB. field. pose proof eB0. lra. Qed.
End W.
Lemma nth_first {A} (l:list A) n i d : (i<n)%nat -> nth i (firstn n l) d = nth i l d. Proof. revert l i. induction n; intros l i H. lia. destruct l. destruct i; reflexivity. destruct i. reflexivity. cbn [firstn nth]. apply IHn. lia. Qed.
Theorem mat M u u' : matrice k = Some (true,M) -> cube u -> cube u' -> exists m:nat->nat->R, (forall j i, (j<3)%nat -> (i<3)%nat -> exists U, bor U /\ Poly2.dans U (m j i) (mc M j i)) /\
 forall i, (i<3)%nat -> GB u i-GB u' i = m 0%nat i*(iz (bdp k)/u1*(u 0%nat-u' 0%nat))+m 1%nat i*(iz (bdl k)/u1*(u 1%nat-u' 1%nat))+m 2%nat i*(hc (bfin k)*eB*(u 2%nat-u' 2%nat)).
Proof. intros HM Hu Hu'. unfold matrice in HM. destruct (suiteD (bpas k) (debut (bp k) (bdp k) (bl k) (bdl k)) col0) as [[X C]|] eqn:Su; [|discriminate]. destruct (ser (bfin k) X) as [[V w]|] eqn:Se; [|discriminate]. destruct (serD (bfin k) (map plat X++C)) as [[V2 w2]|] eqn:Sd; [|discriminate]. cbv zeta in HM.
 injection HM as HB HM. apply andb_true_iff in HB as [HB _]. unfold fenB in HB. cbv zeta in HB. apply andb_true_iff in HB as [HB _]. apply andb_true_iff in HB as [HB _]. apply andb_true_iff in HB as [HB Ep]. apply andb_true_iff in HB as [HB Bl]. apply andb_true_iff in HB as [HB Bm]. apply andb_true_iff in HB as [Bp Cs].
 pose proof (Hu 0%nat ltac:(lia)) as h0. pose proof (Hu 1%nat ltac:(lia)) as h1. pose proof (Hu 2%nat ltac:(lia)) as h2. pose proof (Hu' 0%nat ltac:(lia)) as h0'. pose proof (Hu' 1%nat ltac:(lia)) as h1'. pose proof (Hu' 2%nat ltac:(lia)) as h2'.
 set (al := iz (bdp k)/u1*(u 0%nat-u' 0%nat)) in *. set (be := iz (bdl k)/u1*(u 1%nat-u' 1%nat)) in *. set (c := bfin k) in *. set (D := sD c) in *. set (Z := vals D (fenS k) V w) in *.
 destruct (suiteD_ok (u 0%nat) (u 1%nat) (u' 0%nat) (u' 1%nat) al be h0 h1 h0' h1' _ _ _ _ _ _ _ _ _ (RX0 _ _ h0 h1) (RX0 _ _ h0' h1') RC0 (dep_dif _ _ _ _) Su) as [K1 [K2 [c1 [c2 [K3 K4]]]]]. fold (etB (u 0%nat) (u 1%nat)) in K1,K4. fold (etB (u' 0%nat) (u' 1%nat)) in K2,K4.
 set (y := etB (u 0%nat) (u 1%nat)) in *. set (y' := etB (u' 0%nat) (u' 1%nat)) in *. pose proof (sB1 Cs Bm Bl Ep _ h2') as s1. pose proof (sB1 Cs Bm Bl Ep _ h2) as s2.
 destruct (colonne (u 0%nat) (u 1%nat) (u' 0%nat) (u' 1%nat) al be h0 h1 h0' h1' c X C V V2 w w2 y y' c1 c2 Bp Se Sd K1 K2 K3 K4 0 (sB (u' 2%nat)) (plat (fenS k)) ltac:(rewrite Rabs_right; lra) ltac:(intros U HU; apply (d_plat (U3 0 0 (u' 2%nat))); [apply U3b; auto using z01|now apply sBd])) as [d1 [d2 [L1 L2]]].
 set (YY := map plat (skipn 12 (valsD 0 (plat (fenS k)) V2 w2))) in *.
 assert (ZZ: forall a b x u2, Rabs a<=1 -> Rabs b<=1 -> Rabs u2<=1 -> RX X a b x -> etd (U3 a b u2) (et c x (sB u2)) Z). { intros a b x u2 Ha Hb H2 Ix. pose proof (sB1 Cs Bm Bl Ep _ H2) as Q. apply (et_ok c X V w a b x Bp Se Ha Hb Ix D u2 (sB u2) (fenS k) H2). rewrite Rabs_right; lra. now apply sBd. }
 assert (lZ: length Z = 12%nat) by (unfold Z,vals; now rewrite map_length,seq_length).
 assert (PZ: forall a b x u2, Rabs a<=1 -> Rabs b<=1 -> Rabs u2<=1 -> RX X a b x -> etd U0 (et c x (sB u2)) (map plat Z)). { intros a b x u2 Ha Hb H2 Ix i Hi. rewrite nth_map_t0 by lia. apply (d_plat (U3 a b u2)). now apply U3b. now apply (ZZ a b x u2 Ha Hb H2 Ix i). }
 (* la derivee par rapport a l'instant *)
 assert (DY: forall s i, Rabs s<1 -> is_derive (fun s => Gv (et c y s) i) s (hc c*lg (et c y s) (et c y s) (Fh (et c y s)) i)).
 { intros s i Hs. eapply dval. apply (Gv_der (fun s => et c y s) (fun j => hc c*Fh (et c y s) j+0*Fh (et c y s) j)). intros j Hj. pose proof (dY 12 p_h (oo o_h) OPh OOh (hc c) _ (et_B c X V w (u 0%nat) (u 1%nat) y Bp Se h0 h1 K1) s j false Hs Hj) as Q. rewrite champ_h in Q by auto. eapply dval. exact Q. unfold et. ring. rewrite lg_lin. ring. }
 assert (MV: forall i, exists t2, Rabs t2<=1 /\ Gv (et c y (sB (u 2%nat))) i-Gv (et c y (sB (u' 2%nat))) i = lg (et c y (sB t2)) (et c y (sB t2)) (Fh (et c y (sB t2))) i*(hc c*eB*(u 2%nat-u' 2%nat))).
 { intro i. destruct (MVT_gen (fun s => Gv (et c y s) i) (sB (u' 2%nat)) (sB (u 2%nat)) (fun s => hc c*lg (et c y s) (et c y s) (Fh (et c y s)) i)) as [s [Hs Es]].
   - intros s Hs. apply DY. unfold Rmin,Rmax in Hs. destruct (Rle_dec (sB (u' 2%nat)) (sB (u 2%nat))); apply Rabs_def1; lra.
   - intros s Hs. apply continuity_pt_filterlim. apply (cont_der (fun s => Gv (et c y s) i) s _ (DY s i ltac:(unfold Rmin,Rmax in Hs; destruct (Rle_dec (sB (u' 2%nat)) (sB (u 2%nat))); apply Rabs_def1; lra))).
   - pose proof (eB0 Ep) as e0. set (t2 := (s-sgr c)/eB). assert (Et: sB t2 = s) by (unfold sB,t2; fold c; field; lra). assert (T2: Rabs t2<=1). { apply Rabs_le_between in h2,h2'. unfold sB in Hs. fold c in Hs. assert (a1: eB*-1<=eB*u 2%nat<=eB*1) by (split; apply Rmult_le_compat_l; lra). assert (a2: eB*-1<=eB*u' 2%nat<=eB*1) by (split; apply Rmult_le_compat_l; lra). assert (a3: sgr c-eB<=s<=sgr c+eB) by (unfold Rmin,Rmax in Hs; destruct (Rle_dec (sgr c+eB*u' 2%nat) (sgr c+eB*u 2%nat)); lra). apply Rabs_le. unfold t2. split; apply (Rmult_le_reg_r eB); auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l; lra. }
     exists t2. split. exact T2. rewrite Es,Et. unfold sB. ring. }
 destruct (MV 0%nat) as [r0 [R0 E0]]. destruct (MV 1%nat) as [r1 [R1 E1]]. destruct (MV 2%nat) as [r2 [R2 E2]]. clear MV.
 set (m := fun j i => match j with O => lg (et c y (sB (u' 2%nat))) (et c y' (sB (u' 2%nat))) d1 i | 1%nat => lg (et c y (sB (u' 2%nat))) (et c y' (sB (u' 2%nat))) d2 i | _ => let t := match i with O => r0 | 1%nat => r1 | _ => r2 end in lg (et c y (sB t)) (et c y (sB t)) (Fh (et c y (sB t))) i end).
 exists m. split.
 - intros j i Hj Hi. rewrite <- HM. destruct L1 as [lY IY]. destruct j as [|[|[|j]]]; try lia; unfold mc; cbn [nth m].
   + exists U0. split. exact U0b. apply (lgD_ok U0 U0b 0 _ _ d1 (map plat Z) (firstn 12 YY)); auto. now apply (PZ (u 0%nat) (u 1%nat)). now apply (PZ (u' 0%nat) (u' 1%nat)). intros l Hl. rewrite nth_first by auto. now apply (IY U0 U0b).
   + exists U0. split. exact U0b. apply (lgD_ok U0 U0b 0 _ _ d2 (map plat Z) (skipn 12 YY)); auto. now apply (PZ (u 0%nat) (u 1%nat)). now apply (PZ (u' 0%nat) (u' 1%nat)). intros l Hl. rewrite nth_skip. now apply (IY U0 U0b).
   + cbv zeta. set (t := match i with O => r0 | 1%nat => r1 | _ => r2 end). assert (Ht: Rabs t<=1) by (unfold t; destruct i as [|[|i]]; auto). exists (U3 (u 0%nat) (u 1%nat) t). assert (HU: bor (U3 (u 0%nat) (u 1%nat) t)) by (now apply U3b). split. exact HU. pose proof (ZZ _ _ y t h0 h1 Ht K1) as Q. apply (lgD_ok _ HU D _ _ (Fh (et c y (sB t))) Z (chp D Z)); auto. now apply chp_ok.
 - intros i Hi. unfold GB,yB. fold c y y'. replace (Gv (et c y (sB (u 2%nat))) i-Gv (et c y' (sB (u' 2%nat))) i) with ((Gv (et c y (sB (u 2%nat))) i-Gv (et c y (sB (u' 2%nat))) i)+(Gv (et c y (sB (u' 2%nat))) i-Gv (et c y' (sB (u' 2%nat))) i)) by ring.
   rewrite (Gv_dif (et c y (sB (u' 2%nat)))). rewrite (lg_ext _ _ _ _ i L2),lg_lin. destruct i as [|[|[|i]]]; try lia; [rewrite E0|rewrite E1|rewrite E2]; cbn [m]; ring. Qed.
End K.
