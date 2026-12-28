(* Justesse d'un pas complet, puis de l'enchainement des pas. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Flot4 Mat2. Import ListNotations. Open Scope R_scope.
Definition mB s := BR (cB s). Definition mC s := BR (cC s). Definition vc (s:etat2) : vec := fun i => q (nz i (cc s)).
Definition wf (s:etat2) := bonne s = true /\ ce s = norme (moinsI (mm (exm (cB s)) (tr b0 8 (exm (cC s))))) /\ cn s = norme (exm (cB s)).
Lemma bonne_ok s : bonne s = true -> length (cc s) = 8%nat /\ forme (cB s) = true /\ forme (cC s) = true /\ 2*q (ce s)<=1 /\ 0<=q (cY s) /\ 0<=q (cz s) /\ 0<=q (cX s)<=q (cY s).
Proof. unfold bonne. rewrite !andb_true_iff. intros [[[[[[H1 H2] H3] H4] H5] H7] H6]. apply Nat.eqb_eq in H1. apply q_leb in H4,H5,H6,H7. rewrite q_2,q_Un in H4. rewrite q_0 in H5,H6. split; auto. split; auto. split; auto. lra. Qed.
Section Etat.
Variable s:etat2. Hypothesis W : wf s.
Lemma w1 : length (cc s) = 8%nat /\ forme (cB s) = true /\ forme (cC s) = true /\ 2*q (ce s)<=1 /\ 0<=q (cY s) /\ 0<=q (cz s) /\ 0<=q (cX s)<=q (cY s). Proof. apply bonne_ok,W. Qed.
Lemma EB : matE (mB s) (exm (cB s)). Proof. apply exm_ok,w1. Qed. Lemma EC : matE (mC s) (exm (cC s)). Proof. apply exm_ok,w1. Qed.
Lemma EE : matE (fun i j => mul8 (mB s) (mC s) i j-(if Nat.eqb i j then 1 else 0)) (moinsI (mm (exm (cB s)) (tr b0 8 (exm (cC s))))).
Proof. apply moinsI_ok. exact (mm_ok _ _ _ _ EB (tr_ok _ _ EC)). Qed.
Lemma e0 : 0<=q (ce s). Proof. destruct W as [_ [-> _]]. eapply norme_pos,EE. Qed. Lemma n00 : 0<=q (cn s). Proof. destruct W as [_ [_ ->]]. eapply norme_pos,EB. Qed.
Lemma ap_B v m i : (i<8)%nat -> 0<=m -> (forall j, (j<8)%nat -> Rabs (v j)<=m) -> Rabs (ap (mB s) v i)<=q (cn s)*m.
Proof. intros Hi M0 H. apply ap_b; auto. destruct W as [_ [_ ->]]. apply norme_ok; auto. apply EB. Qed.
Lemma ap_E v m i : (i<8)%nat -> 0<=m -> (forall j, (j<8)%nat -> Rabs (v j)<=m) -> Rabs (v i-ap (mB s) (ap (mC s) v) i)<=q (ce s)*m.
Proof. intros Hi M0 H. rewrite ap_comp. replace (v i-ap (mul8 (mB s) (mC s)) v i) with (-(ap (fun i j => mul8 (mB s) (mC s) i j-(if Nat.eqb i j then 1 else 0)) v i)) by (rewrite ap_mI by auto; ring). rewrite Rabs_Ropp. apply ap_b; auto. destruct W as [_ [-> _]]. apply (norme_ok _ _ i EE Hi). Qed.
Lemma decomp (d:vec) m : 0<=m -> (forall i, (i<8)%nat -> Rabs (ap (mC s) d i)<=m) -> (forall i, (i<8)%nat -> Rabs (d i)<=2*q (cn s)*m) /\ forall i, (i<8)%nat -> Rabs (d i-ap (mB s) (ap (mC s) d) i)<=q (ce s)*(2*q (cn s)*m).
Proof. intros M0 H. destruct (max8 d) as [N [HN [j0 [Hj E]]]]. assert (N0: 0<=N) by (rewrite E; apply Rabs_pos). destruct w1 as [_ [_ [_ [e1 _]]]]. pose proof e0 as e2.
 assert (B: N<=2*q (cn s)*m). { pose proof (ap_E d N j0 Hj N0 HN) as h1. pose proof (ap_B (ap (mC s) d) m j0 Hj M0 H) as h2. assert (h3: N<=q (ce s)*N+q (cn s)*m). { rewrite E at 1. replace (d j0) with ((d j0-ap (mB s) (ap (mC s) d) j0)+ap (mB s) (ap (mC s) d) j0) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. } assert (q (ce s)*N<=1/2*N) by (apply Rmult_le_compat_r; lra). lra. }
 split. intros i Hi. eapply Rle_trans; [apply HN; auto|exact B]. intros i Hi. eapply Rle_trans; [apply (ap_E d N i Hi N0 HN)|]. apply Rmult_le_compat_l; auto. Qed.
Definition dedans (x:vec) := forall i, (i<8)%nat -> Rabs (ap (mC s) (fun k => x k-vc s k) i)<=q (cY s).
Definition serre (x:vec) := forall i, (i<8)%nat -> Rabs (ap (mC s) (fun k => x k-vc s k) i)<=q (cX s).
Lemma serre_d x : serre x -> dedans x. Proof. intros H i Hi. pose proof (H i Hi). destruct w1 as [_ [_ [_ [_ [_ [_ h]]]]]]. lra. Qed.
Lemma fold_ray l Y : 0<=q Y -> forall r x, x<=q r -> x+fold_right (fun y a => Rabs (q y)*q Y+a) 0 l<=q (fold_left (fun a x => a+mulu (BigZ.abs x) Y)%bigZ l r).
Proof. intro Y0. induction l as [|y l IH]; intros r x H; cbn [fold_left fold_right]. lra. rewrite <- Rplus_assoc. apply IH. rewrite q_add. pose proof (q_mule (Rabs (q y)) (q Y) (BigZ.abs y) Y (Rabs_pos _) Y0 ltac:(rewrite q_abs; lra) (Rle_refl _)). lra. Qed.
Lemma som_list l (Yv:R) : length l = 8%nat -> fold_right (fun y a => Rabs (q y)*Yv+a) 0 l = som 8 (fun j => Rabs (q (nz j l))*Yv).
Proof. intro L. do 8 (destruct l as [|? l]; [discriminate|]). destruct l; [|discriminate]. cbn. ring. Qed.
Lemma ray_len : length (rayons s) = length (cB s). Proof. unfold rayons. cbv zeta. now rewrite map_length. Qed.
Lemma boite_ok x : dedans x -> forall i, (i<8)%nat -> inb (x i) (nb i (boite s)).
Proof. intros D i Hi. destruct w1 as [L1 [F1 [_ [e1 [Y0 _]]]]]. pose proof (forme_ok _ F1) as [L2 L3]. pose proof n00 as cn0. unfold boite,nb. rewrite (map2_nth _ (cc s) (rayons s) 0%bigZ 0%bigZ) by (rewrite ?ray_len; lia). apply mk_r.
 change (q (nth i (cc s) 0%bigZ)) with (vc s i). set (d := fun k => x k-vc s k). change (x i-vc s i) with (d i). destruct (decomp d (q (cY s)) Y0 D) as [_ H]. specialize (H i Hi).
 unfold rayons. cbv zeta. set (r := (2*mulu (mulu (ce s) (cn s)) (cY s))%bigZ). pose (g := fun l => fold_left (fun a x => a+mulu (BigZ.abs x) (cY s))%bigZ l r). change (Rabs (d i)<=q (nth i (map g (cB s)) 0%bigZ)). rewrite (nth_indep _ 0%bigZ (g [])) by (rewrite map_length; eapply Nat.lt_le_trans; [exact Hi|]; apply Nat.eq_le_incl; symmetry; exact L2). rewrite map_nth. change (nth i (cB s) []) with (nl i (cB s)).
 pose proof (fold_ray (nl i (cB s)) (cY s) Y0 r (q (ce s)*(2*q (cn s)*q (cY s)))) as K. fold (g (nl i (cB s))) in K. eapply Rle_trans; [|apply K]. 
 - rewrite som_list by auto. replace (d i) with ((d i-ap (mB s) (ap (mC s) d) i)+ap (mB s) (ap (mC s) d) i) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. unfold ap at 1. eapply Rle_trans; [apply som_abs|]. apply som_le. intros j Hj. rewrite Rabs_mult. apply Rmult_le_compat_l. apply Rabs_pos. apply D; auto.
 - unfold r. rewrite q_2. pose proof (q_mule (q (ce s)*q (cn s)) (q (cY s)) (mulu (ce s) (cn s)) (cY s) ltac:(apply Rmult_le_pos; auto; apply e0) Y0 (q_mulu _ _) (Rle_refl _)). lra. Qed.
End Etat.
(* etat complet et vecteurs de base *)
Lemma complet_ok x b X : (forall i, (i<8)%nat -> inb (x i) (nb i b)) -> length b = 8%nat -> complet b = Some X -> net x /\ length X = 11%nat /\ forall i, (i<11)%nat -> inb (full x i) (nb i X).
Proof. intros H L. unfold complet. cbv zeta. destruct (invr (nb 0 b) (nb 1 b)) as [g3|] eqn:E3; [|discriminate]. destruct (invr (nb 2 b) (nb 3 b)) as [g2|] eqn:E2; [|discriminate]. destruct (invr (plus Sc (nb 0 b) (nb 2 b)) (plus Sc (nb 1 b) (nb 3 b))) as [g1|] eqn:E1; [|discriminate].
 intro Q. apply some_inj in Q. subst X. destruct (b_invr _ _ _ _ _ (H 0%nat ltac:(lia)) (H 1%nat ltac:(lia)) E3) as [A3 B3]. destruct (b_invr _ _ _ _ _ (H 2%nat ltac:(lia)) (H 3%nat ltac:(lia)) E2) as [A2 B2]. destruct (b_invr _ _ _ _ _ (b_plus _ _ _ _ (H 0%nat ltac:(lia)) (H 2%nat ltac:(lia))) (b_plus _ _ _ _ (H 1%nat ltac:(lia)) (H 3%nat ltac:(lia))) E1) as [A1 B1].
 split. repeat split; assumption. split. rewrite app_length,L. reflexivity. intros i Hi. unfold nb in *. destruct (Nat.lt_ge_cases i 8) as [h|h]. rewrite app_nth1 by lia. rewrite full_lt by auto. now apply H. rewrite app_nth2 by lia. rewrite L. cas i 11%nat; try lia; cbn [nth Nat.sub]; assumption. Qed.
Lemma pente_ok g x y a b G G' X X' Yv Y' : pente g x y = Some (a,b) -> inb G g -> inb G' g -> inb X x -> inb X' x -> inb Yv y -> inb Y' y -> inb (-(G*G*(G'*G')/(G+G'))*(X+X')) a /\ inb (-(G*G*(G'*G')/(G+G'))*(Yv+Y')) b.
Proof. unfold pente. cbv zeta. destruct (divb _ _) as [k|] eqn:E; [|discriminate]. intros Q g1 g2 x1 x2 y1 y2. apply some_inj in Q. injection Q as <- <-. destruct (b_div _ _ _ _ _ (b_mul _ _ _ _ (b_mul _ _ _ _ g1 g1) (b_mul _ _ _ _ g2 g2)) (b_plus _ _ _ _ g1 g2) E) as [K _].
 rewrite !Ropp_mult_distr_l_reverse. split; apply b_opp,b_mul; auto; apply b_plus; auto. Qed.
Lemma inb_eq x y b : x = y -> inb x b -> inb y b. Proof. now intros ->. Qed.
Lemma bases_ok x x' b g D : (forall i, (i<8)%nat -> inb (x i) (nb i b) /\ inb (x' i) (nb i b)) -> (forall i, (8<=i<11)%nat -> inb (full x i) (nb (i-8) g) /\ inb (full x' i) (nb (i-8) g)) -> bases b g = Some D -> length D = 88%nat /\ forall j k, (j<8)%nat -> (k<11)%nat -> inb (ext x x' (ei j) k) (nth (11*j+k) D b0).
Proof. intros H K. unfold bases. cbv zeta. destruct (pente (nb 0 g) (nb 0 b) (nb 1 b)) as [[a3 b3]|] eqn:E3; [|discriminate]. destruct (pente (nb 1 g) (nb 2 b) (nb 3 b)) as [[a2 b2]|] eqn:E2; [|discriminate]. destruct (pente (nb 2 g) (plus Sc (nb 0 b) (nb 2 b)) (plus Sc (nb 1 b) (nb 3 b))) as [[a1 b1]|] eqn:E1; [|discriminate].
 intro Q. apply some_inj in Q. subst D. destruct (H 0%nat ltac:(lia)) as [h0 h0']. destruct (H 1%nat ltac:(lia)) as [h1 h1']. destruct (H 2%nat ltac:(lia)) as [h2 h2']. destruct (H 3%nat ltac:(lia)) as [h3 h3']. destruct (K 8%nat ltac:(lia)) as [k0 k0']. destruct (K 9%nat ltac:(lia)) as [k1 k1']. destruct (K 10%nat ltac:(lia)) as [k2 k2'].
 destruct (pente_ok _ _ _ _ _ _ _ _ _ _ _ E3 k0 k0' h0 h0' h1 h1') as [P3 Q3]. destruct (pente_ok _ _ _ _ _ _ _ _ _ _ _ E2 k1 k1' h2 h2' h3 h3') as [P2 Q2]. destruct (pente_ok _ _ _ _ _ _ _ _ _ _ _ E1 k2 k2' (b_plus _ _ _ _ h0 h2) (b_plus _ _ _ _ h0' h2') (b_plus _ _ _ _ h1 h3) (b_plus _ _ _ _ h1' h3')) as [P1 Q1].
 split. reflexivity. intros j k Hj Hk.
 cas j 8%nat; try lia; cas k 11%nat; try lia; cbn [Nat.mul Nat.add nth app e8 seq map flat_map Nat.eqb];
  first [exact b_uno | exact b_zero | (eapply inb_eq; [|exact P3]; unfold ext,pen,ei; cbn [Nat.eqb]; ring) | (eapply inb_eq; [|exact Q3]; unfold ext,pen,ei; cbn [Nat.eqb]; ring) | (eapply inb_eq; [|exact P2]; unfold ext,pen,ei; cbn [Nat.eqb]; ring) | (eapply inb_eq; [|exact Q2]; unfold ext,pen,ei; cbn [Nat.eqb]; ring)
   | (eapply inb_eq; [|exact P1]; unfold ext,pen,ei,X1,Y1; cbn [Nat.eqb]; ring) | (eapply inb_eq; [|exact Q1]; unfold ext,pen,ei,X1,Y1; cbn [Nat.eqb]; ring) | (eapply inb_eq; [|exact b_zero]; unfold ext,pen,ei,X1,Y1; cbn [Nat.eqb]; ring)]. Qed.
