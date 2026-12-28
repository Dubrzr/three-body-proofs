(* Existence : un depart a l'arret dont le mouvement s'arrete de nouveau apres la duree T. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2 Long2 Point2 Dep2 Etats2 Inv2 Nomb2. Import ListNotations. Open Scope R_scope.
Global Opaque BigZ.max BigZ.abs.
Lemma som_ext_ n f g : (forall i, (i<n)%nat -> f i = g i) -> som n f = som n g. Proof. induction n as [|n IH]; intro H; simpl; auto. rewrite IH,H; auto. Qed.
(* ce que devient une difference, dans les coordonnees de depart *)
Lemma suit_B s d v m : wf s -> q (cz s)<=1 -> suit s d v m -> forall i, (i<8)%nat -> Rabs (d i-ap (mB s) v i)<=q (rD s)*m.
Proof. intros W Z1 [m0 [Hv Hd]] i Hi. destruct (w1 s W) as [_ [_ [_ [_ [_ [z0 _]]]]]]. pose proof (e0 s W) as e00. pose proof (n00 s W) as n0.
 set (w := ap (mC s) d). assert (Hw: forall j, (j<8)%nat -> Rabs (w j)<=2*m). { intros j Hj. replace (w j) with ((w j-v j)+v j) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (Hv j Hj). pose proof (Hd j Hj) as h. fold w in h. assert (q (cz s)*m<=1*m) by (apply Rmult_le_compat_r; auto). lra. }
 destruct (decomp s W d (2*m) ltac:(lra) Hw) as [_ D]. pose proof (D i Hi) as h1. pose proof (ap_B s W (fun k => w k-v k) (q (cz s)*m) i Hi ltac:(apply Rmult_le_pos; auto) Hd) as h2. rewrite ap_moins in h2.
 replace (d i-ap (mB s) v i) with ((d i-ap (mB s) (ap (mC s) d) i)+(ap (mB s) w i-ap (mB s) v i)) by (unfold w; ring). eapply Rle_trans; [apply Rabs_triang|]. unfold rD. rewrite q_add. assert (E4: q (4*mulu (ce s) (cn s))%bigZ = 4*q (mulu (ce s) (cn s))). { unfold q. rewrite BigZ.spec_mul,mult_IZR. change (zz 4%bigZ) with 4%Z. unfold Rdiv. ring. } rewrite E4.
 pose proof (q_mulu (ce s) (cn s)) as k1. pose proof (q_mulu (cn s) (cz s)) as k2. assert (q (ce s)*(2*q (cn s)*(2*m))<=4*q (mulu (ce s) (cn s))*m). { replace (q (ce s)*(2*q (cn s)*(2*m))) with (4*(q (ce s)*q (cn s))*m) by ring. apply Rmult_le_compat_r; auto. lra. }
 assert (q (cn s)*(q (cz s)*m)<=q (mulu (cn s) (cz s))*m) by (rewrite <- Rmult_assoc; now apply Rmult_le_compat_r). lra. Qed.
Lemma quasi (M N:mat) A B v m i : matE M A -> matE N B -> 8*q (norme (moinsI (mm A (tr b0 8 B))))<=1 -> (i<8)%nat -> 0<=m -> (forall j, (j<8)%nat -> Rabs (v j)<=m) -> Rabs (ap M (ap N v) i-v i)<=1/8*m.
Proof. intros HM HN h Hi m0 K. rewrite ap_comp,<- ap_mI by auto. pose proof (moinsI_ok _ _ (mm_ok _ _ _ _ HM (tr_ok _ _ HN))) as Q. pose proof (norme_ok _ _ i Q Hi) as R0_. cbv beta in R0_. eapply Rle_trans; [apply (ap_b _ v m _ i m0 R0_); auto|]. apply Rmult_le_compat_r; auto. lra. Qed.
Section Ex.
Variables (s0 sF:etat2)(l:list BigZ.t)(J:list (list BigZ.t)).
Hypotheses (W0:wf s0)(WF:wf sF)(M:mene s0 sF l)(H:existe_ s0 sF J = true)(DEP0:forall k, (3<=k<8)%nat -> vc s0 k = 0).
Notation f := (flot l).
Definition Gx (x:vec) : vec := fun k => match k with 0 => x 3 | 1 => x 4 | 2 => x 5 | 3 => x 6 | 4 => x 7 | 5 => f x 4 | 6 => f x 5 | _ => f x 6 end%nat.
Definition Kx (x:vec) : vec := fun i => x i-ap (BR J) (Gx x) i.
Definition nJ := norme (exm J).
Lemma q_8 a : q (8*a)%bigZ = 8*q a. Proof. unfold q. rewrite BigZ.spec_mul,mult_IZR. change (zz 8%bigZ) with 8%Z. unfold Rdiv. ring. Qed.
Lemma tout : forme J = true /\ forme (E8 sF) = true /\ eqm (cC s0) I8 = true /\ q (cz sF)<=1 /\ q (cX s0) = 0 /\ 8*q (norme (moinsI (mm (exm J) (tr b0 8 (exm (E8 sF))))))<=1 /\ 8*q (norme (moinsI (mm (exm (E8 sF)) (tr b0 8 (exm J)))))<=1 /\ 8*q (mulu nJ (rD sF))<=1 /\ 2*q (mulu nJ (maxabs (map (fun i => nz i (cc sF)) [4;5;6]%nat)+2*mulu (cn sF) (cX sF))%bigZ)<=q (cY s0).
Proof. unfold existe_ in H. cbv zeta in H. rewrite !andb_true_iff in H. destruct H as [[[[[[[[h1 h2] h3] h4] h5] h6] h7] h8] h9]. apply q_leb in h4,h6,h7,h8,h9. rewrite q_Un,?q_8 in *. rewrite q_2 in h9. split; auto. split; auto. split; auto. split; auto. split; [|auto]. rewrite BigZ.spec_eqb in h5. apply Z.eqb_eq in h5. unfold q. rewrite h5. change (zz 0%bigZ) with 0%Z. unfold Rdiv. ring. Qed.
Lemma EJ_ : matE (BR J) (exm J). Proof. apply exm_ok,tout. Qed. Lemma EE_ : matE (BR (E8 sF)) (exm (E8 sF)). Proof. apply exm_ok,tout. Qed.
Lemma nJ0 : 0<=q nJ. Proof. apply (norme_pos _ _ EJ_). Qed.
Lemma ap_J v m i : (i<8)%nat -> 0<=m -> (forall j, (j<8)%nat -> Rabs (v j)<=m) -> Rabs (ap (BR J) v i)<=q nJ*m. Proof. intros Hi m0 K. apply ap_b; auto. apply norme_ok; auto. apply EJ_. Qed.
Lemma JE v m i : (i<8)%nat -> 0<=m -> (forall j, (j<8)%nat -> Rabs (v j)<=m) -> Rabs (ap (BR J) (ap (BR (E8 sF)) v) i-v i)<=1/8*m.
Proof. intros Hi m0 K. apply (quasi _ _ (exm J) (exm (E8 sF))); auto. apply EJ_. apply EE_. apply tout. Qed.
Lemma EJ v m i : (i<8)%nat -> 0<=m -> (forall j, (j<8)%nat -> Rabs (v j)<=m) -> Rabs (ap (BR (E8 sF)) (ap (BR J) v) i-v i)<=1/8*m.
Proof. intros Hi m0 K. apply (quasi _ _ (exm (E8 sF)) (exm J)); auto. apply EE_. apply EJ_. apply tout. Qed.
Lemma I8_ i j : (i<8)%nat -> (j<8)%nat -> BR I8 i j = if Nat.eqb i j then 1 else 0.
Proof. intros Hi Hj. cas i 8%nat; try lia; cas j 8%nat; try lia; first [exact q_Un|exact q_0]. Qed.
Lemma C0 d i : (i<8)%nat -> ap (mC s0) d i = d i.
Proof. intro Hi. destruct tout as [_ [_ [h _]]]. rewrite <- (ap_I d i Hi). apply ap_ext; auto. intros j Hj. unfold mC. rewrite (eqm_ok _ _ h). now apply I8_. Qed.
Lemma ded x : (forall i, (i<8)%nat -> Rabs (x i-vc s0 i)<=q (cY s0)) -> dedans s0 x. Proof. intros K i Hi. rewrite C0 by auto. now apply K. Qed.
Lemma suit0 d m : 0<=m -> (forall i, (i<8)%nat -> Rabs (d i)<=m) -> suit s0 d d m.
Proof. intros m0 K. split; auto. split; auto. intros i Hi. rewrite C0 by auto. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. apply Rmult_le_pos; auto. apply (w1 s0 W0). Qed.
(* derivee : la difference des arrivees est B fois la difference des departs *)
Lemma lin x x' m : dedans s0 x -> dedans s0 x' -> 0<=m -> (forall i, (i<8)%nat -> Rabs (x i-x' i)<=m) -> forall i, (i<8)%nat -> Rabs (f x i-f x' i-ap (mB sF) (fun k => x k-x' k) i)<=q (rD sF)*m.
Proof. intros Hx Hx' m0 K i Hi. destruct M as [_ [M2 _]]. apply (suit_B sF (fun k => f x k-f x' k) (fun k => x k-x' k) m WF); auto. apply tout. apply M2; auto. now apply suit0. Qed.
Lemma rD0 : 0<=q (rD sF). Proof. pose proof (e0 sF WF). pose proof (n00 sF WF). destruct (w1 sF WF) as [_ [_ [_ [_ [_ [z0 _]]]]]]. unfold rD. rewrite q_add. pose proof (q_mulu (ce sF) (cn sF)). pose proof (q_mulu (cn sF) (cz sF)). assert (E4: q (4*mulu (ce sF) (cn sF))%bigZ = 4*q (mulu (ce sF) (cn sF))) by (unfold q; rewrite BigZ.spec_mul,mult_IZR; change (zz 4%bigZ) with 4%Z; unfold Rdiv; ring). rewrite E4.
 assert (0<=q (ce sF)*q (cn sF)) by (now apply Rmult_le_pos). assert (0<=q (cn sF)*q (cz sF)) by (now apply Rmult_le_pos). lra. Qed.
Lemma E8r i j : (j<8)%nat -> BR (E8 sF) i j = match i with 0 => BR I8 3 j | 1 => BR I8 4 j | 2 => BR I8 5 j | 3 => BR I8 6 j | 4 => BR I8 7 j | 5 => mB sF 4 j | 6 => mB sF 5 j | 7 => mB sF 6 j | _ => BR (E8 sF) i j end%nat.
Proof. intro Hj. cas i 8%nat; reflexivity. Qed.
Lemma dG x x' m : dedans s0 x -> dedans s0 x' -> 0<=m -> (forall i, (i<8)%nat -> Rabs (x i-x' i)<=m) -> forall i, (i<8)%nat -> Rabs (Gx x i-Gx x' i-ap (BR (E8 sF)) (fun k => x k-x' k) i)<=q (rD sF)*m.
Proof. intros Hx Hx' m0 K i Hi. assert (Z0: 0<=q (rD sF)*m) by (apply Rmult_le_pos; auto; apply rD0). pose proof (lin x x' m Hx Hx' m0 K) as L.
 assert (I: forall a k, (k<8)%nat -> (forall j, (j<8)%nat -> BR (E8 sF) a j = BR I8 k j) -> Rabs (x k-x' k-ap (BR (E8 sF)) (fun k => x k-x' k) a)<=q (rD sF)*m).
 { intros a k Hk R. replace (ap (BR (E8 sF)) (fun k => x k-x' k) a) with (x k-x' k). unfold Rminus at 1. rewrite Rplus_opp_r,Rabs_R0; auto. rewrite <- (ap_I (fun k => x k-x' k) k Hk) at 1. unfold ap. apply som_ext_. intros j Hj. rewrite R,I8_ by auto. reflexivity. }
 assert (I': forall a k, (k<8)%nat -> (forall j, (j<8)%nat -> BR (E8 sF) a j = mB sF k j) -> Rabs (f x k-f x' k-ap (BR (E8 sF)) (fun k => x k-x' k) a)<=q (rD sF)*m).
 { intros a k Hk R. replace (ap (BR (E8 sF)) (fun k => x k-x' k) a) with (ap (mB sF) (fun k => x k-x' k) k). now apply L. unfold ap. apply som_ext_. intros j Hj. now rewrite R. }
 cas i 8%nat; try lia; cbn [Gx]; first [apply I|apply I']; try lia; intros j Hj; rewrite E8r by auto; reflexivity. Qed.
Lemma maxabs_ok l0 : forall m x, In x l0 -> Rabs (q x)<=q (fold_left (fun m x => BigZ.max m (BigZ.abs x)) l0 m).
Proof. intros m x Hx. rewrite <- q_abs. apply (fmax_ok BigZ.abs l0 m). exact Hx. Qed.
Lemma ctr p p' m : 0<=m -> pres 8 p (vc s0) (q (cY s0)) -> pres 8 p' (vc s0) (q (cY s0)) -> pres 8 p p' m -> pres 8 (Kx p) (Kx p') (m/2).
Proof. intros m0 Hp Hp' K i Hi. pose proof (dG p p' m (ded p Hp) (ded p' Hp') m0 K) as D. set (d := fun k => p k-p' k) in *. set (er := fun k => Gx p k-Gx p' k-ap (BR (E8 sF)) d k) in *. assert (Z0: 0<=q (rD sF)*m) by (apply Rmult_le_pos; auto; apply rD0).
 assert (E: Kx p i-Kx p' i = -(ap (BR J) (ap (BR (E8 sF)) d) i-d i)-ap (BR J) er i). { assert (A1: ap (BR J) (Gx p) i = ap (BR J) (Gx p') i+ap (BR J) (ap (BR (E8 sF)) d) i+ap (BR J) er i). { rewrite <- (ap_plus (BR J) (Gx p') (ap (BR (E8 sF)) d)),<- ap_plus. apply ap_ext; auto. intros; unfold er; ring. } unfold Kx. rewrite A1. change (d i) with (p i-p' i). ring. }
 rewrite E. pose proof (JE d m i Hi m0 K) as h1. pose proof (ap_J er _ i Hi Z0 D) as h2. destruct tout as [_ [_ [_ [_ [_ [_ [_ [h3 _]]]]]]]]. pose proof (q_mulu nJ (rD sF)) as h4. assert (h5: q nJ*(q (rD sF)*m)<=1/8*m) by (rewrite <- Rmult_assoc; apply Rmult_le_compat_r; auto; lra).
 unfold Rminus at 1. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_Ropp. lra. Qed.
Lemma dep_ : pres 8 (Kx (vc s0)) (vc s0) (q (cY s0)/2).
Proof. destruct tout as [_ [_ [_ [_ [X0 [_ [_ [_ h]]]]]]]]. set (mx := maxabs (map (fun i => nz i (cc sF)) [4;5;6]%nat)) in *. set (ro := (mx+2*mulu (cn sF) (cX sF))%bigZ) in *.
 assert (Y0: 0<=q (cY s0)) by apply (w1 s0 W0). assert (Dc: dedans s0 (vc s0)) by (apply ded; intros; unfold Rminus; rewrite Rplus_opp_r,Rabs_R0; auto).
 assert (Sc0: serre s0 (vc s0)). { intros i Hi. rewrite C0 by auto. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0,X0. lra. }
 destruct M as [M1 _]. destruct (M1 _ Dc) as [_ [_ [_ [_ Se]]]]. specialize (Se Sc0). destruct (w1 sF WF) as [_ [_ [_ [_ [_ [_ [x0 _]]]]]]]. destruct (decomp sF WF (fun k => f (vc s0) k-vc sF k) (q (cX sF)) x0 Se) as [D _].
 assert (F: forall k, In k [4;5;6]%nat -> Rabs (f (vc s0) k)<=q ro). { intros k Hk. assert (k8: (k<8)%nat) by (simpl in Hk; lia). pose proof (D k k8) as h1. assert (h2: Rabs (vc sF k)<=q mx) by (unfold vc,mx,maxabs; apply maxabs_ok; apply (in_map (fun i => nz i (cc sF))); exact Hk). unfold ro. rewrite q_add,q_2. pose proof (q_mulu (cn sF) (cX sF)). replace (f (vc s0) k) with ((f (vc s0) k-vc sF k)+vc sF k) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
 assert (R0_: 0<=q ro) by (eapply Rle_trans; [apply Rabs_pos|apply (F 4%nat); simpl; auto]).
 assert (V: forall k, (3<=k<8)%nat -> vc s0 k = 0) by exact DEP0.
 assert (Gb: forall k, (k<8)%nat -> Rabs (Gx (vc s0) k)<=q ro). { intros k Hk. cas k 8%nat; try lia; cbn [Gx]; first [rewrite V by lia; rewrite Rabs_R0; exact R0_|apply F; simpl; auto]. }
 intros i Hi. unfold Kx. replace (vc s0 i-ap (BR J) (Gx (vc s0)) i-vc s0 i) with (-ap (BR J) (Gx (vc s0)) i) by ring. rewrite Rabs_Ropp. eapply Rle_trans; [apply (ap_J _ _ i Hi R0_ Gb)|]. pose proof (q_mulu nJ ro). lra. Qed.
(* l'orbite *)
Theorem existe : exists p, (forall i, (i<8)%nat -> Rabs (p i-vc s0 i)<=q (cY s0)) /\ dedans s0 p /\ p 3%nat = 0 /\ (forall i, (4<=i<8)%nat -> p i = 0) /\ f p 4%nat = 0 /\ f p 5%nat = 0 /\ f p 6%nat = 0.
Proof. assert (Y0: 0<=q (cY s0)) by apply (w1 s0 W0). destruct (point_fixe 8 Kx (vc s0) (q (cY s0)) Y0 ctr dep_) as [p [P1 P2]]. exists p. split; auto. split. now apply ded.
 assert (Z: forall i, (i<8)%nat -> ap (BR J) (Gx p) i = 0) by (intros i Hi; pose proof (P2 i Hi) as h; unfold Kx in h; lra).
 destruct (max8 (Gx p)) as [N [HN [j0 [Hj EN]]]]. assert (N0: 0<=N) by (rewrite EN; apply Rabs_pos). pose proof (EJ (Gx p) N j0 Hj N0 HN) as h.
 assert (Z2: ap (BR (E8 sF)) (ap (BR J) (Gx p)) j0 = 0). { unfold ap at 1. rewrite <- (Rmult_0_r (INR 8)),<- (som_cst 8 0). apply som_ext_. intros j Hjj. rewrite Z by auto. ring. }
 rewrite Z2,Rminus_0_l,Rabs_Ropp,<- EN in h. assert (N = 0) by lra. assert (G: forall k, (k<8)%nat -> Gx p k = 0) by (intros k Hk; apply Rabs_eq_0; pose proof (HN k Hk); pose proof (Rabs_pos (Gx p k)); lra).
 split. apply (G 0%nat); lia. split. intros i Hi. cas i 8%nat; try lia; [apply (G 1%nat)|apply (G 2%nat)|apply (G 3%nat)|apply (G 4%nat)]; lia. split; [apply (G 5%nat); lia|]. split; [apply (G 6%nat)|apply (G 7%nat)]; lia. Qed.
End Ex.
