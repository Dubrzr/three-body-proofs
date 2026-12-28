(* L'etape d'ordre 4, et la forme normale complete. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat Echelle Init Init2 Init3 An Germ CosAn Norm Mots Grando Etape Etape2 Lineaire Base Forme Forme2 Dev Uni. Import ListNotations. Open Scope C_scope.
(* ---- applications analytiques de R^4 qui fixent 0 ---- *)
Definition AnV (Q:vec->vec) := (forall i, An (fun X => Q X i) /\ Q z0 i = 0%R) /\ (forall i X, (4<=i)%nat -> Q X i = 0%R).
Lemma AnV_comp Q R : AnV Q -> AnV R -> AnV (fun X => R (Q X)).
Proof. intros [H1 H2] [K1 K2]. assert (E: forall i, Q z0 i = z0 i) by (intro i; exact (proj2 (H1 i))). split; [|intros; now apply K2]. intro i. split. apply (An_comp (fun X => R X i) 4 (fun i X => Q X i)); auto. exact (proj1 (K1 i)).
 replace (Q z0) with z0. exact (proj2 (K1 i)). apply FunctionalExtensionality.functional_extensionality. intro j. now rewrite E. Qed.
Lemma An_zz i : An (fun X => fst (zz X i)) /\ An (fun X => snd (zz X i)).
Proof. destruct i as [|[|[|i]]]; cbn [zz fst snd]; split; try apply An_var; apply An_opp, An_var. Qed.
Lemma An_pw k : forall c, An (fun X => fst (pw k c (zz X))) /\ An (fun X => snd (pw k c (zz X))).
Proof. induction k as [|k IH]; intro c; cbn [pw]. split; apply An_cst. assert (Q: forall i, An (fun X => fst (zz X i*pw k (fun w => c (i::w)) (zz X))%C) /\ An (fun X => snd (zz X i*pw k (fun w => c (i::w)) (zz X))%C)).
 { intro i. destruct (An_zz i) as [a b]. destruct (IH (fun w => c (i::w))) as [a' b']. split; cbn [fst snd Cmult]; [apply An_minus|apply An_plus]; now apply An_mult. }
 split; [apply (An_ext' (fun X => fst (zz X 0%nat*pw k (fun w => c (0%nat::w)) (zz X))%C+fst (zz X 1%nat*pw k (fun w => c (1%nat::w)) (zz X))%C+fst (zz X 2%nat*pw k (fun w => c (2%nat::w)) (zz X))%C+fst (zz X 3%nat*pw k (fun w => c (3%nat::w)) (zz X))%C)%R)|apply (An_ext' (fun X => snd (zz X 0%nat*pw k (fun w => c (0%nat::w)) (zz X))%C+snd (zz X 1%nat*pw k (fun w => c (1%nat::w)) (zz X))%C+snd (zz X 2%nat*pw k (fun w => c (2%nat::w)) (zz X))%C+snd (zz X 3%nat*pw k (fun w => c (3%nat::w)) (zz X))%C)%R)]; try (intro; reflexivity); (apply An_plus; [apply An_plus; [apply An_plus|]|]); try exact (proj1 (Q _)); exact (proj2 (Q _)). Qed.
Lemma pw_z0 k c : (1<=k)%nat -> pw k c (zz z0) = 0.
Proof. intro H. destruct k; [lia|]. cbn [pw]. rewrite S4_c. assert (E: forall i, (i<4)%nat -> zz z0 i = 0) by (intros i Hi; destruct i as [|[|[|[|i]]]]; try lia; unfold zz,z0; apply injective_projections; cbn; ring). rewrite !E by lia. cring. Qed.
Lemma AnV_Ph k F : (1<=k)%nat -> AnV (Ph k F).
Proof. intro H. destruct (An_pw k (F 0%nat)) as [a b]. destruct (An_pw k (F 1%nat)) as [a' b']. split. 2: { intros i X Hi. destruct i as [|[|[|[|i]]]]; try lia. reflexivity. }
 intro i. split. destruct i as [|[|[|[|i]]]]; cbn [Ph rv fst snd Cplus]; [apply An_plus; auto; apply (proj1 (An_zz 0))|apply An_plus; auto; apply (proj1 (An_zz 1))|apply An_plus; auto; apply (proj2 (An_zz 0))|apply An_plus; auto; apply (proj2 (An_zz 1))|apply An_cst].
 unfold Ph. rewrite !pw_z0 by auto. destruct i as [|[|[|[|i]]]]; cbn; try reflexivity; unfold z0; ring. Qed.
Lemma AnV_lin (f:vec->vec) (a:nat->nat->R) : (forall X i, (i<4)%nat -> f X i = (a i 0%nat*X 0%nat+a i 1%nat*X 1%nat+a i 2%nat*X 2%nat+a i 3%nat*X 3%nat)%R) -> (forall X i, (4<=i)%nat -> f X i = 0%R) -> AnV f.
Proof. intros H H'. split. 2: { intros; now apply H'. } intro i. destruct (Nat.lt_ge_cases i 4) as [h|h]. split. apply (An_ext' (fun X => (a i 0%nat*X 0%nat+a i 1%nat*X 1%nat+a i 2%nat*X 2%nat+a i 3%nat*X 3%nat)%R)). intro. now rewrite H. repeat apply An_plus; apply An_scal, An_var. rewrite H by auto. unfold z0. ring.
 split. apply (An_ext' (fun X => 0%R)). intro. now rewrite H'. apply An_cst. now apply H'. Qed.
Lemma AnV_S0 v : AnV (S0 v).
Proof. apply (AnV_lin (S0 v) (fun i j => match i,j with 0,0 => UU v 0 0 | 0,1 => UU v 0 1 | 1,0 => UU v 1 0 | 1,1 => UU v 1 1 | 2,2 => VV v 0 0 | 2,3 => VV v 0 1 | 3,2 => VV v 1 0 | 3,3 => VV v 1 1 | _,_ => 0%R end%nat)). intros X i Hi. destruct i as [|[|[|[|i]]]]; try lia; unfold S0; ring. intros X i Hi. destruct i as [|[|[|[|i]]]]; try lia; reflexivity. Qed.
Lemma AnV_S1 v : AnV (S1 v).
Proof. apply (AnV_lin (S1 v) (fun i j => match i,j with 0,0 => Up v 0 0 | 0,1 => Up v 0 1 | 1,0 => Up v 1 0 | 1,1 => Up v 1 1 | 2,2 => Vp v 0 0 | 2,3 => Vp v 0 1 | 3,2 => Vp v 1 0 | 3,3 => Vp v 1 1 | _,_ => 0%R end%nat)). intros X i Hi. destruct i as [|[|[|[|i]]]]; try lia; unfold S1; ring. intros X i Hi. destruct i as [|[|[|[|i]]]]; try lia; reflexivity. Qed.
(* ---- developpement d'ordre 4 dans les lettres complexes ---- *)
Definition Nl (i j:nat) : C := match i,j with 0,0 => RtoC (/2) | 0,2 => RtoC (/2) | 1,1 => RtoC (/2) | 1,3 => RtoC (/2) | 2,0 => (0,-/2)%R | 2,2 => (0,/2)%R | 3,1 => (0,-/2)%R | 3,3 => (0,/2)%R | _,_ => RtoC 0 end%nat.
Lemma Nl_ok X i : (i<4)%nat -> lt_ X i = S4c (fun j => Nl i j*zz X j).
Proof. intro H. rewrite S4_c. destruct i as [|[|[|[|i]]]]; try lia; unfold lt_,Nl,zz; apply injective_projections; cbn [fst snd Cmult Cplus RtoC]; field. Qed.
Lemma dev_zz (Q:vec->vec) j : AnV Q -> (forall X, Q (tr X) = Q X) -> (j<2)%nat -> exists q:nat->list nat->C, EQ 5 (fun X => zz (Q X) j) (fun X => sC 4 (fun k => pw k (q k) (zz X))).
Proof. intros [H _] HT Hj. destruct (An_dev 4 _ (proj1 (H j))) as [q0 E0]. destruct (An_dev 4 _ (proj1 (H (2+j)%nat))) as [q1 E1].
 exists (fun k w => gsubc Nl (q0 k) w+Ci*gsubc Nl (q1 k) w). apply (EQ_ext 5 (fun X => RtoC (Q (tr X) j)+Ci*RtoC (Q (tr X) (2+j)%nat)) (fun X => sC 4 (fun k => pw k (q0 k) (lt_ X))+Ci*sC 4 (fun k => pw k (q1 k) (lt_ X)))).
 - intro X. rewrite HT. destruct j as [|[|j]]; try lia; unfold zz; apply injective_projections; cbn; ring.
 - intro X. assert (E: forall k c, pw k c (lt_ X) = pw k (gsubc Nl c) (zz X)). { intros. rewrite <- pw_sub. apply pw_ext; auto. intros i Hi. now apply Nl_ok. } cbn [sC]. rewrite !E,!pw_plus,!pw_scal. ring.
 - apply EQ_plus; [exact E0|apply EQ_scal; exact E1]. Qed.
Lemma nbS a i w : nb_ a (i::w) = if Nat.eqb a i then S (nb_ a w) else nb_ a w. Proof. unfold nb_. cbn [filter]. destruct (Nat.eqb a i); reflexivity. Qed.
Lemma nb_som w : let4 w -> length w = (nb_ 0 w+nb_ 1 w+nb_ 2 w+nb_ 3 w)%nat.
Proof. induction w as [|i w IH]; intro H. reflexivity. inversion H; subst. rewrite !nbS. cbn [length]. rewrite IH by auto. cs4 i; cbn [Nat.eqb]; lia. Qed.
Lemma reso_pair j w m : (j<2)%nat -> let4 w -> length w = (2*m)%nat -> reso j w = false.
Proof. intros Hj H L. rewrite nb_som in L by auto. destruct (reso j w) eqn:R; auto. exfalso. unfold reso in R. destruct j as [|[|j]]; try lia; apply andb_true_iff in R as [R1 R2]; apply Nat.eqb_eq in R1,R2; lia. Qed.
Section F.
Variable v : nat->nat->nat->R. Variable P : vec->vec.
Hypotheses (dA:detr (lA v)<>0%R)(dD:detr (lD v)<>0%R)(dAU:detr (mmr (lA v) (UU v))<>0%R)(dCU:detr (mmr (lC v) (UU v))<>0%R)(p1:(0<L1 v)%R)(p2:(0<L2 v)%R)(ps:(0<=dsc Rplus Rminus Rmult IZR (gr v))%R).
Hypothesis HPr : forall i, (i<4)%nat -> EQ 4 (fun X => lr (P X) i) (fun X => lr (lp v X) i+pw 2 (cq2 v i) (lr X)+pw 3 (cq3 v i) (lr X)).
Notation u := (uR v). Notation nr := (nr v).
Hypotheses (N2:nr 2%nat)(N3:nr 3%nat)(N4:nr 4%nat)(HA:AnV P).
Notation Uc := (Uc v). Notation U1 := (U1 v p1 p2). Notation Pc := (Pc v P). Notation d1R := (d1R v). Notation ro3 := (ro3 v).
Lemma AnV_Pc : AnV Pc.
Proof. unfold Forme2.Pc,tour,Pb,Pa. apply (AnV_comp (Ph 3 (Fs u d1R)) (fun X => Ph 3 _ (Ph 2 _ (S1 v (P (S0 v (Ph 2 (F2 v) X))))))). apply AnV_Ph; lia. apply (AnV_comp (fun X => Ph 2 _ (S1 v (P (S0 v (Ph 2 (F2 v) X))))) (Ph 3 _)); [|apply AnV_Ph; lia]. apply (AnV_comp (fun X => S1 v (P (S0 v (Ph 2 (F2 v) X)))) (Ph 2 _)); [|apply AnV_Ph; lia]. apply (AnV_comp (fun X => P (S0 v (Ph 2 (F2 v) X))) (S1 v)); [|apply AnV_S1]. apply (AnV_comp (fun X => S0 v (Ph 2 (F2 v) X)) P); auto. apply (AnV_comp (Ph 2 (F2 v)) (S0 v)). apply AnV_Ph; lia. apply AnV_S0. Qed.
Lemma Pc_tr X : Pc (tr X) = Pc X. Proof. reflexivity. Qed.
Lemma dev4 j : (j<2)%nat -> exists e, EQ 5 (fun X => zz (Pc X) j) (fun X => u j*zz X j+pw 3 (ro3 j) (zz X)+pw 4 e (zz X)).
Proof. intro Hj. destruct (dev_zz Pc j AnV_Pc Pc_tr Hj) as [q E]. exists (q 4%nat). pose proof (pas3 v P dA dD dAU dCU p1 p2 ps HPr N2 N3 j Hj) as E3.
 set (e1 := fun w:list nat => match w with [i] => if Nat.eqb i j then u j else 0 | _ => 0 end:C). set (q' := fun k => match k with 0 => q 0%nat | 1 => fun w => (q 1%nat w-e1 w)%C | 2 => q 2%nat | 3 => fun w => (q 3%nat w-ro3 j w)%C | _ => fun _ => RtoC 0 end%nat).
 assert (L1': forall X, pw 1 e1 (zz X) = u j*zz X j). { intro X. cbn [pw]. rewrite S4_c. unfold e1. destruct j as [|[|j]]; try lia; cbn [Nat.eqb]; cring. }
 assert (Z: forall X, sC 3 (fun k => pw k (q' k) (zz X)) = sC 3 (fun k => pw k (q k) (zz X))-(u j*zz X j+pw 3 (ro3 j) (zz X))). { intro X. unfold q'. cbn [sC]. rewrite (pw_moins 1),(pw_moins 3),L1'. ring. }
 assert (O: OO 4 (fun X => sC 3 (fun k => pw k (q' k) (zz X)))). { apply (OO_ext' 4 (fun X => sC 3 (fun k => pw k (q k) (zz X))-(u j*zz X j+pw 3 (ro3 j) (zz X)))). intro; now rewrite Z. apply (EQ_trans 4 _ (fun X => zz (Pc X) j)); auto. apply EQ_sym. eapply EQ_trans; [apply (EQ_le 5); [lia|exact E]|]. apply EQ_sym. apply (EQ_ext 4 (fun X => sC 3 (fun k => pw k (q k) (zz X))) (fun X => sC 3 (fun k => pw k (q k) (zz X))+pw 4 (q 4%nat) (zz X))); auto. apply EQ_0. apply OO_pw. }
 assert (HZ: forall X (s:R) i, (i<4)%nat -> zz (fun j => (s*X j)%R) i = RtoC s*zz X i) by (intros X s i Hi; destruct i as [|[|[|[|i]]]]; try lia; unfold zz; apply injective_projections; cbn; ring).
 assert (Nu: forall X, sC 3 (fun k => pw k (q' k) (zz X)) = 0). { intro X. change (sC 3 (fun k => pw k (q' k) (zz (tr X))) = 0). set (T := (Rabs (X 0%nat)+Rabs (X 1%nat)+Rabs (X 2%nat)+Rabs (X 3%nat)+1)%R). pose proof (Rabs_pos (X 0%nat)). pose proof (Rabs_pos (X 1%nat)). pose proof (Rabs_pos (X 2%nat)). pose proof (Rabs_pos (X 3%nat)). assert (T0: (0<T)%R) by (unfold T; lra).
   apply (poly_nul 3 q' zz HZ O (tr X) T T0). intro i. unfold tr. destruct (Nat.ltb_spec i 4). unfold T. destruct i as [|[|[|[|i]]]]; try lia; lra. rewrite Rabs_R0. lra. }
 eapply EQ_trans; [exact E|]. match goal with |- EQ 5 ?f _ => apply (EQ_ext 5 f f); [auto| |apply EQ_refl] end. intro X. change (sC 4 (fun k => pw k (q k) (zz X))) with (sC 3 (fun k => pw k (q k) (zz X))+pw 4 (q 4%nat) (zz X)). f_equal. pose proof (Z X) as z. rewrite Nu in z. transitivity (0+(u j*zz X j+pw 3 (ro3 j) (zz X))). rewrite z. ring. ring. Qed.
Theorem ordre4 : exists e:nat->list nat->C, forall j, (j<2)%nat -> EQ 5 (fun X => zz (tour u 4 e Pc X) j) (fun X => u j*zz X j+pw 3 (ro3 j) (zz X)).
Proof. destruct (dev4 0%nat ltac:(lia)) as [e0 E0]. destruct (dev4 1%nat ltac:(lia)) as [e1 E1]. exists (fun j => match j with O => e0 | _ => e1 end). intros j Hj.
 pose proof (etape_r u Uc U1 4 Pc ro3 (fun j => match j with O => e0 | _ => e1 end) ltac:(lia) N4) as T. eapply EQ_trans; [apply T; auto|]. { intros k Hk. destruct k as [|[|k]]; try lia; assumption. }
 match goal with |- EQ 5 ?f _ => apply (EQ_ext 5 f f); [auto| |apply EQ_refl] end. intro X. rewrite (pw_ext 4 _ (fun _ => 0) (zz X) (zz X)); [|intros w L W; unfold ro; now rewrite (reso_pair j w 2 Hj W L)|auto]. rewrite pw_0. ring. Qed.
End F.
