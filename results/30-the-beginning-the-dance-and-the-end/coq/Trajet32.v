(* In English: from the arrival of any body j, along every finite word u, to the departure of any body k. The boxes and flights of the excursion are
   hypotheses here (HE); Final32.v replaces them by the certified ones. *)
(* De l'arrivee de n'importe quel corps j, le long de n'importe quelle suite u, jusqu'au depart de n'importe quel corps k. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Arc Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Vols6 Point6 Real9 Chemin9 Repos9 Atlas9 Miroir10 Boucle10 Reseau10 Reduit10 Atlas10 Reduit11 Tour11 Figures11 Mots11 Atlas11.
Require Import Evade14 Fini14 Chaine14 Fuite14 Choix14 Ejection14 Deux32 Chaine32 Mouv32 Mots32. Import ListNotations. Open Scope R_scope.
(* les noms : f_j echange 1 et j *)
Definition nom_ (j a:nat) : nat := match j with 2%nat => match a with 1%nat => 2 | 2%nat => 1 | _ => a end | 3%nat => match a with 1%nat => 3 | 3%nat => 1 | _ => a end | _ => a end%nat.
Definition ksj (j:nat) : list nat := match j with 2%nat => [2;1] | 3%nat => [1;2] | _ => [2] end%nat.
Lemma nom_im j : lettre j -> im3 (ksj j) = map3 (nom_ j) (1,3,2)%nat. Proof. intros [->|[->| ->]]; vm_compute; reflexivity. Qed.
Lemma nom_inv j a : lettre j -> lettre a -> nom_ j (nom_ j a) = a /\ lettre (nom_ j a). Proof. intros [->|[->| ->]] [->|[->| ->]]; cbn; unfold lettre; auto. Qed.
Lemma ksj_t j : tous2 (ksj j). Proof. intros k H. unfold lt2. destruct j as [|[|[|[|j]]]]; cbn in H; intuition lia. Qed.
Lemma nom_u j u : lettre j -> (forall a, In a u -> lettre a) -> map (nom_ j) (map (nom_ j) u) = u /\ forall a, In a (map (nom_ j) u) -> lettre a.
Proof. intros Hj H. split. rewrite map_map. rewrite <- (map_id u) at 2. apply map_ext_in. intros a Ha. now apply nom_inv; auto. intros a Ha. apply in_map_iff in Ha. destruct Ha as [x [<- Hx]]. now apply nom_inv; auto. Qed.
Section E.
Variables (nE:nat)(kE:nat->nat)(cE:nat->v4->v4)(NE:nat->v4->v4->R->i5->R)(TE:nat->R->R).
Hypotheses (HE:forall i, (i<nE)%nat -> maillon tm9 (kE i) (cE i) (cE (S i)) (NE i) (TE i))(BE:cE 0%nat = cP9 0%nat)(LE:map kE (seq 0 nE) = lkE)(HF:forall z, bx z -> crit (S6 (cE nE z))).
Variables (NP NF NY NZ NK:nat->v4->v4->R->i5->R)(NB:v4->v4->R->i5->R)(TP TF TY TZ TK:nat->R->R)(TB:R->R).
Hypotheses (HP:forall i, (i<nP)%nat -> maillon tm9 (kP9 i) (cP9 i) (cP9 (S i)) (NP i) (TP i))(HFr:forall i, (i<nF)%nat -> maillon tm9 (kF9 i) (cF9 i) (cF9 (S i)) (NF i) (TF i))
 (HB:maillon tm9 3 (cF9 nF) (rC (cF9 nF)) NB TB)
 (HY:forall i, (i<nY)%nat -> maillon tm9 (kY i) (cY i) (cY (S i)) (NY i) (TY i))(HZ:forall i, (i<nZ)%nat -> maillon tm9 (kZ i) (cZ i) (cZ (S i)) (NZ i) (TZ i))(HK:forall i, (i<nK)%nat -> maillon tm9 (kK i) (cK i) (cK (S i)) (NK i) (TK i)).
Definition MT3 := mot kP9 kF9 kY kZ kK nP nF nY nZ nK cP9 cF9 cY cZ cK NP NF NY NZ NK NB TP TF TY TZ TK TB.
Definition LEl3 := suite kE cE NE TE nE. Definition LAr := List.rev (map rvl LEl3).
Lemma MT3k bs m : map lk (MT3 m bs) = motk lkP lkF lkY lkZ Mots11.lkK m bs. Proof. rewrite lkK_eq. exact (lk_mot kP9 kF9 kY kZ kK nP nF nY nZ nK cP9 cF9 cY cZ cK NP NF NY NZ NK NB TP TF TY TZ TK TB bs m). Qed.
Lemma MT3c bs m : chem tm9 (base cP9 m) (MT3 m bs) (base cP9 (fin_m m bs)).
Proof. exact (mot_ok kP9 kF9 kY kZ kK nP nF nY nZ nK cP9 cF9 cY cZ cK NP NF NY NZ NK NB TP TF TY TZ TK TB tm9 HP HFr HB HY HZ HK eq_refl eq_refl eq_refl S0 S1 SY SZ eq_refl SK bs m). Qed.
Lemma cLE3 : chem tm9 (cP9 0%nat) LEl3 (cE nE). Proof. pose proof (chem_suite tm9 kE cE NE TE nE HE) as q. rewrite BE in q. exact q. Qed.
Lemma cLA3 : chem tm9 (rC (cE nE)) LAr (cP9 0%nat). Proof. pose proof (chem_rvl tm9 LEl3 _ _ cLE3) as q. rewrite S0 in q. exact q. Qed.
Lemma kLE3 : map lk LEl3 = lkE. Proof. unfold LEl3. now rewrite lk_suite. Qed.
Lemma kLA3 : map lk LAr = lkA. Proof. unfold LAr. rewrite lk_rvl. now rewrite kLE3. Qed.
Definition HH3 (u:list nat)(k:nat) : list lien := LAr++MT3 false (blocs3 u k)++LEl3.
Lemma HH3_c u k : lettre k -> (forall a, In a u -> lettre a) -> chem tm9 (rC (cE nE)) (HH3 u k) (cE nE).
Proof. intros Hk H. apply (chem_app tm9 _ _ (cP9 0%nat)). exact cLA3. apply (chem_app tm9 _ _ (cP9 0%nat)). pose proof (MT3c (blocs3 u k) false) as q. rewrite (proj1 (blocs3_ok u k Hk H)) in q. exact q. exact cLE3. Qed.
Lemma HH3_k u k : map lk (HH3 u k) = kd3 u k. Proof. unfold HH3,kd3. rewrite !map_app,kLA3,kLE3,MT3k. reflexivity. Qed.
Lemma HH3_0 u k : HH3 u k<>[]. Proof. intro E. apply (f_equal (map lk)) in E. rewrite HH3_k in E. unfold kd3 in E. apply app_eq_nil in E. destruct E as [E _]. vm_compute in E. discriminate E. Qed.
Theorem trajet_ : forall (u:list nat)(j k:nat), lettre j -> lettre k -> (forall a, In a u -> lettre a) -> exists (q:mouvement)(tau:nat->R)(v:list nat)(m:nat), length v = S m /\ (0<m)%nat /\ solution_globale 1 1 1 q /\ (forall t, energie 1 1 1 q t = -1) /\ tau 0%nat = 0 /\
 (forall i, (i<m)%nat -> tau i<tau (S i)) /\ (forall i, (i<=m)%nat -> type (nth i v 0%nat) q (tau i)) /\ (forall t j, 0<=t<=tau m -> type j q t -> exists i, (i<=m)%nat /\ tau i = t /\ nth i v 0%nat = j) /\ rl v u /\ s_arrive q j 0 /\ s_echappe q k (tau m).
Proof. intros u0 j k0 Hj Hk0 Hu0. destruct (nom_u j u0 Hj Hu0) as [Eu Hu]. destruct (nom_inv j k0 Hj Hk0) as [Ek Hk]. set (u := map (nom_ j) u0) in *. set (k := nom_ j k0) in *.
 pose proof (HH3_c u k Hk Hu) as CH. pose proof (HH3_0 u k) as H0. destruct (existe_d tm9 (cE nE) (cE nE) (HH3 u k) CH) as [z [s HS]].
 destruct (mouvement_d tm9 (cE nE) (cE nE) (HH3 u k) tm9_0 CH H0 HF HF (ksj j) z s (ksj_t j) HS) as [q [Q [tau [_ [_ [_ [F1 [F1' [F2 [F3 [F4 [F5 [F6 F7]]]]]]]]]]]]].
 exists q,tau,(Ld (HH3 u k) (ksj j)),(length (HH3 u k)). split. apply Ld_len. split. { destruct (HH3 u k); [congruence|simpl; lia]. } repeat (split; [assumption|]).
 destruct (lecture_d u k Hk Hu) as [L1 [a [c L2]]]. destruct (lets_map3' (nom_ j) (kd3 u k) (1,3,2)%nat) as [m1 m2]. rewrite <- nom_im in m1,m2 by exact Hj. unfold Ld in *. rewrite HH3_k in *. rewrite m1,m2,L2 in *.
 split. { assert (E: tiers3 (im3 (ksj j))::map (nom_ j) (lets (1,3,2)%nat (kd3 u k)) = map (nom_ j) (2%nat::lets (1,3,2)%nat (kd3 u k))) by (rewrite nom_im by exact Hj; reflexivity). rewrite E. rewrite <- Eu. exact (rl_map (nom_ j) _ _ L1). }
 split. { assert (E: deux3 (fs (im3 (ksj j)) [3%nat]) = j) by (destruct Hj as [->|[->| ->]]; vm_compute; reflexivity). now rewrite E in F6. }
 cbn [map3 deux3] in F7. now rewrite Ek in F7. Qed.
End E.
