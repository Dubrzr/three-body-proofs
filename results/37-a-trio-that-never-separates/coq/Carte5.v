(* Les coefficients de P le long d'une direction sont dans les encadrements calcules. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Long2 Orb2 Geo2 Nomb2 Exist2 Dep2 Etats2 Inv2 Rel2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pas3b Pas3ok Chaine3 Fin3 Serie Alg Subst Subst2 An Germ FlotA FlotB Racine Arr Arr2 Arr3 Depart3 Vol Temps Carte4. Import ListNotations. Open Scope R_scope.
Definition tr (X:vec) : vec := fun i => if Nat.ltb i 4 then X i else 0.
Lemma tr_4 X : (forall i, (4<=i)%nat -> X i = 0) -> tr X = X. Proof. intro H. apply functional_extensionality. intro i. unfold tr. destruct (Nat.ltb_spec i 4); auto. symmetry. now apply H. Qed.
Lemma tr_tr X : tr (tr X) = tr X. Proof. apply tr_4. intros i Hi. unfold tr. now replace (Nat.ltb i 4) with false by (symmetry; now apply Nat.ltb_ge). Qed.
Lemma tr_bv X t : 0<=t -> bv X t -> bv (tr X) t. Proof. intros H B i. unfold tr. destruct (Nat.ltb i 4). apply B. now rewrite Rabs_R0. Qed.
(* le premier etat contient le depart *)
Lemma I8c : eqm (cC etat_0) I8 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wf0 : wf etat_0. Proof. split; [|split]; vm_compute; reflexivity. Qed.
Lemma ded0 x : (forall i, (i<8)%nat -> Rabs (x i-vc etat_0 i)<=q (cY etat_0)) -> dedans etat_0 x.
Proof. intros H i Hi. replace (ap (mC etat_0) (fun k => x k-vc etat_0 k) i) with (x i-vc etat_0 i). now apply H. symmetry. rewrite <- (ap_I (fun k => x k-vc etat_0 k) i Hi). apply ap_ext; auto. intros j Hj. unfold mC. rewrite (eqm_ok _ _ I8c). now apply I8_. Qed.
Lemma depE_ext p E E' i : (forall k, (k<4)%nat -> E k = E' k) -> depE p E i = depE p E' i. Proof. intro H. unfold depE. cas i 8%nat; rewrite ?H by lia; reflexivity. Qed.
Section C.
Variables (Q:R->vec)(T:R)(p pT:vec). Hypothesis O : orbite etat_0 Q T p pT.
Variables (r:R)(z:vec->R->vec)(y:vec->vec)(w:vec->R->vec)(b:vec->vec)(eta e':R).
Hypotheses (r0:0<r)(e0:0<eta)(e1:0<e')(Hy:forall i, (i<11)%nat -> An (fun X => y X i))(Hy0:forall i, (i<11)%nat -> y z0 i = full pT i)(Hb:forall i, (i<13)%nat -> An (fun X => b X i))(Hb0:forall i, (i<13)%nat -> b z0 i = bas pT i).
Hypothesis H : forall X, bv X r -> (solB (z X) (-eta) (T+eta) /\ (forall i, (i<11)%nat -> z X 0 i = full (st p X) i) /\ (forall i, (i<11)%nat -> z X T i = y X i) /\ forall u i, 0<=u<=T -> (i<11)%nat -> Rabs (z X u i-Q u i)<=1) /\
  (forall t, -e'<t<31/32+e' -> forall i, (i<13)%nat -> is_derive (fun t => w X t i) t (cfin (w X t) i)) /\ (forall i, (i<13)%nat -> w X 0 i = wi (y X) i) /\ (forall i, (i<13)%nat -> w X (31/32) i = b X i) /\ (forall u i, 0<=u<=31/32 -> (i<13)%nat -> Rabs (w X u i-bas pT i)<=1).
Definition Pp (X:vec) : vec := fun j => if Nat.ltb j 4 then out (b (tr X)) j-out (b z0) j else 0.
Lemma tr_z0 : tr z0 = z0. Proof. apply tr_4. reflexivity. Qed.
Lemma Pp_tr X : Pp (tr X) = Pp X. Proof. unfold Pp. now rewrite tr_tr. Qed.
Lemma out_an j : An (fun X => out (b X) j).
Proof. assert (HB: forall i, (i<11)%nat -> An (fun X => b X i)) by (intros; apply Hb; lia). assert (L: An (fun X => /sqrt ((b X 2%nat*b X 2%nat+b X 3%nat*b X 3%nat)*b X 9%nat))).
 { apply (An_isq (fun X => (b X 2%nat*b X 2%nat+b X 3%nat*b X 3%nat)*b X 9%nat)). anp HB. rewrite !Hb0 by lia. unfold bas. rewrite !wi_lt by lia. cbn [full]. destruct (oNT _ _ _ _ _ O) as [_ [n2 _]]. unfold r2 in *. apply Rmult_lt_0_compat; auto. now apply Rinv_0_lt_compat,sqrt_lt_R0. }
 unfold out. destruct j as [|[|[|j]]]; repeat first [exact L|apply An_cst|apply HB; lia|apply An_mult|apply An_minus|apply An_plus]. Qed.
Lemma tr_an i : An (fun X => tr X i). Proof. unfold tr. destruct (Nat.ltb i 4). apply An_var. apply An_cst. Qed.
Theorem Pp_an : (forall i, An (fun X => Pp X i) /\ Pp z0 i = 0) /\ forall i X, (4<=i)%nat -> Pp X i = 0.
Proof. split. 2: { intros i X Hi. unfold Pp. now replace (Nat.ltb i 4) with false by (symmetry; now apply Nat.ltb_ge). } intro i. unfold Pp. destruct (Nat.ltb i 4). 2: { split; auto. apply An_cst. } split.
 - apply An_minus; [|apply An_cst]. apply (An_comp (fun X => out (b X) i) 4 (fun k X => tr X k)). apply out_an. intros k Hk. split. apply tr_an. now rewrite tr_z0. intros k X Hk. unfold tr. now replace (Nat.ltb k 4) with false by (symmetry; now apply Nat.ltb_ge).
 - rewrite tr_z0. ring. Qed.
Lemma net_loc : exists r', 0<r' /\ forall X, bv X r' -> net (st p X).
Proof. pose proof (st_an p) as A. assert (E: forall i, (i<8)%nat -> st p z0 i = p i) by (intros; now apply (sts Q T p pT O)). destruct (oN _ _ _ _ _ O) as [n3 [n2 n1]].
 assert (G: forall f:vec->R, An f -> 0<f z0 -> exists r', 0<r' /\ forall X, bv X r' -> 0<f X). { intros f Hf P0. destruct (An_cont f (f z0/2) Hf ltac:(lra)) as [r' [p' q']]. exists r'. split; auto. intros X B. pose proof (q' X B) as h. apply Rabs_le_between in h. lra. }
 destruct (G (fun X => r3 (st p X))) as [s3 [p3 q3]]. unfold r3. apply An_plus; apply An_mult; apply A. unfold r3 in *. now rewrite !E by lia.
 destruct (G (fun X => r2 (st p X))) as [s2 [p2 q2]]. unfold r2. apply An_plus; apply An_mult; apply A. unfold r2 in *. now rewrite !E by lia.
 destruct (G (fun X => r1 (st p X))) as [s1 [p1 q1]]. unfold r1,X1,Y1. apply An_plus; apply An_mult; apply An_plus; apply A. unfold r1,X1,Y1 in *. now rewrite !E by lia.
 exists (Rmin s3 (Rmin s2 s1)). split. repeat apply Rmin_glb_lt; auto. intros X B. pose proof (Rmin_l s3 (Rmin s2 s1)). pose proof (Rmin_r s3 (Rmin s2 s1)). pose proof (Rmin_l s2 s1). pose proof (Rmin_r s2 s1). split; [|split]; [apply q3|apply q2|apply q1]; apply (bv_le X (Rmin s3 (Rmin s2 s1))); auto; lra. Qed.
Lemma majb (f:vec) n : exists M, 0<=M /\ forall i, (i<n)%nat -> Rabs (f i)<=M.
Proof. induction n as [|n [M [M0 HM]]]. exists 0. split. lra. intros; lia. exists (M+Rabs (f n)). pose proof (Rabs_pos (f n)). split. lra. intros i Hi. destruct (Nat.eq_dec i n) as [->|N]. lra. pose proof (HM i ltac:(lia)). lra. Qed.
Theorem dir_ok (L DF:list dirv) (kd:nat) (s':etat2) N' K' a1 a2 a3 a4 B : let d := [a1;a2;a3;a4] in (forall l, Rabs (dv d l)<=1) -> T = duree lpas -> wf s' -> mene etat_0 s' lpas -> okC etat_0 L lpas s' DF -> (kd<length L)%nat -> nth kd L D0 = ini etat_0 (vect d) -> fin3 N' K' s' (nth kd DF D0) = Some B ->
 exists a:nat->jt, (forall j, (j<4)%nat -> inb (j1 (a j)) (nb j B) /\ inb (j2 (a j)) (nb (4+j) B) /\ inb (j3 (a j)) (nb (8+j) B)) /\ forall j, (j<4)%nat -> J3 (fun e => Pp (fun l => e*dv d l) j) (Jt 0 (j1 (a j)) (j2 (a j)) (j3 (a j))).
Proof. intros d Hd HTl W' MM [_ OC] Hkd Ek C2. pose proof (ded0 p (opos _ _ _ _ _ O)) as Dp. pose proof (oT0 _ _ _ _ _ O) as T0. pose proof (oy _ _ _ _ _ O) as p3. pose proof (oRp _ _ _ _ _ O) as pr. set (X := fun (e:R) (l:nat) => e*dv d l).
 assert (dv4: forall l, (4<=l)%nat -> dv d l = 0) by (intros l Hl; unfold dv,d; rewrite nth_overflow; [reflexivity|cbn; lia]).
 assert (TX: forall e, tr (X e) = X e) by (intro e; apply tr_4; intros l Hl; unfold X; rewrite dv4 by auto; ring).
 assert (BX: forall e, Rabs e<=r -> bv (X e) r). { intros e He l. unfold X. rewrite Rabs_mult. pose proof (Hd l). pose proof (Rabs_pos e). pose proof (Rabs_pos (dv d l)). rewrite <- (Rmult_1_r r). apply Rmult_le_compat; auto. }
 assert (X0: X 0 = z0) by (apply functional_extensionality; intro l; unfold X,z0; ring).
 rewrite <- HTl in OC. destruct MM as [M1 _]. destruct (M1 p Dp) as [_ [Nx' [AR [Dx' _]]]]. rewrite <- HTl in AR. set (x' := flot lpas p) in *.
 pose proof (ini_ok etat_0 p a1 a2 a3 a4 wf0 Dp) as I0'. cbv zeta in I0'. fold d in I0'. rewrite <- Ek in I0'. destruct (OC p kd _ _ _ Dp Hkd I0') as [X1' [X2' [X3' [O' J']]]].
 (* les mouvements de la famille *)
 destruct (majn 11 (fun t i _ => Q t i) 0 T (Rlt_le _ _ T0)) as [MQ [mq HQ]]. { intros t i s Ht Hi. apply (ex_derive_continuous (V:=R_NormedModule) (fun t => Q t i)). eexists. exact (oS _ _ _ _ _ O (-1) (T+1) t ltac:(lra) i Hi). }
 destruct net_loc as [rn [rn0 HN]]. set (rr := Rmin r rn). assert (rr0: 0<rr) by now apply Rmin_glb_lt. assert (l1: rr<=r) by apply Rmin_l. assert (l2: rr<=rn) by apply Rmin_r.
 assert (BN: forall e, Rabs e<=rr -> net (st p (X e))). { intros e He. apply HN. intros l. unfold X. rewrite Rabs_mult. pose proof (Hd l). pose proof (Rabs_pos e). pose proof (Rabs_pos (dv d l)). rewrite <- (Rmult_1_r rn). apply Rmult_le_compat; auto; lra. }
 assert (FU: forall e, Rabs e<=rr -> forall t, 0<=t<=T -> forall i, (i<11)%nat -> z (X e) t i = full (z (X e) t) i). { intros e He t Ht i Hi. destruct (H (X e) (BX e ltac:(lra))) as [[S1 [S2 _]] _].
   assert (NB: bonG (z (X e) 0)). { destruct (full_bon _ (BN e He)) as [b1 [b2 b3]]. unfold bonG,r3,r2,r1,X1,Y1 in *. rewrite !S2 by lia. auto. }
   destruct (bon_full _ (bon_flot (z (X e)) (-eta) (T+eta) 0 S1 ltac:(lra) NB t ltac:(lra))) as [_ E]. apply E. }
 assert (PH: phys (fun e t => z (X e) t) T (MQ+1) rr). { intros e He. destruct (H (X e) (BX e ltac:(lra))) as [[S1 [_ [_ S4]]] _]. split; [|split].
   - intros t i Ht Hi. apply S1; auto. lra. - intros t i Ht Hi. pose proof (S4 t i Ht Hi) as h. pose proof (HQ t Ht i false Hi) as h2. cbv beta in h2. replace (z (X e) t i) with ((z (X e) t i-Q t i)+Q t i) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. - intros t i Ht Hi. now apply FU. }
 assert (J0: forall i, (i<8)%nat -> J3 (fun e => z (X e) 0 i) (e8J p (X1v p (Eo (dv d))) (X2v (Eo (dv d))) o_ i)).
 { intros i Hi. apply (J3_ext (fun e => depE p (fun l => e*Eo (dv d) l) i)); [|now apply dep_J3]. exists rr. split; auto. intros e He. destruct (H (X e) (BX e ltac:(lra))) as [[_ [S2 _]] _]. rewrite S2 by lia. rewrite full_lt by auto. unfold st. apply depE_ext. intros k Hk. unfold Eo,X. ring. }
 pose proof (J' (fun e t => z (X e) t) (MQ+1) rr rr0 PH J0) as JT. cbv beta in JT. change (flot lpas p) with x' in JT.
 destruct (fin3_ok N' K' s' (nth kd DF D0) B x' X1' X2' X3' W' Dx' O' C2) as [_ [_ [a [Ba Ja]]]]. destruct (majb (bas pT) 13) as [Mb [mb Hbb]].
 assert (JO: forall j, (j<4)%nat -> J3 (fun e => out (w (X e) (31/32)) j) (a j)).
 { apply (Ja (fun e => z (X e) T) (fun e => w (X e)) (Mb+1) rr rr0 JT). - intros e He i Hi. apply FU; auto. lra.
   - intros e He. destruct (H (X e) (BX e ltac:(lra))) as [_ [K1 [_ [_ K4]]]]. split. intros t i Ht Hi. apply K1; auto. lra. intros t i Ht Hi. pose proof (K4 t i Ht Hi) as h. pose proof (Hbb i Hi). replace (w (X e) t i) with ((w (X e) t i-bas pT i)+bas pT i) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra.
   - intros e He i Hi. destruct (H (X e) (BX e ltac:(lra))) as [[_ [_ [S3 _]]] [_ [K2' _]]]. rewrite K2' by auto. apply wi_ext; auto. intros k Hk. symmetry. now apply S3. }
 exists a. split; auto. intros j Hj. pose proof (JO j Hj) as J1.
 assert (Ea: j0 (a j) = out (b z0) j). { destruct J1 as [C [rj [_ [rp h]]]]. pose proof (h 0 ltac:(rewrite Rabs_R0; lra)) as h0. unfold p4,jv in h0. rewrite !Rmult_0_l,Rmult_0_r,Rplus_0_r in h0. rewrite X0 in h0. destruct (H z0 (bvz r (Rlt_le _ _ r0))) as [_ [_ [_ [K3 _]]]]. rewrite (out_ext _ (b z0) j) in h0 by (intros; apply K3; lia). apply Rabs_le_between in h0. lra. }
 apply (J3_ext (fun e => out (w (X e) (31/32)) j-out (b z0) j)). { exists rr. split; auto. intros e He. unfold Pp. replace (Nat.ltb j 4) with true by (symmetry; now apply Nat.ltb_lt). fold (X e). rewrite TX. f_equal. destruct (H (X e) (BX e ltac:(lra))) as [_ [_ [_ [K3 _]]]]. apply out_ext. intros; apply K3; lia. }
 eapply J3_eq; [|exact (J3_moins _ _ _ _ J1 (J3_cst (out (b z0) j)))]. unfold jsu. cbn [j0 j1 j2 j3]. rewrite Ea. f_equal; ring. Qed.
End C.
