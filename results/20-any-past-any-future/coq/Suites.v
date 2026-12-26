(* Des suites d'absences choisies d'avance, dans le passe et dans l'avenir ; puis le passage a la limite. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Outils Topo1 Phy Loin Orb Depart Passage Fen Chemin Chemin2 Chemin3 Orbite Absence Limite2. Import ListNotations. Open Scope R_scope.
Notation zb r p := (cz (bar (Dep r p))). Notation wb r p := (cw (bar (Dep r p))).
Lemma zb_eq r p E : Box r p -> zb r p E = -zx r p (-E). Proof. intro B. exact (bar_mv _ E 2%nat (Inv_Dep _ _ B) ltac:(lia)). Qed.
Lemma wb_eq r p E : Box r p -> wb r p E = wx r p (-E). Proof. intro B. exact (bar_mv _ E 3%nat (Inv_Dep _ _ B) ltac:(lia)). Qed.
Fixpoint FC (l:list nat) (r p:R) : Prop := match l with [] => True | n::l => exists r' p', Box r' p' /\ Exc n r p r' p' /\ FC l r' p' end.
Fixpoint PC (l:list nat) (r p:R) : Prop := match l with [] => True | n::l => exists r' p', Box r' p' /\ Exc n r' p' r p /\ PC l r' p' end.
Definition gp0 s := 2*Pp*cl s+(p0-Pp).
Lemma base : Chem (fun _ => rc-dl) gp0.
Proof. split. intro. apply continuous_const. split. intro. apply (cont_lin cl). apply cl_c. unfold gp0. split. intro s. pose proof (cl_b s). split. replace (rc-dl-rc) with (-dl) by ring. rewrite Rabs_Ropp,Rabs_right; unfold dl; lra. apply Rabs_le. unfold Pp in *. split; nra. rewrite cl_0,cl_1. split; ring. Qed.
Section S.
Variable N0:nat.
Hypothesis PCh : forall n, (N0<=n)%nat -> forall gr gp, Chem gr gp -> exists sg gr' gp', (forall t, 0<=sg t<=1) /\ (forall t, continuous sg t) /\ Chem gr' gp' /\ forall t, Exc n (gr (sg t)) (gp (sg t)) (gr' t) (gp' t).
Lemma passe l : (forall n, In n l -> (N0<=n)%nat) -> exists gr gp, Chem gr gp /\ forall t, PC l (gr t) (gp t).
Proof. induction l as [|n l IH]; intro H'. exists (fun _ => rc-dl),gp0. split. apply base. intro t. exact I. destruct IH as [gr [gp [C P]]]. intros; apply H'; now right. destruct (PCh n (H' n (or_introl eq_refl)) gr gp C) as [sg [gr' [gp' [S1 [S2 [C' E]]]]]]. exists gr',gp'. split; auto. intro t. exists (gr (sg t)),(gp (sg t)). split. apply C. split; auto. Qed.
Lemma futur l : (forall n, In n l -> (N0<=n)%nat) -> forall gr gp, Chem gr gp -> exists sg:R->R, forall t, FC l (gr (sg t)) (gp (sg t)).
Proof. induction l as [|n l IH]; intros H' gr gp C. exists (fun t => t). intro t. exact I. destruct (PCh n (H' n (or_introl eq_refl)) gr gp C) as [sg [gr' [gp' [S1 [S2 [C' E]]]]]]. destruct (IH ltac:(intros; apply H'; now right) gr' gp' C') as [sg' Q]. exists (fun t => sg (sg' t)). intro t. exists (gr' (sg' t)),(gp' (sg' t)). split. apply C'. split; auto. Qed.
(* un numero assez grand *)
Definition gd (A:R) : nat := S (Z.to_nat (up (20*Rabs A+1))).
Lemma gd_ok A n : (gd A<=n)%nat -> A<lo n-T1.
Proof. intro Hn. pose proof PI2_3_2 as P3. pose proof PI_4 as P4. pose proof (Rabs_pos A) as A0. destruct (archimed (20*Rabs A+1)) as [U _]. assert (U0: (0<=up (20*Rabs A+1))%Z) by (apply le_IZR; lra). apply le_INR in Hn. unfold gd in Hn. rewrite S_INR,INR_IZR_INZ,Z2Nat.id in Hn by auto. assert (INR n*6<=INR n*(2*PI)) by (apply Rmult_le_compat_l; [apply pos_INR|lra]). pose proof (Rle_abs A). unfold lo. lra. Qed.
Definition n1 := Nat.max N0 4. Definition Mb := 142+720*hi n1.
Definition nu (j:nat) := Nat.max n1 (gd (18/cst_c (1100000+INR j))). Definition nk (K:R) := Nat.max n1 (gd (18/cst_c (142+720*K))).
Lemma hi0 n : 0<=hi n. Proof. unfold hi. pose proof T1_pos. pose proof PI_RGT_0. pose proof (pos_INR n). assert (0<=INR n*(2*PI)) by (apply Rmult_le_pos; lra). lra. Qed.
Fixpoint Sm (i j:nat) : R := match j with O => hi (nu i) | S j => hi (nu i)+Sm (S i) j end.
Lemma nu_ok j : (N0<=nu j)%nat /\ (4<=nu j)%nat /\ 18/cst_c (1100000+INR j)<lo (nu j)-T1. Proof. unfold nu,n1. split. lia. split. lia. apply gd_ok. lia. Qed.
Lemma nk_ok K : (N0<=nk K)%nat /\ (4<=nk K)%nat /\ 18/cst_c (142+720*K)<lo (nk K)-T1. Proof. unfold nk,n1. split. lia. split. lia. apply gd_ok. lia. Qed.
Lemma z00 r p : Box r p -> Rabs (zx r p 0) = 142. Proof. intro B. rewrite z0_ by auto. rewrite Rabs_left; lra. Qed.
Lemma FC_B k : forall r p, Box r p -> FC (repeat n1 k) r p -> forall E, 0<=E<=INR k -> Rabs (zx r p E)<=Mb.
Proof. pose proof (hi0 n1) as H0. induction k as [|k IH]; intros r p B F E HE. - simpl in HE. replace E with 0 by lra. rewrite z00 by auto. unfold Mb. lra.
 - destruct F as [r' [p' [B' [X F]]]]. rewrite S_INR in HE. destruct (absence n1 r p r' p' ltac:(unfold n1; lia) B B' X) as [tau [L1 [Lh [Zs [_ [Zm _]]]]]]. destruct (Rle_dec E tau). apply Zm; lra. replace E with ((E-tau)+tau) by ring. rewrite <- (Ropp_involutive (zx r p (E-tau+tau))),<- Zs,Rabs_Ropp. apply (IH r' p' B' F). lra. Qed.
Lemma PC_B k : forall r p, Box r p -> PC (repeat n1 k) r p -> forall E, 0<=E<=INR k -> Rabs (zb r p E)<=Mb.
Proof. pose proof (hi0 n1) as H0. induction k as [|k IH]; intros r p B F E HE. - simpl in HE. replace E with 0 by lra. rewrite zb_eq,Ropp_0,Rabs_Ropp,z00 by auto. unfold Mb. lra.
 - destruct F as [r' [p' [B' [X F]]]]. rewrite S_INR in HE. destruct (absence n1 r' p' r p ltac:(unfold n1; lia) B' B X) as [tau [L1 [Lh [Zs [_ [Zm _]]]]]]. rewrite zb_eq,Zs,Ropp_involutive by auto. destruct (Rle_dec E tau). apply Zm; lra. replace (-E+tau) with (-(E-tau)) by ring. rewrite <- Rabs_Ropp,<- zb_eq by auto. apply (IH r' p' B' F). lra. Qed.
Lemma FC_O k : forall i r p, Box r p -> FC (map nu (seq i k)) r p -> forall j, (j<k)%nat -> (exists E, INR j<=E<=Sm i j /\ INR (i+j)<=Rabs (zx r p E)) /\ (exists E, INR j<=E<=Sm i j /\ Rabs (zx r p E)<=142).
Proof. induction k as [|k IH]; intros i r p B F j Hj. lia. destruct F as [r' [p' [B' [X F]]]]. destruct (nu_ok i) as [_ [N4 Nb]]. destruct (absence (nu i) r p r' p' N4 B B' X) as [tau [L1 [Lh [Zs [_ [_ [Zh _]]]]]]]. pose proof (hi0 (nu i)) as H0. destruct j as [|j].
 - cbn [Sm INR]. rewrite Nat.add_0_r. split. destruct (Zh (1100000+INR i) ltac:(pose proof (pos_INR i); lra) Nb) as [c [Hc Zc]]. exists c. split. lra. pose proof (Rle_abs (zx r p c)). lra. exists 0. split. lra. rewrite z00; auto; lra.
 - cbn [Sm]. rewrite S_INR. replace (i+S j)%nat with (S i+j)%nat by lia. destruct (IH (S i) r' p' B' F j ltac:(lia)) as [[E1 [H1 Z1]] [E2 [H2 Z2]]]. split. exists (E1+tau). split. lra. rewrite <- (Ropp_involutive (zx r p (E1+tau))),<- Zs,Rabs_Ropp. exact Z1. exists (E2+tau). split. lra. rewrite <- (Ropp_involutive (zx r p (E2+tau))),<- Zs,Rabs_Ropp. exact Z2. Qed.
Lemma PC_O k : forall i r p, Box r p -> PC (map nu (seq i k)) r p -> forall j, (j<k)%nat -> (exists E, INR j<=E<=Sm i j /\ INR (i+j)<=Rabs (zb r p E)) /\ (exists E, INR j<=E<=Sm i j /\ Rabs (zb r p E)<=142).
Proof. induction k as [|k IH]; intros i r p B F j Hj. lia. destruct F as [r' [p' [B' [X F]]]]. destruct (nu_ok i) as [_ [N4 Nb]]. destruct (absence (nu i) r' p' r p N4 B' B X) as [tau [L1 [Lh [Zs [_ [_ [Zh _]]]]]]]. pose proof (hi0 (nu i)) as H0. assert (Zr: forall E, zb r p E = zx r' p' (tau-E)) by (intro E; rewrite zb_eq,Zs,Ropp_involutive by auto; f_equal; ring). destruct j as [|j].
 - cbn [Sm INR]. rewrite Nat.add_0_r. split. destruct (Zh (1100000+INR i) ltac:(pose proof (pos_INR i); lra) Nb) as [c [Hc Zc]]. exists (tau-c). split. lra. rewrite Zr. replace (tau-(tau-c)) with c by ring. pose proof (Rle_abs (zx r' p' c)). lra. exists 0. split. lra. rewrite zb_eq,Ropp_0,Rabs_Ropp,z00; auto; lra.
 - cbn [Sm]. rewrite S_INR. replace (i+S j)%nat with (S i+j)%nat by lia. destruct (IH (S i) r' p' B' F j ltac:(lia)) as [[E1 [H1 Z1]] [E2 [H2 Z2]]]. assert (Zr': forall E, Rabs (zb r p (E+tau)) = Rabs (zb r' p' E)) by (intro E; rewrite Zr,(zb_eq r' p') by auto; rewrite Rabs_Ropp; do 2 f_equal; ring). split. exists (E1+tau). split. lra. rewrite Zr'. exact Z1. exists (E2+tau). split. lra. rewrite Zr'. exact Z2. Qed.
Definition Loi (z w:R->R) t := 0<=w t /\ 95.8<=z t /\ H z w t<=0.
Lemma FC_P K r p : 0<=K -> Box r p -> FC [nk K] r p -> forall t, T1<=t<=T1+K -> Loi (zx r p) (wx r p) t.
Proof. intros K0 B [r' [p' [B' [X _]]]]. destruct (nk_ok K) as [_ [N4 Nb]]. destruct (absence (nk K) r p r' p' N4 B B' X) as [tau [L1 [Lh [Zs [_ [_ [_ Q]]]]]]]. destruct (Q K K0 Nb) as [Q1 _]. exact Q1. Qed.
Lemma PC_P K r p : 0<=K -> Box r p -> PC [nk K] r p -> forall t, 0<=t<=K -> Loi (zb r p) (wb r p) t.
Proof. intros K0 B [r' [p' [B' [X _]]]] t Ht. destruct (nk_ok K) as [_ [N4 Nb]]. destruct (absence (nk K) r' p' r p N4 B' B X) as [tau [L1 [Lh [Zs [Ws [_ [_ Q]]]]]]]. destruct (Q K K0 Nb) as [_ Q2]. destruct (Q2 (tau-t) ltac:(lra)) as [G1 [G2 G3]]. unfold Loi,H in *. rewrite zb_eq,wb_eq,Zs,Ws,Ropp_involutive by auto. replace (-t+tau) with (tau-t) by ring. split. lra. split. lra. replace ((-wx r' p' (tau-t))^2) with (wx r' p' (tau-t)^2) by ring. exact G3. Qed.
End S.
