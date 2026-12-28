(* Tant que l'horloge n'a pas depasse t5 < B, la solution regularisee et le mouvement de Newton coincident. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Bloc1 Bloc4 Bloc5 Bloc7 Lien1 Lien2 Lien3 Lien4 Lien5 Trois. Require Ham. Import ListNotations. Open Scope R_scope.
Definition th (f:R->vec) (t:R) := RInt (fun u => lam (f u)) 0 t.
Definition Pk (x:vec) := R1 x<>0 /\ R2 x<>0 /\ R3 x<>0.
Lemma lam_pos x : 0<=lam x. Proof. unfold lam,R1,R2,R3. pose proof (Rle_0_sqr (x 0%nat)). pose proof (Rle_0_sqr (x 2%nat)). pose proof (Rle_0_sqr (x 4%nat)). unfold Rsqr in *. repeat apply Rmult_le_pos; lra. Qed.
Lemma loc_eps (P:R->Prop) t : locally t P -> exists d, 0<d /\ forall u, Rabs (u-t)<d -> P u. Proof. intros [d H]. exists d. split. apply cond_pos. intros u Hu. apply H. exact Hu. Qed.
Lemma Gn_lin l y i : (i<11)%nat -> Gn l y i = l*Gn 1 y i. Proof. intro H. cas i 11%nat; try lia; cbn [Gn]; ring. Qed.
Section L.
Variables (m:mouvement)(A B:R). Hypotheses (N:newton m A B)(A0:A<0)(B0:0<B)(Ar:arret m 0)(NA:~aligne m 0).
Variables (f:R->vec)(Af Bf:R). Hypothesis D : depuis (y0 m) f Af Bf.
Variables (ep ps0:R). Hypotheses (Ep:ep*ep = 1)(E0:forall i, (i<11)%nat -> Zh f ep ps0 0 i = Yn m 0 i).
Let So := Sol m f Af Bf D. Let Jo : Af<0<Bf := Jf m f Af Bf D.
Let G6 := F6 m f Af Bf D. Let G7 := F7 m f Af Bf D. Let GK := FK m A B N A0 B0 NA f Af Bf D.
Lemma cfi t i : Af<t<Bf -> (i<9)%nat -> is_derive (fun t => f t i) t (F (f t) i). Proof. intros Ht Hi. now apply (So t Ht). Qed.
Lemma cR (g:vec->R) t : (g = R1 \/ g = R2 \/ g = R3) -> Af<t<Bf -> continuous (fun u => g (f u)) t.
Proof. intros Hg Ht. pose proof (cfi t 0%nat Ht ltac:(lia)) as D0. pose proof (cfi t 2%nat Ht ltac:(lia)) as D2. pose proof (cfi t 4%nat Ht ltac:(lia)) as D4. destruct Hg as [-> |[-> | ->]]; eapply cont_der; unfold R1,R2,R3; der. Qed.
Lemma cla t : Af<t<Bf -> continuous (fun u => lam (f u)) t.
Proof. intro Ht. pose proof (cfi t 0%nat Ht ltac:(lia)) as D0. pose proof (cfi t 2%nat Ht ltac:(lia)) as D2. pose proof (cfi t 4%nat Ht ltac:(lia)) as D4. eapply cont_der. unfold lam,R1,R2,R3. der. Qed.
Lemma dth t : Af<t<Bf -> is_derive (th f) t (lam (f t)).
Proof. intro Ht. apply (is_derive_RInt (fun u => lam (f u)) (th f) 0 t).
 - assert (L: locally t (fun u => Af<u<Bf)). { apply (open_and (fun u => Af<u) (fun u => u<Bf)); [apply open_gt|apply open_lt|exact Ht]. } eapply filter_imp; [|exact L]. intros u Hu. apply (RInt_correct (V:=R_CompleteNormedModule)). apply (ex_RInt_continuous (V:=R_CompleteNormedModule)). intros z Hz. apply cla. pose proof Jo. unfold Rmin,Rmax in Hz. destruct (Rle_dec 0 u); lra.
 - now apply cla. Qed.
Lemma th0 : th f 0 = 0. Proof. unfold th. rewrite RInt_point. reflexivity. Qed.
Lemma th_mono s t : 0<=s<=t -> t<Bf -> th f s<=th f t.
Proof. intros H K. pose proof Jo. pose proof (mono_neg (fun t => -th f t) (fun t => -lam (f t)) s t ltac:(lra)) as Q. cbv beta in Q. assert (-th f t<=-th f s); [|lra]. apply Q. intros u Hu. apply dopp. apply dth. lra. intros u Hu. pose proof (lam_pos (f u)). lra. Qed.
Lemma lPk t : Af<t<Bf -> Pk (f t) -> locally t (fun u => Pk (f u)).
Proof. intros Ht [P1 [P2 P3]]. assert (G: forall g, (g = R1 \/ g = R2 \/ g = R3) -> g (f t)<>0 -> locally t (fun u => g (f u)<>0)). { intros g Hg H. exact (cR g t Hg Ht (fun y => y<>0) (open_neq 0 (g (f t)) H)). } apply filter_and; [apply G; auto|apply filter_and; apply G; auto]. Qed.
Lemma lth t : Af<t<Bf -> A<th f t<B -> locally t (fun u => A<th f u<B).
Proof. intros Ht H. pose proof (cont_der _ _ _ (dth t Ht)) as C. apply (C (fun y => A<y<B)). apply (open_and (fun y => A<y) (fun y => y<B)); [apply open_gt|apply open_lt|exact H]. Qed.
Variable t5 : R. Hypothesis T5 : 0<t5<B.
Lemma pont s : 0<=s<Bf -> (forall u, 0<=u<=s -> Pk (f u)) -> th f s<=t5 -> forall u i, 0<=u<=s -> (i<11)%nat -> Zh f ep ps0 u i = Yn m (th f u) i.
Proof. intros Hs HP Hth. pose proof Jo as J. assert (Hu: forall u, 0<=u<=s -> 0<=th f u<=t5). { intros u Hu. pose proof (th_mono 0 u ltac:(lra) ltac:(lra)) as K. rewrite th0 in K. pose proof (th_mono u s ltac:(lra) ltac:(lra)). lra. }
 assert (G: forall t, 0<=t<=s -> exists d, 0<d /\ forall u, Rabs (u-t)<d -> Pk (f u) /\ A<th f u<B). { intros t Ht. apply loc_eps. apply filter_and. apply lPk. lra. now apply HP. apply lth. lra. pose proof (Hu t Ht). lra. }
 destruct (G 0 ltac:(lra)) as [d1 [d1p H1]]. destruct (G s ltac:(lra)) as [d2 [d2p H2]]. set (A' := -Rmin d1 (-Af)). set (B' := s+Rmin d2 (Bf-s)).
 assert (HA: A'<0 /\ Af<=A' /\ -d1<=A'). { unfold A'. pose proof (Rmin_l d1 (-Af)). pose proof (Rmin_r d1 (-Af)). assert (0<Rmin d1 (-Af)) by (apply Rmin_glb_lt; lra). lra. } assert (HB: s<B' /\ B'<=Bf /\ B'<=s+d2). { unfold B'. pose proof (Rmin_l d2 (Bf-s)). pose proof (Rmin_r d2 (Bf-s)). assert (0<Rmin d2 (Bf-s)) by (apply Rmin_glb_lt; lra). lra. }
 assert (Q: forall t, A'<t<B' -> Pk (f t) /\ A<th f t<B). { intros t Ht. destruct (Rlt_dec t 0). apply H1. rewrite Rabs_left; lra. destruct (Rle_dec t s). split. apply HP. lra. pose proof (Hu t ltac:(lra)). lra. apply H2. rewrite Rabs_right; lra. }
 intros u i Hui Hi. apply (unic_new (Zh f ep ps0) (fun u => Yn m (th f u)) (fun u => lam (f u)) 0 s 0); auto; try lra.
 - intros t Ht. apply cla. lra.
 - intros t j Ht Hj. assert (S': solB f A' B') by (apply (solB_inc f Af Bf); [lra|lra|exact So]). assert (g6: forall t, A'<t<B' -> f t 6%nat = 1) by (intros z Hz; apply G6; lra). assert (g7: forall t, A'<t<B' -> f t 7%nat = 1) by (intros z Hz; apply G7; lra). assert (gK: forall t, A'<t<B' -> Kx (f t) = 0) by (intros z Hz; apply GK; lra). assert (gP: forall t, A'<t<B' -> R1 (f t)<>0 /\ R2 (f t)<>0 /\ R3 (f t)<>0) by (intros z Hz; apply (Q z Hz)). apply (dZh f A' B' ep ps0); auto; lra.
 - intros t j Ht Hj. rewrite Gn_lin by auto. eapply dval. apply (is_derive_comp (fun s => Yn m s j) (th f) t (Gn 1 (Yn m (th f t)) j) (lam (f t))). apply (dYn m A B); auto. pose proof (Hu t Ht). lra. apply dth. lra. unfold scal. simpl. unfold mult. simpl. reflexivity.
 - intros j Hj. rewrite th0. now apply E0. Qed.
Lemma cth t : Af<t<Bf -> continuous (th f) t. Proof. intro Ht. eapply cont_der. now apply dth. Qed.
Lemma egR s : 0<s<Bf -> th f s<=t5 -> (forall u, 0<=u<s -> Pk (f u)) -> R1 (f s) = ecart m 2 3 (th f s) /\ R2 (f s) = ecart m 1 3 (th f s) /\ R3 (f s) = ecart m 1 2 (th f s).
Proof. intros Hs Hth HP. pose proof Jo as J. assert (Hh: A<th f s<B). { pose proof (th_mono 0 s ltac:(lra) ltac:(lra)) as K. rewrite th0 in K. lra. }
 assert (G: forall (g:vec->R) i j, (g = R1 \/ g = R2 \/ g = R3) -> corps i -> corps j -> i<>j -> (forall u, 0<=u<s -> g (f u) = ecart m i j (th f u)) -> g (f s) = ecart m i j (th f s)).
 { intros g i j Hg Hi Hj Dij H. assert (C: continuous (fun u => ecart m i j (th f u)) s). { apply (continuous_comp (th f) (ecart m i j)). apply cth. lra. eapply cont_der. apply (dec m A B N); auto. } assert (Cg: continuous (fun u => g (f u)) s) by (apply cR; auto; lra).
  assert (U1: g (f s)-ecart m i j (th f s)<=0). { apply (clos (fun u => g (f u)-ecart m i j (th f u)) s). apply (continuous_minus (fun u => g (f u)) (fun u => ecart m i j (th f u)) s Cg C). lra. intros u Hu. rewrite H by lra. lra. }
  assert (U2: ecart m i j (th f s)-g (f s)<=0). { apply (clos (fun u => ecart m i j (th f u)-g (f u)) s). apply (continuous_minus (fun u => ecart m i j (th f u)) (fun u => g (f u)) s C Cg). lra. intros u Hu. rewrite H by lra. lra. } lra. }
 assert (E: forall u, 0<=u<s -> forall i, (i<11)%nat -> Zh f ep ps0 u i = Yn m (th f u) i). { intros u Hu i Hi. apply (pont u); auto; try lra. intros v Hv. apply HP. lra. pose proof (th_mono u s ltac:(lra) ltac:(lra)). lra. }
 assert (I: forall a b, a<>0 -> /a = /b -> a = b). { intros a b Ha H. rewrite <- (Rinv_inv a),<- (Rinv_inv b). now rewrite H. }
 repeat split; apply G; auto using c1,c2,c3; intros u Hu; destruct (HP u Hu) as [P1 [P2 P3]]; apply I; auto. exact (E u Hu 8%nat ltac:(lia)). exact (E u Hu 9%nat ltac:(lia)). exact (E u Hu 10%nat ltac:(lia)). Qed.
Theorem suivi T : 0<=T<Bf -> th f T<=t5 -> forall u, 0<=u<=T -> Pk (f u) /\ forall i, (i<11)%nat -> Zh f ep ps0 u i = Yn m (th f u) i.
Proof. intros HT Hth. pose proof Jo as J. assert (HP: forall u, 0<=u<=T -> Pk (f u)).
 { apply induc. lra.
  - destruct (qp m A B N A0 B0) as [P1 [P2 P3]]. destruct (R0 m A B N A0 B0 NA) as [e1 [e2 e3]]. pose proof (f0 m f Af Bf D) as E. unfold Pk. replace (R1 (f 0)) with (R1 (y0 m)) by (unfold R1; now rewrite !E by lia). replace (R2 (f 0)) with (R2 (y0 m)) by (unfold R2; now rewrite !E by lia). replace (R3 (f 0)) with (R3 (y0 m)) by (unfold R3; now rewrite !E by lia). rewrite e1,e2,e3. repeat split; lra.
  - intros s Hs H. pose proof (th_mono s T ltac:(lra) ltac:(lra)) as K. pose proof (th_mono 0 s ltac:(lra) ltac:(lra)) as K0. rewrite th0 in K0. destruct (egR s ltac:(lra) ltac:(lra) H) as [e1 [e2 e3]]. unfold Pk. rewrite e1,e2,e3. repeat split; apply (nzc m A B N); auto using c1,c2,c3; lra.
  - intros s Hs H. destruct (loc_eps _ s (lPk s ltac:(lra) (H s ltac:(lra)))) as [d [d0 Hd]]. exists (d/2). split. lra. intros u Hu _. apply Hd. rewrite Rabs_right; lra. }
 intros u Hu. split. now apply HP. intros i Hi. apply (pont T); auto. Qed.
End L.
