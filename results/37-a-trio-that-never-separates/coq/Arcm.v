(* Morceaux de trajectoire bornes : on peut les retourner, les tourner, les agrandir, les mettre bout a bout sans fin. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog2 Boule2 Champ2 Flot2 Flot3 Mat2 Pasok2 Long2 Orb2 Geo2 Inv2 Simi. Import ListNotations. Open Scope R_scope.
Definition Arcm (M D:R)(x y:vec) := 0<D /\ exists f e, 0<e /\ solB f (-e) (D+e) /\ (forall i, (i<11)%nat -> f 0 i = x i) /\ (forall i, (i<11)%nat -> f D i = y i) /\ forall t i, 0<=t<=D -> (i<11)%nat -> Rabs (f t i)<=M.
Lemma Arcm_ext M D x y x' y' : (forall i, (i<11)%nat -> x i = x' i) -> (forall i, (i<11)%nat -> y i = y' i) -> Arcm M D x y -> Arcm M D x' y'.
Proof. intros Ex Ey [D0 [f [e [e0 [S [F0 [F1 B]]]]]]]. split; auto. exists f,e. split; auto. split; auto. split; [|split; auto]. intros i Hi. now rewrite F0,Ex by auto. intros i Hi. now rewrite F1,Ey by auto. Qed.
Lemma Arcm_le M M' D x y : M<=M' -> Arcm M D x y -> Arcm M' D x y.
Proof. intros H [D0 [f [e [e0 [S [F0 [F1 B]]]]]]]. split; auto. exists f,e. split; auto. split; auto. split; auto. split; auto. intros t i Ht Hi. specialize (B t i Ht Hi). lra. Qed.
Lemma trv_ext x y i : (forall i, (i<11)%nat -> x i = y i) -> (i<11)%nat -> trv x i = trv y i. Proof. intros H Hi. cas i 11%nat; try lia; cbn [trv]; rewrite H by lia; reflexivity. Qed.
Lemma trv_abs x i : Rabs (trv x i) = Rabs (x i). Proof. cas i 11%nat; cbn [trv]; rewrite ?Rabs_Ropp; reflexivity. Qed.
Theorem Arcm_trv M D x y : Arcm M D x y -> Arcm M D (trv y) (trv x).
Proof. intros [D0 [f [e [e0 [S [F0 [F1 B]]]]]]]. split; auto. exists (fun t => trv (f (-(t+-D)))),e. split; auto. split; [|split; [|split]].
 - pose proof (solB_dec _ (-D) _ _ (solB_trv f _ _ S)) as Q. eapply solB_inc; [| |exact Q]; lra. - intros i Hi. apply trv_ext; auto. intros k Hk. rewrite <- F1 by auto. f_equal. ring. - intros i Hi. apply trv_ext; auto. intros k Hk. rewrite <- F0 by auto. f_equal. ring.
 - intros t i Ht Hi. rewrite trv_abs. apply B; auto. lra. Qed.
Definition Ks (mu:R) := 2*(mu*mu)+2*/mu+/(mu*mu).
Lemma simi_b mu c s x M i : 0<mu -> c*c+s*s = 1 -> 0<=M -> (forall i, (i<11)%nat -> Rabs (x i)<=M) -> Rabs (simi mu c s x i)<=Ks mu*M.
Proof. intros m0 E M0 B. pose proof (Rinv_0_lt_compat _ m0) as i0. assert (mm: 0<mu*mu) by nra. pose proof (Rinv_0_lt_compat _ mm) as i1. assert (C: Rabs c<=1 /\ Rabs s<=1) by (split; apply Rabs_le; nra). destruct C as [c1 s1].
 assert (R1: forall u v, Rabs u<=M -> Rabs v<=M -> Rabs (c*u-s*v)<=2*M /\ Rabs (s*u+c*v)<=2*M). { intros u v Hu Hv. assert (P: forall a b, Rabs a<=1 -> Rabs b<=M -> Rabs (a*b)<=M). { intros a b Ha Hb. rewrite Rabs_mult. rewrite <- (Rmult_1_l M). apply Rmult_le_compat; auto; apply Rabs_pos. }
  split. unfold Rminus. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. pose proof (P c u c1 Hu). pose proof (P s v s1 Hv). lra. eapply Rle_trans; [apply Rabs_triang|]. pose proof (P s u s1 Hu). pose proof (P c v c1 Hv). lra. }
 assert (Q: forall k u l, 0<k -> Rabs u<=l*M -> k*l<=Ks mu -> Rabs (k*u)<=Ks mu*M). { intros k u l k0 Hu Hk. rewrite Rabs_mult,(Rabs_right k) by lra. apply Rle_trans with (k*(l*M)). apply Rmult_le_compat_l; lra. rewrite <- Rmult_assoc. now apply Rmult_le_compat_r. }
 assert (KS: mu*mu*2<=Ks mu /\ /mu*2<=Ks mu /\ /(mu*mu)*1<=Ks mu) by (unfold Ks; repeat split; lra). destruct KS as [k1 [k2 k3]].
 pose proof (fun i Hi => B i Hi) as B'. cas i 11%nat; cbn [simi]; try (apply (Q _ _ 2); auto; apply R1; apply B; lia); try (apply (Q _ _ 1); auto; rewrite Rmult_1_l; apply B; lia). rewrite Rabs_R0. apply Rmult_le_pos; auto. lra. Qed.
Theorem Arcm_sim mu c s M D x y : 0<mu -> c*c+s*s = 1 -> 0<=M -> Arcm M D x y -> Arcm (Ks mu*M) (D*cub mu) (simi mu c s x) (simi mu c s y).
Proof. intros m0 E M0 [D0 [f [e [e0 [S [F0 [F1 B]]]]]]]. pose proof (cubp mu m0) as c0. split. now apply Rmult_lt_0_compat. exists (fun t => simi mu c s (f (t/cub mu))),(e*cub mu). split. now apply Rmult_lt_0_compat. split; [|split; [|split]].
 - pose proof (solB_sim f _ _ mu c s m0 E S) as Q. eapply solB_inc; [| |exact Q]; apply Req_le; ring. - intros i Hi. apply simi_ext. intros k Hk. rewrite <- F0 by auto. f_equal. unfold Rdiv. ring. - intros i Hi. apply simi_ext. intros k Hk. rewrite <- F1 by auto. f_equal. field. lra.
 - intros t i Ht Hi. apply simi_b; auto. intros k Hk. apply B; auto. split; apply Rmult_le_reg_r with (cub mu); auto; unfold Rdiv; rewrite ?Rmult_assoc,?Rinv_l,?Rmult_1_r,?Rmult_0_l by lra; lra. Qed.
(* ---- bout a bout ---- *)
Lemma colle (f g:R->R) b l : f b = g b -> is_derive f b l -> is_derive g b l -> is_derive (fun t => if Rle_dec t b then f t else g t) b l.
Proof. intros E H K. apply is_derive_Reals in H. apply is_derive_Reals in K. apply is_derive_Reals. intros eps He. destruct (H eps He) as [d1 H1]. destruct (K eps He) as [d2 K1].
 assert (Hd: 0<Rmin d1 d2) by (apply Rmin_pos; [apply d1|apply d2]). exists (mkposreal _ Hd). intros x Hx Hx2. simpl in Hx2. pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2).
 destruct (Rle_dec b b) as [_|n]; [|lra]. destruct (Rle_dec (b+x) b). apply H1; lra. rewrite E. apply K1; lra. Qed.
Lemma colle_sol f g T A B d : 0<d -> A<T<B -> solB f A (T+d) -> solB g (T-d) B -> (forall i, (i<11)%nat -> f T i = g T i) -> solB (fun t => if Rle_dec t T then f t else g t) A B.
Proof. intros d0 HT Hf Hg E t Ht i Hi. destruct (Rtotal_order t T) as [L|[L|L]].
 - destruct (Rle_dec t T); [|lra]. apply (is_derive_ext_loc (fun t => f t i)). 2: apply Hf; auto; lra. assert (P: 0<T-t) by lra. exists (mkposreal _ P). intros y Hy. unfold ball in Hy; cbn in Hy; unfold AbsRing_ball,abs,minus,plus,opp in Hy; cbn in Hy. apply Rabs_lt_between in Hy. destruct (Rle_dec y T); [reflexivity|lra].
 - subst t. destruct (Rle_dec T T); [|lra]. apply (is_derive_ext (fun t => if Rle_dec t T then f t i else g t i)). intro y. destruct (Rle_dec y T); reflexivity. apply colle. now apply E. apply Hf; auto; lra. rewrite (F_ext (f T) (g T)) by auto. apply Hg; auto; lra.
 - destruct (Rle_dec t T); [lra|]. apply (is_derive_ext_loc (fun t => g t i)). 2: apply Hg; auto; lra. assert (P: 0<t-T) by lra. exists (mkposreal _ P). intros y Hy. unfold ball in Hy; cbn in Hy; unfold AbsRing_ball,abs,minus,plus,opp in Hy; cbn in Hy. apply Rabs_lt_between in Hy. destruct (Rle_dec y T); [lra|reflexivity]. Qed.
From Coq Require Import ClassicalChoice.
Section Inf.
Variables (M dl:R)(D:nat->R)(S:nat->vec). Hypotheses (dl0:0<dl)(HA:forall n, dl<=D n /\ Arcm M (D n) (S n) (S (Datatypes.S n))).
Definition morceau (n:nat) (p:(R->vec)*R) := 0<snd p /\ solB (fst p) (-snd p) (D n+snd p) /\ (forall i, (i<11)%nat -> fst p 0 i = S n i) /\ (forall i, (i<11)%nat -> fst p (D n) i = S (Datatypes.S n) i) /\ forall t i, 0<=t<=D n -> (i<11)%nat -> Rabs (fst p t i)<=M.
Fixpoint tn (n:nat) : R := match n with O => 0 | Datatypes.S n => tn n+D n end.
Section Choix.
Variable p : nat->(R->vec)*R. Hypothesis Hp : forall n, morceau n (p n).
Fixpoint GG (n:nat) : R->vec := match n with O => fst (p O) | Datatypes.S n => fun t => if Rle_dec t (tn (Datatypes.S n)) then GG n t else fst (p (Datatypes.S n)) (t+-tn (Datatypes.S n)) end.
Lemma tn_b n : INR n*dl<=tn n. Proof. induction n as [|n IH]. cbn. lra. rewrite S_INR. cbn [tn]. destruct (HA n) as [h _]. lra. Qed.
Lemma tn_0 n : 0<=tn n. Proof. eapply Rle_trans; [|apply tn_b]. apply Rmult_le_pos. apply pos_INR. lra. Qed.
Lemma tn_m n m : (n<=m)%nat -> tn n<=tn m. Proof. induction 1 as [|m H IH]. lra. cbn [tn]. destruct (HA m) as [h _]. lra. Qed.
Lemma GG_ok n : exists d, 0<d /\ solB (GG n) (-snd (p O)) (tn (Datatypes.S n)+d) /\ (forall i, (i<11)%nat -> GG n (tn (Datatypes.S n)) i = S (Datatypes.S n) i) /\ (forall t i, 0<=t<=tn (Datatypes.S n) -> (i<11)%nat -> Rabs (GG n t i)<=M).
Proof. induction n as [|n [d [d0 [Sg [E B]]]]].
 - destruct (Hp O) as [e0 [S0 [A0 [A1 B0]]]]. exists (snd (p O)). cbn [tn GG]. rewrite Rplus_0_l. auto.
 - destruct (Hp (Datatypes.S n)) as [e1 [S1 [A0 [A1 B1]]]]. set (T := tn (Datatypes.S n)) in *. set (e := snd (p (Datatypes.S n))) in *. set (f := fst (p (Datatypes.S n))) in *. pose proof (tn_0 (Datatypes.S n)) as T0. fold T in T0. destruct (HA (Datatypes.S n)) as [h _]. destruct (Hp O) as [e0 _]. exists e. split; auto.
  assert (Et: tn (Datatypes.S (Datatypes.S n)) = T+D (Datatypes.S n)) by reflexivity. rewrite Et. cbn [GG]. fold T f. pose proof (Rmin_l d e) as l1. pose proof (Rmin_r d e) as l2. assert (m0: 0<Rmin d e) by now apply Rmin_glb_lt.
  split; [|split].
  + apply (colle_sol (GG n) (fun t => f (t+-T)) T (-snd (p O)) (T+D (Datatypes.S n)+e) (Rmin d e)); auto. lra. eapply solB_inc; [| |exact Sg]; lra. eapply solB_inc; [| |apply (solB_dec f (-T) _ _ S1)]; lra. intros i Hi. rewrite E by auto. rewrite <- A0 by auto. f_equal. ring.
  + intros i Hi. destruct (Rle_dec (T+D (Datatypes.S n)) T); [lra|]. rewrite <- A1 by auto. f_equal. ring.
  + intros t i Ht Hi. destruct (Rle_dec t T) as [l|l]. apply B; auto. lra. apply B1; auto. lra. Qed.
Lemma GG_m n m t : (n<=m)%nat -> t<=tn (Datatypes.S n) -> GG m t = GG n t.
Proof. intros H Ht. induction H as [|m H IH]; auto. cbn [GG]. destruct (Rle_dec t (tn (Datatypes.S m))) as [l|l]; auto. exfalso. apply l. eapply Rle_trans; [exact Ht|]. apply tn_m. lia. Qed.
Definition NN (t:R) := Z.to_nat (up (t/dl)).
Lemma NN_ok t : t<=tn (Datatypes.S (NN t)).
Proof. eapply Rle_trans; [|apply tn_b]. rewrite S_INR. unfold NN. destruct (archimed (t/dl)) as [a _]. assert (IZR (up (t/dl))<=INR (Z.to_nat (up (t/dl)))). { rewrite INR_IZR_INZ. apply IZR_le. lia. } assert (t/dl*dl<=(INR (Z.to_nat (up (t/dl)))+1)*dl) by (apply Rmult_le_compat_r; lra). replace (t/dl*dl) with t in H0 by (field; lra). exact H0. Qed.
Definition Ginf (t:R) : vec := GG (NN t) t.
Lemma Ginf_e n t : t<=tn (Datatypes.S n) -> Ginf t = GG n t.
Proof. intro H. unfold Ginf. destruct (Nat.le_ge_cases n (NN t)) as [h|h]. now apply GG_m. symmetry. apply GG_m; auto. apply NN_ok. Qed.
End Choix.
Theorem infini : exists g e, 0<e /\ (forall B, solB g (-e) B) /\ (forall i, (i<11)%nat -> g 0 i = S 0%nat i) /\ (forall t i, 0<=t -> (i<11)%nat -> Rabs (g t i)<=M).
Proof. destruct (choice morceau) as [p Hp]. { intro n. destruct (HA n) as [_ [_ [f [e [e0 H]]]]]. exists (f,e). split; auto. }
 exists (Ginf p),(snd (p O)). destruct (Hp O) as [e0 [_ [A0 _]]]. split; auto. split; [|split].
 - intros B t Ht i Hi. set (n := NN (t+1)). destruct (GG_ok p Hp n) as [d [d0 [Sg _]]]. pose proof (NN_ok (t+1)) as N. fold n in N. rewrite (Ginf_e p n t) by lra. apply (is_derive_ext_loc (fun t => GG p n t i)). { exists (mkposreal 1 Rlt_0_1). intros y Hy. apply Rabs_lt_between' in Hy. simpl in Hy. rewrite (Ginf_e p n y) by lra. reflexivity. } apply Sg; auto. lra.
 - intros i Hi. rewrite (Ginf_e p O 0) by (apply tn_0). now apply A0.
 - intros t i Ht Hi. set (n := NN t). destruct (GG_ok p Hp n) as [d [d0 [_ [_ B]]]]. pose proof (NN_ok t) as N. fold n in N. rewrite (Ginf_e p n t) by exact N. apply B; auto. Qed.
End Inf.
