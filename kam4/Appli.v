(* Une application analytique de R^4 dans R^4 donnee par des series, appliquee a quatre fonctions. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre. Import ListNotations. Open Scope R_scope.
Definition at4 {P:Type} (K:nat->P->R) (p:P) : vec := fun i => if (i<?4)%nat then K i p else 0.
Lemma at4_lt P (K:nat->P->R) p i : (i<4)%nat -> at4 K p i = K i p. Proof. intro H. unfold at4. now rewrite (proj2 (Nat.ltb_lt i 4) H). Qed.
Lemma at4_all P (Q:R->Prop) (K:nat->P->R) p : (forall i, (i<4)%nat -> Q (K i p)) -> Q 0 -> forall i, Q (at4 K p i). Proof. intros H Z i. unfold at4. destruct (i<?4)%nat eqn:E; auto. apply H. now apply Nat.ltb_lt. Qed.
Section Ap.
Variables (Ps:nat->nat->list mot)(rho a d:R)(W:nat->R)(Y s xi:R).
Hypotheses (HW:forall j, ser (fun n => wps rho (Ps j n)) (W j))(d0:0<d)(a0:0<=a)(ar:a+2*d<=rho)(C1:forall j, /d*W j<=Y)(C2:forall j, 2*(/d*/d)*W j<=Y*s).
Hypotheses (HY:4<=Y)(Hs:0<s<=1)(Hx:0<=xi<=1).
Notation mo := (mo Y s xi).
Definition PV {P:Type} (j:nat) (K:nat->P->R) (p:P) : R := val (Ps j) (at4 K p).
Definition PD {P:Type} (j:nat) (K D:nat->P->R) (p:P) : R := der (Ps j) (at4 K p) (at4 D p).
Lemma r0 : 0<=rho. Proof. lra. Qed. Lemma W0 j : 0<=W j. Proof. eapply ser_pos; [|apply HW]. intro n. apply wps0. exact r0. Qed.
Lemma der_ext q x x' y y' : (forall i, x i = x' i) -> (forall i, y i = y' i) -> der q x y = der q x' y'. Proof. intros E F. unfold der. apply Series_ext. intro n. apply pl_ext. intro w. now apply dmon_ext. Qed.
Lemma val_ext q x x' : (forall i, x i = x' i) -> val q x = val q x'. Proof. intros E. unfold val. apply Series_ext. intro n. apply pl_ext. intro w. now apply mon_ext. Qed.
Section B.
Context {P:Type} {b:(P->R)->R->Prop}. Hypothesis A : calg b.
Lemma b4 (K:nat->P->R) m : 0<=m -> (forall i, (i<4)%nat -> b (K i) m) -> forall i, b (fun p => at4 K p i) m.
Proof. intros H0 H i. unfold at4. destruct (i<?4)%nat eqn:E. apply (b_eq A (K i)); auto. apply H. now apply Nat.ltb_lt. apply (b_le A _ 0); auto. apply (b_0 A). Qed.
Lemma pv_der j K D k m n : (forall i, (i<4)%nat -> b (K i) a) -> (forall i, (i<4)%nat -> b (D i) (mo k m n)) -> b (PD j K D) (mo (S k) m n).
Proof. intros H E. assert (M0: 0<=mo k m n) by now apply mo0. apply (b_le A _ (/d*mo k m n*W j)). rewrite <- mo_S. replace (/d*mo k m n*W j) with (/d*W j*mo k m n) by ring. apply Rmult_le_compat_r; auto. unfold PD. apply (der_b A (Ps j) rho (W j) (HW j) (fun i p => at4 K p i) (fun i p => at4 D p i) a (mo k m n) d); auto using b4. lra. Qed.
Lemma pv_rem j K D k m n : (forall i, (i<4)%nat -> b (K i) a) -> (forall i, (i<4)%nat -> b (D i) (mo k m n)) -> mo k m n<=d -> b (fun p => PV j (fun i p => K i p+D i p) p-PV j K p-PD j K D p) (mo (S (k+k)) (S (m+m)) (n+n)).
Proof. intros H E Hd. assert (M0: 0<=mo k m n) by now apply mo0. apply (b_le A _ (/d*/d*(mo k m n*mo k m n)*W j)). replace (mo (S (k+k)) (S (m+m)) (n+n)) with (Y*s*(mo k m n*mo k m n)) by (rewrite mo_mul; unfold Ordre.mo; cbn [pow]; ring). replace (/d*/d*(mo k m n*mo k m n)*W j) with (/d*/d*W j*(mo k m n*mo k m n)) by ring. apply Rmult_le_compat_r. now apply Rmult_le_pos. specialize (C2 j). assert (0<=/d*/d*W j) by (apply Rmult_le_pos; [|apply W0]; apply Rmult_le_pos; apply Rlt_le,Rinv_0_lt_compat; auto). lra.
 eapply (b_eq A); [|apply (rem_b A (Ps j) rho (W j) (HW j) (fun i p => at4 K p i) (fun i p => at4 D p i) a (mo k m n) d); auto using b4; lra]. intro p. cbv beta. unfold PV,PD. f_equal. f_equal. apply val_ext. intro i. unfold at4. destruct (i<?4)%nat; ring. Qed.
Lemma pv_var j K Z D k m n k' m' n' : (forall i, (i<4)%nat -> b (K i) a) -> (forall i, (i<4)%nat -> b (Z i) (mo k m n)) -> (forall i, (i<4)%nat -> b (D i) (mo k' m' n')) -> mo k m n<=d -> b (fun p => PD j (fun i p => K i p+Z i p) D p-PD j K D p) (mo (S (k+k')) (S (m+m')) (n+n')).
Proof. intros H E F Hd. assert (M0: 0<=mo k m n) by now apply mo0. assert (M1: 0<=mo k' m' n') by now apply mo0. apply (b_le A _ (2*(/d*/d)*(mo k m n*mo k' m' n')*W j)). replace (mo (S (k+k')) (S (m+m')) (n+n')) with (Y*s*(mo k m n*mo k' m' n')) by (rewrite mo_mul; unfold Ordre.mo; cbn [pow]; ring). replace (2*(/d*/d)*(mo k m n*mo k' m' n')*W j) with (2*(/d*/d)*W j*(mo k m n*mo k' m' n')) by ring. apply Rmult_le_compat_r; auto. now apply Rmult_le_pos.
 eapply (b_eq A); [|apply (var_b A (Ps j) rho (W j) (HW j) (fun i p => at4 K p i) (fun i p => at4 D p i) (fun i p => at4 Z p i) a (mo k' m' n') (mo k m n) d); auto using b4; lra]. intro p. cbv beta. unfold PD. f_equal. apply der_ext; auto. intro i. unfold at4. destruct (i<?4)%nat; ring. Qed.
End B.
(* linearite, au point p *)
Section L.
Context {P:Type}. Variables (K:nat->P->R)(p:P). Hypothesis HK : forall i, (i<4)%nat -> Rabs (K i p)<=a.
Lemma bK : bv (at4 K p) a. Proof. intro i. apply (at4_all P (fun z => Rabs z<=a)); auto. now rewrite Rabs_R0. Qed.
Lemma bfin (D:nat->P->R) : exists m, bv (at4 D p) m.
Proof. set (m := Rabs (D 0%nat p)+Rabs (D 1%nat p)+Rabs (D 2%nat p)+Rabs (D 3%nat p)). pose proof (Rabs_pos (D 0%nat p)). pose proof (Rabs_pos (D 1%nat p)). pose proof (Rabs_pos (D 2%nat p)). pose proof (Rabs_pos (D 3%nat p)). exists m. intro i. apply (at4_all P (fun z => Rabs z<=m)). intros [|[|[|[|j]]]] Hj; try (exfalso; lia); unfold m; lra. rewrite Rabs_R0. unfold m. lra. Qed.
Lemma ar1 : a+d<=rho. Proof. lra. Qed.
Lemma PD_ad j (D D' D'':nat->P->R) : (forall i, (i<4)%nat -> D'' i p = D i p+D' i p) -> PD j K D'' p = PD j K D p+PD j K D' p.
Proof. intro E. unfold PD. destruct (bfin D) as [m1 H1]. destruct (bfin D') as [m2 H2]. rewrite <- (der_ad (Ps j) rho (W j) a d (HW j) d0 a0 ar1 _ _ _ (Rmax m1 m2)); auto using bK. apply der_ext; auto. intro i. unfold vad,at4. destruct (i<?4)%nat eqn:Q. apply E. now apply Nat.ltb_lt. ring. intro i. eapply Rle_trans. apply H1. apply Rmax_l. intro i. eapply Rle_trans. apply H2. apply Rmax_r. Qed.
Lemma PD_sc j (g:P->R) (D D'':nat->P->R) : (forall i, (i<4)%nat -> D'' i p = g p*D i p) -> PD j K D'' p = g p*PD j K D p.
Proof. intro E. unfold PD. destruct (bfin D) as [m1 H1]. rewrite <- (der_sc (Ps j) rho (W j) a d (HW j) d0 a0 ar1 _ _ _ m1); auto using bK. apply der_ext; auto. intro i. unfold at4. destruct (i<?4)%nat eqn:Q. apply E. now apply Nat.ltb_lt. ring. Qed.
(* combinaison de quatre directions *)
Lemma PD_4 j (g1 g2 g3 g4:P->R) (D1 D2 D3 D4 D:nat->P->R) : (forall i, (i<4)%nat -> D i p = g1 p*D1 i p+g2 p*D2 i p+(g3 p*D3 i p+g4 p*D4 i p)) -> PD j K D p = g1 p*PD j K D1 p+g2 p*PD j K D2 p+(g3 p*PD j K D3 p+g4 p*PD j K D4 p).
Proof. intro E. rewrite (PD_ad j (fun i p => g1 p*D1 i p+g2 p*D2 i p) (fun i p => g3 p*D3 i p+g4 p*D4 i p) D) by auto. rewrite (PD_ad j (fun i p => g1 p*D1 i p) (fun i p => g2 p*D2 i p) (fun i p => g1 p*D1 i p+g2 p*D2 i p)) by auto. rewrite (PD_ad j (fun i p => g3 p*D3 i p) (fun i p => g4 p*D4 i p) (fun i p => g3 p*D3 i p+g4 p*D4 i p)) by auto. rewrite (PD_sc j g1 D1 (fun i p => g1 p*D1 i p)),(PD_sc j g2 D2 (fun i p => g2 p*D2 i p)),(PD_sc j g3 D3 (fun i p => g3 p*D3 i p)),(PD_sc j g4 D4 (fun i p => g4 p*D4 i p)) by auto. reflexivity. Qed.
End L.
(* derivee de la composee dans une direction du tore *)
Lemma pv_ch {L:Type} j c (K U:nat->L*(R*R)->R) m : (forall i p, (i<4)%nat -> Rabs (K i p)<=a) -> (forall i p, (i<4)%nat -> Rabs (U i p)<=m) -> (forall i, (i<4)%nat -> isd c (K i) (U i)) -> isd c (PV j K) (PD j K U).
Proof. intros H E D l x0 t. unfold PV,PD. assert (m0': 0<=m) by (eapply Rle_trans; [|apply (E 0%nat (l,x0)); lia]; apply Rabs_pos). apply (chaine (Ps j) rho (W j) a d (HW j) d0 a0 ar1 (fun t => at4 K (l,along x0 (vc c) t)) (fun t => at4 U (l,along x0 (vc c) t)) m).
 - intros i u. unfold at4. destruct (i<?4)%nat eqn:Q. apply D. now apply Nat.ltb_lt. apply (is_derive_const (V:=R_NormedModule)).
 - intros u i. apply (at4_all _ (fun z => Rabs z<=a)); auto. now rewrite Rabs_R0.
 - intros u i. apply (at4_all _ (fun z => Rabs z<=m)); auto. now rewrite Rabs_R0. Qed.
End Ap.
