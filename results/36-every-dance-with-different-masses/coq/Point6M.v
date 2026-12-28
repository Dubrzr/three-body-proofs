(* Resultat VI : point fixe d'une contraction sur un produit quelconque d'intervalles, et chaine infinie de vols. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import SuiteM FlotM ArcM BoutsM SymM Code6M Depart6M Vol6M Appli6M Norm6M Forme6M Unic6M Vols6M.
Import ListNotations. Open Scope R_scope.
Section PF.
Variable I:Type. Variable T:(I->R)->I->R.
Definition bo1 (u:I->R) := forall i, Rabs (u i)<=1.
Hypothesis T1 : forall u, bo1 u -> bo1 (T u).
Hypothesis T2 : forall u v de, bo1 u -> bo1 v -> 0<=de -> (forall i, Rabs (u i-v i)<=de) -> forall i, Rabs (T u i-T v i)<=63/64*de.
Fixpoint U (n:nat) : I->R := match n with O => fun _ => 0 | S n => T (U n) end.
Lemma U1 n : bo1 (U n). Proof. induction n. intro i. simpl. rewrite Rabs_R0. lra. simpl. now apply T1. Qed.
Lemma k0 n : 0<(63/64)^n. Proof. apply pow_lt. lra. Qed.
Lemma U2 n : forall i, Rabs (U (S n) i-U n i)<=(63/64)^n.
Proof. induction n; intro i. - simpl. rewrite Rminus_0_r. apply (T1 (fun _ => 0)). intro. rewrite Rabs_R0. lra. - simpl. apply (T2 (T (U n)) (U n) ((63/64)^n)). apply (U1 (S n)). apply U1. apply Rlt_le,k0. exact IHn. Qed.
Lemma U3 n m : forall i, Rabs (U (n+m) i-U n i)<=64*((63/64)^n-(63/64)^(n+m)).
Proof. induction m; intro i. - rewrite Nat.add_0_r,!Rminus_diag_eq by reflexivity. rewrite Rabs_R0. lra.
 - rewrite Nat.add_succ_r. replace (U (S (n+m)) i-U n i) with ((U (S (n+m)) i-U (n+m) i)+(U (n+m) i-U n i)) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (U2 (n+m) i). specialize (IHm i). change ((63/64)^S (n+m)) with (63/64*(63/64)^(n+m)). lra. Qed.
Lemma U4 n m i : (n<=m)%nat -> Rabs (U m i-U n i)<=64*(63/64)^n. Proof. intro H. replace m with (n+(m-n))%nat by lia. pose proof (U3 n (m-n) i). pose proof (k0 (n+(m-n))). lra. Qed.
Lemma petit eps : 0<eps -> exists n, 64*(63/64)^n<eps.
Proof. intro H. destruct (pow_lt_1_zero (63/64) ltac:(rewrite Rabs_right; lra) (eps/64) ltac:(lra)) as [n Hn]. exists n. specialize (Hn n (Nat.le_refl n)). rewrite Rabs_right in Hn by (apply Rle_ge,Rlt_le,k0). lra. Qed.
Definition lm (i:I) : R := real (Lim_seq (fun n => U n i)).
Lemma lm_ok n i : Rabs (lm i-U n i)<=64*(63/64)^n.
Proof. assert (C: ex_finite_lim_seq (fun n => U n i)). { apply ex_lim_seq_cauchy_corr. intro eps. destruct (petit (eps/2) ltac:(pose proof (cond_pos eps); lra)) as [N HN]. exists N. intros a b Ha Hb. replace (U a i-U b i) with ((U a i-U N i)-(U b i-U N i)) by ring. eapply Rle_lt_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. pose proof (U4 N a i Ha). pose proof (U4 N b i Hb). lra. }
 pose proof (Lim_seq_correct' _ C) as L. fold (lm i) in L. apply Rabs_le_between'. split.
 - apply (is_lim_seq_le_loc (fun _ => U n i-64*(63/64)^n) (fun m => U m i) (Finite (U n i-64*(63/64)^n)) (Finite (lm i))); [exists n|apply is_lim_seq_const|exact L]. intros m Hm. pose proof (U4 n m i Hm) as q. apply Rabs_le_between' in q. lra.
 - apply (is_lim_seq_le_loc (fun m => U m i) (fun _ => U n i+64*(63/64)^n) (Finite (lm i)) (Finite (U n i+64*(63/64)^n))); [exists n|exact L|apply is_lim_seq_const]. intros m Hm. pose proof (U4 n m i Hm) as q. apply Rabs_le_between' in q. lra. Qed.
Lemma lm1 : bo1 lm. Proof. intro i. destruct (Rle_dec (Rabs (lm i)) 1) as [|N]; auto. exfalso. destruct (petit (Rabs (lm i)-1) ltac:(lra)) as [n Hn]. pose proof (lm_ok n i). pose proof (U1 n i). pose proof (Rabs_triang (lm i-U n i) (U n i)) as t. replace (lm i-U n i+U n i) with (lm i) in t by ring. lra. Qed.
Theorem fixe : exists u, bo1 u /\ forall i, T u i = u i.
Proof. exists lm. split. apply lm1. intro i. apply cond_eq. intros eps He. destruct (petit (eps/3) ltac:(lra)) as [n Hn]. pose proof (T2 lm (U n) (64*(63/64)^n) lm1 (U1 n) ltac:(pose proof (k0 n); lra) (lm_ok n) i) as a. pose proof (lm_ok (S n) i) as b. change (U (S n) i) with (T (U n) i) in b. simpl pow in b. pose proof (k0 n).
 replace (T lm i-lm i) with ((T lm i-T (U n) i)-(lm i-T (U n) i)) by ring. eapply Rle_lt_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. Qed.
Theorem fixe_unique u v : bo1 u -> bo1 v -> (forall i, T u i = u i) -> (forall i, T v i = v i) -> forall i, u i = v i.
Proof. intros Hu Hv Fu Fv. assert (K: forall n i, Rabs (u i-v i)<=2*(63/64)^n). { induction n; intro i. simpl. pose proof (Hu i). pose proof (Hv i). pose proof (Rabs_triang (u i) (-v i)). rewrite Rabs_Ropp in H1. unfold Rminus. lra.
   rewrite <- Fu,<- Fv. pose proof (T2 u v (2*(63/64)^n) Hu Hv ltac:(pose proof (k0 n); lra) IHn i). simpl. lra. }
 intro i. apply cond_eq. intros eps He. destruct (petit eps He) as [n Hn]. pose proof (K n i). pose proof (k0 n). lra. Qed.
End PF.
(* un maillon : application contractante dont les points fixes sont des vols *)
Definition sw (z:v4) : v4 := fun i => match i with K1 => z K3 | K2 => z K4 | K3 => z K1 | K4 => z K2 end.
Definition io (i:i5) : i5 := match i with F1 => F3 | F2 => F4 | F3 => F1 | F4 => F2 | F5 => F5 end.
Definition maillon (mu:ms) (tm:R) (k:nat) (cL cR:v4->v4) (N:v4->v4->R->i5->R) (TT:R->R) := contr N /\ forall z z' t, bx z -> bx z' -> Rabs t<=1 -> (forall i, N z z' t i = own z z' t i) -> vol mu tm k (cL z) (cR z') (TT t).
Definition rN (N:v4->v4->R->i5->R) : v4->v4->R->i5->R := fun z z' t i => N (sw z') (sw z) t (io i).
Definition rC (c:v4->v4) : v4->v4 := fun z => RR (c (sw z)).
Lemma sw_sw z : sw (sw z) = z. Proof. apply functional_extensionality. intros [| | |]; reflexivity. Qed.
Lemma sw_bx z : bx z -> bx (sw z). Proof. intros H [| | |]; unfold sw; apply H. Qed.
Lemma own_sw z z' t i : own (sw z') (sw z) t (io i) = own z z' t i. Proof. destruct i; reflexivity. Qed.
Lemma maillon_rev mu tm k cL cR N TT : maillon mu tm k cL cR N TT -> maillon (rms (pms k mu)) tm (rk k) (rC cR) (rC cL) (rN N) TT.
Proof. intros [[L IN] F]. split; [constructor|].
 - intros z z' t u u' s de Hz Hz' Ht Hu Hu' Hs d0 D1 D2 D3 i. unfold rN. apply L; auto using sw_bx; intros [| | |]; unfold sw; auto.
 - intros z z' t Hz Hz' Ht i. unfold rN. apply IN; auto using sw_bx.
 - intros z z' t Hz Hz' Ht H. unfold rC. apply vol_rev. apply F; auto using sw_bx. intro i. replace i with (io (io i)) by (destruct i; reflexivity). rewrite own_sw. apply (H (io i)). Qed.
(* une chaine de maillons, indexee par un type quelconque avec successeur et predecesseur *)
Section Chaine.
Variable X:Type. Variables next prev:X->X. Hypotheses (NP:forall p, next (prev p) = p)(PN:forall p, prev (next p) = p).
Variables (mm:X->ms) (tm:R) (ks:X->nat) (ch:X->v4->v4) (NN:X->v4->v4->R->i5->R) (TT:X->R->R).
Hypothesis HM : forall p, maillon (mm p) tm (ks p) (ch p) (ch (next p)) (NN p) (TT p).
Definition ZZ (u:X*i5->R) (p:X) : v4 := fun j => u (p,match j with K1=>F1|K2=>F2|K3=>F3|K4=>F4 end).
Definition TX (u:X*i5->R) (q:X*i5) : R := let (p,i) := q in match i with F3|F4 => NN (prev p) (ZZ u (prev p)) (ZZ u p) (u (prev p,F5)) i | _ => NN p (ZZ u p) (ZZ u (next p)) (u (p,F5)) i end.
Lemma ZZ_bx u p : bo1 _ u -> bx (ZZ u p). Proof. intros H [| | |]; unfold ZZ; apply H. Qed.
Lemma TX1 u : bo1 _ u -> bo1 _ (TX u). Proof. intros H [p i]. unfold TX. destruct i; apply HM; auto using ZZ_bx; apply H. Qed.
Lemma TX2 u v de : bo1 _ u -> bo1 _ v -> 0<=de -> (forall i, Rabs (u i-v i)<=de) -> forall i, Rabs (TX u i-TX v i)<=63/64*de.
Proof. intros Hu Hv d0 H [p i]. unfold TX. destruct i; apply HM; auto using ZZ_bx; try apply Hu; try apply Hv; try (intros [| | |]; unfold ZZ; apply H); apply H. Qed.
(* un point fixe : positions z, temps s *)
Record solch (z:X->v4) (s:X->R) := { s_z : forall p, bx (z p); s_s : forall p, Rabs (s p)<=1; s_f : forall p i, NN p (z p) (z (next p)) (s p) i = own (z p) (z (next p)) (s p) i }.
Definition co6 (z:X->v4) (s:X->R) (q:X*i5) : R := let (p,i) := q in match i with F1 => z p K1 | F2 => z p K2 | F3 => z p K3 | F4 => z p K4 | F5 => s p end.
Lemma ZZ_co z s p : ZZ (co6 z s) p = z p. Proof. apply functional_extensionality. intros [| | |]; reflexivity. Qed.
Lemma solch_fix z s : solch z s -> bo1 _ (co6 z s) /\ forall q, TX (co6 z s) q = co6 z s q.
Proof. intros [a b c]. split. intros [p [| | | |]]; simpl; auto; apply a. intros [p i]. unfold TX. rewrite !ZZ_co. pose proof (c p i) as c1. pose proof (c (prev p) i) as c2. rewrite NP in c2. destruct i; cbn [co6 own] in *; auto. Qed.
Theorem chaine : exists z s, solch z s.
Proof. destruct (fixe _ TX TX1 TX2) as [u [B F]]. exists (ZZ u),(fun p => u (p,F5)). constructor. intro p; now apply ZZ_bx. intro p; apply B.
 intros p i. pose proof (F (p,i)) as f1. pose proof (F (next p,i)) as f2. unfold TX in f1,f2. rewrite PN in f2. destruct i; cbn [own]; auto. Qed.
Theorem chaine_unique z s z' s' : solch z s -> solch z' s' -> (forall p, z p = z' p) /\ forall p, s p = s' p.
Proof. intros H H'. destruct (solch_fix z s H) as [a b]. destruct (solch_fix z' s' H') as [a' b']. pose proof (fixe_unique _ TX TX2 _ _ a a' b b') as E. split; intro p. apply functional_extensionality. intros [| | |]. exact (E (p,F1)). exact (E (p,F2)). exact (E (p,F3)). exact (E (p,F4)). exact (E (p,F5)). Qed.
Lemma solch_vol z s p : solch z s -> vol (mm p) tm (ks p) (ch p (z p)) (ch (next p) (z (next p))) (TT p (s p)).
Proof. intros [a b c]. destruct (HM p) as [_ F]. apply F; auto. Qed.
End Chaine.
