(* Une chaine de maillons contractants, sans rien demander d'autre. Repris de Point6. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Point6.
Import ListNotations. Open Scope R_scope.
Lemma contr_rN N : contr N -> contr (rN N).
Proof. intros [L IN]. constructor.
 - intros z z' t u u' s de Hz Hz' Ht Hu Hu' Hs d0 D1 D2 D3 i. unfold rN. apply L; auto using sw_bx; intros [| | |]; unfold sw; auto.
 - intros z z' t Hz Hz' Ht i. unfold rN. apply IN; auto using sw_bx. Qed.
Lemma io_io i : io (io i) = i. Proof. destruct i; reflexivity. Qed.
Lemma rN_eq N z z' t : (forall i, rN N z z' t i = own z z' t i) -> forall i, N (sw z') (sw z) t i = own (sw z') (sw z) t i.
Proof. intros H i. rewrite <- (io_io i),own_sw. apply H. Qed.
(* une chaine de maillons, indexee par un type quelconque avec successeur et predecesseur *)
Section ChaineG.
Variable X:Type. Variables next prev:X->X. Hypotheses (NP:forall p, next (prev p) = p)(PN:forall p, prev (next p) = p).
Variable NN:X->v4->v4->R->i5->R.
Hypothesis HM : forall p, contr (NN p).
Definition ZZ (u:X*i5->R) (p:X) : v4 := fun j => u (p,match j with K1=>F1|K2=>F2|K3=>F3|K4=>F4 end).
Definition TX (u:X*i5->R) (q:X*i5) : R := let (p,i) := q in match i with F3|F4 => NN (prev p) (ZZ u (prev p)) (ZZ u p) (u (prev p,F5)) i | _ => NN p (ZZ u p) (ZZ u (next p)) (u (p,F5)) i end.
Lemma ZZ_bx u p : bo1 _ u -> bx (ZZ u p). Proof. intros H [| | |]; unfold ZZ; apply H. Qed.
Lemma TX1 u : bo1 _ u -> bo1 _ (TX u). Proof. intros H [p i]. unfold TX. destruct i; apply HM; auto using ZZ_bx; apply H. Qed.
Lemma TX2 u v de : bo1 _ u -> bo1 _ v -> 0<=de -> (forall i, Rabs (u i-v i)<=de) -> forall i, Rabs (TX u i-TX v i)<=63/64*de.
Proof. intros Hu Hv d0 H [p i]. unfold TX. destruct i; apply HM; auto using ZZ_bx; try apply Hu; try apply Hv; try (intros [| | |]; unfold ZZ; apply H); apply H. Qed.
Theorem chaineG : exists z s, solch X next NN z s.
Proof. destruct (fixe _ TX TX1 TX2) as [u [B F]]. exists (ZZ u),(fun p => u (p,F5)). constructor. intro p; now apply ZZ_bx. intro p; apply B.
 intros p i. pose proof (F (p,i)) as f1. pose proof (F (next p,i)) as f2. unfold TX in f1,f2. rewrite PN in f2. destruct i; cbn [own]; auto. Qed.
End ChaineG.
