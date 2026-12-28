(* Resultat XXXV. Compacite : une propriete vraie autour de chaque suite infinie de 1, 2, 3 est vraie avec les memes constantes pour toutes. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith ClassicalDedekindReals Classical ConstructiveEpsilon.
Require Import Figures10.
Import ListNotations.
Definition em (P:Prop) : {P}+{~P}. Proof. destruct (sig_not_dec P) as [h|h]. left. now apply NNPP. right. exact h. Qed.
Definition ch1 (P:nat->Prop) (H:exists n, P n) : {n|P n} := constructive_indefinite_ground_description_nat P (fun n => em (P n)) H.
Definition mots (U:Z->nat) := forall i, lettre (U i).
Definition pareil (n:nat) (U U':Z->nat) := forall i, (Z.abs i<Z.of_nat n)%Z -> U i = U' i.
Definition modi (n a b:nat) (U:Z->nat) : Z->nat := fun i => if Z.eqb i (Z.of_nat n) then a else if Z.eqb i (-Z.of_nat n) then b else U i.
Lemma mots_modi n a b U : lettre a -> lettre b -> mots U -> mots (modi n a b U).
Proof. intros Ha Hb H i. unfold modi. destruct (Z.eqb i (Z.of_nat n)); auto. destruct (Z.eqb i (-Z.of_nat n)); auto. Qed.
Lemma modi_pareil n a b U : pareil n (modi n a b U) U.
Proof. intros i Hi. unfold modi. destruct (Z.eqb_spec i (Z.of_nat n)). lia. destruct (Z.eqb_spec i (-Z.of_nat n)). lia. reflexivity. Qed.
Lemma modi_S n U U' : pareil n U' U -> pareil (S n) U' (modi n (U' (Z.of_nat n)) (U' (-Z.of_nat n)%Z) U).
Proof. intros H i Hi. unfold modi. destruct (Z.eqb_spec i (Z.of_nat n)) as [->|N1]; auto. destruct (Z.eqb_spec i (-Z.of_nat n)) as [->|N2]; auto. apply H. lia. Qed.
Section E.
Variable G:nat->(Z->nat)->Prop.
Hypothesis G_ext : forall n U U', pareil n U U' -> G n U -> G n U'.
Hypothesis G_fin : forall n U, mots U -> (forall a b, lettre a -> lettre b -> G (S n) (modi n a b U)) -> G n U.
Hypothesis G_loc : forall U, mots U -> exists n, G n U.
Section N.
Variable U0:Z->nat. Hypotheses (M0:mots U0)(N0:~G 0 U0).
Definition mauvais (n:nat) := {U:Z->nat|mots U /\ ~G n U}.
Lemma encore n U : mots U -> ~G n U -> exists a, lettre a /\ exists b, lettre b /\ ~G (S n) (modi n a b U).
Proof. intros M N. apply NNPP. intro H. apply N. apply G_fin; auto. intros a b Ha Hb. apply NNPP. intro H'. apply H. exists a. split; auto. exists b. auto. Qed.
Definition pas_ (n:nat) (x:mauvais n) : mauvais (S n).
Proof. destruct x as [U [M N]]. destruct (ch1 _ (encore n U M N)) as [a [Ha H]]. destruct (ch1 _ H) as [b [Hb H']]. exists (modi n a b U). split; auto. now apply mots_modi. Defined.
Lemma pas_pareil n x : pareil n (proj1_sig (pas_ n x)) (proj1_sig x).
Proof. destruct x as [U [M N]]. unfold pas_. destruct (ch1 _ _) as [a [Ha H]]. destruct (ch1 _ _) as [b [Hb H']]. cbn [proj1_sig]. apply modi_pareil. Qed.
Fixpoint su (n:nat) : mauvais n := match n with O => exist _ U0 (conj M0 N0) | S n => pas_ n (su n) end.
Definition Lim (i:Z) : nat := proj1_sig (su (S (Z.abs_nat i))) i.
Lemma su_Lim n : pareil n (proj1_sig (su n)) Lim.
Proof. induction n as [|n IH]; intros i Hi. lia. destruct (Z.eq_dec (Z.abs i) (Z.of_nat n)) as [E|N].
 - unfold Lim. replace (Z.abs_nat i) with n by lia. reflexivity.
 - transitivity (proj1_sig (su n) i). apply (pas_pareil n (su n)). lia. apply IH. lia. Qed.
Lemma faux : False.
Proof. assert (ML: mots Lim) by (intro i; unfold Lim; apply (proj2_sig (su (S (Z.abs_nat i))))). destruct (G_loc Lim ML) as [n Hn]. apply (proj2 (proj2_sig (su n))). apply (G_ext n Lim); auto. intros i Hi. symmetry. now apply su_Lim. Qed.
End N.
Theorem eventail : forall U, mots U -> G 0 U. Proof. intros U M. apply NNPP. intro N. exact (faux U M N). Qed.
End E.
(* minimum et maximum sur les trois lettres *)
Open Scope R_scope.
Lemma trois_min (P:nat->R->R->Prop) : (forall a k C k' C', 0<k' -> k'<=k -> C<=C' -> 0<C -> P a k C -> P a k' C') -> (forall a, lettre a -> exists k C, 0<k /\ 0<C /\ P a k C) -> exists k C, 0<k /\ 0<C /\ forall a, lettre a -> P a k C.
Proof. intros M H. destruct (H 1%nat ltac:(now left)) as [k1 [C1 [a1 [b1 h1]]]]. destruct (H 2%nat ltac:(right; now left)) as [k2 [C2 [a2 [b2 h2]]]]. destruct (H 3%nat ltac:(right; now right)) as [k3 [C3 [a3 [b3 h3]]]].
 set (k := Rmin k1 (Rmin k2 k3)). set (C := C1+C2+C3). assert (k0: 0<k) by (unfold k; repeat apply Rmin_pos; auto). assert (K1: k<=k1) by apply Rmin_l. assert (K0: k<=Rmin k2 k3) by apply Rmin_r. pose proof (Rmin_l k2 k3). pose proof (Rmin_r k2 k3).
 exists k,C. split; auto. split. unfold C; lra. intros a [->|[->| ->]]; [apply (M _ k1 C1)|apply (M _ k2 C2)|apply (M _ k3 C3)]; auto; try lra; unfold C; lra. Qed.
Print Assumptions eventail.
