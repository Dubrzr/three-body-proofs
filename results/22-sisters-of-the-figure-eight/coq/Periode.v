(* Une danse dont la suite d'alignements repete longtemps le meme bloc, puis fait autre chose, ne peut pas se repeter trop tot. *)
From Coq Require Import Reals ZArith Lra Lia List Arith. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Tour11.
Import ListNotations.
Fixpoint rep {A} (m:nat) (B:list A) : list A := match m with O => [] | S m => B++rep m B end.
Lemma rep_len {A} m (B:list A) : length (rep m B) = (m*length B)%nat. Proof. induction m; simpl; auto. rewrite app_length,IHm. reflexivity. Qed.
Lemma rep_S {A} m (B:list A) : rep (S m) B = rep m B++B. Proof. induction m as [|m IH]. simpl. now rewrite app_nil_r. change (rep (S (S m)) B) with (B++rep (S m) B). rewrite IH at 1. rewrite app_assoc. reflexivity. Qed.
Section Mots.
Variables (e:Z->nat) (X1 B X:list nat) (m j0:nat). Notation A := (length B). Notation a0 := (length X1).
Hypothesis HE : forall i, (i<length (X1++rep (S m) B++X))%nat -> e (Z.of_nat i) = nth i (X1++rep (S m) B++X) 0%nat.
Hypotheses (hj:(j0<length X)%nat) (hd:nth j0 X 0%nat<>nth j0 (B++X) 0%nat).
Lemma lgr : length (X1++rep (S m) B++X) = (a0+(A+m*A)+length X)%nat. Proof. rewrite !app_length,rep_len. simpl. lia. Qed.
Lemma lu1 i : (i<m*A)%nat -> e (Z.of_nat (a0+i+A)) = e (Z.of_nat (a0+i)).
Proof. intro H. rewrite !HE by (rewrite lgr; lia). rewrite (app_nth2 X1) by lia. rewrite (app_nth2 X1) by lia. replace (a0+i+A-a0)%nat with (A+i)%nat by lia. replace (a0+i-a0)%nat with i by lia.
 change (rep (S m) B) with (B++rep m B) at 1. rewrite <- app_assoc,app_nth2 by lia. replace (A+i-A)%nat with i by lia. rewrite rep_S,<- app_assoc. rewrite !(app_nth1 (rep m B)) by (rewrite rep_len; lia). reflexivity. Qed.
Lemma lu2 : e (Z.of_nat (a0+(m*A+j0)+A))<>e (Z.of_nat (a0+(m*A+j0))).
Proof. rewrite !HE by (rewrite lgr; lia). rewrite (app_nth2 X1) by lia. rewrite (app_nth2 X1) by lia. replace (a0+(m*A+j0)+A-a0)%nat with (A+(m*A+j0))%nat by lia. replace (a0+(m*A+j0)-a0)%nat with (m*A+j0)%nat by lia.
 change (rep (S m) B) with (B++rep m B) at 1. rewrite <- app_assoc,app_nth2 by lia. replace (A+(m*A+j0)-A)%nat with (m*A+j0)%nat by lia. rewrite rep_S,<- app_assoc. rewrite !(app_nth2 (rep m B)) by (rewrite rep_len; lia). rewrite rep_len. replace (m*A+j0-m*A)%nat with j0 by lia. exact hd. Qed.
Theorem pas_de_periode g : (1<=g)%nat -> (forall l, e (l+Z.of_nat g)%Z = e l) -> (m*A<g)%nat.
Proof. intros g1 H. destruct (le_lt_dec g (m*A)) as [L|]; auto. exfalso.
 assert (Hn: forall k l, e (l+Z.of_nat k*Z.of_nat g)%Z = e l). { induction k as [|k IH]; intro l. f_equal. lia. replace (l+Z.of_nat (S k)*Z.of_nat g)%Z with (l+Z.of_nat k*Z.of_nat g+Z.of_nat g)%Z by lia. now rewrite H. }
 assert (Hz: forall k l, e (l+k*Z.of_nat g)%Z = e l). { intros k l. destruct (Z_le_dec 0 k) as [K|K]. rewrite <- (Hn (Z.to_nat k) l). f_equal. rewrite Z2Nat.id by lia. reflexivity. rewrite <- (Hn (Z.to_nat (-k)) (l+k*Z.of_nat g)%Z). f_equal. rewrite Z2Nat.id by lia. lia. }
 assert (G: (0<Z.of_nat g)%Z) by lia.
 assert (T: forall l, e (l+Z.of_nat A)%Z = e l).
 { intro l. pose proof (Z.mod_pos_bound (l-Z.of_nat a0) _ G) as b. pose proof (Z.div_mod (l-Z.of_nat a0) (Z.of_nat g) ltac:(lia)) as d. set (r := ((l-Z.of_nat a0) mod Z.of_nat g)%Z) in *. set (k := ((l-Z.of_nat a0)/Z.of_nat g)%Z) in *.
   replace l with (Z.of_nat (a0+Z.to_nat r)+k*Z.of_nat g)%Z by lia. replace (Z.of_nat (a0+Z.to_nat r)+k*Z.of_nat g+Z.of_nat A)%Z with (Z.of_nat (a0+Z.to_nat r+A)+k*Z.of_nat g)%Z by lia. rewrite !Hz. apply lu1. lia. }
 apply lu2. rewrite Nat2Z.inj_add. apply T. Qed.
End Mots.
