(* Calcul de Coq : pas 156 a 186 de l'orbite, et le developpement d'ordre 3 le long de vingt directions. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Pas2 Pas3 Dep2 Etats2 Verif3c Etats4 Dirs4. Import ListNotations.
Definition seg_6 := firstn 31 (skipn 155 lpas).
Lemma ver_6 : verif3 170 140 100 8 12 seg_6 etat_5 L_5 etat_6 L_6 = true. Proof. native_cast_no_check (eq_refl true). Qed.
