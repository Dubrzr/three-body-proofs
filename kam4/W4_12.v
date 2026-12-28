(* Calcul de Coq : pas 342 a 372 de l'orbite, et le developpement d'ordre 3 le long de vingt directions. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Pas2 Pas3 Dep2 Etats2 Verif3c Etats4 Dirs4. Import ListNotations.
Definition seg_12 := firstn 31 (skipn 341 lpas).
Lemma ver_12 : verif3 170 140 100 8 12 seg_12 etat_11 L_11 etat_12 L_12 = true. Proof. native_cast_no_check (eq_refl true). Qed.
