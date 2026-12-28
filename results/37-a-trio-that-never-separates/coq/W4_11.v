(* Calcul de Coq : pas 311 a 341 de l'orbite, et le developpement d'ordre 3 le long de vingt directions. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Pas2 Pas3 Dep2 Etats2 Verif3c Etats4 Dirs4. Import ListNotations.
Definition seg_11 := firstn 31 (skipn 310 lpas).
Lemma ver_11 : verif3 170 140 100 8 12 seg_11 etat_10 L_10 etat_11 L_11 = true. Proof. native_cast_no_check (eq_refl true). Qed.
