(* Calcul de Coq : pas 1 a 31 de l'orbite, et le developpement d'ordre 3 le long de vingt directions. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Pas2 Pas3 Dep2 Etats2 Verif3c Etats4 Dirs4. Import ListNotations.
Definition seg_1 := firstn 31 (skipn 0 lpas).
Lemma ver_1 : verif3 170 140 100 8 12 seg_1 etat_0 L_0 etat_1 L_1 = true. Proof. native_cast_no_check (eq_refl true). Qed.
