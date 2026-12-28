(* Calcul de Coq : pas 218 a 248 de l'orbite, et le developpement d'ordre 3 le long de vingt directions. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Pas2 Pas3 Dep2 Etats2 Verif3c Etats4 Dirs4. Import ListNotations.
Definition seg_8 := firstn 31 (skipn 217 lpas).
Lemma ver_8 : verif3 170 140 100 8 12 seg_8 etat_7 L_7 etat_8 L_8 = true. Proof. native_cast_no_check (eq_refl true). Qed.
