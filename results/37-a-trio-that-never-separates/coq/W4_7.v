(* Calcul de Coq : pas 187 a 217 de l'orbite, et le developpement d'ordre 3 le long de vingt directions. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Pas2 Pas3 Dep2 Etats2 Verif3c Etats4 Dirs4. Import ListNotations.
Definition seg_7 := firstn 31 (skipn 186 lpas).
Lemma ver_7 : verif3 170 140 100 8 12 seg_7 etat_6 L_6 etat_7 L_7 = true. Proof. native_cast_no_check (eq_refl true). Qed.
