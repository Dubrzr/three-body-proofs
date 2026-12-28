(* Calcul de Coq : pas 94 a 124 de l'orbite, et le developpement d'ordre 3 le long de vingt directions. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Pas2 Pas3 Dep2 Etats2 Verif3c Etats4 Dirs4. Import ListNotations.
Definition seg_4 := firstn 31 (skipn 93 lpas).
Lemma ver_4 : verif3 170 140 100 8 12 seg_4 etat_3 L_3 etat_4 L_4 = true. Proof. native_cast_no_check (eq_refl true). Qed.
