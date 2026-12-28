(* Calcul de Coq : pas 63 a 93 de l'orbite, et le developpement d'ordre 3 le long de vingt directions. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Pas2 Pas3 Dep2 Etats2 Verif3c Etats4 Dirs4. Import ListNotations.
Definition seg_3 := firstn 31 (skipn 62 lpas).
Lemma ver_3 : verif3 170 140 100 8 12 seg_3 etat_2 L_2 etat_3 L_3 = true. Proof. native_cast_no_check (eq_refl true). Qed.
