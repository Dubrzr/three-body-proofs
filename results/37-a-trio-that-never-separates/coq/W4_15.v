(* Calcul de Coq : pas 435 a 465 de l'orbite, et le developpement d'ordre 3 le long de vingt directions. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Pas2 Pas3 Dep2 Etats2 Verif3c Etats4 Dirs4. Import ListNotations.
Definition seg_15 := firstn 31 (skipn 434 lpas).
Lemma ver_15 : verif3 170 140 100 8 12 seg_15 etat_14 L_14 etat_15 L_15 = true. Proof. native_cast_no_check (eq_refl true). Qed.
