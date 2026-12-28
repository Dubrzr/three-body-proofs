(* Calcul de Coq : pas 404 a 434 de l'orbite, et le developpement d'ordre 3 le long de vingt directions. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Pas2 Pas3 Dep2 Etats2 Verif3c Etats4 Dirs4. Import ListNotations.
Definition seg_14 := firstn 31 (skipn 403 lpas).
Lemma ver_14 : verif3 170 140 100 8 12 seg_14 etat_13 L_13 etat_14 L_14 = true. Proof. native_cast_no_check (eq_refl true). Qed.
