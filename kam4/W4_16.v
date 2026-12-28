(* Calcul de Coq : pas 466 a 496 de l'orbite, et le developpement d'ordre 3 le long de vingt directions. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Pas2 Pas3 Dep2 Etats2 Verif3c Etats4 Dirs4. Import ListNotations.
Definition seg_16 := firstn 31 (skipn 465 lpas).
Lemma ver_16 : verif3 170 140 100 8 12 seg_16 etat_15 L_15 etat_16 L_16 = true. Proof. native_cast_no_check (eq_refl true). Qed.
