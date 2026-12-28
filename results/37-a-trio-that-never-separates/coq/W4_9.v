(* Calcul de Coq : pas 249 a 279 de l'orbite, et le developpement d'ordre 3 le long de vingt directions. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Pas2 Pas3 Dep2 Etats2 Verif3c Etats4 Dirs4. Import ListNotations.
Definition seg_9 := firstn 31 (skipn 248 lpas).
Lemma ver_9 : verif3 170 140 100 8 12 seg_9 etat_8 L_8 etat_9 L_9 = true. Proof. native_cast_no_check (eq_refl true). Qed.
