(* Calcul de Coq : pas 280 a 310 de l'orbite, et le developpement d'ordre 3 le long de vingt directions. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Pas2 Pas3 Dep2 Etats2 Verif3c Etats4 Dirs4. Import ListNotations.
Definition seg_10 := firstn 31 (skipn 279 lpas).
Lemma ver_10 : verif3 170 140 100 8 12 seg_10 etat_9 L_9 etat_10 L_10 = true. Proof. native_cast_no_check (eq_refl true). Qed.
