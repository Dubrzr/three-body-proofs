(* Calcul de Coq : pas 1031 a 1278. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Base Cert.
Lemma ver_5 : segm 8 l_5 c_4 Y_4 c_5 Y_5 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
