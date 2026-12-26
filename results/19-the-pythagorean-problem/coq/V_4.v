(* Calcul de Coq : pas 773 a 1030. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Base Cert.
Lemma ver_4 : segm 8 l_4 c_3 Y_3 c_4 Y_4 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
