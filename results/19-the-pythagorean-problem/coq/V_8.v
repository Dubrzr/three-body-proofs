(* Calcul de Coq : pas 1767 a 2016. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Base Cert.
Lemma ver_8 : segm 8 l_8 c_7 Y_7 c_8 Y_8 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
