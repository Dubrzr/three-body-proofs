(* Calcul de Coq : pas 1519 a 1766. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Base Cert.
Lemma ver_7 : segm 8 l_7 c_6 Y_6 c_7 Y_7 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
