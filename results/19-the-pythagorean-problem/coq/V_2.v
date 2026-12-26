(* Calcul de Coq : pas 293 a 532. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Base Cert.
Lemma ver_2 : segm 8 l_2 c_1 Y_1 c_2 Y_2 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
