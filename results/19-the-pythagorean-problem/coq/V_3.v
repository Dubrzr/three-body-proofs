(* Calcul de Coq : pas 533 a 772. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Base Cert.
Lemma ver_3 : segm 8 l_3 c_2 Y_2 c_3 Y_3 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
