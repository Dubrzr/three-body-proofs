(* Calcul de Coq : pas 1 a 292. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Base Cert.
Lemma ver_1 : segm 8 l_1 c_0 Y_0 c_1 Y_1 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
