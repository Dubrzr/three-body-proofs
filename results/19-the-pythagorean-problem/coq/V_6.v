(* Calcul de Coq : pas 1279 a 1518. *)
From Coq Require Import ZArith List. From Bignums Require Import BigZ. Require Import Pas2 Base Cert.
Lemma ver_6 : segm 8 l_6 c_5 Y_5 c_6 Y_6 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
