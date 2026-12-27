(* Le controle des deux premiers morceaux, execute par le noyau de Coq. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Gen1 Gen3 Pol3 Pas3 Cert3.
Lemma cs0 : controle Ld Nd 8 mor0 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma cs1 : controle Ld Nd 8 mor1 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
