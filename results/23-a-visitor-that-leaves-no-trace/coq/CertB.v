(* Le controle des deux derniers morceaux, execute par le noyau de Coq. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Gen1 Gen3 Pol3 Pas3 Cert3.
Lemma cs2 : controle Ld Nd 8 mor2 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma cs3 : controle Ld Nd 8 mor3 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
