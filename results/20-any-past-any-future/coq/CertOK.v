(* Le controle, execute par le noyau de Coq. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Gen1 Gen3 ModCode PasCode2 CertC.
Lemma posl_ok : posl = true. Proof. vm_compute. reflexivity. Qed.
Lemma res_ok : res = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
