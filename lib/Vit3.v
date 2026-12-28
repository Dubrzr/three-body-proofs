From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Num Poly Pas Ess1. Import ListNotations. Open Scope bigZ_scope.
Definition q (a b:Z) := BigZ.of_Z (a*2^56/b).
Definition s0 := depart (q 5 8) (q 1 8) (q 5 8) (q 1 8).
Time Eval vm_compute in match s0 with Some s => verif (acquis decide3) (fun _ => false) arb s | None => false end.
