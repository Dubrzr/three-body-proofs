(* Etats intermediaires du calcul (certificat) : centre, repere, bornes. Ils sont recalcules et compares par Coq. *)
From Coq Require Import List ZArith. From Bignums Require Import BigZ. Require Import Pas2 Dep2. Import ListNotations. Open Scope bigZ_scope.
Definition etat_0 := prepare dep I8 0 (BigZ.shiftl 1 70) 0.
