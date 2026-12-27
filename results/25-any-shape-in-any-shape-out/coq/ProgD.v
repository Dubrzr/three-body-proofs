(* Programme engendre par genprog.py : r, p, z, w, u=1/r, k=1/rho, m ; horloge s = t/2. *)
From Coq Require Import List ZArith. Require Import Gen1. Import ListNotations. Open Scope Z_scope.
Definition p_mas : list op := [Mu 5 5; Mu 0 6; Mu 2 0; Mu 5 1; Mu 10 1; Mu 11 1; Mu 10 10; Mu 0 11; Fa (1) 9; Su 1 2; Fa (4) 5; Su 1 0; Fa (1) 15; Fa (-8) 9; Fa (4) 8; Su 1 0; Mu 17 9; Fa (-1) 0; Mu 19 15; Mu 22 15; Ad 1 0; Fa (-1) 0; Fa (0) 28].
Definition o_mas : list nat := [14; 11; 10; 7; 5; 1; 0]%nat.
