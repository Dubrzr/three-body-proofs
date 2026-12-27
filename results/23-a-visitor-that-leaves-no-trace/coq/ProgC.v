(* Programme engendre par gencap.py : r, p, z, w, u=1/r, k=1/rho a masse m=2 ; horloge s = t/2. *)
From Coq Require Import List ZArith. Require Import Gen1. Import ListNotations. Open Scope Z_scope.
Definition p_cap : list op := [Mu 5 5; Mu 6 0; Mu 2 0; Mu 5 1; Mu 8 8; Mu 9 0; Fa (1) 7; Su 1 2; Fa (8) 5; Su 1 0; Fa (1) 13; Fa (-16) 7; Mu 13 7; Fa (-1) 0; Mu 15 11; Mu 18 11; Ad 1 0; Fa (-1) 0].
Definition o_cap : list nat := [11; 8; 7; 6; 4; 0]%nat.
