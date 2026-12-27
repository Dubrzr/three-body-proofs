(* Programme engendre par genvis.py : r, p, z, w, u=1/r, k=1/rho, masse m du troisieme corps, angle ; horloge s = t/2. *)
From Coq Require Import List ZArith. Require Import Gen1. Import ListNotations. Open Scope Z_scope.
Definition p_vis : list op := [Mu 5 5; Mu 6 0; Mu 2 0; Mu 5 1; Mu 8 8; Fa (1) 6; Mu 10 1; Su 0 2; Mu 14 5; Fa (4) 0; Su 2 0; Fa (1) 14; Fa (2) 8; Mu 19 9; Ad 1 0; Fa (-4) 0; Mu 17 11; Fa (-1) 0; Mu 19 15; Mu 22 15; Ad 1 0; Fa (-1) 0; Su 28 28; Fa (1) 18].
Definition o_vis : list nat := [18; 13; 12; 8; 6; 2; 1; 0]%nat.
