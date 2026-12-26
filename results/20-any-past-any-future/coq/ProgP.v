(* Programme engendre par genphy.py : r, p, z, w, u=1/r, k=1/rho, angle, temps ; horloge de l'anomalie excentrique. *)
From Coq Require Import List ZArith. Require Import Gen1. Import ListNotations. Open Scope Z_scope.
Definition p_phy : list op := [Mu 0 1; Mu 1 4; Mu 2 7; Mu 8 8; Mu 1 0; Fa (2) 4; Mu 10 10; Su 0 11; Fa (2) 0; Mu 9 4; Fa (8) 0; Su 2 0; Fa (2) 10; Mu 15 8; Fa (-24) 0; Mu 16 19; Fa (-2) 0; Mu 19 20; Ad 17 0; Mu 14 0; Fa (-2) 0; Fa (2) 25; Fa (4) 22].
Definition o_phy : list nat := [17; 11; 10; 8; 6; 2; 1; 0]%nat.
