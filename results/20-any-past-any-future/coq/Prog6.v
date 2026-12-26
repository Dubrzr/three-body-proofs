(* Programme engendre par genprog6.py : le probleme isocele, avec pour horloge l'anomalie excentrique. *)
From Coq Require Import List ZArith. Require Import Gen1. Import ListNotations. Open Scope Z_scope.
Definition p_iso : list op := [Mu 0 5; Mu 2 7; Ad 1 0; Mu 4 8; Mu 4 10; Su 1 0; Fa (4) 10; Mu 4 11; Ad 1 0; Mu 0 0; Mu 1 0; Fa (8) 18; Mu 9 19; Fa (2) 0; Ad 2 0; Fa (4) 4; Su 1 0; Fa (4) 20; Mu 15 21; Ad 1 0; Mu 24 24; Mu 12 0; Mu 24 25; Fa (12) 0; Ad 18 0; Mu 27 3; Mu 32 9; Fa (-4) 0; Mu 33 11; Fa (4) 0; Fa (12) 10; Fa (-4) 5; Mu 10 7; Fa (-1) 0; Fa (-1) 40; Mu 13 29; Fa (-4) 0].
Definition o_iso : list nat := [9; 7; 6; 5; 3; 2; 42; 0]%nat.
