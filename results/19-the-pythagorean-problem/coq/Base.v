(* Un troncon de calcul independant : depart dans un cube autour d'un centre donne, arrivee dans un cube autour du centre suivant. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen2 Gen3 Gen4 Prog2 Pas2. Import ListNotations. Open Scope bigZ_scope.
Definition depart (c:list BigZ.t) (Y:BigZ.t) := prepare c I8 0 Y 0.
Definition relie (u:etat2) (c:list BigZ.t) (Y:BigZ.t) : bool := let r := 2*mulu (cn u) (cY u) in Nat.eqb (length c) 8 && forallb (fun i => BigZ.leb (BigZ.abs (nz i (cc u)-nz i c)+r) Y) (seq 0 8).
Definition segm (K:nat) (l c:list BigZ.t) (Y:BigZ.t) (c':list BigZ.t) (Y':BigZ.t) : bool := let s := depart c Y in bonne s && match chaine K l s with Some u => relie u c' Y' | None => false end.
