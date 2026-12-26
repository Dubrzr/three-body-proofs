(* La petite boite autour du huit : deux solutions a la fois, leurs differences (programme p_hh), et la matrice qui en sort. Calcul seul. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen2 Gen3 Gen4 Poly Poly2 Pas ProgH Huit1. Import ListNotations. Open Scope bigZ_scope.
Definition serD (c:step) (X:list t3) := runp (map (fun _ => 0%nat) (sds c)) p_hh o_hh (pred (length (sds c))) 3 (sa c) (sb c) X.
Definition valsD (D:nat) (S:t3) (V:list (nd t3)) (w:list BigN.t) := map (fun i => valp D S (rv t3 (nth i V (n0 t3))) (nu i w)) (seq 0 36).
(* rayon ; encadrement constant qui contient toutes les valeurs *)
Definition ray (x:t3) := tn x-BigZ.abs (c0 x)+er x.
Definition plat (x:t3) : t3 := elar (cst (c0 x)) (ray x).
(* differences des quantites lues ; X : les deux solutions, Y : une colonne *)
Section Di. Variables (D:nat)(X Y:list t3).
Notation "x * y" := (tdot D [x] [y]). Notation "x + y" := (tad x y). Notation "x - y" := (tsu x y).
Definition a1T := ntt 6 X-ntt 4 X. Definition b1T := ntt 7 X-ntt 5 X. Definition c1T := tsc (-1) (ntt 4 X+tsc 2 (ntt 6 X)). Definition d1T := tsc (-1) (ntt 5 X+tsc 2 (ntt 7 X)).
Definition a1D := ntt 6 Y-ntt 4 Y. Definition b1D := ntt 7 Y-ntt 5 Y. Definition c1D := tsc (-1) (ntt 4 Y+tsc 2 (ntt 6 Y)). Definition d1D := tsc (-1) (ntt 5 Y+tsc 2 (ntt 7 Y)).
Definition Ddp := (b1T*ntt 2 Y+b1D*ntt 2 X)+(ntt 1 X*c1D+ntt 1 Y*c1T)-((a1T*ntt 3 Y+a1D*ntt 3 X)+(ntt 0 X*d1D+ntt 0 Y*d1T)).
Definition Dpt (x y x1 y1 Dx Dy Dx1 Dy1:t3) := (x*Dx1+Dx*x1)+(ntt 11 X*(y*Dy1+Dy*y1)+ntt 11 Y*(y*y1)).
Definition Dw1 := Dpt (ntt 0 X) (ntt 1 X) a1T b1T (ntt 0 Y) (ntt 1 Y) a1D b1D+Dpt (ntt 2 X) (ntt 3 X) c1T d1T (ntt 2 Y) (ntt 3 Y) c1D d1D+Dpt (ntt 0 X+ntt 2 X) (ntt 1 X+ntt 3 X) (a1T+c1T) (b1T+d1T) (ntt 0 Y+ntt 2 Y) (ntt 1 Y+ntt 3 Y) (a1D+c1D) (b1D+d1D).
Definition Dis2 := ntt 10 Y-ntt 8 Y.
Definition del := ntt 1 X*ntt 2 X-ntt 0 X*ntt 3 X.
(* le champ, calcule sur un encadrement *)
Definition f1T := ntt 8 X*(ntt 8 X*ntt 8 X). Definition f2T := ntt 9 X*(ntt 9 X*ntt 9 X). Definition f3T := ntt 10 X*(ntt 10 X*ntt 10 X).
Definition chp : list t3 := [ntt 6 X-ntt 4 X;ntt 7 X-ntt 5 X;tsc (-1) (ntt 4 X+tsc 2 (ntt 6 X));tsc (-1) (ntt 5 X+tsc 2 (ntt 7 X));
 ntt 0 X*f1T+(ntt 0 X+ntt 2 X)*f3T;ntt 1 X*f1T+(ntt 1 X+ntt 3 X)*f3T;ntt 2 X*f2T-ntt 0 X*f1T;ntt 3 X*f2T-ntt 1 X*f1T;
 tsc (-1) (f1T*(ntt 0 X*(ntt 6 X-ntt 4 X)+ntt 11 X*(ntt 1 X*(ntt 7 X-ntt 5 X))));f2T*(ntt 2 X*(ntt 4 X+tsc 2 (ntt 6 X))+ntt 11 X*(ntt 3 X*(ntt 5 X+tsc 2 (ntt 7 X))));f3T*((ntt 0 X+ntt 2 X)*(tsc 2 (ntt 4 X)+ntt 6 X)+ntt 11 X*((ntt 1 X+ntt 3 X)*(tsc 2 (ntt 5 X)+ntt 7 X)));cst 0].
End Di.
Definition ligne (D:nat) (X Y:list t3) := [Ddp D X Y;Dw1 D X Y;Dis2 Y].
Definition col0 : list t3 := let o := cst 0 in let u := cst Un in [o;o;o;o;u;o;tsc (-2) u;o;o;o;o;o]++[o;o;o;o;o;o;o;o;o;o;o;u].
(* l'instant de chaque pas est ici une constante *)
Definition constS (c:step) := match (sS c:list (list (list BigZ.t))) with [[[_]]] => true | _ => false end.
Definition sg (c:step) : BigZ.t := match (sS c:list (list (list BigZ.t))) with [[[v]]] => v | _ => 0 end.
Fixpoint suiteD (l:list step) (X C:list t3) : option (list t3*list t3) := match l with [] => Some (X,C) | c::l => match ser c X with None => None | Some (V,w) => match serD c (map plat X++C) with None => None | Some (V2,w2) => let S := fin (sS c) 0 in
 if bonpas c && constS c && bonS S && monte (sD c) S V w deux then suiteD l (map (tro (sD c)) (vals (sD c) S V w)) (map plat (skipn 12 (valsD 0 (plat S) V2 w2))) else None end end end.
Record boi := Bo { bp:BigZ.t; bdp:BigZ.t; bl:BigZ.t; bdl:BigZ.t; bpas:list step; bfin:step; beps:BigZ.t }.
Definition fenS (k:boi) := tad (fin (sS (bfin k)) 0) (fin (pvar 3 2 (beps k)) 0).
Definition fenB (k:boi) V w : bool := let c := bfin k in let S := fin (sS c) 0 in let Sm := tsu S (cst (beps k)) in let Sp := tad S (cst (beps k)) in
 bonpas c && constS c && bonS Sm && bonS Sp && BigZ.ltb 0 (beps k) && monte (sD c) Sm V w cinq && nega (dpr (sD c) (vals (sD c) Sp V w)).
Definition som2 (D:nat) (Z:list t3) := (nonn (is1 Z) || nonn (op1 D Z)) && (nonn (is3 Z) || nonn (op3 D Z)) && posi (del D Z).
Definition matrice (k:boi) : option (bool*list (list t3)) := match suiteD (bpas k) (debut (bp k) (bdp k) (bl k) (bdl k)) col0 with None => None | Some (X,C) => match ser (bfin k) X with None => None | Some (V,w) => match serD (bfin k) (map plat X++C) with None => None | Some (V2,w2) =>
 let D := sD (bfin k) in let Z := vals D (fenS k) V w in let P := map plat Z in let Y := map plat (skipn 12 (valsD 0 (plat (fenS k)) V2 w2)) in Some (fenB k V w && som2 D Z,[ligne 0 P (firstn 12 Y);ligne 0 P (skipn 12 Y);ligne D Z (chp D Z)]) end end end.
(* norme de I - C M, en unites (bdp, bdl, duree du dernier pas fois beps) *)
Definition ech (k:boi) (j:nat) : BigZ.t := match j with 0%nat => BigZ.shiftl (bdp k) (sb (bfin k)) | 1%nat => BigZ.shiftl (bdl k) (sb (bfin k)) | _ => sa (bfin k)*beps k end.
Definition ci (C:list (list BigZ.t)) (i l:nat) : BigZ.t := nth l (nth i C []) 0.
Definition mc (M:list (list t3)) (j l:nat) : t3 := nth l (nth j M []) t0.
Definition eij (C:list (list BigZ.t)) (M:list (list t3)) (i j:nat) : BigZ.t := BigZ.abs ((if Nat.eqb i j then Un*Un else 0)-(ci C i 0*c0 (mc M j 0)+ci C i 1*c0 (mc M j 1)+ci C i 2*c0 (mc M j 2)))
 +(BigZ.abs (ci C i 0)*ray (mc M j 0)+BigZ.abs (ci C i 1)*ray (mc M j 1)+BigZ.abs (ci C i 2)*ray (mc M j 2)).
Definition ctr (k:boi) (C:list (list BigZ.t)) (M:list (list t3)) (nu de:BigZ.t) : bool := forallb (fun i => BigZ.leb ((ech k 0*eij C M i 0+ech k 1*eij C M i 1+ech k 2*eij C M i 2)*de) (nu*(ech k i*(Un*Un)))) [0%nat;1%nat;2%nat].
Definition contracte (k:boi) (C:list (list BigZ.t)) (nu de:BigZ.t) := match matrice k with Some (b,M) => b && ctr k C M nu de | None => false end.
