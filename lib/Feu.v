(* Feuille « bloc » : test que toute une case est entree dans le bloc. Aucune preuve ici. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen2 Gen3 Gen4 Prog Champ Poly Poly2 Pas Loc. Import ListNotations. Open Scope bigZ_scope.
Definition DB := 8%nat.
Definition le16 (x:tm 2) (z:Z) := BigZ.leb (ma x) (u16 z).
Definition bloct (s:etat 2) : bool := match regle1 s 0, regle1 s 1, regle1 s 2 with Some O, Some O, Some c => Nat.leb c 2 &&
 let X := boite DB s in let V := nth 0 (vt s) t0 in let T := nth 1 (vt s) t0 in let mu := mu DB in
 match signe (bol (nt 4 X)), invD DB V with Some t, Some iV =>
 let f := fun x => if t then x else tsc (-1) x in
 let a : t3 := (nt 0 X,mu V (nt 2 X),f (mu (mu V T) (nt 4 X))) in let b : t3 := (mu V (nt 1 X),nt 3 X,f (mu T (nt 5 X))) in
 let m := moy DB a in let bm := moy DB b in let u := @cst 2 Un in
 match signe (bol m), invD DB m with Some true, Some im =>
 let uu := m3 (fun x => tsu (mu x im) u) a in let ob := m3 (fun x => tsu x bm) b in
 let y := z3w (fun o u => cm DB qK (tsu o (cm DB qOm u))) ob uu in let z := z3w (fun o u => cm DB qK (tsu (cm DB qOp u) o)) ob uu in
 let e := mu (mu (nt 2 (pa s)) (mu iV iV)) (mu m m) in let '(y1,y2,y3) := y in
 le16 y1 nRho && le16 y2 nRho && le16 y3 nRho && le16 (c3 z) nZm && le16 (red DB (prd DB) cd y z e) nZd && le16 e nE1 && BigZ.leb (10*ma (tsu bm (crat qBe))) Un && le16 (red DB (pr3 DB) c3 y z e) nZs
 | _,_ => false end | _,_ => false end | _,_,_ => false end.
