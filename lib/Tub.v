(* Les sorties du bloc : etat de depart du calcul, a quatre variables (v, z3, zd redresse, e). Aucune preuve ici. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen2 Gen3 Gen4 Prog Champ Poly Poly2 Pas Loc. Import ListNotations. Open Scope bigZ_scope.
Definition Bt := map (fun i => map (fun j => if Nat.eqb j 1 then (if Nat.odd i then Un else 0) else if Nat.eqb i j then Un else 0) (seq 0 6)) (seq 0 6).
Definition ytub (j:nat) (sg:bool) (v:tm 4) : t3 := let r := @cst 4 (u16 nRho) in let ya := if sg then r else tsc (-1) r in let yb := if sg then tsc (-1) v else v in let yc := if sg then tsu v r else tsu r v in match j with O => (ya,yb,yc) | _ => (yb,yc,ya) end.
Definition tubdep (D kb:nat) (j:nat) (sg:bool) (v0 v1 g0 g1:Z) : option (etat 4) := let e := ivl 4 3 0 nE1 in
 match loc D kb (ytub j sg (ivl 4 0 v0 v1)) (ivl 4 1 g0 g1) (ivl 4 2 (-nZd) nZd) e with None => None | Some (z,a,b,bm,del) =>
 let '(a1,a2,a3) := a in let '(b1,b2,b3) := b in let u := @cst 4 Un in Some (Et [a1;b1;a2;b2;a3;b3] [u;u;e] [u;u] Bt [0;del;0;0;0;0] ns0) end.
Definition decT (a b c:nat) := Nat.eqb a 1 && Nat.eqb b 1 && Nat.leb c 1.
Definition tubv (j:nat) (sg:bool) (v0 v1 g0 g1:Z) (a:arbre 4) : bool := match tubdep 6 5 j sg v0 v1 g0 g1 with Some s => verif (acquis decT) (fun _ => false) a s | None => false end.
