(* Un pas du calcul sur les modeles, code seul. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen3 Gen4 Prog6 ModCode. Import ListNotations.
Open Scope bigZ_scope.
Definition P := 110. Definition Pn := 110%bigN. Definition U1 := BigZ.shiftl 1 P.
Definition gx (i:nat) (l:list mo) := nth i l m0.
Section S.
Variable L:nat. (* degres gardes : L-1 au plus *)
Definition runm (w:BigZ.t) (N K:nat) (a:BigZ.t) (X:list mo) : option (list mo) :=
 match moteur mo BigN.t (mad w) (msu w) (mfa w) (mdot P w L) (mnx w a 48) mno m0 BigN.add (umu Pn) ufa 0%bigN (unx (BigZ.to_N a) 48%bigN) BigN.leb p_iso o_iso N K X with
 | Some (V,t) => Some (map2 (fun v t => mval w 31 5 (rv mo v) t) V t) | None => None end.
Definition quatre := BigZ.shiftl 4 P.
Definition rayon w (X:list mo) := mad w (cste w quatre) (mad w (mmul P w L (gx 0 X) (gx 5 X)) (mmul P w L (gx 1 X) (gx 6 X))).
Definition refait w (X:list mo) : option (list mo) := let X := map (ren w) X in let r := rayon w X in
 match misq P w L 6 (mad w (mmul P w L r r) (mmul P w L (gx 2 X) (gx 2 X))) with Some k => Some [gx 0 X;gx 1 X;gx 2 X;gx 3 X;k;gx 5 X;gx 6 X;gx 7 X] | None => None end.
Definition pas (N K:nat) (X:list mo) (q:BigZ.t*BigZ.t) : option (list mo) := if BigZ.ltb 0 (fst q) && BigZ.leb 0 (snd q) then match refait (snd q) X with Some X => runm (snd q) N K (fst q) X | None => None end else None.
Fixpoint chaine (N K:nat) (l:list (BigZ.t*BigZ.t)) (X:list mo) := match l with [] => Some X | q::l => match pas N K X q with Some X => chaine N K l X | None => None end end.
(* encadrement d'un nombre par son modele, et sur les bords a = 1, a = -1 *)
Definition minm (m:mo) := let c := nth 0 (nth 0 (pc m) []) 0 in c+BigZ.abs c-n1 (pc m)-pe m.
Definition maxm (m:mo) := let c := nth 0 (nth 0 (pc m) []) 0 in n1 (pc m)+c-BigZ.abs c+pe m.
Definition bord (e:BigZ.t) (m:mo) := mkm 0 [fold_right (fun r s => add1 r (map (BigZ.mul e) s)) [] (pc m)] (pe m).
(* depart : p = p0 + P0 a, r = r0 + d b, z = -Z0 *)
Definition depart (w p0 P0 r0 d Z0:BigZ.t) : option (list mo) :=
 let p := mkm w [[p0];[P0]] 0 in let r := mkm w [[r0;d]] 0 in let r2 := mmul P w L r r in let z := cste w (-Z0) in
 match misq P w L 6 r2, misq P w L 6 (mad w r2 (mmul P w L z z)) with Some u, Some k =>
  let e2 := mad w (msu w (mad w (mmul P w L p p) (mmul P w L u u)) (mfa w 2 u)) (cste w (BigZ.shiftr U1 2)) in (* 2 eps = p^2+u^2-2u+1/4 *)
  let e := demi w e2 in let n := msu w (mfa w 4 k) e in
  match misq P w L 6 (mfa w 6 n) with Some q => Some [msu w r (cste w quatre);mfa w 2 (mmul P w L r p);z;mmul P w L n q;k;cste w U1;cste w 0;e] | None => None end | _,_ => None end.
End S.
