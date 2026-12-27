(* Un pas du calcul sur les modeles a trois parametres, l'etat de depart et la lecture de la fin. Code seul. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen3 Gen4 ProgC Pol3. Import ListNotations.
Open Scope bigZ_scope.
Definition P := 55. Definition Pn := 55%bigN. Definition U1 := BigZ.shiftl 1 P.
Section S.
Variable L:nat. (* degres gardes : L-1 au plus *)
Definition g3 (i:nat) (l:list m3) := nth i l z3.
Definition runm (N K:nat) (a:BigZ.t) (X:list m3) : option (list m3) :=
 match moteur m3 BigN.t ad3 su3 fa3 (tdot3 P L) (nx3 a 48) no3 z3 BigN.add (umu Pn) ufa 0%bigN (unx (BigZ.to_N a) 48%bigN) BigN.leb p_cap o_cap N K X with
 | Some (V,t) => Some (map2 (fun v t => val3 31 5 (rv m3 v) t) V t) | None => None end.
(* u et k sont recalcules a partir de r et z *)
Definition refait (X:list m3) : option (list m3) := let r := g3 0 X in let z := g3 2 X in let r2 := mul3 P L r r in
 match isq3 P L 6 r2, isq3 P L 6 (ad3 r2 (mul3 P L z z)) with Some u, Some k => Some [r;g3 1 X;z;g3 3 X;u;k] | _,_ => None end.
Definition pas (N K:nat) (X:list m3) (h:BigZ.t) := if BigZ.ltb 0 h then match refait X with Some X => runm N K h X | None => None end else None.
Fixpoint chaine (N K:nat) (l:list BigZ.t) (X:list m3) := match l with [] => Some X | h::l => match pas N K X h with Some X => chaine N K l X | None => None end end.
(* depart : z = -(Z0+Zd c), p = d a, u = 1+d+d b, energie e0+ed c *)
Definition depart (d Z0 Zd e0 ed:BigZ.t) : option (list m3) :=
 let p := mk3 [[[0];[d]]] 0 in let v := mk3 [[[d;d]]] 0 in let u := mk3 [[[U1+d;d]]] 0 in let z := mk3 [[[-Z0]];[[-Zd]]] 0 in let e := mk3 [[[e0]];[[ed]]] 0 in
 match isq3 P L 6 (mul3 P L u u) with Some r => match isq3 P L 6 (ad3 (mul3 P L r r) (mul3 P L z z)) with Some k =>
  let n := su3 (ad3 (fa3 4 e) (fa3 32 k)) (fa3 2 (ad3 (mul3 P L v v) (mul3 P L p p))) in
  match isq3 P L 6 n with Some q => Some [r;p;z;mul3 P L n q;u;k] | None => None end | None => None end | None => None end.
(* la vitesse w est negative a la fin *)
Definition fin_neg (X:list m3) := let w := g3 3 X in BigZ.ltb (2*c0_ w+tot (n3 w)+e3 w) 0.
Record morceau := Mor { md:BigZ.t; mZ0:BigZ.t; mZd:BigZ.t; me0:BigZ.t; med:BigZ.t; ml:list BigZ.t }.
Definition controle (N K:nat) (q:morceau) := match depart (md q) (mZ0 q) (mZd q) (me0 q) (med q) with Some X => match chaine N K (ml q) X with Some Y => fin_neg Y | None => false end | None => false end.
End S.
