(* Ce qu'on verifie au centre de la petite boite pour l'existence. Calcul seul. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen2 Gen3 Gen4 Poly Poly2 Pas ProgH Huit1 Huit10. Import ListNotations. Open Scope bigZ_scope.
Definition detC (C:list (list BigZ.t)) := ci C 0 0*(ci C 1 1*ci C 2 2-ci C 1 2*ci C 2 1)-ci C 0 1*(ci C 1 0*ci C 2 2-ci C 1 2*ci C 2 0)+ci C 0 2*(ci C 1 0*ci C 2 1-ci C 1 1*ci C 2 0).
Definition centre (k:boi) (C:list (list BigZ.t)) : bool := match suiteD (bpas k) (debut (bp k) (bdp k) (bl k) (bdl k)) col0 with None => false | Some (X,_) => match ser (bfin k) X with None => false | Some (V,w) =>
 let D := sD (bfin k) in let Z := vals D (fenS k) V w in let G := [dpr D Z;w1t D Z;is2 Z] in let g := fun l => c0 (nth l G t0) in let e := fun l => er (nth l G t0) in
 nonn (is1 Z) && match bpas k with [] => false | _ => true end && BigZ.ltb 0 (bdp k) && BigZ.ltb 0 (bdl k) && BigZ.ltb 0 (bl k-bdl k) && negb (BigZ.eqb (detC C) 0) &&
 forallb (fun i => BigZ.leb (BigZ.shiftl (BigZ.abs (ci C i 0*g 0%nat+ci C i 1*g 1%nat+ci C i 2*g 2%nat)+(BigZ.abs (ci C i 0)*e 0%nat+BigZ.abs (ci C i 1)*e 1%nat+BigZ.abs (ci C i 2)*e 2%nat)) (sb (bfin k)+1)) (ech k i*Un)) [0%nat;1%nat;2%nat] end end.
