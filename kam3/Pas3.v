(* Developpement d'ordre 3 le long de l'orbite : a chaque pas, ce qui s'ajoute aux coefficients d'ordre 2 et 3, dans le repere transporte. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen2 Gen3 Gen4 Prog2 Prog3 Pas2 Nomb2. Import ListNotations.
Open Scope bigZ_scope.
Notation m_ := (mul P Sc). Notation p_ := (plus Sc). Notation s_ := (moins Sc). Notation d_ := (dot P Sc).
Definition half (c:Z) (x:bo) := lin Sc 1 0 (BigZ.of_Z c) x 2.
(* developpement de 1/|q| : g = valeur, (a0,b0) la position, (a1,b1).. les coefficients suivants *)
Definition gj (g a0 b0 a1 b1 a2 b2 a3 b3:bo) : bo*bo*bo :=
 let g2 := m_ g g in let a := m_ g2 (d_ [a0;b0] [a1;b1]) in let b := m_ g2 (p_ (fab Sc 2 (d_ [a0;b0] [a2;b2])) (d_ [a1;b1] [a1;b1])) in let c := m_ g2 (d_ [a0;b0;a1;b1] [a3;b3;a2;b2]) in let aa := m_ a a in
 (opp (m_ g a),m_ g (half 1 (s_ (fab Sc 3 aa) b)),m_ g (half 1 (s_ (fab Sc 3 (m_ a b)) (p_ (fab Sc 2 c) (fab Sc 5 (m_ a aa)))))).
Definition compl3 (X0 X1 X2 X3:list bo) : list bo*list bo*list bo :=
 let e l i := nb i l in let s l := (p_ (e l 0%nat) (e l 2%nat),p_ (e l 1%nat) (e l 3%nat)) in
 let '(u1,u2,u3) := gj (e X0 8%nat) (e X0 0%nat) (e X0 1%nat) (e X1 0%nat) (e X1 1%nat) (e X2 0%nat) (e X2 1%nat) (e X3 0%nat) (e X3 1%nat) in
 let '(v1,v2,v3) := gj (e X0 9%nat) (e X0 2%nat) (e X0 3%nat) (e X1 2%nat) (e X1 3%nat) (e X2 2%nat) (e X2 3%nat) (e X3 2%nat) (e X3 3%nat) in
 let '(w1,w2,w3) := let '(a0,c0) := s X0 in let '(a1,c1) := s X1 in let '(a2,c2) := s X2 in let '(a3,c3) := s X3 in gj (e X0 10%nat) a0 c0 a1 c1 a2 c2 a3 c3 in
 (X1++[u1;v1;w1],X2++[u2;v2;w2],X3++[u3;v3;w3]).
Definition z8 : list bo := repeat b0 8.
(* encadrement d'un vecteur connu dans le repere *)
Definition xb (s:etat2) (V:list bo) (m:BigZ.t) : list bo := let r := mulu (rD s) m in map (fun l => elarg Sc (d_ l V) r) (exm (cB s)).
Definition maxv (l:list bo) := fold_left (fun a x => BigZ.max a (ma x)) l 0.
Record dirv := Dv { dw1:list bo; dn1:BigZ.t; dw2:list bo; dn2:BigZ.t; dw3:list bo; dn3:BigZ.t }.
Definition pas3 (N K:nat) (s:etat2) (a:BigZ.t) (s':etat2) (X0:list bo) (D:dirv) : option dirv :=
 let C := exm (cC s') in let X1 := xb s (dw1 D) (dn1 D) in let X2 := xb s (dw2 D) (dn2 D) in
 let '(A1,A2,_) := compl3 X0 X1 z8 z8 in let '(B1,B2,B3) := compl3 X0 X1 X2 z8 in
 match runb p_j2 o_j2 N K a 48 (X0++A1++A2), runb p_j3 o_j3 N K a 48 (X0++B1++B2++B3) with Some VA, Some VB =>
  let q := map (fun l => d_ l (firstn 8 (skipn 22 VA))) C in let r := map (fun l => d_ l (firstn 8 (skipn 33 VB))) C in
  if BigZ.leb (cz s) Un then Some (Dv (dw1 D) (dn1 D) (map2 p_ (dw2 D) q) (dn2 D+maxv q) (map2 p_ (dw3 D) r) (dn3 D+maxv r)) else None | _,_ => None end.
Fixpoint pas3l (N K:nat) s a s' X0 (L:list dirv) : option (list dirv) := match L with [] => Some [] | D::L => match pas3 N K s a s' X0 D, pas3l N K s a s' X0 L with Some D', Some L' => Some (D'::L') | _,_ => None end end.
(* le pas de Pas2, avec des ordres choisis *)
Definition pas2n (N0 N1 K:nat) (s:etat2) (a:BigZ.t) : option etat2 :=
 match complet (map ex (cc s)) with None => None | Some X0 => match runb p_base o_base N0 K a 48 X0 with None => None | Some V0 =>
 let bx := boite s in match complet bx with None => None | Some X1 => match bases bx (skipn 8 X1) with None => None | Some D => match runb p_plein o_plein N1 K a 48 (X1++D) with None => None | Some V1 =>
 let s' := finpas s V0 V1 in if BigZ.ltb 0 a && Nat.eqb (length X1) 11 && Nat.eqb (length D) 88 && bonne s' then Some s' else None end end end end end.
Fixpoint chaine3 (N0 N1 N K K2:nat) (l:list BigZ.t) (s:etat2) (L:list dirv) : option (etat2*list dirv) := match l with [] => Some (s,L) | a::l =>
 match pas2n N0 N1 K s a with None => None | Some s' => match complet (boite s) with None => None | Some X0 => match pas3l N K2 s a s' X0 L with None => None | Some L' => chaine3 N0 N1 N K K2 l s' L' end end end end.
