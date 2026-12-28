(* Un pas du calcul : point central, difference de deux mouvements voisins, changement de repere. Tout est en entiers exacts. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen2 Gen3 Gen4 Prog2. Import ListNotations.
Open Scope bigZ_scope.
Definition P := 200%bigZ. Definition Sc := 176%bigZ. Definition Pn := 200%bigN. Definition Un := BigZ.shiftl 1 P.
Definition ex (m:BigZ.t) := mk Sc m 0.
Definition divb (a b:bo) : option bo := let lo := bm b-be b in if BigZ.ltb 0 lo then let c := BigZ.shiftl (bm a) P/bm b in let r := moins Sc a (mul P Sc (ex c) b) in Some (mk Sc c (BigZ.shiftl (BigZ.abs (bm r)+be r) P/lo+1)) else None.
Definition racb (a:bo) : option bo := let c := BigZ.sqrt (BigZ.shiftl (bm a) P) in if BigZ.ltb 0 c then let r := moins Sc a (mul P Sc (ex c) (ex c)) in Some (mk Sc c (BigZ.shiftl (BigZ.abs (bm r)+be r) P/c+1)) else None.
Definition uno := ex Un.
Definition invr (x y:bo) : option bo := match racb (plus Sc (mul P Sc x x) (mul P Sc y y)) with Some r => divb uno r | None => None end.
Definition runb (p:list op) (outs:list nat) (N K:nat) (a b:BigZ.t) (X:list bo) : option (list bo) :=
 match moteur bo BigN.t (plus Sc) (moins Sc) (fab Sc) (dot P Sc) (nxb Sc a b) nor b0 BigN.add (umu Pn) ufa 0%bigN (unx (BigZ.to_N a) (BigZ.to_N b)) BigN.leb p outs N K X with
 | Some (V,w) => Some (map2 (fun v w => valb Sc 31 5 (rv bo v) w) V w) | None => None end.
Definition nb (i:nat) (l:list bo) := nth i l b0. Definition nz (i:nat) (l:list BigZ.t) := nth i l 0. Definition nl {A} (i:nat) (l:list (list A)) := nth i l [].
(* etat complet (11 nombres) a partir des 8 nombres position-vitesse *)
Definition complet (s:list bo) : option (list bo) := let x3 := nb 0 s in let y3 := nb 1 s in let x2 := nb 2 s in let y2 := nb 3 s in
 match invr x3 y3, invr x2 y2, invr (plus Sc x3 x2) (plus Sc y3 y2) with Some g3, Some g2, Some g1 => Some (s++[g3;g2;g1]) | _,_,_ => None end.
(* pente de 1/r : (1/r-1/r') = - K ((x+x')(x-x')+(y+y')(y-y')), K = g^2 g'^2/(g+g') *)
Definition pente (g x y:bo) : option (bo*bo) := let g2 := mul P Sc g g in match divb (mul P Sc g2 g2) (plus Sc g g) with Some k => Some (opp (mul P Sc k (plus Sc x x)),opp (mul P Sc k (plus Sc y y))) | None => None end.
Definition e8 (j:nat) : list bo := map (fun i => if Nat.eqb i j then uno else b0) (seq 0 8).
(* les huit vecteurs de base, avec leur action sur les trois 1/r *)
Definition bases (s:list bo) (g:list bo) : option (list bo) := let x3 := nb 0 s in let y3 := nb 1 s in let x2 := nb 2 s in let y2 := nb 3 s in
 match pente (nb 0 g) x3 y3, pente (nb 1 g) x2 y2, pente (nb 2 g) (plus Sc x3 x2) (plus Sc y3 y2) with Some (a3,b3), Some (a2,b2), Some (a1,b1) =>
  Some (e8 0++[a3;b0;a1]++e8 1++[b3;b0;b1]++e8 2++[b0;a2;a1]++e8 3++[b0;b2;b1]++flat_map (fun j => e8 j++[b0;b0;b0]) [4;5;6;7]%nat) | _,_,_ => None end.
(* matrices : listes de lignes *)
Definition tr {A} (d:A) (n:nat) (M:list (list A)) := map (fun j => map (fun l => nth j l d) M) (seq 0 n).
Definition mm (A Bt:list (list bo)) := map (fun l => map (dot P Sc l) Bt) A.
Definition exm (M:list (list BigZ.t)) := map (map ex) M.
Definition ma (x:bo) := BigZ.abs (bm x)+be x.
Definition nligne (l:list bo) := fold_left (fun s x => s+ma x) l 0.
Definition norme (M:list (list bo)) := fold_left (fun s l => BigZ.max s (nligne l)) M 0.
Definition moinsI (M:list (list bo)) := map2 (fun i l => map2 (fun j x => if Nat.eqb i j then moins Sc x uno else x) (seq 0 8) l) (seq 0 8) M.
(* inverse d'une matrice symplectique : M^-1 d' M etc., M = ((25,15),(15,23))/... , M^-1 = ((23,-15),(-15,25))/350 *)
Definition Mm (i j:nat) := match i,j with O,O => 25 | S O,S O => 23 | _,_ => 15 end. Definition Mi (i j:nat) := match i,j with O,O => 23 | S O,S O => 25 | _,_ => -15 end.
Definition invs (B:list (list BigZ.t)) : list (list BigZ.t) := let e i j := nz j (nl i B) in
 let bl (sg:BigZ.t) (oi oj:nat) (i j:nat) := (* bloc transpose de B commencant en (oi,oj) *) let a := (i mod 2)%nat in let b := (j mod 2)%nat in let i := (i/2)%nat in let j := (j/2)%nat in
   let f k l := Mi i k*Mm l j*e (oi+2*l+b)%nat (oj+2*k+a)%nat in sg*(f 0%nat 0%nat+f 0%nat 1%nat+f 1%nat 0%nat+f 1%nat 1%nat)/350 in
 map (fun i => map (fun j => if Nat.ltb i 4 then if Nat.ltb j 4 then bl 1 4%nat 4%nat i j else bl (-1) 0%nat 4%nat i (j-4)%nat else if Nat.ltb j 4 then bl (-1) 4%nat 0%nat (i-4)%nat j else bl 1 0%nat 0%nat (i-4)%nat (j-4)%nat) (seq 0 8)) (seq 0 8).
Definition mulu a b := BigZ.shiftr (a*b) P+1. (* produit de deux majorants *)
Record etat2 := Et { cc:list BigZ.t; cB:list (list BigZ.t); cC:list (list BigZ.t); ce:BigZ.t (* norme de I-BC *); cn:BigZ.t (* norme de B *); cX:BigZ.t (* ecart du depart central *); cY:BigZ.t (* demi-largeur de la boite *); cz:BigZ.t (* ecart de la matrice *) }.
(* une iteration de Newton pour l'inverse : C + C (I - B C) *)
Definition affine (B C:list (list BigZ.t)) := let Ec := map (map (fun x => BigZ.opp (bm x))) (moinsI (mm (exm B) (tr b0 8 (exm C)))) in map2 (map2 BigZ.add) C (map (map bm) (mm (exm C) (tr b0 8 (exm Ec)))).
Definition prepare (c:list BigZ.t) (B:list (list BigZ.t)) (X Y z:BigZ.t) := let C := affine B (affine B (invs B)) in let e := norme (moinsI (mm (exm B) (tr b0 8 (exm C)))) in Et c B C e (norme (exm B)) X Y z.
Definition rayons (s:etat2) := let r := 2*mulu (mulu (ce s) (cn s)) (cY s) in map (fun l => fold_left (fun a x => a+mulu (BigZ.abs x) (cY s)) l r) (cB s).
Definition colonnes (V:list bo) := map (fun i => map (fun j => nb (11+11*j+i)%nat V) (seq 0 8)) (seq 0 8).
(* ordres des series : assez pour que la troncature reste negligeable devant la boite, compte tenu de l'etirement *)
Definition ordres (s:etat2) := let w := BigZ.log2 (cn s)-200 in (BigZ.to_Z ((158+w)*100/232),BigZ.to_Z ((44+2*w)*100/232)).
Definition forme {A} (M:list (list A)) := Nat.eqb (length M) 8 && forallb (fun l => Nat.eqb (length l) 8) M.
Definition bonne (s:etat2) := Nat.eqb (length (cc s)) 8 && forme (cB s) && forme (cC s) && BigZ.leb (2*ce s) Un && BigZ.leb 0 (cX s) && BigZ.leb (cX s) (cY s) && BigZ.leb 0 (cz s).
Definition ecart (C':list (list bo)) (p:list bo) (c':list BigZ.t) := fold_left (fun m l => BigZ.max m (ma (dot P Sc l (map2 (fun x c => moins Sc x (ex c)) p c')))) C' 0.
(* fin d'un pas : V0 vient du point central, V1 de la boite *)
Definition finpas (s:etat2) (V0 V1:list bo) : etat2 :=
 let M := colonnes V1 in let Bt := tr b0 8 (exm (cB s)) in let B' := map (map bm) (mm M Bt) in let p := firstn 8 V0 in let c' := map bm p in
 let s' := prepare c' B' 0 0 0 in let C' := exm (cC s') in let CM := mm C' (tr b0 8 M) in let r := norme (moinsI (mm CM Bt)) in let k := mulu (norme CM) (ce s) in
 let g := ecart C' p c' in let av Y := Y+mulu r Y+mulu k (2*mulu (cn s) Y)+g in
  let th := 2*mulu (cn s) (Un+cz s) in let z' := cz s+mulu r (Un+cz s)+mulu k th in
 Et c' B' (cC s') (ce s') (cn s') (av (cX s)) (av (cY s)) z'.
Definition boite (s:etat2) := map2 (fun c r => mk Sc c r) (cc s) (rayons s).
Definition pas2 (K:nat) (s:etat2) (a:BigZ.t) : option etat2 := let N0 := Z.to_nat (fst (ordres s)) in let N1 := Z.to_nat (snd (ordres s)) in
 match complet (map ex (cc s)) with None => None | Some X0 => match runb p_base o_base N0 K a 48 X0 with None => None | Some V0 =>
 let bx := boite s in match complet bx with None => None | Some X1 => match bases bx (skipn 8 X1) with None => None | Some D => match runb p_plein o_plein N1 K a 48 (X1++D) with None => None | Some V1 =>
 let s' := finpas s V0 V1 in if BigZ.ltb 0 a && Nat.eqb (length X1) 11 && Nat.eqb (length D) 88 && bonne s' then Some s' else None end end end end end.
Fixpoint chaine (K:nat) (l:list BigZ.t) (s:etat2) : option etat2 := match l with [] => Some s | a::l => match pas2 K s a with Some s' => chaine K l s' | None => None end end.
(* comparaison de deux etats : memes centres, memes reperes, bornes plus petites *)
Fixpoint eql (l l':list BigZ.t) := match l,l' with x::l,y::l' => BigZ.eqb x y && eql l l' | [],[] => true | _,_ => false end.
Fixpoint eqm (l l':list (list BigZ.t)) := match l,l' with x::l,y::l' => eql x y && eqm l l' | [],[] => true | _,_ => false end.
Definition verif (K:nat) (l:list BigZ.t) (s t:etat2) := bonne s && bonne t && match chaine K l s with Some u => eql (cc u) (cc t) && eqm (cC u) (cC t) && BigZ.leb (cX u) (cX t) && BigZ.leb (cY u) (cY t) && BigZ.leb (cz u) (cz t) | None => false end.
Definition I8 : list (list BigZ.t) := map (fun i => map (fun j => if Nat.eqb i j then Un else 0) (seq 0 8)) (seq 0 8).
