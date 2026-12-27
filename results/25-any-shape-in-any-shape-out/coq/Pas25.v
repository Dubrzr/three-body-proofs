(* Un pas du calcul sur les modeles a trois parametres (a : place sur le chemin ; b : energie ; c : masse du troisieme corps), les etats de depart et la lecture de la fin. Code seul. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen3 Gen4 ProgD Pol3. Import ListNotations.
Open Scope bigZ_scope.
Definition P := 55. Definition Pn := 55%bigN. Definition U1 := BigZ.shiftl 1 P.
Section S.
Variable L:nat. (* degres gardes : L-1 au plus *)
Definition g3 (i:nat) (l:list m3) := nth i l z3.
Definition runm (N K:nat) (a:BigZ.t) (X:list m3) : option (list m3) :=
 match moteur m3 BigN.t ad3 su3 fa3 (tdot3 P L) (nx3 a 48) no3 z3 BigN.add (umu Pn) ufa 0%bigN (unx (BigZ.to_N a) 48%bigN) BigN.leb p_mas o_mas N K X with
 | Some (V,t) => Some (map2 (fun v t => val3 31 5 (rv m3 v) t) V t) | None => None end.
(* u et k sont recalcules a partir de r et z *)
Definition refait (X:list m3) : option (list m3) := let r := g3 0 X in let z := g3 2 X in let r2 := mul3 P L r r in
 match isq3 P L 6 r2, isq3 P L 6 (ad3 r2 (mul3 P L z z)) with Some u, Some k => Some [r;g3 1 X;z;g3 3 X;u;k;g3 6 X] | _,_ => None end.
Definition pas (N K:nat) (X:list m3) (h:BigZ.t) := if BigZ.ltb 0 h then match refait X with Some X => runm N K h X | None => None end else None.
Fixpoint chaine (N K:nat) (l:list BigZ.t) (X:list m3) := match l with [] => Some X | h::l => match pas N K X h with Some X => chaine N K l X | None => None end end.
(* modele lineaire x0 + xa a + xb b + xc c *)
Definition lin3 (x0 xa xb xc:BigZ.t) : m3 := mk3 [[[x0;xb];[xa]];[[xc]]] 0.
Definition un3 := cst3 U1.
Definition rac (x:m3) : option m3 := match isq3 P L 6 x with Some q => Some (mul3 P L x q) | None => None end.
Definition invp (x:m3) : option m3 := isq3 P L 6 (mul3 P L x x).
Definition pour {A} (o:option m3) (f:m3->option A) : option A := match o with Some x => f x | None => None end.
Section D.
Variables ep ma : m3. (* energie reduite, masse *)
Definition d2 := ad3 (fa3 2 un3) ma.
(* 1/r = 1+v, ou v^2 = 1-p^2+m g *)
Definition vit (p g:m3) (f:m3->option (list m3)) : option (list m3) := pour (rac (ad3 (su3 un3 (mul3 P L p p)) (mul3 P L ma g))) (fun v => f (ad3 un3 v)).
(* hauteur du troisieme corps, donnee par l'energie *)
Definition haut (g w u:m3) (f:m3->m3->option (list m3)) : option (list m3) := pour (invp d2) (fun im => pour (invp (ad3 (su3 g (fa3 2 ep)) (mul3 P L (mul3 P L w w) im))) (fun q => pour (invp u) (fun r =>
 let ro := fa3 8 q in pour (rac (su3 (mul3 P L ro ro) (mul3 P L r r))) (fun z => f r z)))).
(* premiere partie du chemin : p, g, w donnes *)
Definition depZ (p g w:m3) : option (list m3) := vit p g (fun u => haut g w u (fun r z => pour (isq3 P L 6 (ad3 (mul3 P L r r) (mul3 P L z z))) (fun k => Some [r;p;z;w;u;k;ma]))).
(* deuxieme partie : p, g donnes, hauteur t fois celle du point N = (pn, gn, wn) *)
Definition depW (pn gn wn t p g:m3) : option (list m3) := vit pn gn (fun un => haut gn wn un (fun _ zn => vit p g (fun u => pour (invp u) (fun r => let z := mul3 P L zn t in
 pour (isq3 P L 6 (ad3 (mul3 P L r r) (mul3 P L z z))) (fun k => pour (rac (mul3 P L d2 (su3 (ad3 (fa3 8 k) (fa3 2 ep)) g))) (fun w => Some [r;p;z;fa3 (-1) w;u;k;ma])))))).
(* la fin : le troisieme corps est au-dessous, il descend, et -w^2 z - 8(2+m) + 2(2+m) eps z > 0 *)
Definition negatif (x:m3) := BigZ.ltb (2*c0_ x+tot (n3 x)+e3 x) 0.
Definition fini (X:list m3) := let z := g3 2 X in let w := g3 3 X in negatif z && negatif w && negatif (su3 (ad3 (mul3 P L (mul3 P L w w) z) (fa3 8 d2)) (fa3 2 (mul3 P L d2 (mul3 P L ep z)))).
End D.
(* le chemin depend de la masse ; ses coefficients sont en 2^-10 *)
Definition d45 (x:BigZ.t) := cst3 (BigZ.shiftl x 45).
Definition ch_B := (2994,1185,1047). Definition ch_p := (731,341). Definition ch_g := (80,191). Definition ch_w := (3994,1521). Definition ch_P := (-922).
Definition aff (q:BigZ.t*BigZ.t) (x:m3) := ad3 (d45 (fst q)) (mul3 P L (d45 (snd q)) x).
(* une cellule : place sur le chemin entre a et b, masse entre c et d, en 2^-20 ; l'energie reduite va de 0 a 1/256 *)
Definition milieu (a b:BigZ.t) := BigZ.shiftl (a+b) 34. Definition demi (a b:BigZ.t) := BigZ.shiftl (b-a) 34.
Section M.
Variables (a b c d:BigZ.t).
Definition mep := lin3 (BigZ.shiftl 1 46) 0 (BigZ.shiftl 1 46) 0. Definition mma := lin3 (milieu c d) 0 0 (demi c d). Definition mpl := lin3 (milieu a b) (demi a b) 0 0.
Definition mB := ad3 (d45 (fst (fst ch_B))) (ad3 (mul3 P L (d45 (snd (fst ch_B))) mma) (mul3 P L (d45 (snd ch_B)) (mul3 P L mma mma))).
Definition m_p := aff ch_p mma. Definition m_g := aff ch_g mma. Definition m_w := aff ch_w mma. Definition m_P := d45 ch_P.
Definition depart (pr:bool) : option (list m3) := let p := mul3 P L m_p mpl in if pr then depZ mep mma p (ad3 mB (mul3 P L (su3 m_g mB) mpl)) (fa3 (-1) (mul3 P L m_w mpl))
 else depW mep mma m_p m_g (fa3 (-1) m_w) mpl p (ad3 m_P (mul3 P L (su3 m_g m_P) mpl)).
Definition controle (N K:nat) (pr:bool) (l:list BigZ.t) := match depart pr with Some X => match chaine N K l X with Some Y => fini mep mma Y | None => false end | None => false end.
End M.
(* un rectangle (place, masse), coupe et recoupe jusqu'a ce que chaque cellule passe *)
Inductive arbre := Fe (l:list BigZ.t) | Cs (x:BigZ.t) (g e:arbre) | Cm (x:BigZ.t) (g e:arbre).
Fixpoint verif (N K:nat) (pr:bool) (a b c d:BigZ.t) (t:arbre) : bool := match t with
 | Fe l => controle a b c d N K pr l
 | Cs x g e => if verif N K pr a x c d g then verif N K pr x b c d e else false
 | Cm x g e => if verif N K pr a b c x g then verif N K pr a b x d e else false end.
End S.
