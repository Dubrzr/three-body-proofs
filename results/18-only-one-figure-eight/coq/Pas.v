(* Le calcul : un pas pour toute une case, les coupes, l'arbre. Entiers exacts, arrondis explicites (unite 2^-56). *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen2 Gen3 Gen4 Prog Champ Poly Poly2. Import ListNotations.
Open Scope bigZ_scope.
Definition Sc := 32%bigZ. Definition Un := BigZ.shiftl 1 P.
Definition nz (i:nat) (l:zr) := nth i l 0. Definition nl {A} (i:nat) (l:list (list A)) := nth i l [].
Definition mulu a b := BigZ.shiftr (a*b) P+1.
Definition mb (x:bo) := BigZ.abs (bm x)+be x.
Fixpoint sabs (l r:zr) := match l,r with a::l,b::r => BigZ.abs a*b+sabs l r | _,_ => 0 end.
Definition ray (B:list zr) (r:zr) := map (fun l => BigZ.shiftr (sabs l r) P+1) B.
Definition deriv (l:list bo) := map2 (fun n c => mk Sc (n*bm c) (n*be c)) (map (fun n => BigZ.of_Z (Z.of_nat n)) (seq 1 (length l))) l.
Definition bint (a b:BigZ.t) := mk Sc (BigZ.shiftr (a+b) 1) (BigZ.shiftr (b-a) 1+2).
Definition horz (l:list bo) (s:bo) := horn P Sc (rev l) s b0.
Definition signe (b:bo) : option bool := if BigZ.ltb (be b) (bm b) then Some true else if BigZ.ltb (bm b) (-be b) then Some false else None.
Definition avc (x:nat*bool) (f d:bo) : option (nat*bool) := let (n,s) := x in match signe f with Some t => Some (if Bool.eqb s t then (n,s) else (S n,t)) | None => match signe d with Some t => if Bool.eqb s t then None else Some (n,s) | None => None end end.
(* les valeurs prises pendant le pas restent plus petites que 64 *)
Definition BMX := BigZ.shiftl 64 P.
Definition un_int (l l':list bo) (w:BigZ.t) (a b:BigZ.t) (x:nat*bool) : option (nat*bool) := if negb (BigZ.leb 0 a && BigZ.leb a b && BigZ.ltb b Un) then None else let s := bint a b in let f := horz l s in let f := mk Sc (bm f) (be f+w) in if BigZ.leb (BigZ.abs (bm f)+be f) BMX then let d := horz l' s in avc x f (mk Sc (bm d) (be d+(BigZ.shiftl w P/(Un-b)+1))) else None.
Fixpoint ints (l l':list bo) (w a0 pas:BigZ.t) (j:nat) (slo shi:BigZ.t) (x:nat*bool) : option (nat*bool) := match j with O => un_int l l' w a0 shi x | S j => let b := match j with O => slo | _ => a0+pas end in match un_int l l' w a0 b x with Some y => ints l l' w b pas j slo shi y | None => None end end.
Definition MS := 8%nat.
Definition nu (i:nat) (l:list BigN.t) := nth i l 0%bigN.
Definition forme {A} (M:list (list A)) := Nat.eqb (length M) 6 && forallb (fun l => Nat.eqb (length l) 6) M.
Definition max6 (l:zr) := fold_right BigZ.max 0 l. Definition nr (l:zr) := fold_right (fun a s => BigZ.abs a+s) 0 l.
(* I - Q Qt *)
Definition restQ (Q:list zr) := map2 (fun i l => map2 (fun j l' => BigZ.abs ((if Nat.eqb i j then Un*Un else 0)-somz (map2 BigZ.mul l l'))) (seq 0 6) Q) (seq 0 6) Q.
Definition trz (M:list zr) := map (fun j => map (nz j) M) (seq 0 6).
(* repere : orthogonalisation approchee des colonnes, de la plus importante a la moins importante (simple suggestion : le resultat est controle) *)
Definition ps (x y:zr) := BigZ.shiftr (somz (map2 BigZ.mul x y)) P.
Definition enleve (v q:zr) := let c := ps v q in map2 (fun a b => a-BigZ.shiftr (c*b) P) v q.
Definition unit1 (v:zr) := let n := BigZ.sqrt (somz (map2 BigZ.mul v v)) in map (fun a => BigZ.shiftl a P/n) v.
Fixpoint inser (x:BigZ.t*zr) (l:list (BigZ.t*zr)) := match l with [] => [x] | y::l' => if BigZ.ltb (fst y) (fst x) then x::l else y::inser x l' end.
Definition ortho (M:list zr) (r:zr) : list zr := let l := fold_left (fun a x => inser x a) (map2 (fun c r => (r*r*somz (map2 BigZ.mul c c),c)) M r) [] in
 rev (fold_left (fun qs x => let v := fold_right (fun q v => enleve v q) (snd x) qs in let v := fold_right (fun q v => enleve v q) v qs in unit1 v::qs) l []).
Section Nv. Context {n:nat}.
Definition nt (i:nat) (l:list (tm n)) := nth i l t0.
(* etat : six polynomes exacts (centre), parametres E w Pi, v et t, repere, demi-largeurs, comptes de zeros (nombre, signe) *)
Record etat := Et { cP:list (tm n); pa:list (tm n); vt:list (tm n); cB:list zr; rh:zr; ns:list (nat*bool) }.
(* un pas : h = ha/2^hb, degres par ordre (centre, colonnes), degres, puissance de 2, horloge *)
Record cert := Ce { ha:BigZ.t; hb:BigZ.t; dsb:list nat; dsp:list nat; cD:nat; cL:nat; cE:nat; ck:nat; cs:pt n }.
Definition cN c := pred (length (dsb c)). Definition cM c := pred (length (dsp c)).
Definition ma (x:tm n) := tn x+er x.
Definition boite (D:nat) (s:etat) := map2 (fun p r => elar (tro D p) r) (cP s) (ray (cB s) (rh s)).
Definition colo (B:list zr) : list (tm n) := flat_map (fun j => map (fun l => cst (nz j l)) B) (seq 0 6).
Fixpoint horp (D:nat) (S:tm n) (l:list (tm n)) (acc:tm n) : tm n := match l with [] => acc | c::l => horp D S l (tad (tdot D [acc] [S]) c) end.
Definition valp (D:nat) (S:tm n) (l:list (tm n)) (w:BigN.t) := elar (horp D S l t0) (BigZ.Pos w).
Definition bol (x:tm n) : bo := let c := c0 x in mk Sc c (tn x-BigZ.abs c+er x).
Definition compte1 (V:list (nd (tm n))) (w:list BigN.t) (slo shi:BigZ.t) (q:nat) (x:nat*bool) := let l := map bol (fw (tm n) (nth (2*q) V (n0 (tm n)))) in ints l (deriv (List.tl l)) (BigZ.Pos (nth (2*q) w 0%bigN)) 0 (slo/8) MS slo shi x.
Definition compter V w slo shi (l:list (nat*bool)) : option (list (nat*bool)) := match l with [a;b;c] => match compte1 V w slo shi 0 a, compte1 V w slo shi 1 b, compte1 V w slo shi 2 c with Some a, Some b, Some c => Some [a;b;c] | _,_,_ => None end | _ => None end.
Definition ech (k:nat) (i:nat) (x:tm n) := if Nat.even i then tsc (BigZ.shiftl 1 (BigZ.of_Z (Z.of_nat k))) x else x.
Definition evA (D cE:nat) (S0:tm n) V0 w0 := map (fun i => tro cE (valp D S0 (rv (tm n) (nth i V0 (n0 (tm n)))) (nu i w0))) (seq 0 6).
Definition evM (L:nat) (S1:tm n) V1 w1 := map (fun j => map (fun i => valp L S1 (rv (tm n) (nth (9+6*j+i) V1 (n0 (tm n)))) (nu (9+6*j+i) w1)) (seq 0 6)) (seq 0 6). (* colonnes *)
Definition poids (f:list (tm n)->tm n) (M:list (list (tm n))) (r:zr) := somz (map2 (fun col r => ma (f col)*r) M r).
Definition gg (L:nat) (Qt:list zr) M r e := map (fun q => let qc := map cst q in BigZ.shiftr (poids (tdot L qc) M r+sabs q e) P+1) Qt.
Definition dmx M r e := max6 (map (fun i => BigZ.shiftr (poids (nt i) M r) P+1+nz i e) (seq 0 6)).
Definition sortie (s:etat) (k:nat) (A:list (tm n)) (Qt:list zr) (g:zr) (sup:BigZ.t) n' := let kz := BigZ.of_Z (Z.of_nat k) in
 Et (map2 (fun i a => ech k i (fin (co a) 0)) (seq 0 6) A) (match pa s with [E;w;Pi] => [E;w;tdv (2*kz) Pi] | l => l end) (vt s)
  (map2 (fun i l => if Nat.even i then map (fun x => BigZ.shiftl x kz) l else l) (seq 0 6) (trz Qt)) (map (fun x => x+sup) g) n'.
Definition repr (s:etat) (k L:nat) (A:list (tm n)) (M:list (list (tm n))) n' : option etat :=
 let e := map er A in let Qt := ortho (map (map c0) M) (rh s) in
 let r := BigZ.shiftr (max6 (map somz (restQ (trz Qt)))) P+1 in
 if negb (BigZ.leb (2*r) Un && forme Qt) then None else
 Some (sortie s k A Qt (gg L Qt M (rh s) e) (mulu (mulu (2*max6 (map nr Qt)) r) (dmx M (rh s) e)) n').
Definition sh32 (x:BigZ.t) : BigZ.t := BigZ.shiftl x 32.
Definition horl (c:cert) := pmap n sh32 (cs c).
Definition pas (s:etat) (c:cert) : option etat :=
 if negb (BigZ.ltb 0 (ha c) && BigZ.leb 0 (hb c)) then None else
 match runp (dsb c) p_base o_base (cN c) 8 (ha c) (hb c) (cP s++map (tro (cD c)) (pa s)) with None => None | Some (V0,w0) =>
 match runp (dsp c) p_plein o_plein (cM c) 8 (ha c) (hb c) (boite (cL c) s++map (tro (cL c)) (pa s)++colo (cB s)) with None => None | Some (V1,w1) =>
 let S0 := fin (horl c) 0 in let c0 := pc0 n (horl c) in let va := tn S0-BigZ.abs c0 in
 match compter V1 w1 (c0-va) (c0+va) (ns s) with None => None | Some n' =>
 repr s (ck c) (cL c) (evA (cD c) (cE c) S0 V0 w0) (evM (cL c) (tro (cL c) S0) V1 w1) n' end end end.
(* fin : les signes sont certains, et les nombres de zeros suffisent *)
Definition regle1 (s:etat) (q:nat) : option nat := let i := (2*q)%nat in let x := nt i (boite 20 s) in let (n0,sg) := nth q (ns s) (0%nat,true) in match signe (bol x) with Some t => Some (if Bool.eqb t sg then n0 else S n0) | None => None end.
Definition acquis (dec:nat->nat->nat->bool) (s:etat) := match regle1 s 0, regle1 s 1, regle1 s 2 with Some a, Some b, Some c => dec a b c | _,_,_ => false end.
End Nv.
Global Arguments etat : clear implicits. Global Arguments cert : clear implicits.
Definition Ce2 := @Ce 2. Definition Ce4 := @Ce 4.
Definition decide3 (a b c:nat) := let ok p q r := (Nat.eqb p 1 && Nat.eqb q 1 && Nat.leb r 3) || (Nat.eqb p 0 && Nat.eqb q 0 && Nat.leb 3 r) in ok a b c || ok b c a || ok c a b.
Definition decide1 (a b c:nat) := Nat.eqb a 1 && Nat.eqb b 1 && Nat.eqb c 1.
(* coupe : la variable i devient (X i + s)/2, s = 1 ou -1 ; q : polynome obtenu, e : marge *)
Definition half (x:BigZ.t) : BigZ.t := BigZ.shiftr x 1.
Fixpoint hs {n:nat} (s:bool) (l:pt (S n)) : pt (S n)*BigZ.t := match l with [] => ([],0) | p::l => let (r,e) := hs s l in let t := pmap (S n) half (padd (S n) (z_ n::r) (if s then r else pmap (S n) BigZ.opp r)) in (padd (S n) [p] t,e+nbr (S n) t) end.
Fixpoint psb (n i:nat) (s:bool) : pt n -> pt n*BigZ.t := match n with O => fun p => (p,0) | S n => fun l => if Nat.eqb i n then hs s l else (map (fun p => fst (psb n i s p)) l,somz (map (fun p => snd (psb n i s p)) l)) end.
Definition subs {n} (i:nat) (s:bool) (x:tm n) : tm n := let (q,e) := psb n i s (co x) in fin q (er x+e).
Definition coupe {n} (i:nat) (b:bool) (s:etat n) : etat n := Et (map (subs i b) (cP s)) (map (subs i b) (pa s)) (map (subs i b) (vt s)) (cB s) (rh s) (ns s).
Inductive arbre (n:nat) := Pa (c:cert n) (a:arbre n) | Co (i:nat) (g d:arbre n) | Fi | Bl.
Global Arguments Pa {n}. Global Arguments Co {n}. Global Arguments Fi {n}. Global Arguments Bl {n}.
Fixpoint verif {n:nat} (fi bl:etat n->bool) (a:arbre n) (s:etat n) : bool := match a with
 | Pa c a => match pas s c with Some s => verif fi bl a s | None => false end
 | Co i g h => verif fi bl g (coupe i false s) && verif fi bl h (coupe i true s)
 | Fi => fi s | Bl => bl s end.
(* polynome du premier degre c + a X i *)
Definition ll {n} (i:nat) (c a:BigZ.t) : tm n := fin (padd n (pcst n c) (pvar n i a)) 0.
(* inverse d'un polynome *)
Fixpoint newt {n} (k:nat) (x y:tm n) : tm n := match k with O => y | S k => newt k x (fin (co (tdot 10 [y] [tsu (cst (2*Un)) (tdot 10 [x] [y])])) 0) end.
Definition invt {n} (x:tm n) : option (tm n) := let y := newt 4 x (cst (BigZ.shiftl Un P/c0 x)) in let r := ma (tsu (cst Un) (tdot 10 [x] [y])) in if BigZ.leb (2*r) Un then Some (elar y (2*mulu (ma y) r+1)) else None.
Definition idm := map (fun i => map (fun j => if Nat.eqb i j then Un else 0) (seq 0 6)) (seq 0 6).
Definition ns0 := [(0%nat,true);(0%nat,true);(0%nat,true)].
(* depart : v = v0+a X0, t = w0+b X1 *)
Definition depart (v0 a w0 b:BigZ.t) : option (etat 2) := let V := ll 0 v0 a in let T := ll 1 w0 b in let un := cst Un in let E := tdot 10 [V] [V] in let w := tdot 10 [T] [T] in
 match invt (tad un w), invt (tad un (tdot 10 [E] [w])), invt (tad un E) with Some i1, Some i2, Some i3 =>
  Some (Et [un;cst 0;un;cst 0;un;cst 0] [E;w;tad i1 (tdot 10 [E;E] [i2;i3])] [V;T] idm [0;0;0;0;0;0] ns0) | _,_,_ => None end.
