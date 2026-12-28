(* Pres du triangle equilateral : coordonnees locales, et calcul de l'etat a partir d'elles. Aucune preuve ici. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen2 Gen3 Gen4 Prog Champ Poly Poly2 Pas. Import ListNotations. Open Scope bigZ_scope.
(* constantes (numerateur, denominateur) *)
Definition qOp := ((-80510)%Z,100000%Z). Definition qOm := ((-496842)%Z,100000%Z). Definition qK := (100000%Z,416332%Z). Definition qBe := ((-230940)%Z,100000%Z).
Definition qNA := (64%Z,1000%Z). Definition qNB := ((-975)%Z,1000%Z). Definition qNC := (2013%Z,1000%Z). Definition qND := ((-145)%Z,1000%Z). Definition qLa := (361%Z,10%Z).
(* bloc : unite 1/65536 *)
Definition nRho := 13107%Z. Definition nZs := 3277%Z. Definition nZd := 459%Z. Definition nE1 := 328%Z. Definition nZm := 4063%Z.
Definition u16 (z:Z) := BigZ.shiftl (BigZ.of_Z z) (P-16).
Section Nv. Context {n:nat}.
Definition crat (q:Z*Z) : tm n := elar (cst (BigZ.shiftl (BigZ.of_Z (fst q)) P/BigZ.of_Z (snd q))) 1.
Definition un := @cst n Un.
Section Dg. Variable D:nat.
Definition mu (a b:tm n) := tdot D [a] [b].
Definition cm (q:Z*Z) (a:tm n) := tdot D [a] [crat q].
Fixpoint newtD (k:nat) (x y:tm n) : tm n := match k with O => y | S k => newtD k x (fin (co (tdot D [y] [tsu (cst (2*Un)) (tdot D [x] [y])])) 0) end.
Definition invD (x:tm n) : option (tm n) := let y := newtD 3 x (cst (BigZ.shiftl Un P/c0 x)) in let r := ma (tsu (cst Un) (tdot D [x] [y])) in if BigZ.leb (2*r) Un then Some (elar y (2*mulu (ma y) r+1)) else None.
(* triplets *)
Definition t3 := (tm n*tm n*tm n)%type.
Definition m3 (f:tm n->tm n) (a:t3) : t3 := let '(a1,a2,a3) := a in (f a1,f a2,f a3).
Definition z3w (f:tm n->tm n->tm n) (a b:t3) : t3 := let '(a1,a2,a3) := a in let '(b1,b2,b3) := b in (f a1 b1,f a2 b2,f a3 b3).
Definition so (a:t3) := let '(a1,a2,a3) := a in tad (tad a1 a2) a3.
Definition moy (a:t3) := cm (1%Z,3%Z) (so a).
(* energie K et sa pente quand les trois b montent ensemble *)
Definition rrr (a:t3) : t3*tm n := let '(a1,a2,a3) := a in let q1 := mu a1 a1 in let q2 := mu a2 a2 in let q3 := mu a3 a3 in ((tad q2 q3,tad q1 q3,tad q1 q2),tad (tad q1 q2) q3).
Definition mmm (a b:t3) : t3 := let '(a1,a2,a3) := a in let '(b1,b2,b3) := b in (tdot D [a3;tsc (-1) a2] [b2;b3],tdot D [a1;tsc (-1) a3] [b3;b1],tdot D [a2;tsc (-1) a1] [b1;b2]).
Definition Kt (r:t3) (s:tm n) (m b:t3) (e:tm n) : tm n := let '(r1,r2,r3) := r in let '(m1,m2,m3) := m in let '(b1,b2,b3) := b in
 let f mi bi := tdot D [mu s bi;mi] [bi;mi] in let r12 := mu r1 r2 in
 tad (tdot D [r1;r2;r3] [f m1 b1;f m2 b2;f m3 b3]) (tad (tsc (-8) (tad r12 (mu r3 (tad r1 r2)))) (tsc 8 (mu e (mu r12 r3)))).
Definition ajb (bm:tm n) (o:t3) : t3 := m3 (tad bm) o.
Definition t_e0 (x:tm n) := Tm (co x) (no x) (tn x) 0.
Fixpoint itb (k:nat) (a:t3) (r:t3) (s:tm n) (o:t3) (e bm:tm n) : tm n := match k with O => bm | S k => let b := ajb bm o in itb k a r s o e (t_e0 (tad bm (cm (1%Z,83%Z) (Kt r s (mmm a b) b e)))) end.
(* haut d'un polynome : valeur maximale *)
Definition sup (x:tm n) := let c := c0 x in c+(tn x-BigZ.abs c)+er x.
(* b moyen (centre, rayon) : solution de K = 0 *)
Definition bmoy (kb:nat) (a:t3) (o:t3) (e:tm n) : option (tm n*BigZ.t) := let (r,s) := rrr a in
 let bm := itb kb (m3 t_e0 a) (m3 t_e0 r) (t_e0 s) (m3 t_e0 o) (t_e0 e) (t_e0 (crat qBe)) in
 let b := ajb bm o in let m := mmm a b in let res := ma (Kt r s m b e) in
 let '(a1,a2,a3) := a in let '(r1,r2,r3) := r in let '(m1,m2,m3') := m in let '(b1,b2,b3) := b in
 let n1 := tsu a3 a2 in let n2 := tsu a1 a3 in let n3 := tsu a2 a1 in
 let L := tsc 2 (tdot D [r1;r2;r3] [tdot D [s;m1] [b1;n1];tdot D [s;m2] [b2;n2];tdot D [s;m3'] [b3;n3]]) in
 let C2 := tdot D [r1;r2;r3] [tad s (mu n1 n1);tad s (mu n2 n2);tad s (mu n3 n3)] in
 let pe := -sup L-(BigZ.shiftr (ma C2) 2+1) in
 let db := ma (tsu bm (crat qBe)) in
 if BigZ.ltb 0 pe && BigZ.ltb (8*db) Un then Some (bm,BigZ.shiftl res P/pe+1) else None.
(* des coordonnees locales y1 y2 y3, z3, zd redresse, e, aux a_k, au centre de b_k, au rayon commun *)
Definition loc (kb:nat) (y:t3) (z3 zt e:tm n) : option (t3*t3*t3*tm n*BigZ.t) := let '(y1,y2,y3) := y in
 let dy := tsu y1 y2 in let h := @cst n (BigZ.shiftr Un 1) in
 match invD (tad un (tdot D [y3;z3] [cm (1%Z,2%Z) (crat qNB);crat qNC])) with None => None | Some id =>
 let num := tad zt (tdot D [cm qNA dy;cm qNB dy;cm qND e] [tsc (-1) y3;cm ((-1)%Z,2%Z) z3;dy]) in
 let zd := mu num id in let z1 := mu h (tsu zd z3) in let z2 := mu h (tsc (-1) (tad zd z3)) in let z := (z1,z2,z3) in
 let a := z3w (fun y z => tad un (tad y z)) y z in let o := z3w (fun y z => tdot D [y;z] [crat qOp;crat qOm]) y z in
 match bmoy kb a o e with None => None | Some (bm,del) => Some (z,a,ajb bm o,bm,del) end end.
(* champ *)
Definition opT (o:op) (E:list (tm n)) := match o with Ad i j => tad (nth i E t0) (nth j E t0) | Su i j => tsu (nth i E t0) (nth j E t0) | Mu i j|Mx i j|My i j => tdot D [nth i E t0] [nth j E t0] | Fa c i => tfa c (nth i E t0) end.
Fixpoint evT (p:list op) (E:list (tm n)) := match p with [] => E | o::p => evT p (opT o E::E) end.
Definition champT (X:list (tm n)) := let E := evT p_base X in map (fun o => nth o E t0) o_base.
(* produit composante par composante, moins la moyenne *)
Definition prm (p q:t3) : tm n := let '(p1,p2,p3) := p in let '(q1,q2,q3) := q in cm (1%Z,3%Z) (tdot D [p1;p2;p3] [q1;q2;q3]).
Definition pr3 (p q:t3) : tm n := let '(p1,p2,p3) := p in let '(q1,q2,q3) := q in tsu (mu p3 q3) (prm p q).
Definition prd (p q:t3) : tm n := let '(p1,p2,p3) := p in let '(q1,q2,q3) := q in tdot D [p1;tsc (-1) p2] [q1;q2].
Definition c3 (a:t3) := let '(_,_,a3) := a in a3. Definition cd (a:t3) := let '(a1,a2,_) := a in tsu a1 a2.
Definition red (pr:t3->t3->tm n) (c:t3->tm n) (y z:t3) (e:tm n) := tsu (tsu (tsu (tsu (c z) (cm qNA (pr y y))) (cm qNB (pr y z))) (cm qNC (pr z z))) (cm qND (mu e (c y))).
Definition dred (pr:t3->t3->tm n) (c:t3->tm n) (y z dy dz:t3) (e mA:tm n) := tsu (tsu (tsu (tsu (c dz) (cm qNA (tsc 2 (pr y dy)))) (cm qNB (tad (pr dy z) (pr y dz)))) (cm qNC (tsc 2 (pr z dz)))) (cm qND (mu e (tad (c dy) (tsc 2 (mu mA (c y)))))).
Definition la (x:BigZ.t) := x*BigZ.of_Z (fst qLa)/BigZ.of_Z (snd qLa).
Definition face1 (kb:nat) (y:t3) (z3 zt e:tm n) : bool := match loc kb y z3 zt e with None => false | Some (z,a,b,bm,del) =>
 let b := m3 (fun x => elar x del) b in let '(a1,a2,a3) := a in let '(b1,b2,b3) := b in
 match champT [a1;b1;a2;b2;a3;b3;un;un;e] with f0::f1::f2::f3::f4::f5::_ =>
 let mA := moy (f0,f2,f4) in let mB := moy (f1,f3,f5) in
 let du := z3w (fun f a => tsu f (mu a mA)) (f0,f2,f4) a in let do_ := m3 (fun f => tsu f mB) (f1,f3,f5) in
 let dy := z3w (fun o u => cm qK (tsu o (cm qOm u))) do_ du in let dz := z3w (fun o u => cm qK (tsu (cm qOp u) o)) do_ du in
 let T3 := tad (dred pr3 c3 y z dy dz e mA) (cm qLa (red pr3 c3 y z e)) in let Td := tad (dred prd cd y z dy dz e mA) (cm qLa (red prd cd y z e)) in
 BigZ.ltb (ma T3) (la (u16 nZs)) && BigZ.ltb (ma Td) (la (u16 nZd)) && BigZ.ltb (sup mA) 0 && BigZ.ltb (10*(ma (tsu bm (crat qBe))+del)) Un
 | _ => false end end.
Definition face2 (kb:nat) (y:t3) (z3 zt e:tm n) (s:bool) : bool := match loc kb y z3 zt e with None => false | Some (z,a,b,bm,del) => let r := red pr3 c3 y z e in if s then BigZ.ltb (sup (tsu (cst (u16 nZs)) r)) 0 else BigZ.ltb (sup (tad (cst (u16 nZs)) r)) 0 end.
End Dg.
End Nv.
(* cases : losange los, alpha beta z3 dans des intervalles (unite 1/65536), 5 variables *)
Definition ivl (n i:nat) (a b:Z) : tm n := ll i (BigZ.shiftr (u16 (a+b)) 1) (BigZ.shiftr (u16 (b-a)) 1).
Definition yl (los:nat) (al be:tm 5) : t3 := match los with O => (al,tsu be al,tsc (-1) be) | S O => (tsc (-1) be,al,tsu be al) | _ => (tsu be al,tsc (-1) be,al) end.
Record cf := Cf { los:nat; a0:Z; a1:Z; e0:Z; e1:Z; g0:Z; g1:Z }.
Definition essf1 D kb (c:cf) := face1 D kb (yl (los c) (ivl 5 0 (a0 c) (a1 c)) (ivl 5 1 (e0 c) (e1 c))) (ivl 5 2 (g0 c) (g1 c)) (ivl 5 3 (-nZd) nZd) (ivl 5 4 0 nE1).
Definition essf2 D kb (c:cf) s := face2 D kb (yl (los c) (ivl 5 0 (a0 c) (a1 c)) (ivl 5 1 (e0 c) (e1 c))) (cst (u16 (if s:bool then nZm else (-nZm)%Z))) (ivl 5 3 (-nZd) nZd) (ivl 5 4 0 nE1) s.
