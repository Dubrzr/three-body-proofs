(* Un lien : depart d'un repere, passage par la suite de pas, bilan de contraction dans le repere d'arrivee. Calculs seulement. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Num Prog Calc Cartes Etape.
Import ListNotations. Local Open Scope bigZ_scope.
Definition P := 84. Definition Sc := 60. Definition UN := BigZ.shiftl 1 P.
Definition ex m := mk Sc m 0.
Record repere := Rep { rc:list BigZ.t; rB:list (list BigZ.t) }.   (* centre ; colonnes *)
Definition e0 W := (UN*(UN*UN))/(UN*UN+W*W).
Definition eb W := mk Sc (e0 W) 1.
Definition ab (I:bool) W := if I then eb W else mk Sc (UN-e0 W) 1.
(* boule contenant 1/racine(X^2+Y^2) *)
Definition gbh (X Y:bo) := let hi := (absb X)*(absb X)+(absb Y)*(absb Y) in let lx := BigZ.max 0 (BigZ.abs (bm X)-be X) in let ly := BigZ.max 0 (BigZ.abs (bm Y)-be Y) in let lo := lx*lx+ly*ly in
 (UN*UN/(BigZ.sqrt hi+1),UN*UN/BigZ.sqrt lo+1,BigZ.ltb 0 (BigZ.sqrt lo)).
Definition milieu (l h:BigZ.t) := mk Sc ((l+h)/2) ((h-l)/2+1).
Definition gb X Y := let '(l,h,o) := gbh X Y in milieu l h.
Definition qb X Y := let '(l,h,o) := gbh X Y in milieu (l*l*l*l/(UN*UN*(2*h))) (h*h*h*h/(UN*UN*(2*l))+1).
Definition okg X Y := let '(l,h,o) := gbh X Y in o && BigZ.ltb 0 l.
Definition lig (F:repere) i := map (fun c => nth i c 0) (rB F).
Definition gr (kb:BigZ.t) (F:repere) i := mk Sc (nth i (rc F) 0) (BigZ.succ (BigZ.shiftr (fold_right (fun b s => BigZ.abs b+s) 0 (lig F i)) kb)).
Definition depart (kb:BigZ.t) (I:bool) (W:BigZ.t) (F:repere) : bool*etat_t :=
 let a := ab I W in let X := gr kb F 0 in let Y := gr kb F 1 in let x := ex (nth 0%nat (rc F) 0) in let y := ex (nth 1%nat (rc F) 0) in
 let X1 := plus Sc X (opp a) in let X2 := plus Sc X a in let q1 := qb X1 Y in let q2 := qb X2 Y in
 let col := fun c => let bx := ex (nth 0%nat c 0) in let by_ := ex (nth 1%nat c 0) in let l := fun Xi => plus Sc (mul P Sc (plus Sc Xi Xi) bx) (mul P Sc (plus Sc Y Y) by_) in
  [z0; z0; z0; bx; by_; ex (nth 2%nat c 0); ex (nth 3%nat c 0); opp (mul P Sc q1 (l X1)); opp (mul P Sc q2 (l X2))] in
 (okg X1 Y && okg X2 Y && okg (plus Sc x (opp a)) y && okg (plus Sc x a) y,
  Et [ex W; eb W; a; x; y; ex (nth 2%nat (rc F) 0); ex (nth 3%nat (rc F) 0); gb (plus Sc x (opp a)) y; gb (plus Sc x a) y] (map col (rB F))).
(* bilan ; G : lignes entieres a l'echelle 2^-20 *)
Definition UG := BigZ.shiftl 1 (P+20).
Fixpoint ps_ (g:list BigZ.t) (v:list bo) (M E:BigZ.t) := match g,v with g::gs,b::v => ps_ gs v (M+g*bm b) (E+BigZ.abs g*be b) | _,_ => (M,E) end.
Definition comp4 (l:list bo) := firstn 4 (skipn 3 l).
Definition ligne (kb:BigZ.t) (C:list bo) (SS:list (list bo)) (F':repere) (i:nat) (g:list BigZ.t) : bool :=
 let d := ps_ g (map (fun p => plus Sc (fst p) (ex (-snd p))) (combine (comp4 C) (rc F'))) 0 0 in
 let sr := fun k => ps_ g (comp4 (nth k SS [])) 0 0 in let tg := fun k => ps_ g (map (fun m => ex (-m)) (nth k (rB F') [])) 0 0 in
 let u := fun k => if Nat.eqb k i then UG else 0 in let av := fun (t:BigZ.t) p => BigZ.abs (t-fst p)+snd p in
 BigZ.leb (BigZ.shiftl (BigZ.abs (fst d)+snd d) kb+av (u 0%nat) (sr 0%nat)+av (u 1%nat) (sr 1%nat)+av (u 2%nat) (tg 2%nat)+av (u 3%nat) (tg 3%nat)+av 0 (tg 0%nat)+av 0 (tg 1%nat)+av 0 (sr 2%nat)+av 0 (sr 3%nat)) (UG-BigZ.shiftr UG 6).
Definition bilan (kb:BigZ.t) (e:etat_t) (F':repere) (G:list (list BigZ.t)) := ligne kb (eC e) (eS e) F' 0 (nth 0%nat G []) && ligne kb (eC e) (eS e) F' 1 (nth 1%nat G []) && ligne kb (eC e) (eS e) F' 2 (nth 2%nat G []) && ligne kb (eC e) (eS e) F' 3 (nth 3%nat G []).
Definition carte (I:bool) := if I then C1 else C2.
Definition lien (kb:BigZ.t) (I:bool) (W:BigZ.t) (l:list (pas_t*(etat_t->etat_t->bool))) (F F':repere) (G:list (list BigZ.t)) : bool :=
 let (o,e) := depart kb I W F in let (o',e') := route P Sc kb (carte I) outs l o e in o' && bilan kb e' F' G.
Definition pas14 a := Pas a 14 16 14 14.
