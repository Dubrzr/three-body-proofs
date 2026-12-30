(* Controles faits a chaque pas : position par rapport aux lourdes et aux astres gares, bras. Calculs seulement. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Num Prog Calc Cartes Etape Lien.
Import ListNotations. Local Open Scope bigZ_scope.
Definition pos_ (b:bo) := BigZ.ltb (be b) (bm b).
Definition neg_ (b:bo) := BigZ.ltb (be b) (- bm b).
(* 0 : a l'est, 1 : a l'ouest, 2 : au nord, 3 : au sud *)
Definition lettre (c:nat) (dx dy:bo) : bool := match c with 0%nat => pos_ dx | 1%nat => neg_ dx | 2%nat => pos_ dy | _ => neg_ dy end.
Definition moins (x y:bo) := plus Sc x (opp y).
Definition kk (l:list bo) (i:nat) := nth i l z0.
(* l'astre gare, suivi seul sur les memes pas : pour chaque pas, son etat au depart et son encadrement *)
Fixpoint gare (I:bool) (l:list pas_t) (ok:bool) (C:list bo) : bool*list (list bo*list bo) := match l with [] => (ok,[]) | p::l => let '(o,e',t) := etape P Sc 0 (carte I) outs p (Et C []) in let (ok',L) := gare I l (ok && o) (eC e') in (ok',(C,eC t)::L) end.
(* code d'un pas : pres/loin ; lettres de q-K, q-A, q-B, K-A, K-B, et de q+K quand on la demande (4 sinon) *)
Record code := Cod { cp:bool; c1:nat; c2:nat; c3:nat; c4:nat; c5:nat; c6:nat }.
Definition cellule (kb:BigZ.t) (I:bool) (p:pas_t) (k:code) (K:list bo*list bo) (e t:etat_t) : bool :=
 let q := kk (eC t) in let g := kk (snd K) in let a := q 2%nat in
 lettre (c2 k) (moins (q 3%nat) a) (q 4%nat) && lettre (c3 k) (plus Sc (q 3%nat) a) (q 4%nat) && lettre (c4 k) (moins (g 3%nat) a) (g 4%nat) && lettre (c5 k) (plus Sc (g 3%nat) a) (g 4%nat) &&
 (if Nat.eqb (c6 k) 4 then true else lettre (c6 k) (plus Sc (q 3%nat) (g 3%nat)) (plus Sc (q 4%nat) (g 4%nat))) &&
 (if cp k then let D := map2 moins (gros Sc kb (eC e) (eS e)) (fst K) in let '(o,_,s) := etape P Sc 0 (carte I) outs p (Et (fst K) [D]) in let r := kk (nth 0 (eS s) []) in o && lettre (c1 k) (r 3%nat) (r 4%nat)
  else lettre (c1 k) (moins (q 3%nat) (g 3%nat)) (moins (q 4%nat) (g 4%nat))).
Fixpoint codes (kb:BigZ.t) (I:bool) (l:list (pas_t*code)) (L:list (list bo*list bo)) := match l,L with (p,k)::l,K::L => (p,cellule kb I p k K)::codes kb I l L | _,_ => [] end.
(* boule de depart de l'astre gare, dans un repere, de rayon 2^-36 *)
Definition boite0 (I:bool) (W:BigZ.t) (c:list BigZ.t) : bool*list bo := let a := ab I W in let r := BigZ.shiftl 1 (P-36) in let g := fun i => mk Sc (nth i c 0) r in let X1 := moins (g 0%nat) a in let X2 := plus Sc (g 0%nat) a in
 (okg X1 (g 1%nat) && okg X2 (g 1%nat),[ex W; eb W; a; g 0%nat; g 1%nat; g 2%nat; g 3%nat; gb X1 (g 1%nat); gb X2 (g 1%nat)]).
Definition lienK (kb:BigZ.t) (I:bool) (W:BigZ.t) (l:list (pas_t*code)) (cK:list BigZ.t) (F F':repere) (G:list (list BigZ.t)) : bool :=
 let (o,C) := boite0 I W cK in let (o',L) := gare I (map fst l) o C in o' && lien kb I W (codes kb I l L) F F' G.
(* bras du carrefour : les colonnes faibles 1 et 2 ne sont jamais alignees *)
Definition colk (t:etat_t) (j i:nat) := kk (nth j (eS t) []) i.
Definition croix (t:etat_t) := let m := mul P Sc in moins (m (colk t 1 3) (colk t 2 4)) (m (colk t 1 4) (colk t 2 3)).
Definition grand (t:etat_t) j := absb (colk t j 3)+absb (colk t j 4).
Definition bras (e t:etat_t) := let c := croix t in BigZ.ltb ((grand t 1+grand t 2)*(grand t 0+grand t 3)) (BigZ.shiftl (bm c-be c) (P+3)).
(* traversee en groupe : la colonne faible j l'emporte sur 1/16 de la colonne forte j', dans la direction donnee *)
Definition domine (c j j':nat) (t:etat_t) := let e := fun i => elarg Sc (colk t j i) (BigZ.succ (BigZ.shiftr (absb (colk t j' i)) 4)) in lettre c (e 3%nat) (e 4%nat).
Definition passe2 (k:nat*nat) (e t:etat_t) := domine (fst k) 1 0 t && domine (snd k) 2 3 t.
