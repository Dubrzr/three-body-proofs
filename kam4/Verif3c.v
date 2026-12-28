(* Le test d'un morceau de la chaine : le calcul part d'un etat ecrit d'avance et doit retomber dans l'etat suivant. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen4 Pas2 Pas3. Import ListNotations.
Section Code. Local Open Scope bigZ_scope.
Definition incb (a b:bo) := BigZ.leb (BigZ.abs (bm a-bm b)+be a) (be b) && BigZ.leb (BigZ.abs (bm b)+be b) (BigZ.shiftl (ba b) Sc).
Fixpoint incl_ (l l':list bo) := match l,l' with x::l,y::l' => incb x y && incl_ l l' | [],[] => true | _,_ => false end.
Definition incd (D E:dirv) := incl_ (dw1 D) (dw1 E) && BigZ.leb (dn1 D) (dn1 E) && incl_ (dw2 D) (dw2 E) && BigZ.leb (dn2 D) (dn2 E) && incl_ (dw3 D) (dw3 E) && BigZ.leb (dn3 D) (dn3 E).
Fixpoint incD (L M:list dirv) := match L,M with D::L,E::M => incd D E && incD L M | [],[] => true | _,_ => false end.
Definition verif3 (N0 N1 N K K2:nat) (l:list BigZ.t) (s:etat2) (L:list dirv) (t:etat2) (M:list dirv) := bonne t && match chaine3 N0 N1 N K K2 l s L with
 | Some (u,L') => eql (cc u) (cc t) && eqm (cC u) (cC t) && BigZ.leb (cX u) (cX t) && BigZ.leb (cY u) (cY t) && BigZ.leb (cz u) (cz t) && incD L' M | None => false end.
End Code.
