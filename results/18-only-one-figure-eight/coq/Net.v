(* L'arbre des coupes, les rectangles des cases, et leur comparaison. Calcul seul. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen2 Gen3 Gen4 Poly Poly2 Pas ProgH Huit1 Huit10. Import ListNotations.
(* Fe : case acceptee ; De : hors du domaine ; Bt : dans la petite boite ; Cp, Cl : couper suivant p ou suivant la *)
Inductive arbre := Fe | De | Bt | Cp (a b:arbre) | Cl (a b:arbre).
Definition rect := (Z*Z*Z*Z)%type.
(* unite 2^-16 : le rectangle [p-dp,p+dp] x [l-dl,l+dl] *)
Section A.
Variable bo:rect.
Definition dans_bo (r:rect) := let '(p,dp,l,dl) := r in let '(P,DP,L,DL) := bo in (Z.leb (P-DP) (p-dp) && Z.leb (p+dp) (P+DP) && Z.leb (L-DL) (l-dl) && Z.leb (l+dl) (L+DL))%Z.
Definition dehorsZ (r:rect) := let '(p,dp,l,dl) := r in (Z.leb 0 (p-dp) && Z.leb (5*2^32) (6*((p-dp)*(p-dp)+(l-dl)*2^16)))%Z.
Fixpoint feuilles (t:arbre) (r:rect) : option (list rect) := let '(p,dp,l,dl) := r in match t with Fe => Some [r] | De => if dehorsZ r then Some [] else None | Bt => if dans_bo r then Some [] else None
 | Cp a b => let d := (dp/2)%Z in if Z.eqb dp (2*d) then match feuilles a (p-d,d,l,dl)%Z, feuilles b (p+d,d,l,dl)%Z with Some x, Some y => Some (x++y) | _,_ => None end else None
 | Cl a b => let d := (dl/2)%Z in if Z.eqb dl (2*d) then match feuilles a (p,dp,l-d,d)%Z, feuilles b (p,dp,l+d,d)%Z with Some x, Some y => Some (x++y) | _,_ => None end else None end.
End A.
(* rectangle d'une case, d'une boite *)
Definition a16 (x:BigZ.t) : Z := (Num.zz x/2^40)%Z.
Definition rcas (k:cas) : rect := (a16 (cp k),a16 (dp_ k),a16 (cl k),a16 (dl_ k)). Definition rboi (k:boi) : rect := (a16 (bp k),a16 (bdp k),a16 (bl k),a16 (bdl k)).
Definition net (x:BigZ.t) : bool := Z.eqb (Num.zz x) (2^40*a16 x)%Z.
Definition netc (k:cas) := net (cp k) && net (dp_ k) && net (cl k) && net (dl_ k) && Z.ltb 0 (a16 (dp_ k)) && Z.ltb 0 (a16 (dl_ k)). Definition netb (k:boi) := net (bp k) && net (bdp k) && net (bl k) && net (bdl k) && Z.ltb 0 (a16 (bdp k)) && Z.ltb 0 (a16 (bdl k)).
(* chaque feuille de l'arbre est le rectangle d'une case de la liste *)
Definition eqr (a b:rect) := let '(p,dp,l,dl) := a in let '(P,DP,L,DL) := b in Z.eqb p P && Z.eqb dp DP && Z.eqb l L && Z.eqb dl DL.
Definition toutZ : rect := (2^15,2^15,2^15,2^15)%Z.
Definition couvert (bk:boi) (t:arbre) (R:list rect) := match feuilles (rboi bk) t toutZ with Some l => forallb (fun a => existsb (eqr a) R) l | None => false end.
