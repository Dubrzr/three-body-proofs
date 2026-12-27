(* Modeles polynomiaux a trois parametres a, b, c de [-1,1] : un polynome a coefficients entiers, une erreur, et la somme des valeurs absolues des coefficients, degre par degre. Code seul. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Gen1 Gen3 ModCode. Import ListNotations.
Notation P1 := (list BigZ.t). Notation P2 := (list (list BigZ.t)). Notation P3 := (list (list (list BigZ.t))).
Record m3 := M3 { c3 : P3; e3 : BigZ.t; n3 : P1 }.
Section Code.
Local Open Scope bigZ_scope.
Variables (P:BigZ.t) (L:nat). (* precision, nombre de degres gardes *)
Fixpoint add3 (x y:P3) : P3 := match x,y with a::x,b::y => add2 a b::add3 x y | [],_ => y | _,[] => x end.
Definition map3 (f:BigZ.t->BigZ.t) : P3 -> P3 := map (mapc f).
Definition nb3 (l:P3) := fold_right (fun r s => nb r+s) 0 l.
Fixpoint qaxpy (x:P2) (g acc:P3) : P3 := match g,acc with gj::g,aj::acc => pm x gj aj::qaxpy x g acc | _,_ => acc end.
Fixpoint qm (f g acc:P3) : P3 := match f with [] => acc | fi::f => match qaxpy fi g acc with [] => [] | h::t => h::qm f g t end end.
Fixpoint vide3 (n:nat) : P3 := match n with O => [] | S m => vide (S m)::vide3 m end.
Definition N1 (l:P1) : P1 := map BigZ.abs l.
Fixpoint N2 (l:P2) : P1 := match l with r::l => add1 (N1 r) (0::N2 l) | [] => [] end.
Fixpoint N3 (l:P3) : P1 := match l with r::l => add1 (N2 r) (0::N3 l) | [] => [] end.
Definition tot (l:P1) := fold_right BigZ.add 0 l.
Fixpoint perdu (n:nat) (A B:P1) := match A with a::A => a*tot (skipn n B)+perdu (pred n) A B | [] => 0 end.
Definition mk3 c e := M3 c e (N3 c).
Definition fin3 acc E := mk3 (map3 (fun c => BigZ.shiftr c P) acc) (BigZ.shiftr E P+1+nb3 acc).
Fixpoint dot3 (A B:list m3) (acc:P3) (E:BigZ.t) := match A,B with
 | a::A,b::B => dot3 A B (qm (c3 a) (c3 b) acc) (E+(tot (n3 a)*e3 b+e3 a*(tot (n3 b)+e3 b)+perdu L (n3 a) (n3 b))) | _,_ => fin3 acc E end.
Definition tdot3 A B := dot3 A B (vide3 L) 0.
Definition mul3 a b := tdot3 [a] [b].
Definition ad3 x y := mk3 (add3 (c3 x) (c3 y)) (e3 x+e3 y).
Definition su3 x y := mk3 (add3 (c3 x) (map3 BigZ.opp (c3 y))) (e3 x+e3 y).
Definition fa3 (c:Z) x := let c := BigZ.of_Z c in mk3 (map3 (BigZ.mul c) (c3 x)) (BigZ.abs c*e3 x).
Definition nx3 (a b1:BigZ.t) (n:nat) x := let d := BigZ.shiftl (BigZ.of_Z (Z.of_nat (S n))) b1 in mk3 (map3 (fun c => a*c/d) (c3 x)) (a*e3 x/d+1+nb3 (c3 x)).
Definition no3 (x:m3) : BigN.t := BigZ.to_N (tot (n3 x)+e3 x).
Definition z3 := M3 [] 0 [].
Definition hs3 (sn sb:BigZ.t) (acc c:m3) := mk3 (add3 (map3 (fun c => BigZ.shiftr (c*sn) sb) (c3 acc)) (c3 c)) (BigZ.shiftr (e3 acc*sn) sb+1+nb3 (c3 acc)+e3 c).
Fixpoint ho3 (sn sb:BigZ.t) (l:list m3) (acc:m3) := match l with c::l => ho3 sn sb l (hs3 sn sb acc c) | [] => acc end.
Definition val3 sn sb (l:list m3) (t:BigN.t) := let r := ho3 sn sb l z3 in M3 (c3 r) (e3 r+BigZ.Pos t) (n3 r).
Definition cst3 (c:BigZ.t) := mk3 [[[c]]] 0.
Definition sans3 (x:m3) := M3 (c3 x) 0 (n3 x).
Definition Un3 := BigZ.shiftl 1 P.
Definition demi3 (x:m3) := mk3 (map3 (fun c => BigZ.shiftr c 1) (c3 x)) (e3 x+1+nb3 (c3 x)).
Definition newt3 (n q:m3) := let r := su3 (cst3 Un3) (mul3 (mul3 q q) n) in sans3 (ad3 q (demi3 (mul3 q (sans3 r)))).
Definition c0_ (x:m3) := nth 0 (nth 0 (nth 0 (c3 x) []) []) 0.
(* inverse de la racine carree, verifie apres coup *)
Definition isq3 (it:nat) (n:m3) : option m3 :=
 let c := c0_ n in if BigZ.ltb 0 c then
 let q0 := cst3 (BigZ.shiftl 1 (P+P)/BigZ.sqrt (BigZ.shiftl c P)) in let q := Nat.iter it (newt3 (sans3 n)) q0 in
 let r := su3 (cst3 Un3) (mul3 (mul3 q q) n) in let E := tot (n3 r)+e3 r in
 if BigZ.leb (2*E) Un3 && BigZ.ltb 0 (2*c0_ q-tot (n3 q)) then Some (M3 (c3 q) (BigZ.shiftr (tot (n3 q)*(E+(BigZ.shiftr (2*E*E) P+1))) (P+1)+1) (n3 q)) else None else None.
End Code.
