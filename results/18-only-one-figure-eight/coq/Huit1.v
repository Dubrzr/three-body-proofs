(* Le calcul : une case de departs, des pas de temps, et ce qu'on lit au sommet de l'aire. Aucune preuve ici. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen2 Gen3 Gen4 Poly Poly2 Pas ProgH. Import ListNotations. Open Scope bigZ_scope.
Notation t3 := (tm 3).
Record step := St { sa:BigZ.t; sb:BigZ.t; sds:list nat; sD:nat; sS:pt 3 }.
Definition ntt (i:nat) (l:list t3) := nth i l t0.
Definition ser (c:step) (X:list t3) := runp (sds c) p_h o_h (pred (length (sds c))) 3 (sa c) (sb c) X.
Definition vals (D:nat) (S:t3) (V:list (nd t3)) (w:list BigN.t) := map (fun i => valp D S (rv t3 (nth i V (n0 t3))) (nu i w)) (seq 0 12).
(* quantites lues sur un etat ; D : degre garde *)
Section Lu. Variable D:nat. Variable X:list t3.
Notation "x * y" := (tdot D [x] [y]). Notation "x + y" := (tad x y). Notation "x - y" := (tsu x y).
Let a := ntt 0 X. Let b := ntt 1 X. Let c := ntt 2 X. Let d := ntt 3 X. Let u2 := ntt 4 X. Let w2 := ntt 5 X. Let u3 := ntt 6 X. Let w3 := ntt 7 X. Let la := ntt 11 X.
Let a1 := u3-u2. Let b1 := w3-w2. Let c1 := tsc (-1) (u2+tsc 2 u3). Let d1 := tsc (-1) (w2+tsc 2 w3).
Definition dpr := b1*c+b*c1-(a1*d+a*d1).
Definition ptx (x y x1 y1:t3) := x*x1+la*(y*y1).
Definition op1 := ptx a b a1 b1. Definition op2 := ptx c d c1 d1. Definition op3 := ptx (a+c) (b+d) (a1+c1) (b1+d1).
Definition w1t := op1+op2+op3.
Definition is1 := ntt 10 X-ntt 9 X. Definition is2 := ntt 10 X-ntt 8 X. Definition is3 := ntt 8 X-ntt 9 X.
End Lu.
Definition lo (x:t3) := c0 x-(tn x-BigZ.abs (c0 x)+er x). Definition hi (x:t3) := c0 x+(tn x-BigZ.abs (c0 x)+er x).
Definition posi (x:t3) := BigZ.ltb 0 (lo x). Definition nega (x:t3) := BigZ.ltb (hi x) 0. Definition nonn (x:t3) := posi x || nega x.
Definition exclu D X := nonn (w1t D X) || ((nonn (is2 X) || nonn (op2 D X)) && (nonn (is1 X) || nonn (op1 D X)) && (nonn (is3 X) || nonn (op3 D X))).
(* balayage de [a S/16,b S/16], par la variable X2 *)
Definition bal (S:t3) (a b:BigZ.t) : t3 := tdot 12 [S] [fin (padd 3 (pcst 3 ((a+b)*BigZ.shiftr Un 5)) (pvar 3 2 ((b-a)*BigZ.shiftr Un 5))) 0].
Definition monte (D:nat) (S:t3) (V:list (nd t3)) (w:list BigN.t) (l:list (BigZ.t*BigZ.t)) := forallb (fun x => posi (dpr D (vals D (bal S (fst x) (snd x)) V w))) l.
Definition deux := [(0,8);(8,16)]. Definition cinq := [(0,8);(8,12);(12,14);(14,15);(15,16)].
Definition bonpas (c:step) := BigZ.ltb 0 (sa c) && BigZ.leb 0 (sb c) && Nat.leb (length (sS c:list (pt 2))) 1.
Definition bonS (S:t3) := BigZ.ltb 0 (lo S) && BigZ.ltb (hi S) Un.
Fixpoint suite (l:list step) (X:list t3) : option (list t3) := match l with [] => Some X | c::l => match ser c X with None => None | Some (V,w) => let S := fin (sS c) 0 in
 if bonpas c && bonS S && monte (sD c) S V w deux then suite l (map (tro (sD c)) (vals (sD c) S V w)) else None end end.
Definition dernier (c:step) (ep:BigZ.t) (X:list t3) : bool := match ser c X with None => false | Some (V,w) => let S := fin (sS c) 0 in let Sm := tsu S (cst ep) in let Sp := tad S (cst ep) in let Sb := tad S (fin (pvar 3 2 ep) 0) in
 bonpas c && bonS Sm && bonS Sp && bonS Sb && BigZ.ltb 0 ep && monte (sD c) Sm V w cinq && nega (dpr (sD c) (vals (sD c) Sp V w)) && exclu (sD c) (vals (sD c) Sb V w) end.
Definition debut (p0 dp l0 dl:BigZ.t) : list t3 := let p := ll 0 p0 dp in let o := cst 0 in let u := cst Un in [tsc (-1) u;o;tsc (-1) u;o;p;u;tsc (-2) p;tsc (-2) u;u;u;cst (BigZ.shiftr Un 1);ll 1 l0 dl].
Record cas := Ca { cp:BigZ.t; dp_:BigZ.t; cl:BigZ.t; dl_:BigZ.t; pas_:list step; fin_:step; eps:BigZ.t }.
Definition essai (k:cas) := match suite (pas_ k) (debut (cp k) (dp_ k) (cl k) (dl_ k)) with None => false | Some X => dernier (fin_ k) (eps k) X end.
