(* L'arrivee : du dernier etat a l'instant ou la distance des etoiles 1 et 2 est stationnaire, puis quatre nombres qui ne changent ni par rotation ni par changement d'echelle. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen2 Gen3 Gen4 Prog2 Prog3 Pas2 Nomb2 Dep2 Etats2 Pas3. Import ListNotations.
Open Scope bigZ_scope.
Record bj := Bj { c0_:bo; c1_:bo; c2_:bo; c3_:bo }.
Definition adb (a b:bj) := Bj (p_ (c0_ a) (c0_ b)) (p_ (c1_ a) (c1_ b)) (p_ (c2_ a) (c2_ b)) (p_ (c3_ a) (c3_ b)).
Definition sub (a b:bj) := Bj (s_ (c0_ a) (c0_ b)) (s_ (c1_ a) (c1_ b)) (s_ (c2_ a) (c2_ b)) (s_ (c3_ a) (c3_ b)).
Definition mub (a b:bj) := Bj (m_ (c0_ a) (c0_ b)) (d_ [c0_ a;c1_ a] [c1_ b;c0_ b]) (d_ [c0_ a;c1_ a;c2_ a] [c2_ b;c1_ b;c0_ b]) (d_ [c0_ a;c1_ a;c2_ a;c3_ a] [c3_ b;c2_ b;c1_ b;c0_ b]).
Definition fb3 (c:Z) (a:bj) := Bj (fab Sc c (c0_ a)) (fab Sc c (c1_ a)) (fab Sc c (c2_ a)) (fab Sc c (c3_ a)).
Definition evB := ev bj adb sub mub fb3.
Definition fr (c d:Z) (x:bo) := lin Sc 1 0 (BigZ.of_Z c) x (BigZ.of_Z d).
Definition frb (c d:Z) (a:bj) := Bj (fr c d (c0_ a)) (fr c d (c1_ a)) (fr c d (c2_ a)) (fr c d (c3_ a)).
(* developpement de 1/racine de r, g encadre sa valeur *)
Definition isb (g:bo) (r:bj) : bj := let g2 := m_ g g in let a := fr 1 2 (m_ g2 (c1_ r)) in let b := fr 1 2 (m_ g2 (c2_ r)) in let c := fr 1 2 (m_ g2 (c3_ r)) in let aa := m_ a a in
 Bj g (opp (m_ g a)) (m_ g (s_ (fr 3 2 aa) b)) (m_ g (s_ (s_ (fab Sc 3 (m_ a b)) c) (fr 5 2 (m_ a aa)))).
Definition isq (r:bj) : option bj := if BigZ.ltb 0 (bm (c0_ r)-be (c0_ r)) then match racb (c0_ r) with None => None | Some h => match divb uno h with None => None | Some g => Some (isb g r) end end else None.
Definition aT := BigZ.shiftl 1 48.
Definition fin3 (N K:nat) (s:etat2) (D:dirv) : option (list bo) := if negb (BigZ.leb (cz s) Un) then None else match complet (boite s) with None => None | Some X0 =>
 let '(A,B,C) := compl3 X0 (xb s (dw1 D) (dn1 D)) (xb s (dw2 D) (dn2 D)) (xb s (dw3 D) (dn3 D)) in
 let x := fun i => Bj (nb i X0) (nb i A) (nb i B) (nb i C) in let E := evB p_base (fun i _ => x i) in
 let a1 := adb (adb (mub (x 6%nat) (x 6%nat)) (mub (x 7%nat) (x 7%nat))) (adb (mub (x 2%nat) (E (nth 6 o_base 0%nat) false)) (mub (x 3%nat) (E (nth 7 o_base 0%nat) false))) in
 let a0 := frb 32 31 (adb (mub (x 2%nat) (x 6%nat)) (mub (x 3%nat) (x 7%nat))) in match isq a1 with None => None | Some h => let k := mub h h in
 let V c := (map (fun i => c (x i)) (seq 0 11)++[c k;c a0])%list in match runb p_jf o_jf N K aT 48 (V c0_++V c1_++V c2_++V c3_) with None => None | Some Z =>
 let y := fun i => Bj (nb i Z) (nb (13+i) Z) (nb (26+i) Z) (nb (39+i) Z) in let q2 := mub (y 9%nat) (y 9%nat) in
 match isq (mub (adb (mub (y 2%nat) (y 2%nat)) (mub (y 3%nat) (y 3%nat))) (y 9%nat)) with None => None | Some g =>
 let pr a b c d := adb (mub (y a) (y b)) (mub (y c) (y d)) in let di a b c d := sub (mub (y a) (y b)) (mub (y c) (y d)) in
 let f := [fb3 (-1) (mub (pr 0 2 1 3)%nat q2);fb3 (-1) (mub (di 1 2 0 3)%nat q2);fb3 (-1) (mub (pr 4 2 5 3)%nat g);fb3 (-1) (mub (di 5 2 4 3)%nat g)] in
 Some (map c1_ f++map c2_ f++map c3_ f) end end end end.
(* le depart : une direction, donnee par quatre nombres (e0,e1 : positions ; e2,e3 : vitesses) *)
Definition ini (s:etat2) (E:list BigZ.t) : dirv := let p := boite s in let e := fun i => ex (nz i E) in let n := nb in
 let c := p_ (fab Sc 15 (n 0%nat p)) (fab Sc 23 (n 2%nat p)) in
 let X1 := [e 0%nat;e 1%nat;b0;b0;m_ c (e 2%nat);m_ c (e 3%nat);b0;s_ (m_ (fab Sc 25 (n 1%nat p)) (e 2%nat)) (m_ (p_ (fab Sc 25 (n 0%nat p)) (fab Sc 15 (n 2%nat p))) (e 3%nat))] in
 let X2 := [b0;b0;b0;b0;fab Sc 15 (m_ (e 0%nat) (e 2%nat));fab Sc 15 (m_ (e 0%nat) (e 3%nat));b0;fab Sc 25 (s_ (m_ (e 1%nat) (e 2%nat)) (m_ (e 0%nat) (e 3%nat)))] in
 let C := exm (cC s) in let w1 := map (fun l => d_ l X1) C in let w2 := map (fun l => d_ l X2) C in Dv w1 (maxv w1) w2 (maxv w2) z8 0.
(* les vingt directions, et la matrice qui les place (numerateurs sur 2^50) *)
Definition M0 : list (list Z) := [[(-790632625);(-1203861676);0;0];[(-2684885344);(-13015282868);0;0];[0;0;32968477636;65988138423];[0;0;12542476659;25798886261]]%Z.
Definition dirs : list (list Z) := [[1;0;0;0];[0;1;0;0];[0;0;1;0];[0;0;0;1];[1;1;0;0];[1;0;1;0];[1;0;0;1];[0;1;1;0];[0;1;0;1];[0;0;1;1];[1;(-1);0;0];[1;0;(-1);0];[1;0;0;(-1)];[0;1;(-1);0];[0;1;0;(-1)];[0;0;1;(-1)];[1;1;1;0];[1;1;0;1];[1;0;1;1];[0;1;1;1]]%Z.
Definition vect (d:list Z) : list BigZ.t := map (fun l => BigZ.shiftl (BigZ.of_Z (fold_right Z.add 0%Z (map (fun p => (fst p*snd p)%Z) (combine l d)))) 350) M0.
