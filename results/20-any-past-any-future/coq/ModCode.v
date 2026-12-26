(* Modeles polynomiaux : un nombre qui depend de deux parametres a, b de [-1,1] est represente par un polynome a coefficients entiers et une erreur. Code seul. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Gen1 Gen3. Import ListNotations.
Record mo := Mo { pc : list (list BigZ.t); pe : BigZ.t; pn : BigZ.t; pw : BigZ.t }.
Section Code.
Local Open Scope bigZ_scope.
Variables (P w:BigZ.t) (L:nat). (* precision, poids, nombre de degres gardes *)
Definition nr1 (l:list BigZ.t) := fold_right (fun c s => BigZ.abs c+s) 0 l.
Definition nrw (l:list BigZ.t) := fold_right (fun c s => BigZ.abs c+BigZ.shiftl s w) 0 l.
Definition n1 (l:list (list BigZ.t)) := fold_right (fun r s => nr1 r+s) 0 l.
Definition nw (l:list (list BigZ.t)) := fold_right (fun r s => nrw r+BigZ.shiftl s w) 0 l.
Definition mkm c e := Mo c e (n1 c) (nw c).
Definition nbr (l:list BigZ.t) := fold_right (fun _ s => s+1) 0 l.
Definition nb (l:list (list BigZ.t)) := fold_right (fun r s => nbr r+s) 0 l.
Fixpoint axpy (c:BigZ.t) (y acc:list BigZ.t) := match y,acc with yj::y,aj::acc => (aj+c*yj)::axpy c y acc | _,_ => acc end.
Fixpoint rm (x y acc:list BigZ.t) := match x with [] => acc | xi::x => match axpy xi y acc with [] => [] | h::t => h::rm x y t end end.
Fixpoint paxpy (r:list BigZ.t) (g acc:list (list BigZ.t)) := match g,acc with gj::g,aj::acc => rm r gj aj::paxpy r g acc | _,_ => acc end.
Fixpoint pm (f g acc:list (list BigZ.t)) := match f with [] => acc | fi::f => match paxpy fi g acc with [] => [] | h::t => h::pm f g t end end.
Fixpoint vide (n:nat) : list (list BigZ.t) := match n with O => [] | S m => repeat 0 n::vide m end.
Definition finm acc E := mkm (map (map (fun c => BigZ.shiftr c P)) acc) (BigZ.shiftr E P+1+nb acc).
Definition wL := w*BigZ.of_Z (Z.of_nat L).
Fixpoint dotm (A B:list mo) (acc:list (list BigZ.t)) (E:BigZ.t) := match A,B with
 | a::A,b::B => dotm A B (pm (pc a) (pc b) acc) (E+(pn a*pe b+pe a*(pn b+pe b)+(BigZ.shiftr (pw a*pw b) wL+1))) | _,_ => finm acc E end.
Definition mdot A B := dotm A B (vide L) 0.
Definition mmul a b := mdot [a] [b].
Fixpoint add1 (x y:list BigZ.t) := match x,y with a::x,b::y => (a+b)::add1 x y | [],_ => y | _,[] => x end.
Fixpoint add2 (x y:list (list BigZ.t)) := match x,y with a::x,b::y => add1 a b::add2 x y | [],_ => y | _,[] => x end.
Definition mapc (f:BigZ.t->BigZ.t) := map (map f).
Definition mad x y := mkm (add2 (pc x) (pc y)) (pe x+pe y).
Definition msu x y := mkm (add2 (pc x) (mapc BigZ.opp (pc y))) (pe x+pe y).
Definition mfa (c:Z) x := let c := BigZ.of_Z c in mkm (mapc (BigZ.mul c) (pc x)) (BigZ.abs c*pe x).
Definition mnx (a b1:BigZ.t) (n:nat) x := let d := BigZ.shiftl (BigZ.of_Z (Z.of_nat (S n))) b1 in mkm (mapc (fun c => a*c/d) (pc x)) (a*pe x/d+1+nb (pc x)).
Definition mno (x:mo) : BigN.t := BigZ.to_N (pn x+pe x).
Definition m0 := Mo [] 0 0 0.
Definition mhs (sn sb:BigZ.t) (acc c:mo) := mkm (add2 (mapc (fun c => BigZ.shiftr (c*sn) sb) (pc acc)) (pc c)) (BigZ.shiftr (pe acc*sn) sb+1+nb (pc acc)+pe c).
Fixpoint mho (sn sb:BigZ.t) (l:list mo) (acc:mo) := match l with c::l => mho sn sb l (mhs sn sb acc c) | [] => acc end.
Definition mval sn sb (l:list mo) (t:BigN.t) := let r := mho sn sb l m0 in Mo (pc r) (pe r+BigZ.Pos t) (pn r) (pw r).
Definition ren (x:mo) := mkm (pc x) (pe x).
Definition cste (c:BigZ.t) := mkm [[c]] 0.
Definition sans (x:mo) := Mo (pc x) 0 (pn x) (pw x).
Definition Un := BigZ.shiftl 1 P.
(* q <- q + q (1 - q^2 n)/2 *)
Definition demi (x:mo) := mkm (mapc (fun c => BigZ.shiftr c 1) (pc x)) (pe x+1+nb (pc x)).
Definition newt (n q:mo) := let r := msu (cste Un) (mmul (mmul q q) n) in sans (mad q (demi (mmul q (sans r)))).
Definition misq (it:nat) (n:mo) : option mo :=
 let c := nth 0 (nth 0 (pc n) []) 0 in if BigZ.ltb 0 c then
 let q0 := cste (BigZ.shiftl 1 (P+P)/BigZ.sqrt (BigZ.shiftl c P)) in let q := Nat.iter it (newt (sans n)) q0 in
 let r := msu (cste Un) (mmul (mmul q q) n) in let E := pn r+pe r in
 if BigZ.leb (2*E) Un && BigZ.ltb 0 (2*nth 0 (nth 0 (pc q) []) 0-n1 (pc q)) then Some (Mo (pc q) (BigZ.shiftr (pn q*E) P+1) (pn q) (pw q)) else None else None.
End Code.
