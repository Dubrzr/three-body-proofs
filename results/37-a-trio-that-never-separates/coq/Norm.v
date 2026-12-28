(* Les formules de la forme normale, ecrites une seule fois : elles servent sur les nombres reels et sur les encadrements. *)
From Coq Require Import ZArith List Bool. Import ListNotations.
Section G.
Variables (T:Type)(ad su mu:T->T->T)(iv sq:T->T)(fz:Z->T).
Definition cx := (T*T)%type.
Definition ca (a b:cx) : cx := (ad (fst a) (fst b),ad (snd a) (snd b)). Definition cu (a b:cx) : cx := (su (fst a) (fst b),su (snd a) (snd b)).
Definition cm (a b:cx) : cx := (su (mu (fst a) (fst b)) (mu (snd a) (snd b)),ad (mu (fst a) (snd b)) (mu (snd a) (fst b))).
Definition ng (x:T) : T := su (fz 0) x. Definition cj (a:cx) : cx := (fst a,ng (snd a)). Definition cr (x:T) : cx := (x,fz 0). Definition ci (x:T) : cx := (fz 0,x).
Definition hf (x:T) : T := mu x (iv (fz 2)).
Definition S4 (f:nat->cx) : cx := ca (ca (ca (f 0%nat) (f 1%nat)) (f 2%nat)) (f 3%nat).
(* changement lineaire de lettres dans un polynome homogene donne par ses coefficients (un par mot) *)
Fixpoint gsub (M:nat->nat->cx) (c:list nat->cx) (w:list nat) : cx := match w with [] => c [] | j::w => S4 (fun i => cm (M i j) (gsub M (fun v => c (i::v)) w)) end.
Definition sw (i:nat) : nat := match i with 0 => 2 | 1 => 3 | 2 => 0 | _ => 1 end%nat.
(* termes d'ordre 3 quand on ajoute F (ordre 2) aux variables d'un polynome d'ordre 2 *)
Definition x2 (c c':list nat->cx) (F:nat->list nat->cx) (w:list nat) : cx := match w with [a;b;d] => ca (S4 (fun k => cm (c [a;k]) (F k [b;d]))) (S4 (fun i => cm (c' [i;d]) (F i [a;b]))) | _ => (fz 0,fz 0) end.
Fixpoint uw (u:nat->cx) (w:list nat) : cx := match w with [] => (fz 1,fz 0) | i::w => cm (u i) (uw u w) end.
(* ---- donnees : v k i m = coefficient d'ordre k de la sortie i le long de la direction m ---- *)
Variable v : nat->nat->nat->T.
Definition ip (a b:nat) : nat := match a,b with 0,1 => 4 | 0,2 => 5 | 0,3 => 6 | 1,2 => 7 | 1,3 => 8 | _,_ => 9 end%nat.
Definition it (a b c:nat) : nat := match a,b,c with 0,1,2 => 16 | 0,1,3 => 17 | 0,2,3 => 18 | _,_,_ => 19 end%nat.
Definition q1 (i:nat) (w:list nat) : T := match w with [a] => v 1 i a | _ => fz 0 end.
Definition q2 (i:nat) (w:list nat) : T := match w with [a;b] => if Nat.eqb a b then v 2 i a else if Nat.ltb a b then su (su (v 2 i (ip a b)) (v 2 i a)) (v 2 i b) else fz 0 | _ => fz 0 end.
(* x_a^2 x_b et x_a x_b^2 *)
Definition aab (i a b:nat) : T := su (hf (su (v 3 i (ip a b)) (v 3 i (6+ip a b)))) (v 3 i b).
Definition abb (i a b:nat) : T := su (hf (ad (v 3 i (ip a b)) (v 3 i (6+ip a b)))) (v 3 i a).
Definition q3 (i:nat) (w:list nat) : T := match w with [a;b;c] =>
  if Nat.eqb a b then if Nat.eqb b c then v 3 i a else if Nat.ltb b c then aab i a c else fz 0
  else if Nat.ltb a b then if Nat.eqb b c then abb i a b else if Nat.ltb b c then
   su (v 3 i (it a b c)) (ad (ad (ad (v 3 i a) (v 3 i b)) (v 3 i c)) (ad (ad (ad (aab i a b) (abb i a b)) (ad (aab i a c) (abb i a c))) (ad (aab i b c) (abb i b c)))) else fz 0 else fz 0 | _ => fz 0 end.
(* ---- partie lineaire : blocs A B / C D ---- *)
Definition m2 := nat->nat->T.
Definition mm (a b:m2) : m2 := fun i j => ad (mu (a i 0%nat) (b 0%nat j)) (mu (a i 1%nat) (b 1%nat j)).
Definition det (a:m2) : T := su (mu (a 0 0)%nat (a 1 1)%nat) (mu (a 0 1)%nat (a 1 0)%nat).
Definition inv (a:m2) : m2 := let d := iv (det a) in fun i j => match i,j with 0,0 => mu d (a 1 1) | 0,_ => ng (mu d (a 0 1)) | _,0 => ng (mu d (a 1 0)) | _,_ => mu d (a 0 0) end%nat.
Definition dg (x y:T) : m2 := fun i j => match i,j with 0,0 => x | 0,_ => fz 0 | _,0 => fz 0 | _,_ => y end%nat.
Variable a : nat->nat->T.
Definition bA : m2 := fun i j => a i j. Definition bB : m2 := fun i j => a i (2+j)%nat. Definition bC : m2 := fun i j => a (2+i)%nat j. Definition bD : m2 := fun i j => a (2+i)%nat (2+j)%nat.
Definition gG : m2 := let g := mm (mm (inv bA) bB) (mm (inv bD) bC) in fun i j => ng (g i j).
Variable g : m2.
Definition dsc : T := ad (mu (su (g 0 0)%nat (g 1 1)%nat) (su (g 0 0)%nat (g 1 1)%nat)) (mu (fz 4) (mu (g 0 1)%nat (g 1 0)%nat)).
Definition mu1 : T := hf (ad (ad (g 0 0)%nat (g 1 1)%nat) (sq dsc)). Definition mu2 : T := hf (su (ad (g 0 0)%nat (g 1 1)%nat) (sq dsc)).
Definition U_ : m2 := fun i j => match i,j with 0,0 => su mu1 (g 1 1) | 0,_ => g 0 1 | _,0 => g 1 0 | _,_ => su mu2 (g 0 0) end%nat.
End G.
Arguments ca {T} ad a b. Arguments cu {T} su a b. Arguments cm {T} ad su mu a b. Arguments ng {T} su fz x. Arguments cj {T} su fz a. Arguments cr {T} fz x. Arguments ci {T} fz x. Arguments hf {T} mu iv fz x.
Arguments S4 {T} ad f. Arguments gsub {T} ad su mu M c w. Arguments x2 {T} ad su mu fz c c' F w. Arguments uw {T} ad su mu fz u w. Arguments q2 {T} su fz v i w. Arguments q3 {T} ad su mu iv fz v i w. Arguments mm {T} ad mu a b i j. Arguments det {T} su mu a. Arguments inv {T} su mu iv fz a i j. Arguments dg {T} fz x y i j.
Arguments bA {T} a i j. Arguments bB {T} a i j. Arguments bC {T} a i j. Arguments bD {T} a i j. Arguments gG {T} ad su mu iv fz a i j. Arguments dsc {T} ad su mu fz g. Arguments mu1 {T} ad su mu iv sq fz g. Arguments mu2 {T} ad su mu iv sq fz g. Arguments U_ {T} ad su mu iv sq fz g i j.
Section H.
Variables (T:Type)(ad su mu:T->T->T)(iv sq:T->T)(fz:Z->T)(v:nat->nat->nat->T).
Notation mm := (mm ad mu). Notation inv := (inv su mu iv fz). Notation cm := (cm ad su mu). Notation cj := (cj su fz). Notation cr := (cr fz). Notation ci := (ci fz). Notation hf := (hf mu iv fz). Notation ng := (ng su fz).
Definition a_ := v 1%nat. Definition g_ := gG ad su mu iv fz a_.
Definition l1 := mu1 ad su mu iv sq fz g_. Definition l2 := mu2 ad su mu iv sq fz g_.
Definition t1 := sq l1. Definition t2 := sq l2. Definition c1 := iv (sq (ad (fz 1) l1)). Definition c2 := iv (sq (ad (fz 1) l2)). Definition s1 := mu t1 c1. Definition s2 := mu t2 c2.
Definition UU_ := U_ ad su mu iv sq fz g_. Definition CU := mm (bC a_) UU_.
Definition VV_ := mm (mm (inv (bD a_)) CU) (dg fz (iv t1) (iv t2)). Definition UP := mm (dg fz c1 c2) (inv (mm (bA a_) UU_)). Definition VP := mm (dg fz s1 s2) (inv CU).
(* anciennes variables en fonction des lettres z1 z2 et de leurs conjuguees ; sorties complexes *)
Definition M_ (i j:nat) : T*T := match i with 0 | 1 => cr (hf (UU_ i (Nat.modulo j 2))) | S (S i) => let x := hf (VV_ i (Nat.modulo j 2)) in if Nat.ltb j 2 then ci (ng x) else ci x end%nat.
Definition O_ (j i:nat) : T*T := match i with 0 | 1 => cr (UP j i) | S (S i) => ci (VP j i) end%nat.
Definition u_ (i:nat) : T*T := match i with 0 => (c1,s1) | 1 => (c2,s2) | 2 => (c1,ng s1) | _ => (c2,ng s2) end%nat.
Definition h0 (j:nat) (w:list nat) : T*T := S4 ad (fun i => cm (O_ j i) (gsub ad su mu M_ (fun w => cr (q2 su fz v i w)) w)).
Definition d0 (j:nat) (w:list nat) : T*T := S4 ad (fun i => cm (O_ j i) (gsub ad su mu M_ (fun w => cr (q3 ad su mu iv fz v i w)) w)).
Definition h_ (i:nat) (w:list nat) : T*T := match i with 0 | 1 => h0 i w | S (S i) => cj (h0 i (map sw w)) end%nat.
(* equation homologique : c + u f = u(w) g, avec f et g reels *)
Definition vv (j:nat) (w:list nat) : T*T := cm (cj (u_ j)) (uw ad su mu fz u_ w).
Definition gg (c:T*T) (j:nat) (w:list nat) : T := mu (snd (cm (cj (u_ j)) c)) (iv (snd (vv j w))).
Definition ff (c:T*T) (j:nat) (w:list nat) : T := su (mu (fst (vv j w)) (gg c j w)) (fst (cm (cj (u_ j)) c)).
Definition F_ (i:nat) (w:list nat) : T*T := match i with 0 | 1 => cr (ff (h0 i w) i w) | S (S i) => cr (ff (h0 i (map sw w)) i (map sw w)) end%nat.
Definition G_ (j:nat) (w:list nat) : T := gg (h0 j w) j w.
Definition K_ (i:nat) (w:list nat) : T*T := ca ad (cm (u_ i) (F_ i w)) (h_ i w).
Definition d1 (j:nat) (w:list nat) : T*T := cu su (ca ad (d0 j w) (x2 ad su mu fz (h0 j) (h0 j) F_ w)) (x2 ad su mu fz (fun w => cm (cr (G_ j w)) (u_ (nth 0 w 0%nat))) (fun w => cm (cr (G_ j w)) (u_ (nth 1 w 0%nat))) K_ w).
Definition im (j:nat) (w:list nat) : T := snd (cm (cj (u_ j)) (d1 j w)).
Definition b_ (j k:nat) : T := if Nat.eqb j k then ad (ad (im j [j;j;2+j]) (im j [j;2+j;j])) (im j [2+j;j;j])
 else ad (ad (ad (im j [j;k;2+k]) (im j [j;2+k;k])) (ad (im j [k;j;2+k]) (im j [2+k;j;k]))) (ad (im j [k;2+k;j]) (im j [2+k;k;j])).
Definition db := su (mu (b_ 0 0) (b_ 1 1)) (mu (b_ 0 1) (b_ 1 0)).
End H.
