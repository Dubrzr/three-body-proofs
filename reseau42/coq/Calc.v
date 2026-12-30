(* Calculs en boules pour un programme : series de Taylor, pentes, majorants. Aucune preuve ici. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Num Prog.
Import ListNotations. Local Open Scope bigZ_scope.
Definition renv {T} (l:list T) := rev_append l [].
Definition z0 := Bo 0 0 1.
Definition ser := list bo.
Definition tete (l:ser) := match l with x::_ => x | [] => z0 end.
Fixpoint map2 {A B C} (f:A->B->C) (l:list A) (m:list B) : list C := match l,m with x::l,y::m => f x y::map2 f l m | _,_ => [] end.
Section C.
Variables P Sc : BigZ.t.
Fixpoint lcB (E:list ser) (l:list (Z*nat)) (M Er:BigZ.t) : BigZ.t*BigZ.t := match l with [] => (M,Er) | (c,i)::l => let b := tete (nth i E []) in let c := BigZ.of_Z c in lcB E l (M+c*bm b) (Er+BigZ.abs c*be b) end.
Definition liB (m:nat) (r:BigZ.t*BigZ.t) := let (M,Er) := r in let q := BigZ.of_Z (Z.of_nat m) in mk Sc (BigZ.shiftr M q) (BigZ.shiftr Er q+2).
Definition co (k0:bool) (o:op) (E:list ser) : bo := match o with Mu i j => dot P Sc (nth i E []) (renv (nth j E [])) | Li m c l => liB m (lcB E l (if k0 then BigZ.shiftl (BigZ.of_Z c) P else 0) 0) end.
(* un ordre de plus pour chaque operation *)
Fixpoint passe (k0:bool) (Q:list op) (W E:list ser) : list ser*list ser := match Q with [] => ([],E) | o::Q => let s := co k0 o E::hd [] W in let (R,E') := passe k0 Q (tl W) (s::E) in (s::R,E') end.
Variables a b : BigZ.t.  (* h = a/2^b *)
Definition avance (E:list ser) (k:BigZ.t) (V:list ser) (outs:list nat) := map2 (fun v o => lin Sc a b 1 (tete (nth o E [])) k::v) V outs.
Section Q.
Variables (Q:list op) (outs:list nat).
Fixpoint jets (n:nat) (k0:bool) (k:BigZ.t) (V W:list ser) : list ser*list ser := match n with O => (V,W) | S n => let (W',E) := passe k0 Q W V in jets n false (BigZ.succ k) (avance E k V outs) W' end.
Definition jet n (st:list bo) := jets n true 1 (map (fun x => [x]) st) (map (fun _ => []) Q).
(* pentes ; les valeurs sont donnees en listes directes completes *)
Definition cod (o:op) (E H:list ser) : bo := match o with Mu i j => plus Sc (dot P Sc (nth i H []) (nth j E [])) (dot P Sc (nth j H []) (nth i E [])) | Li m c l => liB m (lcB H l 0 0) end.
Fixpoint passeD (Q:list op) (WV E W H:list ser) : list ser*list ser := match Q with [] => ([],H) | o::Q => let s := cod o E H::hd [] W in let (R,H') := passeD Q (tl WV) (hd [] WV::E) (tl W) (s::H) in (s::R,H') end.
Fixpoint djets (n:nat) (k:BigZ.t) (VV WV V W:list ser) : list ser := match n with O => V | S n => let (W',H) := passeD Q WV VV W V in djets n (BigZ.succ k) VV WV (avance H k V outs) W' end.
Definition djet n (VV WV:list ser) (D:list bo) := djets n 1 VV WV (map (fun x => [x]) D) (map (fun _ => []) Q).
(* majorants : entiers en 2^-40 *)
Fixpoint lcM (l:list (Z*nat)) (e:list BigZ.t) (acc:BigZ.t) := match l with [] => acc | (c,i)::l => lcM l e (acc+BigZ.of_Z (Z.abs c)*nth i e 0) end.
Definition moB (o:op) (e:list BigZ.t) := match o with Mu i j => mq (nth i e 0) (nth j e 0) | Li m c l => BigZ.succ (BigZ.shiftr (lcM l e (BigZ.shiftl (BigZ.of_Z (Z.abs c)) 40)) (BigZ.of_Z (Z.of_nat m))) end.
Fixpoint runB (Q:list op) (e:list BigZ.t) := match Q with [] => e | o::Q => runB Q (moB o e::e) end.
Definition modB (o:op) (m w:list BigZ.t) := match o with Mu i j => mq (nth i w 0) (nth j m 0)+mq (nth j w 0) (nth i m 0) | Li q c l => BigZ.succ (BigZ.shiftr (lcM l w 0) (BigZ.of_Z (Z.of_nat q))) end.
Fixpoint rundB (Q:list op) (m w:list BigZ.t) := match Q with [] => w | o::Q => rundB Q (moB o m::m) (modB o m w::w) end.
End Q.
End C.
Definition rhs (a b:BigZ.t) Q outs (B Z:list BigZ.t) := let e := runB Q Z in map2 (fun x o => x+hk a b (nth o e 0)) B outs.
Definition rhsD (a b:BigZ.t) Q outs (Z B W:list BigZ.t) := let e := rundB Q Z W in map2 (fun x o => x+hk a b (nth o e 0)) B outs.
Definition gonfle (B:list BigZ.t) := map (fun x => x+BigZ.shiftr x 6+8) B.
Fixpoint iterm n (f:list BigZ.t->list BigZ.t) Z := match n with O => Z | S n => iterm n f (f Z) end.
Definition major iM (a b:BigZ.t) Q outs B := let G := gonfle B in iterm iM (rhs (65*a) (b+6) Q outs G) G.
Definition majorD iD (a b:BigZ.t) Q outs Z B := let G := gonfle B in iterm iD (rhsD (65*a) (b+6) Q outs Z G) G.
Fixpoint leL (x y:list BigZ.t) := match x,y with [],[] => true | u::x,v::y => BigZ.leb u v && leL x y | _,_ => false end.
Definition posL (x:list BigZ.t) := forallb (fun u => BigZ.leb 0 u) x.
Definition okM a b Q outs B Z := leL (rhs a b Q outs B Z) Z && posL Z.
Definition okD a b Q outs Z B W := leL (rhsD a b Q outs Z B W) W && posL W.
Section F.
Variables P Sc : BigZ.t.
Definition hauts (st:list bo) := map (haut P) st.
(* valeur en s=1, reste compris ; n1 = 3(N+1) *)
Definition fin1 (n1:BigZ.t) (V:list ser) (Z:list BigZ.t) : list bo := map2 (fun L z => elarg Sc (som Sc L 0 0) (BigZ.succ (BigZ.shiftr (BigZ.shiftl z (P-40)) n1))) V Z.
(* encadrement pendant tout le pas *)
Definition tube (st:list bo) (Z:list BigZ.t) : list bo := map2 (fun x z => elarg Sc x (BigZ.succ (BigZ.shiftr (BigZ.shiftl z (P-40)-BigZ.abs (bm x)+be x) 3))) st Z.
End F.
(* programme bien forme *)
Fixpoint wf (Q:list op) (d:nat) : bool := match Q with [] => true | Mu i j::Q => Nat.ltb i d && Nat.ltb j d && wf Q (S d) | Li _ _ l::Q => forallb (fun p => Nat.ltb (snd p) d) l && wf Q (S d) end.
Definition wfo (Q:list op) (outs:list nat) (d:nat) := wf Q d && forallb (fun o => Nat.ltb o (length Q+d)) outs && Nat.eqb (length outs) d.
