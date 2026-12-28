(* Resultat VI, calculs d'un vol : etat de depart dans la carte des alignements, passe centrale mince, quatre pentes sur une boite resserree, arrivee, critere de contraction. Aucune preuve ici. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Num SuiteM CodeM BoutsM.
Import ListNotations. Local Open Scope bigZ_scope.
Inductive i4 := K1|K2|K3|K4.          (* composantes g13 g23 s13 s23 ; directions x1 x2 y1 y2 *)
Inductive i5 := F1|F2|F3|F4|F5.       (* conditions d'arrivee ; inconnues propres x1 x2 y1' y2' s *)
Definition tab4 {T} (f:i4->T) : i4->T := let a:=f K1 in let b:=f K2 in let c:=f K3 in let d:=f K4 in fun i => match i with K1=>a|K2=>b|K3=>c|K4=>d end.
Definition tabF {T} (f:i5->T) : i5->T := let a:=f F1 in let b:=f F2 in let c:=f F3 in let d:=f F4 in let e:=f F5 in fun i => match i with F1=>a|F2=>b|F3=>c|F4=>d|F5=>e end.
Definition z4 (f:i4->BigZ.t) := f K1+f K2+f K3+f K4.
Definition z5 (f:i5->BigZ.t) := f F1+f F2+f F3+f F4+f F5.
Section C.
Variables P Sc : BigZ.t.
Notation mul := (mul P Sc). Notation plus := (plus Sc). Notation moins := (moins Sc).
(* racine carree d'une boule positive *)
Definition racb (B:bo) := let r := BigZ.sqrt (BigZ.shiftl (bm B) P) in mk Sc r (BigZ.shiftl (be B) P/r+2).
Definition tiers (B:bo) := lin Sc 1 0 1 B 3.
Definition deux (B:bo) := plus B B.
Definition ex (m:BigZ.t) := mk Sc m 0.
(* les poids, en boules : m1m2, m1m3, m2m3, m1m2+m2m3, m1m2+m1m3, 1/(2M), 2/(m1m2m3) *)
Record kon := Kon { kp:bo; ku:bo; kv:bo; kq:bo; ks:bo; kh:bo; ke:bo }.
Variable K : kon.
(* etat de depart *)
Record pre := Pre { pw:i4->bo; pr1:bo; pr2:bo; pr3:bo; pg3:bo; pa':bo; pb:bo; pD:bo; pc2:bo; pc:bo }.
Definition prep (W:i4->bo) : pre := let g1 := W K1 in let g2 := W K2 in let r1 := invb P Sc g1 in let r2 := invb P Sc g2 in let r3 := plus r1 r2 in let g3 := invb P Sc r3 in
  let a := mul (W K3) g1 in let b := mul (W K4) g2 in let D := plus (mul (ks K) (mul r1 r1)) (plus (mul (kp K) (deux (mul r1 r2))) (mul (kq K) (mul r2 r2))) in
  let ab := plus a b in let N := moins (plus (mul (ku K) g1) (plus (mul (kv K) g2) (mul (kp K) g3))) (plus (un1 P Sc) (mul (kh K) (plus (mul (ku K) (mul a a)) (plus (mul (kv K) (mul b b)) (mul (kp K) (mul ab ab)))))) in let c2 := mul (ke K) (mul N (invb P Sc D)) in
  Pre W r1 r2 r3 g3 a b D c2 (racb c2).
Definition prepok (x:pre) := posb (pw x K1) && posb (pw x K2) && posb (pr3 x) && posb (pD x) && posb (pc2 x) && posb (pc x) && posb (mul (pD x) (deux (pc x))).
Definition dep6 (x:pre) : eb := let r1 := pr1 x in let r2 := pr2 x in let c := pc x in let v13 := mul c (plus (mul (kp K) r1) (mul (kq K) r2)) in let v23 := mul c (plus (mul (ks K) r1) (mul (kp K) r2)) in
  tab (fun p o => match p,o with A3,CX => opp r1 | A3,CU => opp (pa' x) | A3,CV => v13 | A3,CG => pw x K1
    | A2,CX => pr3 x | A2,CU => plus (pb x) (pa' x) | A2,CV => moins v23 v13 | A2,CG => pg3 x
    | A1,CX => r2 | A1,CU => pb x | A1,CV => v23 | A1,CG => pw x K2 | _,CY => z0 end).
Definition pen6 (x:pre) (iE:bo) (d:i4->bo) : eb := let g1 := pw x K1 in let g2 := pw x K2 in let r1 := pr1 x in let r2 := pr2 x in let a := pa' x in let b := pb x in let c := pc x in
  let R1 := opp (mul (mul r1 r1) (d K1)) in let R2 := opp (mul (mul r2 r2) (d K2)) in let R3 := plus R1 R2 in let G3 := opp (mul (mul (pg3 x) (pg3 x)) R3) in
  let A := plus (mul (pw x K3) (d K1)) (mul g1 (d K3)) in let B := plus (mul (pw x K4) (d K2)) (mul g2 (d K4)) in
  let dD := plus (plus (mul (ks K) (mul (deux r1) R1)) (mul (kp K) (deux (plus (mul r1 R2) (mul r2 R1))))) (mul (kq K) (mul (deux r2) R2)) in let dK := plus (mul (ku K) (mul (deux a) A)) (plus (mul (kv K) (mul (deux b) B)) (mul (kp K) (mul (deux (plus a b)) (plus A B)))) in
  let dN := moins (plus (mul (ku K) (d K1)) (plus (mul (kv K) (d K2)) (mul (kp K) G3))) (mul (kh K) dK) in let C := mul (moins (mul (ke K) dN) (mul (pc2 x) dD)) iE in
  let V13 := plus (mul C (plus (mul (kp K) r1) (mul (kq K) r2))) (mul c (plus (mul (kp K) R1) (mul (kq K) R2))) in let V23 := plus (mul C (plus (mul (ks K) r1) (mul (kp K) r2))) (mul c (plus (mul (ks K) R1) (mul (kp K) R2))) in
  tab (fun p o => match p,o with A3,CX => opp R1 | A3,CU => opp A | A3,CV => V13 | A3,CG => d K1
    | A2,CX => R3 | A2,CU => plus B A | A2,CV => moins V23 V13 | A2,CG => G3
    | A1,CX => R2 | A1,CU => B | A1,CV => V23 | A1,CG => d K2 | _,CY => z0 end).
Definition ipen (x:pre) := invb P Sc (mul (pD x) (deux (pc x))).
(* arrivee, le corps k (1, 2 ou 3) entre les deux autres : g, g, r.v, r.v dans le nouvel ordre local, puis l'aire *)
Definition cote (k:nat) (i:i4) : pa := match k with 1%nat => match i with K1|K3 => A3 | _ => A2 end | 2%nat => match i with K1|K3 => A2 | _ => A1 end | _ => match i with K1|K3 => A1 | _ => A3 end end.
Definition arrB (k:nat) (y:eb) : i5->bo := tabF (fun i => match i with F1 => y (cote k K1) CG | F2 => y (cote k K2) CG | F3 => rvB P Sc y (cote k K3) | F4 => rvB P Sc y (cote k K4) | F5 => aireB P Sc y end).
Definition darrB (k:nat) (y D:eb) : i5->bo := tabF (fun i => match i with F1 => D (cote k K1) CG | F2 => D (cote k K2) CG | F3 => drB P Sc y D (cote k K3) | F4 => drB P Sc y D (cote k K4)
  | F5 => moins (plus (mul (D A3 CX) (y A2 CY)) (mul (y A3 CX) (D A2 CY))) (plus (mul (D A3 CY) (y A2 CX)) (mul (y A3 CY) (D A2 CX))) end).
(* boite resserree : centre + somme |D_j| 2^-e_j ; pente de G par la relation G^2 (X^2+Y^2) = 1 *)
Definition gros (e:BigZ.t) (b:bo) := BigZ.succ (BigZ.shiftr (BigZ.abs (bm b)+be b) e).
Variable es : i4->BigZ.t.
Definition boite (c:eb) (D:i4->eb) : eb := tab (fun p o => elarg Sc (c p o) (z4 (fun j => gros (es j) (D j p o)))).
Definition gpen (y D:eb) : eb := tab (fun p o => match o with CG => opp (mul (mul (mul (y p CG) (y p CG)) (y p CG)) (plus (mul (y p CX) (D p CX)) (mul (y p CY) (D p CY)))) | _ => D p o end).
Variable cz : pa->pa->BigZ.t.
Variables (iM iD:nat).
Definition maj a b B := let Bg := gonfle B in iterm iM (rhs cz (65*a) (b+6) Bg) Bg.
Definition majD a b Z B := let Bg := gonfle B in iterm iD (rhsD cz (65*a) (b+6) Z Bg) Bg.
(* centre : ordre N0 ; pentes : ordre N *)
Variables (N0:nat) (n10 m90 d60:BigZ.t) (N:nat) (n1 m9 d6:BigZ.t).
Definition pasc (h:BigZ.t*BigZ.t) (c:eb) : option eb := let (a,b) := h in let B := hauts P c in let Z := maj a b B in
  if BigZ.ltb 0 a && BigZ.leb 0 b && okM P cz a b c B Z then Some (fin1 P Sc n10 (jc (jets P Sc cz a b (b+1) c N0)) Z) else None.
Definition et4 (f:i4->bool) := f K1 && f K2 && f K3 && f K4.
Definition pas4 (al:eb->eb->eb->option (list nat)) (h:BigZ.t*BigZ.t) (st:eb) (D:i4->eb) : option (i4->eb) := let (a,b) := h in let B := hauts P st in let Z := maj a b B in
  let BD := tab4 (fun j => hauts P (D j)) in let W := tab4 (fun j => majD a b Z (BD j)) in
  if BigZ.ltb 0 a && BigZ.leb 0 b && okM P cz a b st B Z && et4 (fun j => okD cz a b Z (BD j) (W j)) then
    let J := jets P Sc cz a b (b+1) st N in let F := direct J in
    match al st (fin1 P Sc n1 (jc J) Z) (tube P Sc st Z) with Some [] => Some (tab4 (fun j => fin1 P Sc n1 (dc (djets P Sc cz a b (b+1) F (D j) N)) (W j))) | _ => None end
  else None.
Definition etape al h (c:eb) (D:i4->eb) : option (eb*(i4->eb)) := match pasc h c with None => None | Some c1 =>
  match pas4 al h (boite c D) D with None => None | Some D1 => let b := boite c1 D1 in Some (c1,tab4 (fun j => gpen b (D1 j))) end end.
Fixpoint trajet (hs:list (BigZ.t*BigZ.t)) (c:eb) (D:i4->eb) := match hs with [] => Some (c,D) | h::hs => match etape (alB P Sc) h c D with Some (c1,D1) => trajet hs c1 D1 | None => None end end.
(* dernier pas, temps libre s *)
Definition acc6 a b (y:eb) : eb := let A := accB P Sc cz a b y in tab (fun p o => match o with CG => lin Sc a b (-1) (mul (mul (mul (y p CG) (y p CG)) (y p CG)) (rvB P Sc y p)) 1 | _ => A p o end).
Definition fin4 (h:BigZ.t*BigZ.t) (s:bo) (k:nat) (st:eb) (D:i4->eb) : option ((i4->i5->bo)*(i5->bo)) := let (a,b) := h in let B := hauts P st in let Z := maj a b B in
  let BD := tab4 (fun j => hauts P (D j)) in let W := tab4 (fun j => majD a b Z (BD j)) in
  if BigZ.ltb 0 a && BigZ.leb 0 b && okM P cz a b st B Z && et4 (fun j => okD cz a b Z (BD j) (W j)) && oks P s then
    let J := jets P Sc cz a b (b+1) st N in let F := direct J in let y := evalB P Sc m9 d6 s (jc J) Z in
    match sgn (daireB P Sc (tubeF P Sc st Z)) with Gt => match typB P Sc y with Some q => if Nat.eqb q k then
      Some (tab4 (fun j => darrB k y (evalB P Sc m9 d6 s (dc (djets P Sc cz a b (b+1) F (D j) N)) (W j))),darrB k y (acc6 a b y)) else None | None => None end | _ => None end
  else None.
Definition finc (h:BigZ.t*BigZ.t) (s:bo) (c:eb) : option eb := let (a,b) := h in let B := hauts P c in let Z := maj a b B in
  if BigZ.ltb 0 a && BigZ.leb 0 b && okM P cz a b c B Z && oks P s then Some (evalB P Sc m90 d60 s (jc (jets P Sc cz a b (b+1) c N0)) Z) else None.
(* donnees d'une position : centre, repere (colonnes), exposants *)
Record pos := Pos { ce:i4->BigZ.t; re:i4->i4->BigZ.t; ep:i4->BigZ.t }.
End C.
Section Lien.
Variables P Sc : BigZ.t. Variable K : kon. Variable cz : pa->pa->BigZ.t. Variables (iM iD:nat) (N0:nat) (n10 m90 d60:BigZ.t) (N:nat) (n1 m9 d6:BigZ.t).
Record vol6 := Vol { v_k:nat; v_h0:BigZ.t*BigZ.t; v_hs:list (BigZ.t*BigZ.t); v_hf:BigZ.t*BigZ.t; v_s:BigZ.t; v_ls:BigZ.t; v_C:i5->i5->BigZ.t; v_I:i5->i5->BigZ.t }.
Variables (A A':pos) (V:vol6).
Definition centre6 := prep P Sc K (tab4 (fun i => ex Sc (ce A i))).
Definition large6 := prep P Sc K (tab4 (fun i => mk Sc (ce A i) (z4 (fun j => BigZ.succ (BigZ.shiftr (BigZ.abs (re A i j)) (ep A j)))))).
(* le vol entier : residu au centre, pentes de l'arrivee selon les quatre directions, pente selon s *)
Definition vol_calc : option ((i5->bo)*(i4->i5->bo)*(i5->bo)) := let x0 := centre6 in let xb := large6 in
  if prepok P Sc x0 && prepok P Sc xb && et4 (fun j => BigZ.leb 0 (ep A j)) && BigZ.leb 0 (v_ls V) && BigZ.leb (v_ls V) P then let c0 := dep6 P Sc K x0 in let iE := ipen P Sc xb in let D0 := tab4 (fun j => pen6 P Sc K xb iE (fun i => ex Sc (re A i j))) in
    match etape P Sc (ep A) cz iM iD N0 n10 N n1 (al0 P Sc) (v_h0 V) c0 D0 with None => None | Some (c1,D1) =>
    match trajet P Sc (ep A) cz iM iD N0 n10 N n1 (v_hs V) c1 D1 with None => None | Some (c,D) =>
    match finc P Sc cz iM N0 m90 d60 (v_hf V) (ex Sc (v_s V)) c, fin4 P Sc cz iM iD N m9 d6 (v_hf V) (mk Sc (v_s V) (BigZ.shiftl 1 (P-v_ls V))) (v_k V) (boite Sc (ep A) c D) D with
    | Some y0, Some (M,Ms) => let r := arrB P Sc (v_k V) y0 in Some (tabF (fun i => match i with F1 => moins Sc (r F1) (ex Sc (ce A' K1)) | F2 => moins Sc (r F2) (ex Sc (ce A' K2)) | F3 => moins Sc (r F3) (ex Sc (ce A' K3)) | F4 => moins Sc (r F4) (ex Sc (ce A' K4)) | F5 => r F5 end),M,Ms)
    | _,_ => None end end end
  else None.
(* critere : inconnues propres x1 x2 y1' y2' s, matrice C/2^kc *)
Variables (kc L kb:BigZ.t).
Definition d5 (i j:i5) := match i,j with F1,F1|F2,F2|F3,F3|F4,F4|F5,F5 => 1 | _,_ => 0 end.
Definition dx (i:i5) (j:i4) := match i,j with F1,K1|F2,K2 => 1 | _,_ => 0 end.
Definition dy (i:i5) (j:i4) := match i,j with F3,K3|F4,K4 => 1 | _,_ => 0 end.
Definition rg (k:i5) (j:i4) := match k with F1 => re A' K1 j | F2 => re A' K2 j | F3 => re A' K3 j | F4 => re A' K4 j | F5 => 0 end.
Definition dev6 (c:i5->BigZ.t) (t:BigZ.t) (T:i5->bo) := BigZ.abs (t-z5 (fun k => c k*bm (T k)))+z5 (fun k => BigZ.abs (c k)*be (T k)).
Definition ligne (M:i4->i5->bo) (Ms:i5->bo) (i:i5) : BigZ.t := let c := v_C V i in
  z4 (fun j => BigZ.shiftl (dev6 c (dx i j*BigZ.shiftl 1 (P+kc+ep A j)) (M j)) (L-ep A j))
  +z4 (fun j => BigZ.shiftl (BigZ.abs (dy i j*BigZ.shiftl 1 (P+kc+ep A' j)+z5 (fun k => c k*rg k j))) (L-ep A' j))
  +BigZ.shiftl (dev6 c (d5 i F5*BigZ.shiftl 1 (P+kc+v_ls V)) Ms) (L-v_ls V).
Definition et5 (f:i5->bool) := f F1 && f F2 && f F3 && f F4 && f F5.
(* somme de chaque ligne <= 63/64 ; avec le residu au centre <= 1 *)
Definition contracte (r0:i5->bo) (M:i4->i5->bo) (Ms:i5->bo) : bool := let un := BigZ.shiftl 1 (P+kc+L) in et5 (fun i => let l := ligne M Ms i in BigZ.leb (64*l) (63*un) && BigZ.leb (l+BigZ.shiftl (dev6 (v_C V i) 0 r0) L) un).
(* C est inversible : une matrice I/2^kb verifie |1 - I C| <= 1/2 par ligne *)
Definition inversible : bool := et5 (fun i => BigZ.leb (2*z5 (fun j => BigZ.abs (d5 i j*BigZ.shiftl 1 (kc+kb)-z5 (fun k => v_I V i k*v_C V k j)))) (BigZ.shiftl 1 (kc+kb))).
Definition lien_ok : bool := match vol_calc with Some (r0,M,Ms) => contracte r0 M Ms && inversible && (BigZ.leb 0 kc && BigZ.leb 0 kb && BigZ.leb 0 L && et4 (fun j => BigZ.leb (ep A j) L) && et4 (fun j => BigZ.leb 0 (ep A' j) && BigZ.leb (ep A' j) L) && BigZ.leb (v_ls V) L) | None => false end.
End Lien.
