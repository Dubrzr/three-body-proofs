(* Les deux bouts du calcul : etat initial (et ses pentes) ; dernier pas, conditions d'arrivee, matrice de Newton. Definitions seulement. *)
From Coq Require Import Reals ZArith List Bool. From Bignums Require Import BigZ. Require Import Num SuiteM CodeM EtatM PointM.
Import ListNotations.
(* etat initial : q3=(-lam,0), q1=(lam x,0), q2=(lam,0), vitesses verticales v, -(1+x)v/2, (x-1)v/(2mu) *)
Definition dep (lam mu x v:R) : etat := (fun p c => match p,c with
 | A3,CX => lam*(1+x) | A3,CV => ((2*mu+1)*v-x*v)/(2*mu) | A3,CG => /(lam*(1+x))
 | A2,CX => lam*(1-x) | A2,CV => (-(x*v)-3*v)/2 | A2,CG => /(lam*(1-x))
 | A1,CX => lam*2 | A1,CV => ((2*mu+1)*v-x*v)/(2*mu)+(-(x*v)-3*v)/2 | A1,CG => /(lam*2) | _,_ => 0 end)%R.
(* conditions d'arrivee : trois corps alignes, vitesses relatives perpendiculaires a la droite *)
Definition rv (y:etat) p := (y p CX*y p CU+y p CY*y p CV)%R.
Definition phi (y:etat) (k:tr) : R := match k with I1 => (y A3 CX*y A2 CY-y A3 CY*y A2 CX)%R | I2 => rv y A3 | I3 => rv y A2 end.
Local Open Scope bigZ_scope.
Section B.
Variables P Sc : BigZ.t.
Notation mul := (mul P Sc). Notation plus := (plus Sc). Notation moins := (moins Sc).
Definition un1 := mk Sc (BigZ.shiftl 1 P) 0.
Definition invb (B:bo) := let q := BigZ.shiftl 1 (2*P)/bm B in mk Sc q ((q+1)*be B/(bm B-be B)+2).
Definition posb (B:bo) := BigZ.ltb (be B) (bm B).
Variables lx m3b : BigZ.t.   (* lam = 2^-lx , m3b = 2 mu *)
Definition uxB (X:bo) := lin Sc 1 lx 1 (plus un1 X) 1.
Definition wxB (X:bo) := lin Sc 1 lx 1 (moins un1 X) 1.
Definition zxB := lin Sc 1 lx 2 un1 1.
Definition depB (X V:bo) : eb := let ux := uxB X in let wx := wxB X in let zx := zxB in let xv := mul X V in
  let uv := comb Sc 1 0 (m3b+1) (-1) 0 V xv z0 m3b in let wv := comb Sc 1 0 (-1) (-3) 0 xv V z0 2 in let zv := plus uv wv in
  let a := invb ux in let b := invb wx in let c := invb zx in
  tab (fun p co => match p,co with A3,CX=>ux | A3,CV=>uv | A3,CG=>a | A2,CX=>wx|A2,CV=>wv|A2,CG=>b|A1,CX=>zx|A1,CV=>zv|A1,CG=>c|_,_=>z0 end).
Definition okdep (X:bo) := posb (uxB X) && posb (wxB X) && posb zxB.
Definition dxB (st:eb) (V:bo) : eb := let la := lin Sc 1 lx 1 un1 1 in let a := lin Sc 1 0 (-1) V m3b in let b := lin Sc 1 0 (-1) V 2 in let g3 := st A3 CG in let g2 := st A2 CG in
  tab (fun p co => match p,co with A3,CX=>la | A3,CV=>a | A3,CG=>opp (mul la (mul g3 g3)) | A2,CX=>opp la | A2,CV=>b | A2,CG=>mul la (mul g2 g2) | A1,CV=>plus a b | _,_=>z0 end).
Definition dvB (X:bo) : eb := let a := comb Sc 1 0 (m3b+1) (-1) 0 un1 X z0 m3b in let b := comb Sc 1 0 (-1) (-3) 0 X un1 z0 2 in
  tab (fun p co => match p,co with A3,CV=>a | A2,CV=>b | A1,CV=>plus a b | _,_=>z0 end).
Definition d1B (rn rb:BigZ.t) (Dx Dv:eb) : eb := tab (fun p co => plus (Dx p co) (lin Sc rn rb (-1) (Dv p co) 1)).
(* nombre dyadique m0/2^P0 arrondi a P bits *)
Definition dya (P0 m0:BigZ.t) := mk Sc (BigZ.shiftr m0 (P0-P)) 1.
(* signe de l'energie : 2(2+mu)*2*E = 2 w'^2+m3b(u'^2+z'^2) - 2(4+m3b)/r12 - (4+m3b)m3b(1/r13+1/r23) *)
Definition enB (st:eb) := let s x := mul x x in moins (comb Sc 1 0 2 m3b m3b (s (st A2 CV)) (s (st A3 CV)) (s (st A1 CV)) 1) (comb Sc 1 0 (2*(4+m3b)) ((4+m3b)*m3b) ((4+m3b)*m3b) (st A2 CG) (st A3 CG) (st A1 CG) 1).
(* dernier pas *)
Definition evalB (m9 d6:BigZ.t) (s:bo) (L:pa->co->list bo) (Z:mz) : eb := tab (fun p c => elarg Sc (horn P Sc (tl (L p c)) s (tete (L p c))) (BigZ.succ (BigZ.shiftr (BigZ.shiftl (Z p c) (P-40)*m9) d6))).
Definition rvB (y:eb) p := plus (mul (y p CX) (y p CU)) (mul (y p CY) (y p CV)).
Definition phiB (y:eb) (k:tr) : bo := match k with I1 => aireB P Sc y | I2 => rvB y A3 | I3 => rvB y A2 end.
Definition drB (y D:eb) p := plus (plus (mul (D p CX) (y p CU)) (mul (y p CX) (D p CU))) (plus (mul (D p CY) (y p CV)) (mul (y p CY) (D p CV))).
Definition dphiB (y D:eb) (k:tr) : bo := match k with
 | I1 => moins (plus (mul (D A3 CX) (y A2 CY)) (mul (y A3 CX) (D A2 CY))) (plus (mul (D A3 CY) (y A2 CX)) (mul (y A3 CY) (D A2 CX)))
 | I2 => drB y D A3 | I3 => drB y D A2 end.
Variable cz : pa->pa->BigZ.t.
Definition accB (a b:BigZ.t) (y:eb) : eb := let c := tab3 (fun p => mul (mul (y p CG) (y p CG)) (y p CG)) in let ax := tab3 (fun p => mul (y p CX) (c p)) in let ay := tab3 (fun p => mul (y p CY) (c p)) in
  tab (fun p co => match co with CX => lin Sc a b 1 (y p CU) 1 | CY => lin Sc a b 1 (y p CV) 1 | CU => cmb Sc cz a (b+1) p ax 1 | CV => cmb Sc cz a (b+1) p ay 1 | CG => z0 end).
Variables (N:nat) (m9 d6:BigZ.t).
Definition oks (s:bo) := BigZ.ltb (be s) (bm s) && BigZ.leb (8*(bm s+be s)) (BigZ.shiftl 9 P).
(* centre : valeurs seules *)
Definition finC (h:BigZ.t*BigZ.t) (s:bo) (st:eb) : option eb := let (a,b) := h in let B := hauts P st in let Z := major cz a b B in
  if BigZ.ltb 0 a && BigZ.leb 0 b && okM P cz a b st B Z && oks s then Some (evalB m9 d6 s (jc (jets P Sc cz a b (b+1) st N)) Z) else None.
(* boite : valeurs, pentes, type du dernier alignement *)
Definition finB (h:BigZ.t*BigZ.t) (s:bo) (E:et2) : option ((tr->tr->bo)*nat) := let (a,b) := h in let st := CodeM.ev E in let B := hauts P st in let Z := major cz a b B in
  let B1 := hauts P (e1 E) in let W1 := majorD cz a b Z B1 in let B2 := hauts P (e2 E) in let W2 := majorD cz a b Z B2 in
  if BigZ.ltb 0 a && BigZ.leb 0 b && okM P cz a b st B Z && okD cz a b Z B1 W1 && okD cz a b Z B2 W2 && oks s then
    let J := jets P Sc cz a b (b+1) st N in let F := direct J in let y := evalB m9 d6 s (jc J) Z in
    let D1 := evalB m9 d6 s (dc (djets P Sc cz a b (b+1) F (e1 E) N)) W1 in let D2 := evalB m9 d6 s (dc (djets P Sc cz a b (b+1) F (e2 E) N)) W2 in let D3 := accB a b y in
    match sgn (daireB P Sc (tubeF P Sc st Z)) with Eq => None | _ => match typB P Sc y with None => None | Some k => Some (fun k j => match j with I1 => dphiB y D1 k | I2 => dphiB y D2 k | I3 => dphiB y D3 k end,k) end end
  else None.
End B.
(* matrice de Newton : c i k / 2^kc ; rayons 2^-la i *)
Section M.
Variables (kc:BigZ.t) (c:tr->tr->BigZ.t) (la:tr->BigZ.t).
Definition s3z (f:tr->BigZ.t) := f I1+f I2+f I3.
Definition dev P (M:tr->tr->bo) i j := BigZ.abs ((match i,j with I1,I1|I2,I2|I3,I3 => BigZ.shiftl 1 (P+kc) | _,_ => 0 end)-s3z (fun k => c i k*bm (M k j)))+s3z (fun k => BigZ.abs (c i k)*be (M k j)).
Definition okC P M := let t i := (BigZ.leb 0 (la i-la I1+64) && BigZ.leb 0 (la i-la I2+64) && BigZ.leb 0 (la i-la I3+64)) && BigZ.leb (2*s3z (fun j => BigZ.shiftl (dev P M i j) (la i-la j+64))) (BigZ.shiftl 1 (P+kc+64)) in t I1 && t I2 && t I3.
(* valeur au centre : somme |c| |phi| <= 2^-la/2 *)
Definition ok0 P0 (f:tr->bo) := let t i := BigZ.leb 0 (P0+kc-la i) && BigZ.leb (2*s3z (fun k => BigZ.abs (c i k)*(BigZ.abs (bm (f k))+be (f k)))) (BigZ.shiftl 1 (P0+kc-la i)) in t I1 && t I2 && t I3.
Definition detz := c I1 I1*(c I2 I2*c I3 I3-c I2 I3*c I3 I2)-c I1 I2*(c I2 I1*c I3 I3-c I2 I3*c I3 I1)+c I1 I3*(c I2 I1*c I3 I2-c I2 I2*c I3 I1).
End M.
