(* Calculs : series de Taylor en boules, pentes, majorants, controle des alignements. Aucune preuve ici. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Num SuiteM.
Import ListNotations. Local Open Scope bigZ_scope.
(* tables : force le calcul des 3 (ou 15) valeurs *)
Definition tab3 {T} (f:pa->T) : pa->T := let a:=f A3 in let b:=f A2 in let c:=f A1 in fun p => match p with A3=>a|A2=>b|A1=>c end.
Definition tab5 {T} (f:co->T) : co->T := let x:=f CX in let y:=f CY in let u:=f CU in let v:=f CV in let g:=f CG in fun c => match c with CX=>x|CY=>y|CU=>u|CV=>v|CG=>g end.
Definition tab {T} (f:pa->co->T) : pa->co->T := let a:=tab5 (f A3) in let b:=tab5 (f A2) in let c:=tab5 (f A1) in fun p => match p with A3=>a|A2=>b|A1=>c end.
Definition renv {T} (l:list T) := rev_append l [].
Definition z0 := Bo 0 0 1.
Definition tete (l:list bo) := match l with x::_ => x | [] => z0 end.
Definition eb := pa->co->bo.
(* les poids ne sont connus qu'a 2^-ME pres : les coefficients entiers cz p q approchent les vrais *)
Definition ME := 90.
Section Calcul.
Variables P Sc : BigZ.t.
Variable cz : pa->pa->BigZ.t.
Notation dot := (dot P Sc). Notation plus := (plus Sc). Notation mul := (mul P Sc).
Section Pas.
Variables a b b1 : BigZ.t.   (* h = a/2^b , b1 = b+1 *)
Definition mh (x:bo) := BigZ.abs (bm x)+be x.
Definition cmb (p:pa) (w:pa->bo) k := elarg Sc (comb Sc a b1 (cz p A3) (cz p A2) (cz p A1) (w A3) (w A2) (w A1) k) (BigZ.succ (BigZ.shiftr (a*(mh (w A3)+mh (w A2)+mh (w A1))) (b1+ME))).
Record jet := Jt { jc:pa->co->list bo; jg2:pa->list bo; jcu:pa->list bo; jpr:pa->list bo }.
Definition jstep (J:jet) (k:BigZ.t) : jet :=
  let r := tab (fun p c => match c with CU|CV => [] | _ => renv (jc J p c) end) in
  let g2 := tab3 (fun p => dot (jc J p CG) (r p CG)::jg2 J p) in
  let cu := tab3 (fun p => dot (g2 p) (r p CG)::jcu J p) in
  let pr := tab3 (fun p => plus (dot (jc J p CU) (r p CX)) (dot (jc J p CV) (r p CY))::jpr J p) in
  let ax := tab3 (fun p => dot (cu p) (r p CX)) in let ay := tab3 (fun p => dot (cu p) (r p CY)) in
  let dg := tab3 (fun p => dot (cu p) (renv (pr p))) in
  Jt (tab (fun p c => (match c with CX => lin Sc a b 1 (tete (jc J p CU)) k | CY => lin Sc a b 1 (tete (jc J p CV)) k | CU => cmb p ax k | CV => cmb p ay k | CG => lin Sc a b (-1) (dg p) k end)::jc J p c)) g2 cu pr.
Fixpoint jloop (n:nat) (k:BigZ.t) (J:jet) := match n with O => J | S n => jloop n (BigZ.succ k) (jstep J k) end.
Definition jets (st:eb) n := jloop n 1 (Jt (tab (fun p c => [st p c])) (fun _ => []) (fun _ => []) (fun _ => [])).
(* pentes : listes directes completes des valeurs, listes inversees des pentes *)
Record djet := Dj { dc:pa->co->list bo; dg2:pa->list bo; dcu:pa->list bo; dpr:pa->list bo }.
Record fwd := Fw { fc:pa->co->list bo; fg2:pa->list bo; fcu:pa->list bo; fpr:pa->list bo }.
Definition direct (J:jet) := Fw (tab (fun p c => renv (jc J p c))) (tab3 (fun p => renv (jg2 J p))) (tab3 (fun p => renv (jcu J p))) (tab3 (fun p => renv (jpr J p))).
Variable F:fwd.
Definition dstep (K:djet) (k:BigZ.t) : djet :=
  let d2 := tab3 (fun p => (let t := dot (dc K p CG) (fc F p CG) in plus t t)::dg2 K p) in
  let du := tab3 (fun p => plus (dot (d2 p) (fc F p CG)) (dot (dc K p CG) (fg2 F p))::dcu K p) in
  let dp := tab3 (fun p => plus (plus (dot (dc K p CU) (fc F p CX)) (dot (dc K p CX) (fc F p CU))) (plus (dot (dc K p CV) (fc F p CY)) (dot (dc K p CY) (fc F p CV)))::dpr K p) in
  let ax := tab3 (fun p => plus (dot (du p) (fc F p CX)) (dot (dc K p CX) (fcu F p))) in
  let ay := tab3 (fun p => plus (dot (du p) (fc F p CY)) (dot (dc K p CY) (fcu F p))) in
  let dg := tab3 (fun p => plus (dot (du p) (fpr F p)) (dot (dp p) (fcu F p))) in
  Dj (tab (fun p c => (match c with CX => lin Sc a b 1 (tete (dc K p CU)) k | CY => lin Sc a b 1 (tete (dc K p CV)) k | CU => cmb p ax k | CV => cmb p ay k | CG => lin Sc a b (-1) (dg p) k end)::dc K p c)) d2 du dp.
Fixpoint dloop (n:nat) (k:BigZ.t) (K:djet) := match n with O => K | S n => dloop n (BigZ.succ k) (dstep K k) end.
Definition djets (D:eb) n := dloop n 1 (Dj (tab (fun p c => [D p c])) (fun _ => []) (fun _ => []) (fun _ => [])).
(* majorants *)
Definition mz := pa->co->BigZ.t.
Definition hs2 p (w:pa->BigZ.t) := BigZ.succ (BigZ.shiftr (BigZ.abs (cz p A3)*w A3+BigZ.abs (cz p A2)*w A2+BigZ.abs (cz p A1)*w A1) 1)+BigZ.succ (BigZ.shiftr (w A3+w A2+w A1) ME).
End Pas.
Definition rhs (a b:BigZ.t) (B Z:mz) : mz :=
  let c := tab3 (fun p => mq (mq (Z p CG) (Z p CG)) (Z p CG)) in
  let xc := tab3 (fun p => mq (Z p CX) (c p)) in let yc := tab3 (fun p => mq (Z p CY) (c p)) in
  tab (fun p o => B p o+hk a b (match o with CX => Z p CU | CY => Z p CV | CU => hs2 p xc | CV => hs2 p yc | CG => mq (mq (Z p CX) (Z p CU)+mq (Z p CY) (Z p CV)) (c p) end)).
Definition rhsD (a b:BigZ.t) (Z B W:mz) : mz :=
  let g2 := tab3 (fun p => mq (Z p CG) (Z p CG)) in let c := tab3 (fun p => mq (g2 p) (Z p CG)) in let e := tab3 (fun p => 3*mq (g2 p) (W p CG)) in
  let q := tab3 (fun p => mq (Z p CX) (Z p CU)+mq (Z p CY) (Z p CV)) in
  let f := tab3 (fun p => mq (Z p CX) (W p CU)+mq (Z p CU) (W p CX)+(mq (Z p CY) (W p CV)+mq (Z p CV) (W p CY))) in
  let xc := tab3 (fun p => mq (Z p CX) (e p)+mq (c p) (W p CX)) in let yc := tab3 (fun p => mq (Z p CY) (e p)+mq (c p) (W p CY)) in
  tab (fun p o => B p o+hk a b (match o with CX => W p CU | CY => W p CV | CU => hs2 p xc | CV => hs2 p yc | CG => mq (q p) (e p)+mq (c p) (f p) end)).
Definition gonfle (B:mz) : mz := tab (fun p c => B p c+BigZ.shiftr (B p c) 6+8).
Fixpoint iterm n (f:mz->mz) (Z:mz) := match n with O => Z | S n => iterm n f (f Z) end.
Definition major (a b:BigZ.t) (B:mz) := let Bg := gonfle B in iterm 24 (rhs (65*a) (b+6) Bg) Bg.
Definition majorD (a b:BigZ.t) (Z B:mz) := let Bg := gonfle B in iterm 80 (rhsD (65*a) (b+6) Z Bg) Bg.
Definition le5 (x y:co->BigZ.t) := BigZ.leb (x CX) (y CX) && BigZ.leb (x CY) (y CY) && BigZ.leb (x CU) (y CU) && BigZ.leb (x CV) (y CV) && BigZ.leb (x CG) (y CG).
Definition le15 (x y:mz) := le5 (x A3) (y A3) && le5 (x A2) (y A2) && le5 (x A1) (y A1).
Definition bas (x:bo) := BigZ.shiftr (bm x-be x) (P-40).
Definition okM (a b:BigZ.t) (st:eb) (B Z:mz) := let t p := BigZ.leb (Z p CG) (2*bas (st p CG)) in le15 (rhs a b B Z) Z && le15 (fun _ _ => 0) Z && (t A3 && t A2 && t A1).
Definition okD (a b:BigZ.t) (Z B W:mz) := le15 (rhsD a b Z B W) W && le15 (fun _ _ => 0) W.
Definition hauts (st:eb) : mz := tab (fun p c => haut P (st p c)).
(* valeur en s=1, reste compris ; n1 = 3(N+1) *)
Definition fin1 (n1:BigZ.t) (L:pa->co->list bo) (Z:mz) : eb := tab (fun p c => elarg Sc (som Sc (L p c) 0 0) (BigZ.succ (BigZ.shiftr (BigZ.shiftl (Z p c) (P-40)) n1))).
(* encadrement sur tout le pas ; |s|<=1 : rayon (Z-|x0|)/8 *)
Definition tube (st:eb) (Z:mz) : eb := tab (fun p c => elarg Sc (st p c) (BigZ.succ (BigZ.shiftr (BigZ.shiftl (Z p c) (P-40)-BigZ.abs (bm (st p c))+be (st p c)) 3))).
Definition tubeF (st:eb) (Z:mz) : eb := tab (fun p c => elarg Sc (st p c) (BigZ.succ (BigZ.shiftr (9*(BigZ.shiftl (Z p c) (P-40)-BigZ.abs (bm (st p c))+be (st p c))) 6))).
Definition moins x y := plus x (opp y).
Definition aireB (y:eb) := moins (mul (y A3 CX) (y A2 CY)) (mul (y A3 CY) (y A2 CX)).
Definition daireB (y:eb) := moins (plus (mul (y A3 CU) (y A2 CY)) (mul (y A3 CX) (y A2 CV))) (plus (mul (y A3 CV) (y A2 CX)) (mul (y A3 CY) (y A2 CU))).
Definition psB (y:eb) p q := plus (mul (y p CX) (y q CX)) (mul (y p CY) (y q CY)).
Definition sgn (x:bo) : comparison := if BigZ.ltb (be x) (bm x) then Gt else if BigZ.ltb (be x) (-bm x) then Lt else Eq.
Definition typB (y:eb) : option nat := match sgn (psB y A3 A2) with Gt => Some 1%nat | _ => match sgn (psB y A2 A1) with Lt => Some 2%nat | _ => match sgn (psB y A3 A1) with Lt => Some 3%nat | _ => None end end end.
(* alignements pendant un pas : aucun, ou un seul de type connu *)
Definition alB (st st1 T:eb) : option (list nat) := match sgn (aireB T) with Eq => match sgn (daireB T) with Eq => None | _ => match sgn (aireB st), sgn (aireB st1) with Gt,Gt | Lt,Lt => Some [] | Gt,Lt | Lt,Gt => match typB T with Some k => Some [k] | None => None end | _,_ => None end end | _ => Some [] end.
(* premier pas : l'aire part de 0 et varie dans un seul sens *)
Definition al0 (st st1 T:eb) : option (list nat) := match sgn (daireB T) with Eq => None | _ => Some [] end.
(* un pas sans pentes *)
Definition pas1 (N:nat) (n1:BigZ.t) (h:BigZ.t*BigZ.t) (st:eb) : option eb := let (a,b) := h in let B := hauts st in let Z := major a b B in
  if BigZ.ltb 0 a && BigZ.leb 0 b && okM a b st B Z then Some (fin1 n1 (jc (jets a b (b+1) st N)) Z) else None.
Fixpoint suite1 N n1 (l:list (BigZ.t*BigZ.t)) st := match l with [] => Some st | h::l => match pas1 N n1 h st with Some s => suite1 N n1 l s | None => None end end.
(* un pas avec deux pentes et les alignements *)
Record et2 := E2 { ev:eb; e1:eb; e2:eb }.
Definition pas2 (al:eb->eb->eb->option (list nat)) (N:nat) (n1:BigZ.t) (h:BigZ.t*BigZ.t) (E:et2) : option (et2*list nat) := let (a,b) := h in let st := ev E in let B := hauts st in let Z := major a b B in
  let B1 := hauts (e1 E) in let W1 := majorD a b Z B1 in let B2 := hauts (e2 E) in let W2 := majorD a b Z B2 in
  if BigZ.ltb 0 a && BigZ.leb 0 b && okM a b st B Z && okD a b Z B1 W1 && okD a b Z B2 W2 then
    let J := jets a b (b+1) st N in let F := direct J in let st1 := fin1 n1 (jc J) Z in
    match al st st1 (tube st Z) with None => None | Some l => Some (E2 st1 (fin1 n1 (dc (djets a b (b+1) F (e1 E) N)) W1) (fin1 n1 (dc (djets a b (b+1) F (e2 E) N)) W2),l) end
  else None.
Fixpoint suite2 N n1 (l:list (BigZ.t*BigZ.t)) E (k:list nat) := match l with [] => Some (E,k) | h::l => match pas2 alB N n1 h E with Some (E',k') => suite2 N n1 l E' (k++k') | None => None end end.
End Calcul.
(* tables des masses : m3=1 et m3=1/2 *)
Definition czS p q := match p,q with A3,A3 => -4 | A3,A2 => 2 | A3,A1 => -2 | A2,A3 => 2 | A2,A2 => -4 | A2,A1 => -2 | A1,A3 => -2 | A1,A2 => -2 | A1,A1 => -4 end.
Definition czD p q := match p,q with A3,A3 => -3 | A3,A2 => 2 | A3,A1 => -2 | A2,A3 => 1 | A2,A2 => -4 | A2,A1 => -1 | A1,A3 => -2 | A1,A2 => -2 | A1,A1 => -3 end.
