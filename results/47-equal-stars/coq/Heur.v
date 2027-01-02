(* Heuristics : how to choose the multipliers and the cuts. Nothing here has to be proved. *)
From Coq Require Import PrimFloat Uint63 List Bool Arith.
From Interval Require Import Interval.Float_full_primfloat.
Require Import Lp.
Import ListNotations.
Module I := PrimFloatIntervalFull.
Open Scope float_scope.
Set Warnings "-inexact-float".

Definition lo (i : I.type) : float := I.lower i. Definition hi (i : I.type) : float := I.upper i.
Definition mid (i : I.type) : float := (lo i + hi i)/2. Definition rad (i : I.type) : float := (hi i - lo i)/2.

(* linear model of a function on the box of a pair : g0 + gx X + gy Y + cw e + own error, |own error| <= er ; X, Y in [-1,1] *)
Record fn := mkF { g0 : float; gx : float; gy : float; er : float; cw : float }.
Record pd := mkP { pi : nat; pj : nat; dx : I.type; dy : I.type; cap : I.type; cx : float; cy : float; hx : float; hy : float; ex : float; ey : float;
  fr : fn; ft : fn; fw : fn; fu : fn }.

Definition angles : list (float*float) := let c := 0.70710678118654752 in let m := PrimFloat.opp c in [(1,0);(c,c);(0,1);(m,c);(-1,0);(m,m);(0,-1);(c,m)].
Definition grid : list (float*float) := [(-1,-1);(-1,0);(-1,1);(0,-1);(0,0);(0,1);(1,-1);(1,0);(1,1)].
Fixpoint rings (fuel : nat) (q shi cx cy hx hy : float) : list (float*float) :=
  match fuel with O => nil | S fuel => if q*q <? shi then
    fold_right (fun (u : float*float) l => let x := q*fst u - cx in let y := q*snd u - cy in if (fabs x <=? hx) && (fabs y <=? hy) then ((if 0 <? hx then x/hx else 0), (if 0 <? hy then y/hy else 0)) :: l else l)
      (rings fuel (q*1.7) shi cx cy hx hy) angles else nil end.
Record sp := mkS { sx : float; sy : float; s0 : float; s1 : float; s2 : float; s3 : float }.
Definition sample (n ex ey cx cy hx hy smin : float) (u : float*float) : sp :=
  let dx := cx + fst u*hx in let dy := cy + snd u*hy in let q := dx*dx + dy*dy in
  let '(x, y, dx, dy, q) := if q <? smin then let '(dx, dy) := if 1e-12 <? q then let f := PrimFloat.sqrt (smin/q) in (dx*f, dy*f) else (PrimFloat.sqrt smin, 0) in
       ((if 0 <? hx then (dx - cx)/hx else 0), (if 0 <? hy then (dy - cy)/hy else 0), dx, dy, smin) else (fst u, snd u, dx, dy, q) in
  let p := 1/PrimFloat.sqrt q in let w := p*p*p in mkS x y (w*(dx*ex + dy*ey)) (w*(dy*ex - dx*ey)) w (p - q/n).
Definition fsum {A} (f : A -> float) (l : list A) := fold_left (fun s x => s + f x) l 0.
Definition range {A} (f : A -> float) (l : list A) : float*float := fold_left (fun r x => let v := f x in (fmin (fst r) v, fmax (snd r) v)) l (big, - big).
Definition infl := 1.05.
Definition model (n : float) (i j : nat) (dx dy cap : I.type) (pc : float) : pd :=
  let cx := mid dx in let cy := mid dy in let hx := rad dx in let hy := rad dy in
  let r2 := cx*cx + cy*cy in let r := PrimFloat.sqrt r2 in let '(ex, ey) := if 1e-9 <? r then (cx/r, cy/r) else (1, 0) in
  let smin := 1/(pc*pc) in let lx := fmax 0 (fabs cx - hx) in let ly := fmax 0 (fabs cy - hy) in let slo := fmax smin (lx*lx + ly*ly) in
  let ux := fabs cx + hx in let uy := fabs cy + hy in let shi := ux*ux + uy*uy in
  let pts := if 4*slo <? shi then grid ++ rings 14 (PrimFloat.sqrt slo) shi cx cy hx hy else grid in
  let l := map (sample n ex ey cx cy hx hy smin) pts in let k := fsum (fun _ => 1) l in
  let mx := fsum sx l/k in let my := fsum sy l/k in let xx := fsum (fun s => sx s*sx s) l/k - mx*mx in let yy := fsum (fun s => sy s*sy s) l/k - my*my in let xy := fsum (fun s => sx s*sy s) l/k - mx*my in
  let det := xx*yy - xy*xy in
  let slope (f : sp -> float) := let m := fsum f l/k in let ax := fsum (fun s => f s*sx s) l/k - m*mx in let ay := fsum (fun s => f s*sy s) l/k - m*my in
    if (0 <? hx) && (0 <? hy) then (if 1e-9 <? det then ((ax*yy - ay*xy)/det, (ay*xx - ax*xy)/det) else (0, 0)) else if (0 <? hx) && (1e-9 <? xx) then (ax/xx, 0) else if (0 <? hy) && (1e-9 <? yy) then (0, ay/yy) else (0, 0) in
  let inf := infl*(1 + 0.3*fmax 0 (fmin 1 (PrimFloat.sqrt ((hx*hx + hy*hy)/(r2 + 1e-9))) - 0.2)) in
  let '(wa, wb) := slope s2 in let ew s := s2 s - wa*sx s - wb*sy s in let '(wl, wh) := range ew l in let w0 := (wl + wh)/2 in let wr := (wh - wl)/2*inf + 1e-13 in
  let mw := fsum ew l/k in let sw := fsum (fun s => let e := ew s - mw in e*e) l in
  let other (f : sp -> float) := let '(a, b) := slope f in let e s := f s - a*sx s - b*sy s in let c := if 1e-290 <? sw then fsum (fun s => e s*(ew s - mw)) l/sw else 0 in
    let '(l0, h0) := range (fun s => e s - c*ew s) l in mkF ((l0 + h0)/2 + c*w0) a b ((h0 - l0)/2*inf + 1e-13) c in
  mkP i j dx dy cap cx cy hx hy ex ey (other s0) (other s1) (mkF w0 wa wb wr 1) (other s3).

(* the constraints of order : linear functions of the coordinates which are <= 0 *)
Inductive ocon := OY (i : nat) | OZ (k : nat) | OR (i : nat) (u v : float).
Definition ocoef (c : ocon) (b : nat) : float*float :=
  match c with
  | OY i => if Nat.eqb b (S i) then (0, 1) else if Nat.eqb b i then (0, -1) else (0, 0)
  | OZ k => if Nat.eqb b 1 then (0, -1) else if Nat.eqb b k then (0, -1) else (0, 0)
  | OR i u v => if Nat.eqb b 0 then (-1, 0) else if Nat.eqb b i then (u, v) else (0, 0) end.
Definition box := list (I.type*I.type).
Definition amax (i : I.type) := fmax (fabs (lo i)) (fabs (hi i)).
Fixpoint oys (i : nat) (l : box) : list ocon := match l with b :: ((c :: _) as l') => (if lo (snd b) <? hi (snd c) then (OY i :: oys (S i) l') else oys (S i) l') | _ => nil end.
Fixpoint ors (x0 : float) (i : nat) (l : box) : list ocon := match l with nil => nil | b :: l => let ax := amax (fst b) in let ay := amax (snd b) in
  if x0*x0 <? ax*ax + ay*ay then let cx := mid (fst b) in let cy := mid (snd b) in let q := PrimFloat.sqrt (cx*cx + cy*cy)*1.000000000001 in (if 1e-9 <? q then OR i (cx/q) (cy/q) else OR i 1 0) :: ors x0 (S i) l else ors x0 (S i) l end.
Definition body (z : box) (i : nat) := nth i z (I.zero, I.zero).
Definition cons_ (z : box) : list ocon := let n := length z in let l := tl z in
  oys 1 l ++ (if lo (snd (body z 1)) + lo (snd (body z (Nat.pred n))) <? 0 then [OZ (Nat.pred n)] else nil) ++ ors (lo (fst (body z 0))) 1 l.

(* the columns of the linear program *)
Definition opp2 (b : bool) (x : float) := if b then - x else x.
Definition jac (p : pd) : float*float*float*float := let ix := if 0 <? hx p then 1/hx p else 0 in let iy := if 0 <? hy p then 1/hy p else 0 in
  let rx := gx (fr p)*ix in let ry := gy (fr p)*iy in let tx := gx (ft p)*ix in let ty := gy (ft p)*iy in (ex p*rx - ey p*tx, ex p*ry - ey p*ty, ey p*rx + ex p*tx, ey p*ry + ex p*ty).
Definition slp (f : fn) (p : pd) : float*float := ((if 0 <? hx p then gx f/hx p else 0), (if 0 <? hy p then gy f/hy p else 0)).
Record pj_ := mkJ { ji : nat; jj : nat; jm : float*float*float*float; jw : float*float; ju : float*float }.
Definition addl (x y : list float) := axpy (-1) x y.
Fixpoint upd2 (b : nat) (u v : float) (l : list float) : list float := match l, b with x :: y :: l, O => (x + u) :: (y + v) :: l | x :: y :: l, S b => x :: y :: upd2 b u v l | l, _ => l end.
Definition zcol (m : nat) := repeat 0 m.
(* column of the coordinate (b, ax), without the order rows : E rows, then p1, virial *)
Definition zcolumn (n : nat) (js : list pj_) (b : nat) (ax : bool) : list float :=
  let '(l, w, u) := fold_left (fun (acc : list float*float*float) j => let '(l, w, u) := acc in
     let c := if Nat.eqb (ji j) b then Some (jj j, true) else if Nat.eqb (jj j) b then Some (ji j, false) else None in
     match c with None => acc | Some (c, s) => let '(xx, xy, yx, yy) := jm j in let '(p, q) := if ax then (xy, yy) else (xx, yx) in
        let w1 := (if ax then snd else fst) (jw j) in let u1 := (if ax then snd else fst) (ju j) in
        (upd2 c p q (upd2 b (- p) (- q) l), w + opp2 s w1, u + opp2 s u1) end) js (upd2 b (if ax then 0 else 1) (if ax then 1 else 0) (zcol (2*n)%nat), 0, 0) in l ++ [w; u].
Definition ecols (n no : nat) (p : pd) : list (list float) := let t := zcol no in let z := zcol (2*n) in
  let two u v := upd2 (pi p) u v (upd2 (pj p) (- u) (- v) z) in let r := er (fr p) in let q := er (ft p) in let w := er (fw p) in let cr := cw (fr p) in let ct := cw (ft p) in
  [two (ex p*r) (ey p*r) ++ 0 :: 0 :: t; two (- ey p*q) (ex p*q) ++ 0 :: 0 :: t; two ((ex p*cr - ey p*ct)*w) ((ey p*cr + ex p*ct)*w) ++ w :: (cw (fu p)*w) :: t].
Definition pick (ax : bool) (u : float*float) := if ax then snd u else fst u.
Definition pick2 (ax : bool) (u : I.type*I.type) := if ax then snd u else fst u.
Fixpoint map2abs (s c : list float) : list float := match s, c with x :: s, y :: c => (x + fabs y) :: map2abs s c | _, _ => nil end.
(* columns, right-hand side, and the coordinate of each of the first columns *)
Definition build (P : float) (z : box) (ps : list pd) (os : list ocon) : list (list float)*list float*list (nat*bool) :=
  let n := length z in let no := length os in let js := map (fun p => mkJ (pi p) (pj p) (jac p) (slp (fw p) p) (slp (fu p) p)) ps in
  let bod := seq 0 n in
  let coords := filter (fun c : nat*bool => 0 <? rad (pick2 (snd c) (body z (fst c)))) (flat_map (fun b => [(b, false); (b, true)]) bod) in
  let zc := map (fun c : nat*bool => let h := rad (pick2 (snd c) (body z (fst c))) in map (fun x => h*x) (zcolumn n js (fst c) (snd c) ++ map (fun o => pick (snd c) (ocoef o (fst c))) os)) coords in
  let ec := flat_map (ecols n no) ps in let vc := zcol (2*n + 1)%nat ++ fsum (fun p => er (fu p)) ps :: zcol no in
  let e0 := fold_left (fun l p => let u := ex p*g0 (fr p) - ey p*g0 (ft p) in let v := ey p*g0 (fr p) + ex p*g0 (ft p) in upd2 (pi p) (- u) (- v) (upd2 (pj p) u v l)) ps (flat_map (fun b => [- mid (fst b); - mid (snd b)]) z) in
  let ob := map (fun o => fold_left (fun s b => let '(u, v) := ocoef o b in s - u*mid (fst (body z b)) - v*mid (snd (body z b))) bod 0) os in
  let b := e0 ++ (P - fsum (fun p => g0 (fw p)) ps) :: (- fsum (fun p => g0 (fu p)) ps) :: ob in
  let A := zc ++ ec ++ [vc] in
  let S := fold_left (fun s c => map2abs s c) A b in
  let rows := (2*n)%nat :: map (fun i => (2*n + 2 + i)%nat) (seq 0 no) in let m := length b in
  let '(sl, b') := fold_left (fun (acc : list (list float)*list float) r => let s := fmax 0 (nth r S 0)/2 in (setn r s (zcol m) :: fst acc, setn r (nth r (snd acc) 0 - s) (snd acc))) rows (nil, b) in
  (A ++ sl, b', coords).
