(* The search. Each box is excluded, or reduced, by one linear combination of the equations ; the combination comes from Heur.v,
   and the conclusion is computed here with interval arithmetic. *)
From Coq Require Import PrimFloat Uint63 List Bool Arith ZArith NArith.
From Interval Require Import Interval.Float_full_primfloat Interval.Interval Real.Xreal Float.Basic.
Require Import Lp Heur Low.
Import ListNotations.
Open Scope nat_scope.
Open Scope iv_scope.

(* ---------- the pairs ---------- *)
Fixpoint pl (n : nat) : list (nat*nat) := match n with O => nil | S m => pl m ++ map (fun i => (i, m)) (seq 0 m) end.
Record raw := mkW { ri : nat; rj : nat; rx : I.type; ry : I.type; rw_ : I.type (* a lower bound of 1/r^3 *) }.
Definition mkraw (z : box) (q : nat*nat) : raw := let i := fst q in let j := snd q in let dx := fst (body z j) - fst (body z i) in let dy := snd (body z j) - snd (body z i) in
  let p := inv (sqr_ (ub (sq dx + sq dy))) in mkW i j dx dy (p*sq p).
Definition cbrt (x : float) : float := let f p := ((p + p + x/(p*p))/3)%float in let p := Nat.iter 40 f 2%float in (p*1.0000000001)%float.
(* an upper bound of 1/r, when the sum of the numbers 1/r^3 is at most P and w is a lower bound for this pair *)
Definition capof (P S w : I.type) : I.type := let u := P - (S - w) in let c := one (cbrt (I.upper u)) in if ipos (c*sq c - u) then c else I.whole.
Definition mkpd (nf : float) (P S : I.type) (e : raw) : pd := let c := capof P S (rw_ e) in model nf (ri e) (rj e) (rx e) (ry e) c (I.upper c).

(* ---------- the combination : one multiplier for each equation, mu >= 0 for the sum of the 1/r^3, nu for the identity of the energy, and the constraints of order ---------- *)
Record comb := mkCb { ev : list (float*float); emu : float; enu : float; eo : list (ocon*float) }.
Definition aff := (I.type*list (I.type*I.type))%type. (* C + sum (u_i x_i + t_i y_i) *)
Fixpoint addb (b : nat) (u v : I.type) (l : list (I.type*I.type)) : list (I.type*I.type) := match l, b with nil, _ => nil | c :: l, O => (fst c + u, snd c + v) :: l | c :: l, S b => c :: addb b u v l end.
Definition sgf (c : comb) (b : nat) : float*float := nth b (ev c) (0, 0)%float.
Definition depth0 := 8%nat.
(* slopes and target, from the linear model *)
Definition guess (c : comb) (p : pd) : float*float*float :=
  let vi := sgf c (pi p) in let vj := sgf c (pj p) in let axf := (fst vi - fst vj)%float in let ayf := (snd vi - snd vj)%float in
  let c0 := (axf*ex p + ayf*ey p)%float in let c1 := (ayf*ex p - axf*ey p)%float in let mf := emu c in let vf := enu c in
  let sx := (if 0 <? hx p then (c0*gx (fr p) + c1*gx (ft p) + mf*gx (fw p) + vf*gx (fu p))/hx p else 0)%float in
  let sy := (if 0 <? hy p then (c0*gy (fr p) + c1*gy (ft p) + mf*gy (fw p) + vf*gy (fu p))/hy p else 0)%float in
  let md := (c0*g0 (fr p) + c1*g0 (ft p) + mf*g0 (fw p) + vf*g0 (fu p) - sx*cx p - sy*cy p)%float in
  let er_ := (fabs c0*er (fr p) + fabs c1*er (ft p) + fabs vf*er (fu p) + fabs (mf + c0*cw (fr p) + c1*cw (ft p) + vf*cw (fu p))*er (fw p))%float in
  (sx, sy, md - 1.05*er_ - 1e-13)%float.
Definition pairpart (inn : I.type) (c : comb) (acc : aff) (p : pd) : aff :=
  let vi := sgf c (pi p) in let vj := sgf c (pj p) in let a1 := one (fst vi) - one (fst vj) in let a2 := one (snd vi) - one (snd vj) in let v := one (enu c) in
  let g := guess c p in let s1 := one (fst (fst g)) in let s2 := one (snd (fst g)) in
  let q := mkR a1 a2 (one (emu c)) v s1 s2 (ub (sqr_ (sq a1 + sq a2))) ((v + v)*inn) (cap p) in
  (fst acc + low depth0 q (snd g) (dx p) (dy p), addb (pj p) s1 s2 (addb (pi p) (- s1) (- s2) (snd acc))).
Definition opart (acc : list (I.type*I.type)) (o : ocon*float) : list (I.type*I.type) := let w := one (snd o) in
  match fst o with OY i => addb (S i) z0 w (addb i z0 (- w) acc) | OZ k => addb 1 z0 (- w) (addb k z0 (- w) acc) | OR i u v => addb 0 (- w) z0 (addb i (w*one u) (w*one v) acc) end.
(* x >= 0, for a number of the processor *)
Definition nneg (x : float) : bool := match I.sign_large (one x) with Xlt => false | Xund => false | _ => true end.
Definition okcon (n : nat) (o : ocon*float) : bool := nneg (snd o) && match fst o with
  | OY i => (1 <=? i)%nat && (S i <? n)%nat | OZ k => (1 <=? k)%nat && (S k =? n)%nat | OR i u v => (1 <=? i)%nat && (i <? n)%nat && ipos (u1 - (sq (one u) + sq (one v))) end.
Definition okcomb (n : nat) (c : comb) : bool := nneg (emu c) && (length (ev c) =? n)%nat && forallb (okcon n) (eo c).
Definition affine (P inn : I.type) (ps : list pd) (c : comb) : aff :=
  let a := fold_left (pairpart inn c) ps (- (one (emu c)*P), map (fun v => (one (fst v), one (snd v))) (ev c)) in (fst a, fold_left opart (eo c) (snd a)).
Fixpoint terms (B : list (I.type*I.type)) (z : box) : list (I.type*I.type) := match B, z with b :: B, c :: z => (fst b*fst c, snd b*snd c) :: terms B z | _, _ => nil end.
Definition total (C : I.type) (t : list (I.type*I.type)) : I.type := fold_left (fun s u => s + (fst u + snd u)) t C.
Definition excluded (P inn : I.type) (z : box) (ps : list pd) (c : comb) : bool := okcomb (length z) c && let a := affine P inn ps c in ipos (total (fst a) (terms (snd a) z)).
Definition sel (ax : bool) (x y : I.type) (c : I.type*I.type) : I.type*I.type := if ax then (fst c, y) else (x, snd c).
Fixpoint setz (b : nat) (ax : bool) (i : I.type) (l : box) : box := match l, b with nil, _ => nil | c :: l, O => sel ax i i c :: l | c :: l, S b => c :: setz b ax i l end.
(* new interval for the coordinate (b, ax) : 0 >= rest + k z *)
Definition cut (P inn : I.type) (z : box) (ps : list pd) (c : comb) (b : nat) (ax : bool) : box :=
  if okcomb (length z) c && (b <? length z)%nat then let a := affine P inn ps c in let r := - total (fst a) (setz b ax z0 (terms (snd a) z)) in let k := pick2 ax (nth b (snd a) (z0, z0)) in let i := pick2 ax (body z b) in
    if ipos k then setz b ax (I.meet i (I.lower_extent (r*inv k))) z else if ipos (- k) then setz b ax (I.meet i (I.upper_extent (r*inv k))) z else z
  else z.

(* false : the order is impossible in the box *)
Definition ordered (z : box) : bool :=
  let n := length z in let r0 := sq (ub (fst (body z 0))) in
  forallb (fun i => negb (ipos (sq (fst (body z i)) + sq (snd (body z i)) - r0))) (seq 1 (Nat.pred n)) &&
  forallb (fun i => negb (ipos (snd (body z (S i)) - snd (body z i)))) (seq 1 (Nat.pred (Nat.pred n))) && negb (ipos (- (snd (body z 1) + snd (body z (Nat.pred n))))).

(* ---------- the two sums p1, p2 on a small box ---------- *)
Definition u5_ := I.fromZ pr 5. Definition u9_ := I.fromZ pr 9.
Record four := mk4 { q1 : I.type; q2 : I.type; q3 : I.type; q4 : I.type }.
Definition per (z : box) (b : nat) : four := let u := body z b in
  fold_left (fun a j => if (b =? j)%nat then a else let v := body z j in let dx := fst v - fst u in let dy := snd v - snd u in let p := inv (sqr_ (sq dx + sq dy)) in let w := p*sq p in let x := dx*p in let y := dy*p in
    mk4 (q1 a + w) (q2 a + w*(sq x - sq y)) (q3 a + (w + w)*(x*y)) (q4 a + sq w)) (seq 0 (length z)) (mk4 z0 z0 z0 z0).
Definition small (z : box) : bool :=
  let t := map (per z) (seq 0 (length z)) in let s1 := fold_left (fun s a => s + q1 a) t z0 in
  let s2 := fold_left (fun s a => s + (u5_ * q4 a + half*(sq (q1 a) + u9_*(sq (q2 a) + sq (q3 a))))) t z0 in
  let k := I.fromZ pr (2*Z.of_nat (length z) - 3) in let p1 := k - s1 in let p2 := k - u6*s1 + s2 in let t := p1 + p1 in
  ipos (- p2) || ipos (- p1) || ipos (p2 - t*p1).

(* ---------- one step ---------- *)
(* Done : nothing left in the box ; Go z' c : all the solutions are in z', which is then cut in two if c is not None *)
Inductive act := Done | Go (z : box) (c : option (nat*bool*float)).
Definition thr := 0.75%float.
Definition mkcomb (n : nat) (os : list ocon) (y : list float) : comb :=
  let v := (fix go (k : nat) (l : list float) := match k, l with S k, a :: b :: l => ((- a)%float, (- b)%float) :: go k l | _, _ => nil end) n y in
  let r := skipn (2*n)%nat y in let m := fmax 0 (- nth 0 r 0)%float in let u := (- nth 1 r 0)%float in mkCb v m u (combine os (map (fun x => fmax 0 (- x)%float) (skipn 2 r))).
Definition influence (z : box) (ps : list pd) (b : nat) (ax : bool) : float :=
  let h := rad (pick2 ax (body z b)) in
  fsum (fun p => if Nat.eqb (pi p) b || Nat.eqb (pj p) b then let c := fun f => fabs (cw f) in ((er (fr p) + er (ft p) + er (fw p)*(1 + c (fr p) + c (ft p) + 2*c (fu p)) + 2*er (fu p))*h/(hx p + hy p + 1e-300))%float else 0%float) ps.
Definition argmax (l : list (nat*(nat*bool)*float)) : nat*(nat*bool) := fst (fold_left (fun (a x : nat*(nat*bool)*float) => if (snd a <? snd x)%float then x else a) l ((0%nat, (0%nat, false)), (-1)%float)).
Definition wide (z : box) : float := fold_left (fun m b => fmax m (fmax (rad (fst b)) (rad (snd b)))) z 0%float.
(* what the heuristics propose : a coordinate, and either one combination which should exclude the box, or two combinations which should reduce this coordinate *)
Record plan := mkPl { pb : nat; pax : bool; pex : option comb; pc1 : option comb; pc2 : option comb }.
Definition heur (P : I.type) (z : box) (ps : list pd) : plan :=
  let n := length z in let os := cons_ z in let bu := build (I.upper P) z ps os in let coords := snd bu in let b := snd (fst bu) in let A := fst (fst bu) in
  let ph := phase1 A b in let ys := fst ph in let t := snd ph in
  let inf := map (fun e : nat*(nat*bool) => (e, influence z ps (fst (snd e)) (snd (snd e)))) (combine (seq 0 (length coords)) coords) in
  let am := argmax inf in let k := Uint63.of_Z (Z.of_nat (fst am)) in let bo := fst (snd am) in let ax := snd (snd am) in
  if (1e-7 <? infeas (snd t))%float then mkPl bo ax (Some (mkcomb n os (duals 1 arti ys t))) None None else
  let t := after1 t in let t1 := phase2 k 1 t in let t2 := phase2 k (-1) t1 in
  mkPl bo ax None (if (-0.9 <? value k t1)%float then Some (mkcomb n os (duals 0 arti ys t1)) else None) (if (value k t2 <? 0.9)%float then Some (mkcomb n os (duals 0 arti ys t2)) else None).
Definition ocut (P inn : I.type) (z : box) (ps : list pd) (c : option comb) (b : nat) (ax : bool) : box := match c with Some c => cut P inn z ps c b ax | None => z end.
Definition step (P inn : I.type) (z : box) : act :=
  if negb (ordered z) then Done else
  let rs := map (mkraw z) (pl (length z)) in let S := fold_left (fun s e => s + rw_ e) rs z0 in
  if ipos (S - P) then Done else
  if (wide z <? 0.25)%float && small z then Done else
  let ps := map (mkpd (PrimFloat.div 1 (I.upper inn)) P S) rs in
  let h := heur P z ps in let i0 := pick2 (pax h) (body z (pb h)) in
  match pex h with
  | Some c => if excluded P inn z ps c then Done else Go z (Some (pb h, pax h, mid i0))
  | None => let z2 := ocut P inn (ocut P inn z ps (pc1 h) (pb h) (pax h)) ps (pc2 h) (pb h) (pax h) in
    let i := pick2 (pax h) (body z2 (pb h)) in if I.is_empty i then Done else Go z2 (if (rad i <? thr*rad i0)%float then None else Some (pb h, pax h, mid i)) end.
Definition lefth (z : box) (b : nat) (ax : bool) (t : float) : box := setz b ax (I.meet (pick2 ax (body z b)) (I.lower_extent (one t))) z.
Definition righth (z : box) (b : nat) (ax : bool) (t : float) : box := setz b ax (I.meet (pick2 ax (body z b)) (I.upper_extent (one t))) z.
Fixpoint search (fuel : nat) (P inn : I.type) (z : box) : bool :=
  match fuel with O => false | S fuel => match step P inn z with
  | Done => true
  | Go z None => search fuel P inn z
  | Go z (Some (b, ax, t)) => search fuel P inn (lefth z b ax t) && search fuel P inn (righth z b ax t)
  end end.
(* the same, counting : steps, and boxes which fail *)
Fixpoint count (fuel : nat) (P inn : I.type) (z : box) (c : N*N) : N*N :=
  match fuel with O => (fst c, N.succ (snd c)) | S fuel => let c := (N.succ (fst c), snd c) in match step P inn z with
  | Done => c
  | Go z None => count fuel P inn z c
  | Go z (Some (b, ax, t)) => count fuel P inn (righth z b ax t) (count fuel P inn (lefth z b ax t) c)
  end end.
Definition sym (R : Z) : I.type := I.join (I.fromZ pr (- R)) (I.fromZ pr R).
Definition big0 (n : nat) : box := let R := Z.of_nat (Nat.pred n) in (I.join z0 (I.fromZ pr R), z0) :: repeat (sym R, sym R) (Nat.pred n).
Definition Pn (n : nat) : I.type := I.fromZ pr (2*Z.of_nat n - 3)*half.
Definition inn_ (n : nat) : I.type := inv (I.fromZ pr (Z.of_nat n)).
