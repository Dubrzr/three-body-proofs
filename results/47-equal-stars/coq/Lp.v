(* A linear program, solved with the floating-point numbers of the processor. Nothing here has to be proved :
   the result is a list of multipliers, which are checked afterwards with interval arithmetic (file Prog.v). *)
From Coq Require Import PrimFloat Uint63 List Bool Arith.
Import ListNotations.
Open Scope float_scope.

Definition fabs := PrimFloat.abs.
Definition fmax (a b : float) := if a <? b then b else a.
Definition fmin (a b : float) := if a <? b then a else b.
Definition big := 1e30.

(* a column of the tableau : a variable which is at 0, between 0 and U *)
Record col := mkC { id : int; sg : float; U : float; d : float; a : list float }.
Record bas := mkB { be : float; bid : int; bsg : float; bU : float }.

Fixpoint best (l : list col) (m : float) (b : option col) : option col :=
  match l with nil => b | c :: l => if d c <? m then (if 0 <? U c then best l (d c) (Some c) else best l m b) else best l m b end.
(* ratio test : step, row, goes to its upper bound, pivot *)
Fixpoint ratio (al : list float) (bs : list bas) (i : nat) (t : float) (r : option nat) (up : bool) (pv : float) : float * option nat * bool * float :=
  match al, bs with
  | x :: al, b :: bs =>
    if 1e-9 <? x then let q := be b/x in if (q <? t - 1e-13) || ((q <=? t + 1e-13) && (fabs pv <? x) && match r with Some _ => true | None => false end) then ratio al bs (S i) q (Some i) false x else ratio al bs (S i) t r up pv
    else if (x <? -1e-9) && (bU b <? 1e29) then let q := (be b - bU b)/x in if (q <? t - 1e-13) || ((q <=? t + 1e-13) && (fabs pv <? - x) && match r with Some _ => true | None => false end) then ratio al bs (S i) q (Some i) true x else ratio al bs (S i) t r up pv
    else ratio al bs (S i) t r up pv
  | _, _ => (t, r, up, pv)
  end.
Fixpoint axpy (f : float) (x y : list float) : list float := match x, y with u :: x, v :: y => (u - f*v) :: axpy f x y | _, _ => nil end.
Fixpoint setn (i : nat) (v : float) (l : list float) : list float := match l, i with nil, _ => nil | _ :: l, O => v :: l | u :: l, S i => u :: setn i v l end.
Fixpoint setb (i : nat) (v : bas) (l : list bas) : list bas := match l, i with nil, _ => nil | _ :: l, O => v :: l | u :: l, S i => u :: setb i v l end.
Fixpoint subb (t : float) (x : list float) (l : list bas) : list bas := match x, l with u :: x, b :: l => mkB (be b - u*t) (bid b) (bsg b) (bU b) :: subb t x l | _, _ => nil end.
Definition repl (e : int) (n : col) (f : col -> col) (l : list col) : list col := map (fun c => if Uint63.eqb (id c) e then n else f c) l.
Definition dfb := mkB 0 0%uint63 1 big.

Fixpoint simplex (fuel : nat) (cs : list col) (bs : list bas) : list col * list bas :=
  match fuel with O => (cs, bs) | S fuel =>
  match best cs (-1e-9) None with
  | None => (cs, bs)
  | Some e =>
    let '(t0, r, up, p) := ratio (a e) bs 0 (U e) None false 0 in
    let t := fmax t0 0 in
    match r with
    | None => simplex fuel (repl (id e) (mkC (id e) (- sg e) (U e) (- d e) (map PrimFloat.opp (a e))) (fun c => c) cs) (subb (U e) (a e) bs)
    | Some r =>
      let b := nth r bs dfb in
      let al2 := setn r (p - 1) (a e) in
      let s := if up then -1 else 1 in
      let n := mkC (bid b) (s*bsg b) (bU b) (- s*d e/p) (setn r (s/p) (map (fun x => - s*x/p) (a e))) in
      simplex fuel (repl (id e) n (fun c => let f := nth r (a c) 0/p in if f =? 0 then c else mkC (id c) (sg c) (U c) (d c - d e*f) (axpy f (a c) al2)) cs)
        (setb r (mkB t (id e) (sg e) (U e)) (subb t (a e) bs))
    end
  end end.

Definition arti := 1000%uint63.
Definition isart (i : int) := Uint63.leb arti i.
(* columns A (each variable between -1 and 1), right-hand side b *)
Fixpoint dot (x y : list float) : float := match x, y with u :: x, v :: y => u*v + dot x y | _, _ => 0 end.
Fixpoint start (cs : list (list float)) (res : list float) : list float * list float :=
  match cs with nil => (nil, res) | c :: cs => let s := if 0 <? dot c res then 1 else -1 in let '(st, r) := start cs (axpy s res c) in (s :: st, r) end.
Definition sum (l : list float) := fold_left PrimFloat.add l 0.
Fixpoint mul2 (k : float) (x y : list float) : list float := match x, y with u :: x, v :: y => k*(u*v) :: mul2 k x y | _, _ => nil end.
Fixpoint mkcols (j : int) (cs : list (list float)) (st ys : list float) : list col :=
  match cs, st with c :: cs, s :: st => let v := mul2 (- s) c ys in mkC j (- s) 2 (- sum v) v :: mkcols (Uint63.add j 1%uint63) cs st ys | _, _ => nil end.
Fixpoint mkbas (i : int) (r : list float) : list bas := match r with nil => nil | x :: r => mkB (fabs x) i 1 big :: mkbas (Uint63.add i 1%uint63) r end.
Definition lpfuel := 300%nat.
Definition phase1 (A : list (list float)) (b : list float) : list float * (list col * list bas) :=
  let '(st, res) := start A b in let ys := map (fun x => if x <? 0 then -1 else 1) res in (ys, simplex lpfuel (mkcols 0%uint63 A st ys) (mkbas arti res)).
Definition infeas (bs : list bas) : float := fold_left (fun s b => if isart (bid b) then s + be b else s) bs 0.
Definition after1 (t : list col * list bas) : list col * list bas :=
  (map (fun c => if isart (id c) then mkC (id c) (sg c) 0 (d c) (a c) else c) (fst t), map (fun b => if isart (bid b) then mkB (be b) (bid b) (bsg b) 0 else b) (snd t)).
Fixpoint findb (k : int) (i : nat) (bs : list bas) : option (nat * bas) := match bs with nil => None | b :: bs => if Uint63.eqb (bid b) k then Some (i, b) else findb k (S i) bs end.
(* minimum of s * (variable k) *)
Definition phase2 (k : int) (s : float) (t : list col * list bas) : list col * list bas :=
  let cs := match findb k 0 (snd t) with
    | Some (i, b) => let g := - s*bsg b in map (fun c => mkC (id c) (sg c) (U c) (g*nth i (a c) 0) (a c)) (fst t)
    | None => map (fun c => mkC (id c) (sg c) (U c) (if Uint63.eqb (id c) k then s*sg c else 0) (a c)) (fst t) end in
  simplex lpfuel cs (snd t).
Fixpoint findc (k : int) (cs : list col) : option col := match cs with nil => None | c :: cs => if Uint63.eqb (id c) k then Some c else findc k cs end.
Definition value (k : int) (t : list col * list bas) : float :=
  match findc k (fst t) with Some c => - sg c | None => match findb k 0 (snd t) with Some (_, b) => bsg b*(be b - 1) | None => 0 end end.
(* the multipliers of the rows ; ph = 1 in the first phase, 0 in the second *)
Fixpoint duals (ph : float) (i : int) (ys : list float) (t : list col * list bas) : list float :=
  match ys with nil => nil | s :: ys => (match findc i (fst t) with Some c => s*(ph - d c) | None => s*ph end) :: duals ph (Uint63.add i 1%uint63) ys t end.
