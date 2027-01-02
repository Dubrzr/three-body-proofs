(* Interval arithmetic and Taylor forms of degree 2, in one, two and three variables h in [-1,1].
   A form encloses a real x when x = a0 + a1 h + a2 h^2 + ... + r, with each coefficient in its interval. *)
From Coq Require Import Reals ZArith Lra Lia Bool List.
From Interval Require Import Real.Xreal Interval.Interval Interval.Float_full Interval.Float_full_primfloat Float.Basic Float.Sig.
Import ListNotations.
Module I := PrimFloatIntervalFull.
Module F := I.F.
Open Scope R_scope.

Ltac sp := repeat match goal with |- _ /\ _ => split end.
Definition pr : F.precision := F.PtoP 53.
Definition has (i : I.type) (x : R) : Prop := contains (I.convert i) (Xreal x).
Notation "a [+] b" := (I.add pr a b) (at level 50, left associativity).
Notation "a [-] b" := (I.sub pr a b) (at level 50, left associativity).
Notation "a [*] b" := (I.mul pr a b) (at level 40, left associativity).

Lemma has_add i j x y : has i x -> has j y -> has (i [+] j) (x+y).
Proof. intros; exact (I.add_correct pr i j (Xreal x) (Xreal y) H H0). Qed.
Lemma has_sub i j x y : has i x -> has j y -> has (i [-] j) (x-y).
Proof. intros; exact (I.sub_correct pr i j (Xreal x) (Xreal y) H H0). Qed.
Lemma has_mul i j x y : has i x -> has j y -> has (i [*] j) (x*y).
Proof. intros; exact (I.mul_correct pr i j (Xreal x) (Xreal y) H H0). Qed.
Lemma has_neg i x : has i x -> has (I.neg i) (-x).
Proof. intros; exact (I.neg_correct i (Xreal x) H). Qed.
Lemma has_abs i x : has i x -> has (I.abs i) (Rabs x).
Proof. intros; exact (I.abs_correct i (Xreal x) H). Qed.
Definition iz (z : Z) : I.type := I.fromZ pr z.
Lemma has_Z z : has (iz z) (IZR z).
Proof. exact (I.fromZ_correct pr z). Qed.
Lemma has_inv i x : x <> 0 -> has i x -> has (I.inv pr i) (/x).
Proof.
intros Hx H. generalize (I.inv_correct pr i (Xreal x) H). unfold has, Xinv, Xinv'. simpl.
case is_zero_spec; intros; [contradiction|assumption].
Qed.
Definition fr (a b : Z) := I.div pr (iz a) (iz b).
Lemma has_fr a b : IZR b <> 0 -> has (fr a b) (IZR a / IZR b).
Proof.
intros H. generalize (I.div_correct pr _ _ _ _ (has_Z a) (has_Z b)). unfold fr, has, Xdiv, Xdiv'.
case is_zero_spec; intros; [contradiction|assumption].
Qed.
Definition seg (a b : Z) := I.join (iz a) (iz b).
Lemma has_seg a b x : IZR a <= x <= IZR b -> has (seg a b) x.
Proof.
intros K. apply (contains_connected (I.convert (seg a b)) (IZR a) (IZR b)); [| |exact K];
apply I.join_correct; [left|right]; apply has_Z.
Qed.
Definition ipos (i : I.type) : bool := match I.sign_strict i with Xgt => true | _ => false end.
Lemma ipos_ok i x : ipos i = true -> has i x -> 0 < x.
Proof.
unfold ipos; intros H Hx. generalize (I.sign_strict_correct i). destruct (I.sign_strict i); try discriminate.
intros K. destruct (K _ Hx) as [_ L]. exact L.
Qed.
Definition ineg0 (i : I.type) : bool := match I.sign_large i with Xlt => true | Xeq => true | _ => false end.
Lemma ineg0_ok i x : ineg0 i = true -> has i x -> x <= 0.
Proof.
unfold ineg0; intros H Hx. generalize (I.sign_large_correct i). destruct (I.sign_large i); try discriminate; intros K.
- generalize (K _ Hx). intros Q. injection Q. intros; lra.
- destruct (K _ Hx) as [_ L]. exact L.
Qed.

Definition i0 := iz 0. Definition i1 := iz 1.
Lemma h0 : has i0 0. Proof. exact (has_Z 0). Qed.
Lemma h1 : has i1 1. Proof. exact (has_Z 1). Qed.
Definition m11 := seg (-1) 1. Definition m01 := seg 0 1.
Definition sy (i : I.type) := i [*] m11. Definition po (i : I.type) := i [*] m01.
Lemma has_sy i x h : -1 <= h <= 1 -> has i x -> has (sy i) (x*h).
Proof. intros H K. apply has_mul; [exact K|apply has_seg; lra]. Qed.
Lemma sq01 h : -1 <= h <= 1 -> 0 <= h*h <= 1. Proof. intros; nra. Qed.
Lemma pr11 h k : -1 <= h <= 1 -> -1 <= k <= 1 -> -1 <= h*k <= 1. Proof. intros; nra. Qed.
Lemma has_po i x h : -1 <= h <= 1 -> has i x -> has (po i) (x*(h*h)).
Proof. intros H K. apply has_mul; [exact K|apply has_seg; apply sq01; exact H]. Qed.

(* one variable *)
Record U := mkU { ua : I.type; ub : I.type; uc : I.type; ur : I.type }.
Definition relU (h x : R) (u : U) : Prop := exists a b c r, has (ua u) a /\ has (ub u) b /\ has (uc u) c /\ has (ur u) r /\ x = a + b*h + c*(h*h) + r.
Definition uadd (u v : U) := mkU (ua u [+] ua v) (ub u [+] ub v) (uc u [+] uc v) (ur u [+] ur v).
Definition usub (u v : U) := mkU (ua u [-] ua v) (ub u [-] ub v) (uc u [-] uc v) (ur u [-] ur v).
Definition uscl (k : I.type) (u : U) := mkU (k [*] ua u) (k [*] ub u) (k [*] uc u) (k [*] ur u).
Definition ucst (k : I.type) := mkU k i0 i0 i0.
Definition uaddc (k : I.type) (u : U) := mkU (k [+] ua u) (ub u) (uc u) (ur u).
Definition umul (u v : U) :=
  let lu := sy (ub u) in let lv := sy (ub v) in let qu := po (uc u) in let qv := po (uc v) in let t := lv [+] qv in
  mkU (ua u [*] ua v) (ua u [*] ub v [+] ub u [*] ua v) (ua u [*] uc v [+] ub u [*] ub v [+] uc u [*] ua v)
      (lu [*] qv [+] qu [*] t [+] ur u [*] (ua v [+] t [+] ur v) [+] (ua u [+] lu [+] qu) [*] ur v).

Lemma relU_add h x y u v : relU h x u -> relU h y v -> relU h (x+y) (uadd u v).
Proof. intros (a&b&c&r&A&B&C&D&->) (a'&b'&c'&r'&A'&B'&C'&D'&->). exists (a+a'),(b+b'),(c+c'),(r+r'). sp; try (apply has_add; assumption). ring. Qed.
Lemma relU_sub h x y u v : relU h x u -> relU h y v -> relU h (x-y) (usub u v).
Proof. intros (a&b&c&r&A&B&C&D&->) (a'&b'&c'&r'&A'&B'&C'&D'&->). exists (a-a'),(b-b'),(c-c'),(r-r'). sp; try (apply has_sub; assumption). ring. Qed.
Lemma relU_scl h k x i u : has i k -> relU h x u -> relU h (k*x) (uscl i u).
Proof. intros K (a&b&c&r&A&B&C&D&->). exists (k*a),(k*b),(k*c),(k*r). sp; try (apply has_mul; assumption). ring. Qed.
Lemma relU_cst h k i : has i k -> relU h k (ucst i).
Proof. intros K. exists k,0,0,0. sp; try exact h0; try exact K. ring. Qed.
Lemma relU_addc h k x i u : has i k -> relU h x u -> relU h (k+x) (uaddc i u).
Proof. intros K (a&b&c&r&A&B&C&D&->). exists (k+a),b,c,r. sp; try assumption. now apply has_add. ring. Qed.
Lemma relU_mul h x y u v : -1 <= h <= 1 -> relU h x u -> relU h y v -> relU h (x*y) (umul u v).
Proof.
intros H (a&b&c&r&A&B&C&D&->) (a'&b'&c'&r'&A'&B'&C'&D'&->).
assert (L := has_sy _ _ _ H B). assert (L' := has_sy _ _ _ H B'). assert (Q := has_po _ _ _ H C). assert (Q' := has_po _ _ _ H C').
exists (a*a'), (a*b'+b*a'), (a*c'+b*b'+c*a'), ((b*h)*(c'*(h*h)) + (c*(h*h))*(b'*h+c'*(h*h)) + r*(a'+(b'*h+c'*(h*h))+r') + (a+b*h+c*(h*h))*r').
unfold umul; cbv zeta; simpl. sp; repeat first [assumption | apply has_add | apply has_mul]. ring.
Qed.

(* s = m + w h, and its inverse *)
Definition usd (m w : I.type) := mkU m w i0 i0.
Lemma relU_sd h m w im iw : has im m -> has iw w -> relU h (m+w*h) (usd im iw).
Proof. intros A B. exists m,w,0,0. sp; try assumption; try exact h0. ring. Qed.
Definition uinv (m w : I.type) :=
  let k := I.inv pr m in let e := w [*] k in let e2 := e [*] e in
  mkU k (I.neg (e [*] k)) (e2 [*] k) (I.neg (sy (e2 [*] e) [*] I.inv pr (m [+] sy w))).
Lemma relU_inv h m w im iw : -1 <= h <= 1 -> m <> 0 -> m+w*h <> 0 -> has im m -> has iw w -> relU h (/(m+w*h)) (uinv im iw).
Proof.
intros H Hm Hs A B. assert (K := has_inv _ _ Hm A). assert (E := has_mul _ _ _ _ B K). assert (S := has_inv _ _ Hs (has_add _ _ _ _ A (has_sy _ _ _ H B))).
exists (/m), (-(w*/m*/m)), (w*/m*(w*/m)*/m), (-((w*/m*(w*/m)*(w*/m))*(h*(h*h))*/(m+w*h))).
unfold uinv; cbv zeta; simpl. sp.
- exact K.
- apply has_neg, has_mul; assumption.
- repeat (apply has_mul; try assumption).
- apply has_neg, has_mul; [|exact S]. apply has_sy; [apply pr11; [exact H|generalize (sq01 h H); lra]|]. repeat (apply has_mul; try assumption).
- field. split; assumption.
Qed.

(* two variables *)
Record B := mkB { b0 : I.type; b1 : I.type; b2 : I.type; b3 : I.type; b4 : I.type; b5 : I.type; br : I.type }.
Definition relB (h k x : R) (b : B) : Prop := exists a0 a1 a2 a3 a4 a5 r, has (b0 b) a0 /\ has (b1 b) a1 /\ has (b2 b) a2 /\ has (b3 b) a3 /\ has (b4 b) a4 /\ has (b5 b) a5 /\ has (br b) r /\
  x = a0 + a1*h + a2*k + a3*(h*h) + a4*(k*k) + a5*(h*k) + r.
Definition bprod (u v : U) : B :=
  let lu := sy (ub u) in let lv := sy (ub v) in let qu := po (uc u) in let qv := po (uc v) in let t := lv [+] qv in
  mkB (ua u [*] ua v) (ub u [*] ua v) (ua u [*] ub v) (uc u [*] ua v) (ua u [*] uc v) (ub u [*] ub v)
      (lu [*] qv [+] qu [*] t [+] ur u [*] (ua v [+] t [+] ur v) [+] (ua u [+] lu [+] qu) [*] ur v).
Definition badd (x y : B) := mkB (b0 x [+] b0 y) (b1 x [+] b1 y) (b2 x [+] b2 y) (b3 x [+] b3 y) (b4 x [+] b4 y) (b5 x [+] b5 y) (br x [+] br y).
Definition bzero := mkB i0 i0 i0 i0 i0 i0 i0.
Lemma relB_prod h k x y u v : -1 <= h <= 1 -> -1 <= k <= 1 -> relU h x u -> relU k y v -> relB h k (x*y) (bprod u v).
Proof.
intros H H' (a&b&c&r&A&B&C&D&->) (a'&b'&c'&r'&A'&B'&C'&D'&->).
assert (L := has_sy _ _ _ H B). assert (L' := has_sy _ _ _ H' B'). assert (Q := has_po _ _ _ H C). assert (Q' := has_po _ _ _ H' C').
exists (a*a'), (b*a'), (a*b'), (c*a'), (a*c'), (b*b'), ((b*h)*(c'*(k*k)) + (c*(h*h))*(b'*k+c'*(k*k)) + r*(a'+(b'*k+c'*(k*k))+r') + (a+b*h+c*(h*h))*r').
unfold bprod; cbv zeta; simpl. sp; repeat first [assumption | apply has_add | apply has_mul]. ring.
Qed.
Lemma relB_add h k x y u v : relB h k x u -> relB h k y v -> relB h k (x+y) (badd u v).
Proof.
intros (a0&a1&a2&a3&a4&a5&r&A0&A1&A2&A3&A4&A5&R&->) (a0'&a1'&a2'&a3'&a4'&a5'&r'&A0'&A1'&A2'&A3'&A4'&A5'&R'&->).
exists (a0+a0'),(a1+a1'),(a2+a2'),(a3+a3'),(a4+a4'),(a5+a5'),(r+r'). sp; try (apply has_add; assumption). ring.
Qed.
Lemma relB_zero h k : relB h k 0 bzero.
Proof. exists 0,0,0,0,0,0,0. sp; try exact h0. ring. Qed.

(* three variables *)
Record T := mkT { t0 : I.type; t1 : I.type; t2 : I.type; t3 : I.type; t4 : I.type; t5 : I.type; t6 : I.type; t7 : I.type; t8 : I.type; t9 : I.type; tr : I.type }.
Section Three.
Variables h k l : R.
Definition poly (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 r : R) := a0 + a1*h + a2*k + a3*l + a4*(h*h) + a5*(k*k) + a6*(l*l) + a7*(h*k) + a8*(h*l) + a9*(k*l) + r.
Definition relT (x : R) (t : T) : Prop := exists a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 r,
  has (t0 t) a0 /\ has (t1 t) a1 /\ has (t2 t) a2 /\ has (t3 t) a3 /\ has (t4 t) a4 /\ has (t5 t) a5 /\ has (t6 t) a6 /\ has (t7 t) a7 /\ has (t8 t) a8 /\ has (t9 t) a9 /\ has (tr t) r /\
  x = poly a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 r.
Hypothesis (H : -1 <= h <= 1) (K : -1 <= k <= 1) (L : -1 <= l <= 1).

Definition tadd (x y : T) := mkT (t0 x [+] t0 y) (t1 x [+] t1 y) (t2 x [+] t2 y) (t3 x [+] t3 y) (t4 x [+] t4 y) (t5 x [+] t5 y) (t6 x [+] t6 y) (t7 x [+] t7 y) (t8 x [+] t8 y) (t9 x [+] t9 y) (tr x [+] tr y).
Definition tsub (x y : T) := mkT (t0 x [-] t0 y) (t1 x [-] t1 y) (t2 x [-] t2 y) (t3 x [-] t3 y) (t4 x [-] t4 y) (t5 x [-] t5 y) (t6 x [-] t6 y) (t7 x [-] t7 y) (t8 x [-] t8 y) (t9 x [-] t9 y) (tr x [-] tr y).
Definition tscl (i : I.type) (x : T) := mkT (i [*] t0 x) (i [*] t1 x) (i [*] t2 x) (i [*] t3 x) (i [*] t4 x) (i [*] t5 x) (i [*] t6 x) (i [*] t7 x) (i [*] t8 x) (i [*] t9 x) (i [*] tr x).
Definition tl_ (x : T) := sy (t1 x) [+] sy (t2 x) [+] sy (t3 x).
Definition tq_ (x : T) := po (t4 x) [+] po (t5 x) [+] po (t6 x) [+] sy (t7 x) [+] sy (t8 x) [+] sy (t9 x).
(* product, the linear and quadratic parts of the first factor being given *)
Definition tmulg (lx qx : I.type) (x y : T) :=
  let ly := tl_ y in let qy := tq_ y in let s := ly [+] qy in let a := t0 x in let b := t0 y in
  mkT (a [*] b) (a [*] t1 y [+] t1 x [*] b) (a [*] t2 y [+] t2 x [*] b) (a [*] t3 y [+] t3 x [*] b)
      (a [*] t4 y [+] t4 x [*] b [+] t1 x [*] t1 y) (a [*] t5 y [+] t5 x [*] b [+] t2 x [*] t2 y) (a [*] t6 y [+] t6 x [*] b [+] t3 x [*] t3 y)
      (a [*] t7 y [+] t7 x [*] b [+] (t1 x [*] t2 y [+] t2 x [*] t1 y)) (a [*] t8 y [+] t8 x [*] b [+] (t1 x [*] t3 y [+] t3 x [*] t1 y)) (a [*] t9 y [+] t9 x [*] b [+] (t2 x [*] t3 y [+] t3 x [*] t2 y))
      (lx [*] qy [+] qx [*] s [+] tr x [*] (b [+] s [+] tr y) [+] (a [+] lx [+] qx) [*] tr y).
Definition tmul (x y : T) := tmulg (tl_ x) (tq_ x) x y.

Ltac open11 := intros (a0&a1&a2&a3&a4&a5&a6&a7&a8&a9&r&A0&A1&A2&A3&A4&A5&A6&A7&A8&A9&R0&->).
Lemma relT_add x y u v : relT x u -> relT y v -> relT (x+y) (tadd u v).
Proof.
open11. intros (a0'&a1'&a2'&a3'&a4'&a5'&a6'&a7'&a8'&a9'&r'&A0'&A1'&A2'&A3'&A4'&A5'&A6'&A7'&A8'&A9'&R'&->).
exists (a0+a0'),(a1+a1'),(a2+a2'),(a3+a3'),(a4+a4'),(a5+a5'),(a6+a6'),(a7+a7'),(a8+a8'),(a9+a9'),(r+r'). sp; try (apply has_add; assumption). unfold poly; ring.
Qed.
Lemma relT_sub x y u v : relT x u -> relT y v -> relT (x-y) (tsub u v).
Proof.
open11. intros (a0'&a1'&a2'&a3'&a4'&a5'&a6'&a7'&a8'&a9'&r'&A0'&A1'&A2'&A3'&A4'&A5'&A6'&A7'&A8'&A9'&R'&->).
exists (a0-a0'),(a1-a1'),(a2-a2'),(a3-a3'),(a4-a4'),(a5-a5'),(a6-a6'),(a7-a7'),(a8-a8'),(a9-a9'),(r-r'). sp; try (apply has_sub; assumption). unfold poly; ring.
Qed.
Lemma relT_scl i c x u : has i c -> relT x u -> relT (c*x) (tscl i u).
Proof.
intros C. open11. exists (c*a0),(c*a1),(c*a2),(c*a3),(c*a4),(c*a5),(c*a6),(c*a7),(c*a8),(c*a9),(c*r). sp; try (apply has_mul; assumption). unfold poly; ring.
Qed.
Lemma relT_mul x y u v : relT x u -> relT y v -> relT (x*y) (tmul u v).
Proof.
open11. intros (a0'&a1'&a2'&a3'&a4'&a5'&a6'&a7'&a8'&a9'&r'&A0'&A1'&A2'&A3'&A4'&A5'&A6'&A7'&A8'&A9'&R'&->).
set (lx := a1*h+a2*k+a3*l). set (ly := a1'*h+a2'*k+a3'*l).
set (qx := a4*(h*h)+a5*(k*k)+a6*(l*l)+a7*(h*k)+a8*(h*l)+a9*(k*l)). set (qy := a4'*(h*h)+a5'*(k*k)+a6'*(l*l)+a7'*(h*k)+a8'*(h*l)+a9'*(k*l)).
assert (P1 := pr11 _ _ H K). assert (P2 := pr11 _ _ H L). assert (P3 := pr11 _ _ K L).
assert (LX : has (tl_ u) lx) by (unfold tl_, lx; repeat first [assumption|apply has_add|apply has_sy]).
assert (LY : has (tl_ v) ly) by (unfold tl_, ly; repeat first [assumption|apply has_add|apply has_sy]).
assert (QX : has (tq_ u) qx) by (unfold tq_, qx; repeat first [assumption|apply has_add|apply has_po|apply has_sy]).
assert (QY : has (tq_ v) qy) by (unfold tq_, qy; repeat first [assumption|apply has_add|apply has_po|apply has_sy]).
exists (a0*a0'), (a0*a1'+a1*a0'), (a0*a2'+a2*a0'), (a0*a3'+a3*a0'), (a0*a4'+a4*a0'+a1*a1'), (a0*a5'+a5*a0'+a2*a2'), (a0*a6'+a6*a0'+a3*a3'),
  (a0*a7'+a7*a0'+(a1*a2'+a2*a1')), (a0*a8'+a8*a0'+(a1*a3'+a3*a1')), (a0*a9'+a9*a0'+(a2*a3'+a3*a2')), (lx*qy+qx*(ly+qy)+r*(a0'+(ly+qy)+r')+(a0+lx+qx)*r').
unfold tmul, tmulg; cbv zeta; simpl. sp; repeat first [assumption | apply has_add | apply has_mul]. unfold poly, lx, ly, qx, qy; ring.
Qed.
Definition tcst (i : I.type) := mkT i i0 i0 i0 i0 i0 i0 i0 i0 i0 i0.
Lemma relT_cst i c : has i c -> relT c (tcst i).
Proof. intros C. exists c,0,0,0,0,0,0,0,0,0,0. sp; try exact h0; try exact C. unfold poly; ring. Qed.

(* three univariate parts ; the forms in two variables, placed on the pairs (0,1), (1,2), (0,2) *)
Definition tu3 (u v w : U) := mkT (ua u [+] ua v [+] ua w) (ub u) (ub v) (ub w) (uc u) (uc v) (uc w) i0 i0 i0 (ur u [+] ur v [+] ur w).
Lemma relT_u3 x y z u v w : relU h x u -> relU k y v -> relU l z w -> relT (x+y+z) (tu3 u v w).
Proof.
intros (a&b&c&r&A&B&C&D&->) (a'&b'&c'&r'&A'&B'&C'&D'&->) (a''&b''&c''&r''&A''&B''&C''&D''&->).
exists (a+a'+a''),b,b',b'',c,c',c'',0,0,0,(r+r'+r''). sp; try exact h0; try (repeat apply has_add; assumption); try assumption. unfold poly; ring.
Qed.
Definition e01 (b : B) := mkT (b0 b) (b1 b) (b2 b) i0 (b3 b) (b4 b) i0 (b5 b) i0 i0 (br b).
Definition e12 (b : B) := mkT (b0 b) i0 (b1 b) (b2 b) i0 (b3 b) (b4 b) i0 i0 (b5 b) (br b).
Definition e02 (b : B) := mkT (b0 b) (b1 b) i0 (b2 b) (b3 b) i0 (b4 b) i0 (b5 b) i0 (br b).
Ltac open7 := intros (a0&a1&a2&a3&a4&a5&r&A0&A1&A2&A3&A4&A5&R0&->).
Lemma relT_01 x b : relB h k x b -> relT x (e01 b).
Proof. open7. exists a0,a1,a2,0,a3,a4,0,a5,0,0,r. sp; try exact h0; try assumption. unfold poly; ring. Qed.
Lemma relT_12 x b : relB k l x b -> relT x (e12 b).
Proof. open7. exists a0,0,a1,a2,0,a3,a4,0,0,a5,r. sp; try exact h0; try assumption. unfold poly; ring. Qed.
Lemma relT_02 x b : relB h l x b -> relT x (e02 b).
Proof. open7. exists a0,a1,0,a2,a3,0,a4,0,a5,0,r. sp; try exact h0; try assumption. unfold poly; ring. Qed.

(* lower bound of b h + a h^2 on [-1,1] *)
Definition qmin (b a : I.type) : I.type :=
  if ipos (a [+] a [-] I.abs b) then I.neg (b [*] b [*] I.inv pr (iz 4 [*] a)) else sy b [+] po a.
Lemma qmin_ok ib ia b a z : -1 <= z <= 1 -> has ib b -> has ia a -> exists j, has (qmin ib ia) j /\ j <= b*z + a*(z*z).
Proof.
intros Z Hb Ha. unfold qmin. case_eq (ipos (ia [+] ia [-] I.abs ib)); intros E.
- assert (Q := ipos_ok _ _ E (has_sub _ _ _ _ (has_add _ _ _ _ Ha Ha) (has_abs _ _ Hb))). assert (0 < a) by (generalize (Rabs_pos b); lra).
  exists (-(b*b*/(4*a))). split.
  + apply has_neg, has_mul; [now apply has_mul|]. apply has_inv; [lra|]. apply has_mul; [exact (has_Z 4)|exact Ha].
  + assert (0 <= a*(z+b/(2*a))*(z+b/(2*a))) by (rewrite Rmult_assoc; apply Rmult_le_pos; [lra|apply Rle_0_sqr]).
    replace (b*z+a*(z*z)) with (a*(z+b/(2*a))*(z+b/(2*a)) + -(b*b*/(4*a))) by (field; lra). lra.
- exists (b*z+a*(z*z)). split; [apply has_add; [now apply has_sy|now apply has_po]|lra].
Qed.
Definition tpos (t : T) : bool :=
  ipos (t0 t [+] qmin (t1 t) (t4 t) [+] qmin (t2 t) (t5 t) [+] qmin (t3 t) (t6 t) [+] (sy (t7 t) [+] sy (t8 t) [+] sy (t9 t)) [+] tr t).
Lemma tpos_ok x t : tpos t = true -> relT x t -> 0 < x.
Proof.
intros P. open11. destruct (qmin_ok _ _ _ _ _ H A1 A4) as (j1&J1&L1). destruct (qmin_ok _ _ _ _ _ K A2 A5) as (j2&J2&L2). destruct (qmin_ok _ _ _ _ _ L A3 A6) as (j3&J3&L3).
assert (P1 := pr11 _ _ H K). assert (P2 := pr11 _ _ H L). assert (P3 := pr11 _ _ K L).
assert (Q : 0 < a0 + j1 + j2 + j3 + (a7*(h*k)+a8*(h*l)+a9*(k*l)) + r).
{ apply (ipos_ok _ _ P). repeat first [assumption|apply has_add|apply has_sy]. }
unfold poly; lra.
Qed.
(* the same, when g = (m0+m1-m2) + w0 h + w1 k - w2 l >= 0 is known : f is replaced by f + (a3/w2) g, with a3 <= 0 *)
Definition tneg3 (mm w0 w1 w2 : I.type) (t : T) : T :=
  let c := t3 t [*] I.inv pr w2 in mkT (t0 t [+] c [*] mm) (t1 t [+] c [*] w0) (t2 t [+] c [*] w1) i0 (t4 t) (t5 t) (t6 t) (t7 t) (t8 t) (t9 t) (tr t).
Lemma tneg3_ok x t mm m w0 w1 w2 v0 v1 v2 : has mm m -> has w0 v0 -> has w1 v1 -> has w2 v2 -> 0 < v2 -> 0 <= m + v0*h + v1*k - v2*l ->
  ineg0 (t3 t) = true -> tpos (tneg3 mm w0 w1 w2 t) = true -> relT x t -> 0 < x.
Proof.
intros M W0 W1 W2 V G N P. open11. assert (N3 := ineg0_ok _ _ N A3).
assert (C := has_mul _ _ _ _ A3 (has_inv _ _ (Rgt_not_eq _ _ V) W2)). set (c := a3*/v2) in *.
assert (Cn : c <= 0). { unfold c. assert (0 < /v2) by (apply Rinv_0_lt_compat; exact V). nra. }
assert (Q : 0 < poly (a0+c*m) (a1+c*v0) (a2+c*v1) 0 a4 a5 a6 a7 a8 a9 r).
{ apply (tpos_ok _ _ P). exists (a0+c*m),(a1+c*v0),(a2+c*v1),0,a4,a5,a6,a7,a8,a9,r. unfold tneg3; cbv zeta; simpl. sp; repeat first [assumption|exact h0|reflexivity|apply has_add|apply has_mul]. }
assert (E : a3 = c*v2) by (unfold c; field; lra). unfold poly in *. rewrite E.
assert (Z : 0 <= (-c)*(m + v0*h + v1*k - v2*l)) by (apply Rmult_le_pos; lra). lra.
Qed.
End Three.
