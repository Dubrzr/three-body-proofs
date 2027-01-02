(* Interval arithmetic with slopes : f(p)-f(c) = s0 (p0-c0) + ... + s3 (p3-c3), with s_i in an interval.
   The rules are algebraic identities, so that no derivative is needed. *)
From Coq Require Import Reals ZArith Lra Bool.
From Interval Require Import Real.Xreal Interval.Interval Interval.Float_full Interval.Float_full_primfloat Float.Basic Float.Sig.
Module I := PrimFloatIntervalFull.
Module F := I.F.
Open Scope R_scope.

Definition pr : F.precision := F.PtoP 53.
Definition has (i : I.type) (x : R) : Prop := contains (I.convert i) (Xreal x).

Lemma has_add i j x y : has i x -> has j y -> has (I.add pr i j) (x+y).
Proof. intros; exact (I.add_correct pr i j (Xreal x) (Xreal y) H H0). Qed.
Lemma has_sub i j x y : has i x -> has j y -> has (I.sub pr i j) (x-y).
Proof. intros; exact (I.sub_correct pr i j (Xreal x) (Xreal y) H H0). Qed.
Lemma has_mul i j x y : has i x -> has j y -> has (I.mul pr i j) (x*y).
Proof. intros; exact (I.mul_correct pr i j (Xreal x) (Xreal y) H H0). Qed.
Lemma has_neg i x : has i x -> has (I.neg i) (-x).
Proof. intros; exact (I.neg_correct i (Xreal x) H). Qed.
Lemma has_sqr i x : has i x -> has (I.sqr pr i) (x*x).
Proof. intros; exact (I.sqr_correct pr i (Xreal x) H). Qed.
Lemma has_Z z : has (I.fromZ pr z) (IZR z).
Proof. exact (I.fromZ_correct pr z). Qed.
Lemma has_inv i x : 0 < x -> has i x -> has (I.inv pr i) (/x).
Proof.
intros Hx H. generalize (I.inv_correct pr i (Xreal x) H). unfold has, Xinv, Xinv'. simpl.
case is_zero_spec; intros; [lra|assumption].
Qed.
Lemma has_sqrt i x : 0 <= x -> has i x -> has (I.sqrt pr i) (sqrt x).
Proof.
intros Hx H. generalize (I.sqrt_correct pr i (Xreal x) H). unfold has, Xsqrt, Xsqrt'. simpl.
try (case is_negative_spec; intros; [lra|assumption]); auto.
Qed.

Record T := mkT { val : I.type; cen : I.type; d0 : I.type; d1 : I.type; d2 : I.type; d3 : I.type }.

Section Rel.
Variables p0 p1 p2 p3 c0 c1 c2 c3 : R.
Definition rel (a b : R) (t : T) : Prop :=
  has (val t) a /\ has (cen t) b /\ exists u0 u1 u2 u3,
  has (d0 t) u0 /\ has (d1 t) u1 /\ has (d2 t) u2 /\ has (d3 t) u3 /\
  a - b = u0*(p0-c0) + u1*(p1-c1) + u2*(p2-c2) + u3*(p3-c3).

Definition tadd (x y : T) := mkT (I.add pr (val x) (val y)) (I.add pr (cen x) (cen y))
  (I.add pr (d0 x) (d0 y)) (I.add pr (d1 x) (d1 y)) (I.add pr (d2 x) (d2 y)) (I.add pr (d3 x) (d3 y)).
Definition tsub (x y : T) := mkT (I.sub pr (val x) (val y)) (I.sub pr (cen x) (cen y))
  (I.sub pr (d0 x) (d0 y)) (I.sub pr (d1 x) (d1 y)) (I.sub pr (d2 x) (d2 y)) (I.sub pr (d3 x) (d3 y)).
Definition tmul (x y : T) := let k u v := I.add pr (I.mul pr (val x) v) (I.mul pr (cen y) u) in
  mkT (I.mul pr (val x) (val y)) (I.mul pr (cen x) (cen y)) (k (d0 x) (d0 y)) (k (d1 x) (d1 y)) (k (d2 x) (d2 y)) (k (d3 x) (d3 y)).
Definition tsqr (x : T) := let m := I.add pr (val x) (cen x) in
  mkT (I.sqr pr (val x)) (I.sqr pr (cen x)) (I.mul pr m (d0 x)) (I.mul pr m (d1 x)) (I.mul pr m (d2 x)) (I.mul pr m (d3 x)).
Definition tcst (z : Z) := let i := I.fromZ pr z in let o := I.fromZ pr 0 in mkT i i o o o o.
Definition tscal (z : Z) (x : T) := let i := I.fromZ pr z in
  mkT (I.mul pr i (val x)) (I.mul pr i (cen x)) (I.mul pr i (d0 x)) (I.mul pr i (d1 x)) (I.mul pr i (d2 x)) (I.mul pr i (d3 x)).
Definition tinv (x : T) := let a := I.inv pr (val x) in let b := I.inv pr (cen x) in let m := I.neg (I.mul pr a b) in
  mkT a b (I.mul pr m (d0 x)) (I.mul pr m (d1 x)) (I.mul pr m (d2 x)) (I.mul pr m (d3 x)).
Definition tsqrt (x : T) := let a := I.sqrt pr (val x) in let b := I.sqrt pr (cen x) in let m := I.inv pr (I.add pr a b) in
  mkT a b (I.mul pr m (d0 x)) (I.mul pr m (d1 x)) (I.mul pr m (d2 x)) (I.mul pr m (d3 x)).

Ltac dd := intros; repeat match goal with H : rel _ _ _ |- _ => destruct H as (?&?&?&?&?&?&?&?&?&?&?) end.

Lemma rel_add a b x a' b' y : rel a b x -> rel a' b' y -> rel (a+a') (b+b') (tadd x y).
Proof. dd. split; [|split]; [now apply has_add|now apply has_add|]. do 4 eexists. repeat split; try (apply has_add; eassumption). lra. Qed.
Lemma rel_sub a b x a' b' y : rel a b x -> rel a' b' y -> rel (a-a') (b-b') (tsub x y).
Proof. dd. split; [|split]; [now apply has_sub|now apply has_sub|]. do 4 eexists. repeat split; try (apply has_sub; eassumption). lra. Qed.
Lemma rel_mul a b x a' b' y : rel a b x -> rel a' b' y -> rel (a*a') (b*b') (tmul x y).
Proof.
dd. split; [|split]; [now apply has_mul|now apply has_mul|]. do 4 eexists. repeat split; try (apply has_add; apply has_mul; eassumption).
replace (a*a'-b*b') with (a*(a'-b')+b'*(a-b)) by ring.
match goal with H : a - b = _, K : a' - b' = _ |- _ => rewrite H, K end. ring.
Qed.
Lemma rel_sqr a b x : rel a b x -> rel (a*a) (b*b) (tsqr x).
Proof.
dd. split; [|split]; [now apply has_sqr|now apply has_sqr|]. do 4 eexists. repeat split; try (apply has_mul; [apply has_add; eassumption|eassumption]).
replace (a*a-b*b) with ((a+b)*(a-b)) by ring. match goal with H : a - b = _ |- _ => rewrite H end. ring.
Qed.
Lemma rel_cst z : rel (IZR z) (IZR z) (tcst z).
Proof. split; [|split]; [apply has_Z|apply has_Z|]. exists 0,0,0,0. repeat split; try apply (has_Z 0). ring. Qed.
Lemma rel_scal z a b x : rel a b x -> rel (IZR z * a) (IZR z * b) (tscal z x).
Proof.
dd. split; [|split]; [apply has_mul; [apply has_Z|assumption]|apply has_mul; [apply has_Z|assumption]|]. do 4 eexists.
repeat split; try (apply has_mul; [apply has_Z|eassumption]).
replace (IZR z*a-IZR z*b) with (IZR z*(a-b)) by ring. match goal with H : a - b = _ |- _ => rewrite H end. ring.
Qed.
Lemma rel_inv a b x : 0 < a -> 0 < b -> rel a b x -> rel (/a) (/b) (tinv x).
Proof.
dd. assert (Ia := has_inv _ _ H H1). assert (Ib := has_inv _ _ H0 H2). split; [|split]; [assumption|assumption|]. do 4 eexists.
repeat split; try (apply has_mul; [apply has_neg, has_mul; eassumption|eassumption]).
replace (/a-/b) with (-(/a*/b)*(a-b)) by (field; lra). match goal with H : a - b = _ |- _ => rewrite H end. ring.
Qed.
Lemma rel_sqrt a b x : 0 < a -> 0 < b -> rel a b x -> rel (sqrt a) (sqrt b) (tsqrt x).
Proof.
dd. assert (Ia := has_sqrt _ _ (Rlt_le _ _ H) H1). assert (Ib := has_sqrt _ _ (Rlt_le _ _ H0) H2).
assert (Pa := sqrt_lt_R0 _ H). assert (Pb := sqrt_lt_R0 _ H0).
assert (Im : has (I.inv pr (I.add pr (I.sqrt pr (val x)) (I.sqrt pr (cen x)))) (/(sqrt a+sqrt b))) by (apply has_inv; [lra|now apply has_add]).
split; [|split]; [assumption|assumption|]. do 4 eexists.
repeat split; try (apply has_mul; [exact Im|eassumption]).
replace (sqrt a-sqrt b) with (/(sqrt a+sqrt b)*(a-b)); [match goal with H : a - b = _ |- _ => rewrite H end; ring|].
assert (Ha := sqrt_def a (Rlt_le _ _ H)). assert (Hb := sqrt_def b (Rlt_le _ _ H0)).
replace (a-b) with (sqrt a*sqrt a-sqrt b*sqrt b) by (rewrite Ha, Hb; reflexivity). field. lra.
Qed.
Lemma rel_let (f g : R -> R) (h : T -> T) a b x : rel a b x -> (forall a b x, rel a b x -> rel (f a) (g b) (h x)) -> rel (let z := a in f z) (let z := b in g z) (let z := x in h z).
Proof. intros H K; exact (K _ _ _ H). Qed.
End Rel.
