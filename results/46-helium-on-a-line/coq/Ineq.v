(* The inequality Q(e,t,u,w) <= -3/100 for 0<=e<=1/2, 0<=t, t^2<=1/2, -1<=u,w<=1, proved by a computation inside Coq. *)
From Coq Require Import Reals ZArith Lra Bool.
From Interval Require Import Real.Xreal Interval.Interval Interval.Float_full Interval.Float_full_primfloat Float.Basic Float.Sig.
Require Import Slopes.
Open Scope R_scope.

Record ops (A : Type) := mkops { oadd : A->A->A; osub : A->A->A; omul : A->A->A; osqr : A->A; oscal : Z->A->A; ocst : Z->A }.
Definition olet {A B : Type} (a : A) (f : A -> B) : B := f a.
Notation "'llet' x := a 'in' b" := (olet a (fun x => b)) (at level 200, x ident, right associativity).

Section Formula.
Context {A : Type} (o : ops A).
Notation "a + b" := (oadd _ o a b). Notation "a - b" := (osub _ o a b). Notation "a * b" := (omul _ o a b).
Notation "# z" := (ocst _ o z) (at level 5). Notation "z '**' a" := (oscal _ o z a) (at level 39). Notation sq := (osqr _ o).
Definition fx (t : A) := sq t.
Definition fy (t : A) := #1 - sq t.
Definition fM (e : A) := #10 - 3 ** e.
Definition fN1 (e t : A) := #1 - e * sq (sq t).
Definition fN2 (e t : A) := #1 - e * sq (#1 - sq t).
(* Mi = 1/(10-3e), i1 = 1/N1, i2 = 1/N2, iy = 1/y, is = 1/sqrt y *)
Definition Qg (e t u w Mi i1 i2 iy is : A) : A :=
  llet x := sq t in llet y := #1 - x in llet P := sq u in llet R := sq w in
  llet x2 := sq x in llet y2 := sq y in llet xy := x * y in llet N1 := #1 - e * x2 in llet N2 := #1 - e * y2 in
  llet l1 := 45 ** R - 15 ** P in llet l2 := 45 ** P - 15 ** R in
  llet g1 := 7 ** (x * x2) + 36 ** (x2 * y) + 45 ** (x * y2) + y2 * l1 in
  llet g2 := 7 ** (y * y2) + 36 ** (y2 * x) + 45 ** (y * x2) + x2 * l2 in
  llet g1p := 21 ** x2 + 36 ** (2 ** xy - x2) + 45 ** (y2 - 2 ** xy) - 2 ** (y * l1) in
  llet g2p := 21 ** y2 + 36 ** (2 ** xy - y2) + 45 ** (x2 - 2 ** xy) - 2 ** (x * l2) in
  llet al := 2 ** (x * (#1 - e * x * x2) * sq i1) + 2 ** (y * (#1 - e * y * y2) * sq i2) + 4 ** (e * sq xy * i1 * i2) in
  llet K0 := (sq N1 * x * g1 + sq N2 * y * g2) * Mi in
  llet K1 := (N1 * (y * (3 ** (x * g1) + x2 * g1p) - 2 ** (x2 * g1) + 15 ** (x * y2 * (N1 - P))) - 2 ** (e * x * x2 * y * g1) - 4 ** (e * y2 * N1 * x2 * g1 * i2)) * Mi
             + e * al * sq (N1 * g1 * Mi) * x2 * x2 * x in
  llet h2 := y * y2 * g2 in
  llet K2 := (N2 * (x * (3 ** (y2 * g2) + y * y2 * g2p) - 2 ** h2 + 15 ** (y2 * x2 * (N2 - R))) - 2 ** (e * xy * h2) - 4 ** (e * x2 * N2 * h2 * i1)) * Mi
             + e * al * sq (N2 * h2 * Mi) in
  llet E00 := ((((((#(-87) + 375 ** x) * #1) - 320 ** x2) - 480 ** (x * x2)) + 768 ** sq x2) - 256 ** (x * sq x2)) in
  llet E10 := ((((((#87 - 507 ** x) + 1014 ** x2) - 750 ** (x * x2)) - 246 ** sq x2) + 978 ** (x * sq x2)) - 768 ** (x2 * sq x2)) + 192 ** (x * x2 * sq x2) in
  llet E20 := ((((#0 - 45 ** x2) + 225 ** (x * x2)) - 495 ** sq x2) + 585 ** (x * sq x2)) - 360 ** (x2 * sq x2) + 90 ** (x * x2 * sq x2) in
  llet E01 := (((#135 - 720 ** x) + 1425 ** x2) - 1260 ** (x * x2)) + 420 ** sq x2 in
  llet E11 := (((((#(-135) + 900 ** x) - 2475 ** x2) + 3600 ** (x * x2)) - 2970 ** sq x2) + 1380 ** (x * sq x2)) - 300 ** (x2 * sq x2) in
  llet E0R := (((#(-30) + 195 ** x) - 585 ** x2) + 840 ** (x * x2)) - 420 ** sq x2 in
  llet E1R := (((((#30 - 225 ** x) + 675 ** x2) - 1050 ** (x * x2)) + 990 ** sq x2) - 720 ** (x * sq x2)) + 300 ** (x2 * sq x2) in
  llet Ex := E00 + e * (E10 + e * E20 + P * E11 + R * E1R) + P * E01 + R * E0R in
  llet Kx := Ex * Mi + 2 ** (e * al * N1 * N2 * x2 * g1 * h2 * sq Mi) in
  2 ** (P * K1) + 2 ** (R * iy * K2) + 2 ** (t * u * w * Kx * is) - K0.
End Formula.

Definition Ro : ops R := mkops R Rplus Rminus Rmult (fun a => a * a) (fun z a => IZR z * a) IZR.
Definition To : ops T := mkops T tadd tsub tmul tsqr tscal tcst.
Definition QR (e t u w : R) : R := Qg Ro e t u w (/ fM Ro e) (/ fN1 Ro e t) (/ fN2 Ro e t) (/ fy Ro t) (/ sqrt (fy Ro t)).

Lemma Q_sym e t u w : QR e t (-u) (-w) = QR e t u w.
Proof. unfold QR, Qg, Ro, olet; cbv beta iota delta [oadd osub omul osqr oscal ocst]. ring. Qed.

Lemma rel_olet p0 p1 p2 p3 c0 c1 c2 c3 (f g : R -> R) (h : T -> T) a b x :
  rel p0 p1 p2 p3 c0 c1 c2 c3 a b x -> (forall a b x, rel p0 p1 p2 p3 c0 c1 c2 c3 a b x -> rel p0 p1 p2 p3 c0 c1 c2 c3 (f a) (g b) (h x)) ->
  rel p0 p1 p2 p3 c0 c1 c2 c3 (olet a f) (olet b g) (olet x h).
Proof. intros H K; exact (K _ _ _ H). Qed.

Ltac go := repeat first
 [ assumption | apply rel_olet; [|intros ? ? ? ?] | apply rel_add | apply rel_sub | apply rel_mul | apply rel_sqr | apply rel_scal | apply rel_cst ].

Section Rel.
Variables p0 p1 p2 p3 c0 c1 c2 c3 : R.
Notation rl := (rel p0 p1 p2 p3 c0 c1 c2 c3).
Lemma rel_Qg e e' te t t' tt u u' tu w w' tw m m' tm i i' ti j j' tj k k' tk s s' ts :
  rl e e' te -> rl t t' tt -> rl u u' tu -> rl w w' tw -> rl m m' tm -> rl i i' ti -> rl j j' tj -> rl k k' tk -> rl s s' ts ->
  rl (Qg Ro e t u w m i j k s) (Qg Ro e' t' u' w' m' i' j' k' s') (Qg To te tt tu tw tm ti tj tk ts).
Proof. intros. unfold Qg, Ro, To; cbv beta iota delta [oadd osub omul osqr oscal ocst]. go. Qed.
Lemma rel_fM e e' te : rl e e' te -> rl (fM Ro e) (fM Ro e') (fM To te).
Proof. intros. unfold fM, Ro, To; cbv beta iota delta [oadd osub omul osqr oscal ocst]. go. Qed.
Lemma rel_fN1 e e' te t t' tt : rl e e' te -> rl t t' tt -> rl (fN1 Ro e t) (fN1 Ro e' t') (fN1 To te tt).
Proof. intros. unfold fN1, Ro, To; cbv beta iota delta [oadd osub omul osqr oscal ocst]. go. Qed.
Lemma rel_fN2 e e' te t t' tt : rl e e' te -> rl t t' tt -> rl (fN2 Ro e t) (fN2 Ro e' t') (fN2 To te tt).
Proof. intros. unfold fN2, Ro, To; cbv beta iota delta [oadd osub omul osqr oscal ocst]. go. Qed.
Lemma rel_fy t t' tt : rl t t' tt -> rl (fy Ro t) (fy Ro t') (fy To tt).
Proof. intros. unfold fy, Ro, To; cbv beta iota delta [oadd osub omul osqr oscal ocst]. go. Qed.
End Rel.

Definition pos (t : T) : bool := match I.sign_strict (val t) with Xgt => match I.sign_strict (cen t) with Xgt => true | _ => false end | _ => false end.
Definition neg (i : I.type) : bool := match I.sign_strict (I.add pr (I.mul pr (I.fromZ pr 100) i) (I.fromZ pr 3)) with Xlt => true | _ => false end.

Lemma pos_ok p0 p1 p2 p3 c0 c1 c2 c3 a b t : pos t = true -> rel p0 p1 p2 p3 c0 c1 c2 c3 a b t -> 0 < a /\ 0 < b.
Proof.
unfold pos; intros H (Ha&Hb&_). generalize (I.sign_strict_correct (val t)) (I.sign_strict_correct (cen t)).
destruct (I.sign_strict (val t)); try discriminate. destruct (I.sign_strict (cen t)); try discriminate.
intros Ka Kb. destruct (Ka _ Ha) as [_ La]. destruct (Kb _ Hb) as [_ Lb]. simpl in La, Lb. lra.
Qed.
Lemma neg_ok i x : neg i = true -> has i x -> x < -3/100.
Proof.
unfold neg; intros H Hx. assert (K := has_add _ _ _ _ (has_mul _ _ _ _ (has_Z 100) Hx) (has_Z 3)).
generalize (I.sign_strict_correct (I.add pr (I.mul pr (I.fromZ pr 100) i) (I.fromZ pr 3))).
destruct (I.sign_strict _); try discriminate. intros L. destruct (L _ K) as [_ M]. simpl in M. lra.
Qed.

Definition i0 := I.fromZ pr 0. Definition i1 := I.fromZ pr 1.
Lemma h0 : has i0 0. Proof. exact (has_Z 0). Qed.
Lemma h1 : has i1 1. Proof. exact (has_Z 1). Qed.
Definition up (i : I.type) : F.type := I.upper (I.abs i).
Definition goodq (q : T) (X0 X1 X2 X3 s0 s1 s2 s3 : I.type) : bool :=
  let r0 := I.mul pr (d0 q) (I.sub pr X0 s0) in let r1 := I.mul pr (d1 q) (I.sub pr X1 s1) in
  let r2 := I.mul pr (d2 q) (I.sub pr X2 s2) in let r3 := I.mul pr (d3 q) (I.sub pr X3 s3) in
  if neg (I.add pr (cen q) (I.add pr (I.add pr r0 r1) (I.add pr r2 r3))) then true else neg (val q).
Definition pack (q : T) (X0 X1 X2 X3 s0 s1 s2 s3 : I.type) : bool * F.type * F.type * F.type * F.type :=
  (goodq q X0 X1 X2 X3 s0 s1 s2 s3, up (I.mul pr (d0 q) (I.sub pr X0 s0)), up (I.mul pr (d1 q) (I.sub pr X1 s1)),
   up (I.mul pr (d2 q) (I.sub pr X2 s2)), up (I.mul pr (d3 q) (I.sub pr X3 s3))).
Definition ev (X0 X1 X2 X3 : I.type) (m0 m1 m2 m3 : F.type) : bool * F.type * F.type * F.type * F.type :=
  let s0 := I.singleton m0 in let s1 := I.singleton m1 in let s2 := I.singleton m2 in let s3 := I.singleton m3 in
  let te := mkT X0 s0 i1 i0 i0 i0 in let tt := mkT X1 s1 i0 i1 i0 i0 in let tu := mkT X2 s2 i0 i0 i1 i0 in let tw := mkT X3 s3 i0 i0 i0 i1 in
  let tM := fM To te in let t1 := fN1 To te tt in let t2 := fN2 To te tt in let ty := fy To tt in
  if (if pos tM then if pos t1 then if pos t2 then pos ty else false else false else false) then
    pack (Qg To te tt tu tw (tinv tM) (tinv t1) (tinv t2) (tinv ty) (tinv (tsqrt ty))) X0 X1 X2 X3 s0 s1 s2 s3
  else (false, F.zero, F.zero, F.zero, F.zero).

Lemma pack_ok q X0 X1 X2 X3 s0 s1 s2 s3 a0 a1 a2 a3 : pack q X0 X1 X2 X3 s0 s1 s2 s3 = (true,a0,a1,a2,a3) -> goodq q X0 X1 X2 X3 s0 s1 s2 s3 = true.
Proof. intros H. assert (K : fst (fst (fst (fst (pack q X0 X1 X2 X3 s0 s1 s2 s3)))) = true) by (rewrite H; reflexivity). exact K. Qed.
Lemma goodq_ok q X0 X1 X2 X3 s0 s1 s2 s3 p0 p1 p2 p3 c0 c1 c2 c3 a b : goodq q X0 X1 X2 X3 s0 s1 s2 s3 = true ->
  has X0 p0 -> has X1 p1 -> has X2 p2 -> has X3 p3 -> has s0 c0 -> has s1 c1 -> has s2 c2 -> has s3 c3 ->
  rel p0 p1 p2 p3 c0 c1 c2 c3 a b q -> a < -3/100.
Proof.
intros G H0 H1 H2 H3 S0 S1 S2 S3 (Qa&Qb&u0&u1&u2&u3&D0&D1&D2&D3&EQ). revert G. unfold goodq.
case_eq (neg (I.add pr (cen q) (I.add pr (I.add pr (I.mul pr (d0 q) (I.sub pr X0 s0)) (I.mul pr (d1 q) (I.sub pr X1 s1))) (I.add pr (I.mul pr (d2 q) (I.sub pr X2 s2)) (I.mul pr (d3 q) (I.sub pr X3 s3)))))); intros N G.
- apply (neg_ok _ _ N). replace a with (b + (u0*(p0-c0) + u1*(p1-c1) + (u2*(p2-c2) + u3*(p3-c3)))) by lra.
  apply has_add; [exact Qb|]. apply has_add; apply has_add; apply has_mul; try assumption; apply has_sub; assumption.
- exact (neg_ok _ _ G Qa).
Qed.
Strategy opaque [Qg goodq pack I.add I.mul I.sub I.sqr I.inv I.sqrt I.singleton].
Lemma ev_ok X0 X1 X2 X3 m0 m1 m2 m3 a0 a1 a2 a3 : ev X0 X1 X2 X3 m0 m1 m2 m3 = (true,a0,a1,a2,a3) ->
  forall p0 p1 p2 p3, has X0 p0 -> has X1 p1 -> has X2 p2 -> has X3 p3 -> QR p0 p1 p2 p3 < -3/100.
Proof.
intros E p0 p1 p2 p3 H0 H1 H2 H3.
set (c := fun m => proj_val (I.convert_bound m)).
assert (S : forall m, has (I.singleton m) (c m)) by (intros; apply I.singleton_correct).
assert (V0 : rel p0 p1 p2 p3 (c m0) (c m1) (c m2) (c m3) p0 (c m0) (mkT X0 (I.singleton m0) i1 i0 i0 i0)) by (split; [exact H0|split; [apply S|exists 1,0,0,0; refine (conj h1 (conj h0 (conj h0 (conj h0 _)))); ring]]).
assert (V1 : rel p0 p1 p2 p3 (c m0) (c m1) (c m2) (c m3) p1 (c m1) (mkT X1 (I.singleton m1) i0 i1 i0 i0)) by (split; [exact H1|split; [apply S|exists 0,1,0,0; refine (conj h0 (conj h1 (conj h0 (conj h0 _)))); ring]]).
assert (V2 : rel p0 p1 p2 p3 (c m0) (c m1) (c m2) (c m3) p2 (c m2) (mkT X2 (I.singleton m2) i0 i0 i1 i0)) by (split; [exact H2|split; [apply S|exists 0,0,1,0; refine (conj h0 (conj h0 (conj h1 (conj h0 _)))); ring]]).
assert (V3 : rel p0 p1 p2 p3 (c m0) (c m1) (c m2) (c m3) p3 (c m3) (mkT X3 (I.singleton m3) i0 i0 i0 i1)) by (split; [exact H3|split; [apply S|exists 0,0,0,1; refine (conj h0 (conj h0 (conj h0 (conj h1 _)))); ring]]).
revert E. unfold ev. cbv zeta.
set (te := mkT X0 _ _ _ _ _) in *. set (tt := mkT X1 _ _ _ _ _) in *. set (tu := mkT X2 _ _ _ _ _) in *. set (tw := mkT X3 _ _ _ _ _) in *.
assert (RM := rel_fM _ _ _ _ _ _ _ _ _ _ _ V0). assert (R1 := rel_fN1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ V0 V1).
assert (R2 := rel_fN2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ V0 V1). assert (Ry := rel_fy _ _ _ _ _ _ _ _ _ _ _ V1).
case_eq (pos (fM To te)); [intros PM|intros _ K; discriminate K].
case_eq (pos (fN1 To te tt)); [intros P1|intros _ K; discriminate K].
case_eq (pos (fN2 To te tt)); [intros P2|intros _ K; discriminate K].
case_eq (pos (fy To tt)); [intros Py|intros _ K; discriminate K].
destruct (pos_ok _ _ _ _ _ _ _ _ _ _ _ PM RM) as [aM bM]. destruct (pos_ok _ _ _ _ _ _ _ _ _ _ _ P1 R1) as [a1' b1'].
destruct (pos_ok _ _ _ _ _ _ _ _ _ _ _ P2 R2) as [a2' b2']. destruct (pos_ok _ _ _ _ _ _ _ _ _ _ _ Py Ry) as [ay by_].
assert (RQ := rel_Qg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V0 V1 V2 V3
  (rel_inv _ _ _ _ _ _ _ _ _ _ _ aM bM RM) (rel_inv _ _ _ _ _ _ _ _ _ _ _ a1' b1' R1) (rel_inv _ _ _ _ _ _ _ _ _ _ _ a2' b2' R2) (rel_inv _ _ _ _ _ _ _ _ _ _ _ ay by_ Ry)
  (rel_inv _ _ _ _ _ _ _ _ _ _ _ (sqrt_lt_R0 _ ay) (sqrt_lt_R0 _ by_) (rel_sqrt _ _ _ _ _ _ _ _ _ _ _ ay by_ Ry))).
intros E. apply pack_ok in E. unfold QR. exact (goodq_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E H0 H1 H2 H3 (S m0) (S m1) (S m2) (S m3) RQ).
Qed.

Definition lt (a b : F.type) : bool := match F.cmp a b with Xlt => true | _ => false end.
Fixpoint check (n : nat) (X0 X1 X2 X3 : I.type) {struct n} : bool :=
  match n with
  | O => false
  | S n =>
    let '(ok,a0,a1,a2,a3) := ev X0 X1 X2 X3 (I.midpoint X0) (I.midpoint X1) (I.midpoint X2) (I.midpoint X3) in
    if ok then true else
    if lt (F.max a0 a1) (F.max a2 a3) then
      if lt a2 a3 then let (l,r) := I.bisect X3 in if check n X0 X1 X2 l then check n X0 X1 X2 r else false
      else let (l,r) := I.bisect X2 in if check n X0 X1 l X3 then check n X0 X1 r X3 else false
    else
      if lt a0 a1 then let (l,r) := I.bisect X1 in if check n X0 l X2 X3 then check n X0 r X2 X3 else false
      else let (l,r) := I.bisect X0 in if check n l X1 X2 X3 then check n r X1 X2 X3 else false
  end.

Lemma check_ok n : forall X0 X1 X2 X3, check n X0 X1 X2 X3 = true ->
  forall p0 p1 p2 p3, has X0 p0 -> has X1 p1 -> has X2 p2 -> has X3 p3 -> QR p0 p1 p2 p3 < -3/100.
Proof.
induction n; intros X0 X1 X2 X3 H p0 p1 p2 p3 H0 H1 H2 H3; [discriminate H|]. simpl in H.
case_eq (ev X0 X1 X2 X3 (I.midpoint X0) (I.midpoint X1) (I.midpoint X2) (I.midpoint X3)). intros [[[ok a0] a1] a2] a3 E. rewrite E in H.
destruct ok; [exact (ev_ok _ _ _ _ _ _ _ _ _ _ _ _ E _ _ _ _ H0 H1 H2 H3)|].
destruct (lt (F.max a0 a1) (F.max a2 a3)); [destruct (lt a2 a3)|destruct (lt a0 a1)];
match type of H with context [I.bisect ?X] => generalize (I.bisect_correct X); destruct (I.bisect X) as [l r] end; intros B; simpl in B;
match type of H with (if ?C then _ else _) = true => case_eq C; intros C1; rewrite C1 in H; [|discriminate H] end.
- destruct (B _ H3) as [K|K]; [exact (IHn _ _ _ _ C1 _ _ _ _ H0 H1 H2 K)|exact (IHn _ _ _ _ H _ _ _ _ H0 H1 H2 K)].
- destruct (B _ H2) as [K|K]; [exact (IHn _ _ _ _ C1 _ _ _ _ H0 H1 K H3)|exact (IHn _ _ _ _ H _ _ _ _ H0 H1 K H3)].
- destruct (B _ H1) as [K|K]; [exact (IHn _ _ _ _ C1 _ _ _ _ H0 K H2 H3)|exact (IHn _ _ _ _ H _ _ _ _ H0 K H2 H3)].
- destruct (B _ H0) as [K|K]; [exact (IHn _ _ _ _ C1 _ _ _ _ K H1 H2 H3)|exact (IHn _ _ _ _ H _ _ _ _ K H1 H2 H3)].
Qed.
Strategy transparent [Qg goodq pack I.add I.mul I.sub I.sqr I.inv I.sqrt I.singleton].
