(* Result XLVII. From the traces to a growing mode, for n positive masses ; the bridge between the sums of Sums.v and the matrices of Modes.v. *)
From mathcomp Require Import all_ssreflect all_algebra.
From mathcomp.real_closed Require Import complex.
From mathcomp.analysis Require Import Rstruct.
From Coq Require Import Reals Lra.
Require Import Spectrum Modes.
Require Sums Plane Blocks.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope complex_scope.

Notation sm := Sums.sm. Notation od := Sums.od. Notation bl := (Blocks.bl).
Notation RR := (Rdefinitions.R : rcfType).
Notation CC := (RR[i]).

Lemma smE n (f : nat -> R) : sm n f = \sum_(i < n) f i.
Proof. by elim: n => [|n IH] /=; rewrite ?big_ord0 // big_ord_recr /= -IH. Qed.

Lemma smC n (f : nat -> R) : \sum_(i < n) ((f i : RR)%:C) = ((sm n f : RR)%:C).
Proof. by rewrite smE raddf_sum. Qed.

Section Glue.
Variable n : nat.
Variables X Y h m : nat -> R.
Hypothesis hm : forall i, Nat.lt i n -> Rmult (h i) (h i) = m i.
Hypothesis h0 : forall i, Nat.lt i n -> Rlt 0 (h i).
Hypothesis distinct : forall i j, Nat.lt i n -> Nat.lt j n -> i <> j -> Rlt 0 (Plane.r2 X Y i j).
Hypothesis centralX : forall i, Nat.lt i n -> sm n (fun j => od i j (Rmult (m j) (Rmult (Rminus (X j) (X i)) (Plane.w X Y i j)))) = Ropp (X i).
Hypothesis centralY : forall i, Nat.lt i n -> sm n (fun j => od i j (Rmult (m j) (Rmult (Rminus (Y j) (Y i)) (Plane.w X Y i j)))) = Ropp (Y i).
Hypothesis n2 : Nat.le 2 n.

Definition M (b : nat -> nat -> R) : 'M[CC]_n := \matrix_(i, j) ((bl n h m b i j : RR)%:C).
Definition row (f : nat -> R) : 'rV[CC]_n := \row_i ((Rmult (h i) (f i) : RR)%:C).
Notation bxx := (Blocks.bxx X Y). Notation bxy := (Blocks.bxy X Y). Notation byy := (Blocks.byy X Y).

Lemma ltn_o (i : 'I_n) : Nat.lt i n. Proof. exact/ssrnat.ltP. Qed.

Lemma rowM f b (i0 : 'I_1) (j : 'I_n) : (row f *m M b) i0 j = (sm n (fun i => Rmult (Rmult (h i) (f i)) (bl n h m b i j)) : RR)%:C.
Proof. by rewrite mxE -smC; apply: eq_bigr => i _; rewrite !mxE -rmorphM. Qed.

Notation one := (row (fun _ => R1)).
Lemma oneM b : (forall i j, b i j = b j i) -> one *m M b = 0.
Proof. by move=> Hs; apply/rowP => j; rewrite rowM mxE (Blocks.col0 n h m hm b j Hs (ltn_o j)). Qed.

Lemma row2 f b g b' k (i0 : 'I_1) (j : 'I_n) : Rplus (sm n (fun i => Rmult (Rmult (h i) (f i)) (bl n h m b i j))) (sm n (fun i => Rmult (Rmult (h i) (g i)) (bl n h m b' i j))) = k ->
  (row f *m M b + row g *m M b') i0 j = (k : RR)%:C.
Proof. by move=> <-; rewrite mxE !rowM -rmorphD. Qed.

Lemma rowN f : row (fun i => Ropp (f i)) = - row f.
Proof. by apply/rowP => j; rewrite !mxE -rmorphN Ropp_mult_distr_r_reverse. Qed.

Lemma dbl (a : R) : ((Rmult 2 a : RR)%:C : CC) = 2%:R * (a : RR)%:C.
Proof. by rewrite (_ : Rmult 2 a = a + a) ?rmorphD ?mulr_natl ?mulr2n //; apply: double. Qed.

Lemma xS' : row X *m M bxx + row Y *m M bxy = 2%:R *: row X.
Proof. by apply/rowP => j; rewrite (row2 _ _ _ _ _ _ _ (Blocks.Sx1 n X Y h m hm distinct centralX j (ltn_o j))) !mxE dbl. Qed.
Lemma yS' : row X *m M bxy + row Y *m M byy = 2%:R *: row Y.
Proof. by apply/rowP => j; rewrite (row2 _ _ _ _ _ _ _ (Blocks.Sx2 n X Y h m hm distinct centralY j (ltn_o j))) !mxE dbl. Qed.
Lemma xJ' : - row Y *m M bxx + row X *m M bxy = row Y.
Proof. by rewrite -rowN; apply/rowP => j; rewrite (row2 _ _ _ _ _ _ _ (Blocks.SJ1 n X Y h m hm centralY j (ltn_o j))) !mxE. Qed.
Lemma yJ' : - row Y *m M bxy + row X *m M byy = - row X.
Proof. by rewrite -!rowN; apply/rowP => j; rewrite (row2 _ _ _ _ _ _ _ (Blocks.SJ2 n X Y h m hm centralX j (ltn_o j))) !mxE. Qed.

Lemma row_row f g : row f *m (row g)^T = ((sm n (fun i => Rmult (Rmult (h i) (f i)) (Rmult (h i) (g i))) : RR)%:C)%:M.
Proof.
apply/matrixP => i0 j0; rewrite !mxE !ord1 eqxx mulr1n -smC; apply: eq_bigr => i _. by rewrite !mxE -rmorphM.
Qed.
Lemma one_row f : sm n (fun i => Rmult (Rmult (h i) R1) (Rmult (h i) (f i))) = R0 -> one *m (row f)^T = 0.
Proof. by move=> E; rewrite row_row E; apply/matrixP => i0 j0; rewrite !mxE mul0rn. Qed.

Lemma symM b : (forall i j, b i j = b j i) -> (M b)^T = M b.
Proof. by move=> Hs; apply/matrixP => i j; rewrite !mxE (Blocks.bl_sym n h m b Hs). Qed.

Lemma trM b : \tr (M b) = (sm n (fun i => bl n h m b i i) : RR)%:C.
Proof. by rewrite -smC; apply: eq_bigr => i _; rewrite mxE. Qed.

Lemma trMM b : \tr (M b *m M b) = (sm n (fun i => sm n (fun j => Rmult (bl n h m b i j) (bl n h m b j i))) : RR)%:C.
Proof. by rewrite -smC; apply: eq_bigr => i _; rewrite mxE -smC; apply: eq_bigr => j _; rewrite !mxE -rmorphM. Qed.

Notation SS := (Modes.S (M bxx) (M bxy) (M byy)).
Notation T1 := (Sums.s2 n (fun i j => Rmult (m j) (Plane.w X Y i j))).
Lemma tr1' : \tr SS = (T1 : RR)%:C.
Proof. by rewrite /Modes.S mxtrace_block !trM -rmorphD -(Blocks.tr1 n X Y h m distinct). Qed.
Lemma tr2' : \tr (SS *m SS) = (Blocks.Tr2 m n X Y : RR)%:C.
Proof.
move: (Blocks.Tr2 m n X Y) (Blocks.tr2 n X Y h m hm distinct) => r <-.
rewrite /Modes.S mulmx_block mxtrace_block !raddfD /= !trMM -!rmorphD; congr (_%:C).
set a := sm n _; set b := sm n _; set c := sm n _. rewrite (_ : Rmult 2 b = b + b); last exact: double.
by rewrite -!addrA.
Qed.

Lemma INR_C : (n%:R : CC) = (INR n : RR)%:C.
Proof. by rewrite INRE rmorph_nat. Qed.

Lemma ReC (r : RR) : complex.Re (r%:C) = r. Proof. by []. Qed.
Lemma two (r : R) : Rmult 2 r = r *+ 2. Proof. by rewrite mulr2n; exact: double. Qed.
Lemma three_C : (3%:R : CC) = (IZR 3 : RR)%:C.
Proof. by rewrite -(INR_IZR_INZ 3) INRE rmorph_nat. Qed.
Lemma six_C : (6%:R : CC) = (IZR 6 : RR)%:C.
Proof. by rewrite -(INR_IZR_INZ 6) INRE rmorph_nat. Qed.

Lemma p1E : complex.Re (p1' (M bxx) (M bxy) (M byy)) = Blocks.P1 m n X Y.
Proof.
rewrite /p1' tr1' INR_C three_C -rmorphMn -!rmorphB /Blocks.P1 two.
exact: (ReC _).
Qed.

Lemma p2E : complex.Re (p2' (M bxx) (M bxy) (M byy)) = Blocks.P2 m n X Y.
Proof.
rewrite /p2' tr1' tr2' INR_C three_C six_C -rmorphMn -rmorphM -!rmorphB -rmorphD /Blocks.P2 two ReC.
move: (Blocks.Tr2 m n X Y) T1 (INR n) => a b c.
by rewrite RplusE !RminusE RmultE.
Qed.

Lemma pos_C (r : R) : Rlt 0 r -> ((r : RR)%:C : CC) != 0.
Proof. by move=> L; rewrite fmorph_eq0; apply/eqP => E; move: L; rewrite E; apply: Rlt_irrefl. Qed.

Lemma mode : Blocks.unst m n X Y -> exists (e : CC) (xi : 'rV_(n+n)), [/\ 0 < complex.Re e, xi != 0 & xi *m Q (M bxx) (M bxy) (M byy) e = 0].
Proof.
move=> H.
have I0 := pos_C _ (Blocks.inertia n X Y h h0 distinct n2).
have W0 := pos_C _ (Blocks.total n h h0 n2).
apply: (@growing_mode _ n (M bxx) (M bxy) (M byy) one (row X) (row Y) _ _ _ xS' yS' xJ' yJ' _ _ _ I0 _ _ W0 (row_row _ _)); rewrite ?p1E ?p2E.
- exact: (oneM _ (Blocks.bxx_sym X Y)).
- exact: (oneM _ (Blocks.bxy_sym X Y)).
- exact: (oneM _ (Blocks.byy_sym X Y)).
- exact: (one_row _ (Blocks.sumX n X Y h m hm centralX)).
- exact: (one_row _ (Blocks.sumY n X Y h m hm centralY)).
- by rewrite !row_row -raddfD -rmorphD Sums.sm_add.
- exact: (symM _ (Blocks.bxx_sym X Y)).
- exact: (symM _ (Blocks.bxy_sym X Y)).
- exact: (symM _ (Blocks.byy_sym X Y)).
by rewrite /unst p1E p2E; case: H => [/RltP H|[/RltP H|/RltP H]]; [apply: Or31|apply: Or32|apply: Or33].
Qed.
End Glue.
