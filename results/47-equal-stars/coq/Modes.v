(* Result XLVII, linear algebra, second part. The small motions of a relative equilibrium : if one of the two traces is negative,
   there is a mode e^(lambda t) with Re lambda > 0. Everything here is over a real closed field R ; S is the matrix made of the
   blocks Sxx, Sxy, Syy, and (x, y) is the figure. *)
From mathcomp Require Import all_ssreflect all_algebra.
From mathcomp.real_closed Require Import complex.
From mathcomp Require Import ring.
Require Import Spectrum.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section Block.
Variable F : closedFieldType.
Lemma tr_sq_block N (P G : 'M[F]_N) (c : F) : G *m G = c%:M ->
  \tr (sq (block_mx 0 P 1%:M G)) = \tr P *+ 2 + c *+ N /\
  \tr (sq (sq (block_mx 0 P 1%:M G))) = \tr (P *m P) *+ 2 + c * \tr P *+ 4 + c ^+ 2 *+ N.
Proof.
move=> GG. have S2 : sq (block_mx 0 P 1%:M G) = block_mx P (P *m G) G (P + c%:M).
  by rewrite /sq mulmx_block !mul0mx mulmx0 !mulmx1 !mul1mx !add0r GG.
split; first by rewrite S2 mxtrace_block raddfD /= mxtrace_scalar addrA mulr2n.
rewrite S2 /sq mulmx_block mxtrace_block !raddfD /= mulmxDl mulmxDl !raddfD /= -(mulmxA P) GG (mxtrace_mulC G) -(mulmxA P) GG.
rewrite (mxtrace_mulC P c%:M) -scalar_mxM !mul_scalar_mx !mxtraceZ mxtrace_scalar expr2.
set a := \tr (P *m P); set b := \tr P; set d := c * c *+ N. by ring.
Qed.
End Block.

Section Modes.
Variable R : rcfType.
Notation C := R[i].
Variable n : nat.
Variables Sxx Sxy Syy : 'M[C]_n.
Variables u x y : 'rV[C]_n.
Hypothesis uxx : u *m Sxx = 0.
Hypothesis uxy : u *m Sxy = 0.
Hypothesis uyy : u *m Syy = 0.
Hypothesis xS : x *m Sxx + y *m Sxy = 2%:R *: x.
Hypothesis yS : x *m Sxy + y *m Syy = 2%:R *: y.
Hypothesis xJ : - y *m Sxx + x *m Sxy = y.
Hypothesis yJ : - y *m Sxy + x *m Syy = - x.
Hypothesis ux : u *m x^T = 0.
Hypothesis uy : u *m y^T = 0.
Variable I : C.
Hypothesis I0 : I != 0.
Hypothesis xx : x *m x^T + y *m y^T = I%:M.
Variable W : C.
Hypothesis W0 : W != 0.
Hypothesis uu : u *m u^T = W%:M.

Definition S := block_mx Sxx Sxy Sxy Syy.
Definition P := 1%:M + S.
Definition Jm : 'M[C]_(n+n) := block_mx 0 1%:M (- 1%:M) 0.
Definition G := (- 2%:R) *: Jm.
Definition A := block_mx 0 P 1%:M G.

Lemma GG : G *m G = (- 4%:R)%:M.
Proof.
rewrite /G -scalemxAl -scalemxAr scalerA /Jm mulmx_block !mul0mx !mulmx0 mul1mx mulmx1 !add0r !addr0 -(raddfN (@scalar_mx _ n)) -scalar_mx_block scale_scalar_mx.
by congr (_ %:M); rewrite mulrN1 mulrNN -natrM.
Qed.

Definition V : 'M[C]_((1+1)+(1+1), n+n) := col_mx (block_mx u 0 0 u) (block_mx x y (- y) x).
Definition Dp : 'M[C]_((1+1)+(1+1)) := block_mx 1%:M 0 0 (block_mx 3%:R%:M 0 0 0).
Definition k2 : 'M[C]_(1+1) := block_mx 0 1%:M (- 1%:M) 0.
Definition K : 'M[C]_((1+1)+(1+1)) := (- 2%:R) *: block_mx k2 0 0 k2.

Lemma VP : V *m P = Dp *m V.
Proof.
rewrite /P mulmxDr mulmx1 /V /Dp mul_block_col !mul0mx mul1mx add0r addr0 mul_col_mx add_col_mx; congr col_mx.
  by rewrite /S mulmx_block !mul0mx uxx uxy uyy !addr0 block_mx0 addr0.
rewrite /S !mulmx_block !mul0mx xS yS xJ yJ add_block_mx !addr0; congr block_mx; rewrite ?mul_scalar_mx.
- by rewrite -{1}[x]scale1r -scalerDl; congr (_ *: _); ring.
- by rewrite -{1}[y]scale1r -scalerDl; congr (_ *: _); ring.
- by rewrite addNr.
- by rewrite subrr.
Qed.

Lemma VG : V *m G = K *m V.
Proof.
rewrite /G /K -scalemxAr -scalemxAl; congr (_ *: _).
rewrite /V /Jm /k2 mul_block_col !mul0mx add0r addr0 mul_col_mx !mulmx_block !mul0mx !mulmx0 !mulmx1 !mul1mx !mulmxN !mulNmx !mulmx1 !mul1mx !add0r !addr0.
by [].
Qed.

Lemma k22 : k2 *m k2 = (- 1)%:M.
Proof. by rewrite /k2 mulmx_block !mul0mx !mulmx0 mul1mx mulmx1 !add0r !addr0 -(raddfN (@scalar_mx _ 1)) -scalar_mx_block. Qed.

Lemma KK : K *m K = (- 4%:R)%:M.
Proof.
rewrite /K -scalemxAl -scalemxAr scalerA mulmx_block !mul0mx !mulmx0 !addr0 !add0r k22 -scalar_mx_block scale_scalar_mx.
by congr (_ %:M); ring.
Qed.

Definition U0 : 'M[C]_(n+n,(1+1)+(1+1)) := V^T *m block_mx (W^-1)%:M 0 0 (I^-1)%:M.

Lemma trC (a b : 'rV[C]_n) : a *m b^T = b *m a^T.
Proof. by rewrite -[LHS]trmxK trmx_mul trmxK; apply/matrixP => i j; rewrite !ord1 mxE. Qed.

Lemma VVT : V *m V^T = block_mx W%:M 0 0 I%:M.
Proof.
rewrite /V tr_col_mx mul_col_row; congr block_mx; rewrite !tr_block_mx mulmx_block ?trmx0 ?mul0mx ?mulmx0 ?addr0 ?add0r ?uu.
- by rewrite -scalar_mx_block.
- by rewrite [(- y)^T]raddfN /= mulmxN ux uy oppr0 block_mx0.
- by rewrite mulNmx !(trC _ u) ux uy oppr0 block_mx0.
- rewrite [(- y)^T]raddfN /= !mulmxN !mulNmx opprK (trC y x) !addNr (addrC (y *m y^T)) xx -scalar_mx_block //.
Qed.

Lemma VU : V *m U0 = 1%:M.
Proof.
rewrite /U0 mulmxA VVT mulmx_block !mul0mx !mulmx0 !addr0 !add0r -!scalar_mxM !divff // -scalar_mx_block //.
Qed.

Definition T := block_mx 0 Dp 1%:M K.

Lemma trT : \tr (sq T) = - 6%:R /\ \tr (sq (sq T)) = 6%:R.
Proof.
have [-> ->] := tr_sq_block Dp KK.
have -> : \tr Dp = 5%:R.
  by rewrite /Dp !mxtrace_block !mxtrace_scalar mxtrace0 !mulr1n; ring.
have -> : \tr (Dp *m Dp) = 11%:R.
  rewrite /Dp mulmx_block !mul0mx !mulmx0 !addr0 !add0r mulmx_block !mul0mx !mulmx0 !addr0 mul1mx -scalar_mxM !mxtrace_block !mxtrace_scalar mxtrace0; ring.
by split; ring.
Qed.

Definition p1' : C := (n%:R *+ 2) - 3%:R - \tr S.
Definition p2' : C := (n%:R *+ 2) - 3%:R - 6%:R * \tr S + \tr (S *m S).

Lemma reduced : exists B : 'M[C]_((n+n)+(n+n)),
  [/\ \tr (sq B) = - p1' *+ 2, \tr (sq (sq B)) = p2' *+ 2 & forall e, e != 0 -> \det (e%:M - B) = 0 -> \det (e%:M - A) = 0].
Proof.
have WU : block_mx V 0 0 V *m block_mx U0 0 0 U0 = 1%:M :> 'M_(((1+1)+(1+1))+((1+1)+(1+1))).
  by rewrite mulmx_block !mul0mx !mulmx0 !addr0 !add0r VU -scalar_mx_block.
have WA : block_mx V 0 0 V *m A = T *m block_mx V 0 0 V.
  by rewrite /A /T !mulmx_block !mul0mx !mulmx0 !addr0 !add0r mulmx1 mul1mx VP VG.
have [B [T2 T4 D]] := deflate WU WA. exists B; split=> //.
  rewrite T2 (trT.1) ((tr_sq_block P GG).1) /P raddfD /= mxtrace_scalar /p1'; ring.
rewrite T4 (trT.2) ((tr_sq_block P GG).2) /P mulmxDl !mulmxDr !mul1mx mulmx1 !raddfD /= mxtrace_scalar /p2'; ring.
Qed.

Lemma Re_sq (e : C) : complex.Re e = 0 -> complex.Re (e ^+ 2) = - (complex.Im e) ^+ 2 /\ complex.Re (e ^+ 4) = (complex.Im e) ^+ 4.
Proof. by case: e => a b /= ->; split; rewrite !exprS expr0 /=; ring. Qed.

(* three signs of instability : all the exponents cannot be purely imaginary *)
Definition unst : Prop := [\/ complex.Re p1' < 0, complex.Re p2' < 0 | complex.Re p1' * complex.Re p1' + complex.Re p1' * complex.Re p1' < complex.Re p2'].
Lemma sum_sq (s : seq C) (f : C -> R) : (forall e, 0 <= f e) -> \sum_(e <- s) f e ^+ 2 <= (\sum_(e <- s) f e) ^+ 2.
Proof.
move=> H. elim: s => [|a s IH]; first by rewrite !big_nil expr0n.
rewrite !big_cons sqrrD. have S0 : 0 <= \sum_(e <- s) f e by apply: sumr_ge0.
apply: le_trans (_ : f a ^+ 2 + (\sum_(e <- s) f e) ^+ 2 <= _); first by rewrite lerD2l.
by rewrite lerD2r lerDl mulrn_wge0 // mulr_ge0.
Qed.
Lemma bad_eigenvalue : unst -> exists e : C, complex.Re e != 0 /\ \det (e%:M - A) = 0.
Proof.
move=> H. have [B [T2 T4 D]] := reduced. have [es [E2 E4 De]] := spectrum B.
case: (boolP (all (fun e => complex.Re e == 0) es)) => [/allP Z|/allPn [e He Re0]]; last first.
  exists e; split=> //. apply: D; last exact: De. by apply: contraNneq Re0 => ->.
exfalso. have H2 : complex.Re (\sum_(e <- es) e^+2) <= 0.
  rewrite raddf_sum /= -oppr_ge0 -sumrN big_seq sumr_ge0 // => e He. by rewrite (Re_sq (eqP (Z _ He))).1 opprK sqr_ge0.
have H4 : 0 <= complex.Re (\sum_(e <- es) e^+4).
  rewrite raddf_sum /= big_seq sumr_ge0 // => e He. by rewrite (Re_sq (eqP (Z _ He))).2 exprn_even_ge0.
have H24 : complex.Re (\sum_(e <- es) e^+4) <= (complex.Re (\sum_(e <- es) e^+2)) ^+ 2.
  rewrite !raddf_sum /= -[X in _ <= X]sqrrN -sumrN.
  rewrite (eq_big_seq (fun e : C => (complex.Im e ^+ 2) ^+ 2)); last by move=> e He; rewrite (Re_sq (eqP (Z _ He))).2 -exprM.
  rewrite [X in _ <= X ^+ 2](eq_big_seq (fun e : C => complex.Im e ^+ 2)); last by move=> e He; rewrite (Re_sq (eqP (Z _ He))).1 opprK.
  by apply: sum_sq => e; apply: sqr_ge0.
move: H2 H4 H24; rewrite -E2 -E4 T2 T4 !raddfMn /= raddfN /= mulNrn oppr_le0 !pmulrn_lge0 // => G1 G2 G3.
case: H => [L|L|L]; [by rewrite ltNge G1 in L|by rewrite ltNge G2 in L|].
have E : (- (complex.Re p1' *+ 2)) ^+ 2 = (complex.Re p1' * complex.Re p1' + complex.Re p1' * complex.Re p1') *+ 2 by ring.
by move: G3; rewrite E lerMn2r /= leNgt L.
Qed.

Hypothesis txx : Sxx^T = Sxx.
Hypothesis txy : Sxy^T = Sxy.
Hypothesis tyy : Syy^T = Syy.

Lemma trJ : Jm^T = - Jm.
Proof. by rewrite /Jm tr_block_mx !trmx0 trmx1 raddfN /= trmx1 opp_block_mx !oppr0 opprK. Qed.

Lemma trG : G^T = - G.
Proof. by rewrite /G linearZ /= trJ scalerN. Qed.

Lemma trP : P^T = P.
Proof. by rewrite /P /S raddfD /= trmx1 tr_block_mx txx txy tyy. Qed.

Definition Q (e : C) := P + e *: G - (e ^+ 2)%:M.

Lemma trQ e : (Q e)^T = Q (- e).
Proof. by rewrite /Q raddfB raddfD /= trP linearZ /= trG tr_scalar_mx sqrrN scalerN scaleNr. Qed.

(* a mode xi e^(e t), with Re e > 0 *)
Lemma growing_mode : unst -> exists (e : C) (xi : 'rV[C]_(n+n)), [/\ 0 < complex.Re e, xi != 0 & xi *m Q e = 0].
Proof.
move=> /bad_eigenvalue [e [Re0 /eqP /det0P [v v0 Hv]]].
move: v0 Hv; rewrite -[v]hsubmxK; set xi := lsubmx v; set eta := rsubmx v => v0 /eqP.
rewrite mulmxBr mul_mx_scalar /A mul_row_block !mulmx0 mulmx1 add0r scale_row_mx subr_eq0 => /eqP /eq_row_mx [E1 E2].
have Hxi : xi *m Q e = 0.
  by rewrite /Q mulmxBr mulmxDr -scalemxAr scalemxAl E1 -E2 mul_mx_scalar expr2 -scalerA E1 subrr.
have xi0 : xi != 0.
  by apply: contraNneq v0 => x0; rewrite x0 -E1 x0 scaler0 row_mx0.
case: (ltrgtP (complex.Re e) 0) => [Hn|Hp|H0]; last by rewrite H0 eqxx in Re0.
  have : \det (Q e)^T == 0 by rewrite det_tr; apply/det0P; exists xi.
  rewrite trQ => /det0P [xi' x1 x2]. exists (- e), xi'; split=> //.
  by case: (e) Hn => a b /=; rewrite oppr_gt0.
by exists e, xi.
Qed.
End Modes.
