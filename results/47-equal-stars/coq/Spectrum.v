(* Result XLVII, linear algebra. Over an algebraically closed field : the traces of A^2 and A^4 are sums over a list of eigenvalues,
   and what happens when a known invariant subspace is removed. *)
From mathcomp Require Import all_ssreflect all_algebra.
Import GRing.Theory.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section Closed.
Variable F : closedFieldType.

Lemma complete_basis (m : nat) (v : 'rV[F]_(1+m)) : v != 0 -> exists Q : 'M[F]_(m,1+m), col_mx v Q \in unitmx.
Proof.
move=> v0. set E := row_ebase v; set C := col_ebase v.
have Ev : v = C *m row_mx 1%:M 0 *m E by rewrite -[LHS]mulmx_ebase rank_rV v0 pid_mx_row.
exists (dsubmx E). have -> : col_mx v (dsubmx E) = block_mx C 0 0 1%:M *m E.
  rewrite -[E in RHS]vsubmxK mul_block_col !mul0mx mul1mx add0r addr0; congr col_mx.
  by rewrite [LHS]Ev mul_mx_row mulmx1 mulmx0 -[E in LHS]vsubmxK mul_row_col mul0mx addr0.
by rewrite unitmx_mul row_ebase_unit andbT unitmxE det_ublock det1 mulr1 -unitmxE col_ebase_unit.
Qed.

Definition sq (m : nat) (A : 'M[F]_m) := A *m A.

Lemma sq_conj m (P A : 'M[F]_m) : P \in unitmx -> sq (P *m A *m invmx P) = P *m sq A *m invmx P.
Proof. by move=> uP; rewrite /sq !mulmxA mulmxKV. Qed.

Lemma tr_conj m (P A : 'M[F]_m) : P \in unitmx -> \tr (P *m A *m invmx P) = \tr A.
Proof. by move=> uP; rewrite mxtrace_mulC mulmxA mulVmx // mul1mx. Qed.

Lemma det_conj m (P A : 'M[F]_m) e : P \in unitmx -> \det (e%:M - P *m A *m invmx P) = \det (e%:M - A).
Proof.
move=> uP. have -> : e%:M - P *m A *m invmx P = P *m (e%:M - A) *m invmx P.
  by rewrite mulmxBr mulmxBl scalar_mxC -(mulmxA e%:M) mulmxV // mulmx1.
by rewrite !det_mulmx det_inv mulrAC divff ?mul1r // -unitfE -unitmxE.
Qed.

Lemma spectrum m (A : 'M[F]_m) : exists es : seq F,
  [/\ \tr (sq A) = \sum_(e <- es) e^+2, \tr (sq (sq A)) = \sum_(e <- es) e^+4 & forall e, e \in es -> \det (e%:M - A) = 0].
Proof.
elim: m A => [|m IH] A.
  by exists [::]; split=> //; rewrite big_nil [LHS]big_ord0.
have /closed_rootP [a ra] : size (char_poly A) != 1%N by rewrite size_char_poly.
move: ra; rewrite -eigenvalue_root_char => /eigenvalueP [v vA v0].
have [Q uP] := @complete_basis m v v0. set P : 'M[F]_(1+m) := col_mx v Q in uP.
set D : 'M[F]_(1+m) := P *m A *m invmx P.
have v1 : (v : 'rV_(1+m)) *m invmx P = row_mx 1%:M 0.
  have := mulmxV uP; rewrite /P mul_col_mx -(vsubmxK 1%:M) => /eq_col_mx [-> _].
  by rewrite scalar_mx_block block_mxEv col_mxKu.
have ED : D = block_mx a%:M 0 (dlsubmx D) (drsubmx D).
  rewrite -[LHS]submxK; congr block_mx; rewrite /ulsubmx /ursubmx /D /P mul_col_mx mul_col_mx col_mxKu vA -scalemxAl v1 scale_row_mx ?row_mxKl ?row_mxKr ?scaler0 //.
  by rewrite scalemx1.
set L := dlsubmx D in ED. set B := drsubmx D in ED. have [es [T2 T4 De]] := IH B.
have S2 : sq D = block_mx (a^+2)%:M 0 (L *m a%:M + B *m L) (sq B).
  by rewrite /sq ED mulmx_block !mul0mx !mulmx0 !addr0 !add0r -scalar_mxM.
have S4 : sq (sq D) = block_mx (a^+4)%:M 0 ((L *m a%:M + B *m L) *m (a^+2)%:M + sq B *m (L *m a%:M + B *m L)) (sq (sq B)).
  by rewrite {1}/sq S2 mulmx_block !mul0mx !mulmx0 !addr0 !add0r -scalar_mxM -exprD.
exists (a :: es); split.
- rewrite big_cons -T2 -(tr_conj _ uP) -sq_conj // -/D S2 (mxtrace_block (_ : 'M_1)) mxtrace_scalar mulr1n //.
- rewrite big_cons -T4 -(tr_conj _ uP) -!sq_conj // -/D S4 (mxtrace_block (_ : 'M_1)) mxtrace_scalar mulr1n //.
move=> e; rewrite inE => /orP He. rewrite -(det_conj _ _ uP) -/D ED.
have -> : e%:M - block_mx a%:M 0 L B = block_mx (e - a)%:M 0 (- L) (e%:M - B) :> 'M_(1+m).
  by rewrite (scalar_mx_block 1 m) opp_block_mx add_block_mx oppr0 !addr0 add0r raddfB.
rewrite (@det_lblock _ 1 m) det_scalar1; case: He => [/eqP ->|/De ->]; by rewrite ?subrr ?mul0r ?mulr0.
Qed.

(* W is an invariant subspace (rows), T the matrix of A on it ; B acts as A does modulo W *)
Lemma deflate r m (A : 'M[F]_m) (W : 'M[F]_(r,m)) (U : 'M[F]_(m,r)) (T : 'M[F]_r) :
  W *m U = 1%:M -> W *m A = T *m W -> exists B : 'M[F]_m,
  [/\ \tr (sq B) = \tr (sq A) - \tr (sq T), \tr (sq (sq B)) = \tr (sq (sq A)) - \tr (sq (sq T)) & forall e, e != 0 -> \det (e%:M - B) = 0 -> \det (e%:M - A) = 0].
Proof.
move=> WU WA. set P := 1%:M - U *m W. have PP : P *m P = P.
  by rewrite /P mulmxBl mul1mx mulmxBr mulmx1 !mulmxA -(mulmxA U) WU mulmx1 subrr subr0.
have WP : W *m P = 0 by rewrite /P mulmxBr mulmx1 mulmxA WU mul1mx subrr.
have PAP : P *m (A *m P) = A *m P.
  by rewrite {1}/P mulmxBl mul1mx -!mulmxA (mulmxA W) WA -!mulmxA WP !mulmx0 subr0.
have B2 : sq (A *m P) = sq A *m P.
  by rewrite /sq -[LHS]mulmxA PAP mulmxA.
have P2 : P *m (sq A *m P) = sq A *m P.
  by rewrite -B2 /sq [LHS]mulmxA PAP.
have B4 : sq (sq (A *m P)) = sq (sq A) *m P.
  by rewrite B2 [LHS]/sq -[LHS]mulmxA P2 mulmxA.
have W2 : W *m sq A = sq T *m W by rewrite /sq [LHS]mulmxA WA -[LHS]mulmxA WA mulmxA.
have W4 : W *m sq (sq A) = sq (sq T) *m W by rewrite [sq (sq A)]/sq [LHS]mulmxA W2 -[LHS]mulmxA W2 mulmxA.
have TP X Y : W *m X = Y *m W -> \tr (X *m P) = \tr X - \tr Y.
  move=> H; rewrite /P mulmxBr mulmx1 raddfB /=; congr (_ - _).
  by rewrite mulmxA mxtrace_mulC mulmxA H -mulmxA WU mulmx1.
exists (A *m P); split; [by rewrite B2 (TP _ _ W2)|by rewrite B4 (TP _ _ W4)|].
move=> e e0 /eqP; rewrite -det_tr => /det0P [v v0 Hv]. apply/eqP; rewrite -det_tr; apply/det0P; exists v => //.
have H1 : A *m P *m v^T = e *: v^T.
  move: (congr1 trmx Hv); rewrite trmx_mul trmxK trmx0 mulmxBl mul_scalar_mx => /eqP; rewrite subr_eq0 => /eqP -> //.
have H2 : P *m v^T = v^T.
  apply: (scalerI e0). by rewrite scalemxAr -H1 [LHS]mulmxA PAP.
apply: trmx_inj; rewrite trmx_mul trmxK trmx0 mulmxBl mul_scalar_mx -{2}H2 mulmxA H1 subrr //.
Qed.
End Closed.
