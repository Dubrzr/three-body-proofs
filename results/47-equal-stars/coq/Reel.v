(* Result XLVII. The growing mode, written with real numbers only. *)
From mathcomp Require Import all_ssreflect all_algebra.
From mathcomp.real_closed Require Import complex.
From mathcomp.analysis Require Import Rstruct.
From Coq Require Import Reals Lra.
Require Import Spectrum Modes Glue.
Require Sums Plane Blocks.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope complex_scope.

Definition cx (a b : R) : CC := Complex (a : RR) (b : RR).
Lemma cxD a b c d : cx a b + cx c d = cx (Rplus a c) (Rplus b d). Proof. by []. Qed.
Lemma cxN a b : - cx a b = cx (Ropp a) (Ropp b). Proof. by []. Qed.
Lemma cxM a b c d : cx a b * cx c d = cx (Rminus (Rmult a c) (Rmult b d)) (Rplus (Rmult a d) (Rmult b c)). Proof. by []. Qed.
Lemma cxC a : (a : RR)%:C = cx a R0. Proof. by []. Qed.
Lemma cx0 : (0 : CC) = cx R0 R0. Proof. by []. Qed.
Lemma cx_sum n (f g : nat -> R) : \sum_(i < n) cx (f i) (g i) = cx (sm n f) (sm n g).
Proof. elim: n => [|n IH] /=; first by rewrite big_ord0. by rewrite big_ord_recr /= IH cxD. Qed.
Lemma cxP a b c d : cx a b = cx c d -> a = c /\ b = d. Proof. by case. Qed.

Section Lignes.
Variables (n : nat) (Sxx Sxy Syy : 'M[CC]_n) (a b : 'rV[CC]_n) (e : CC).
Lemma ligne : row_mx a b *m Q Sxx Sxy Syy e =
  row_mx (a + (a *m Sxx + b *m Sxy) + (2%:R * e) *: b - (e ^+ 2) *: a) (b + (a *m Sxy + b *m Syy) - (2%:R * e) *: a - (e ^+ 2) *: b).
Proof.
rewrite /Q /P /S /G /Jm mulmxBr mulmxDr mulmxDr mulmx1 mul_mx_scalar scalerA -scalemxAr !mul_row_block !mulmx0 !mulmx1 !mulmxN !mulmx1 !add0r !addr0.
rewrite !scale_row_mx !add_row_mx opp_row_mx add_row_mx; congr (row_mx _ _); congr (_ - _); congr (_ + _).
  by rewrite scalerN mulrN scaleNr opprK mulrC.
by rewrite mulrN scaleNr mulrC.
Qed.
End Lignes.

Lemma cxr a b c : cx a b * (c : RR)%:C = cx (Rmult a c) (Rmult b c).
Proof. by rewrite cxC cxM; congr cx; [rewrite Rmult_0_r Rminus_0_r|rewrite Rmult_0_r Rplus_0_l]. Qed.
Definition rw (n : nat) (a b : nat -> R) : 'rV[CC]_n := \row_i cx (a i) (b i).
Lemma rwM n (h m a b : nat -> R) (B : nat -> nat -> R) (j : 'I_n) :
  (rw n a b *m M n h m B) 0 j = cx (sm n (fun i => Rmult (a i) (bl n h m B i j))) (sm n (fun i => Rmult (b i) (bl n h m B i j))).
Proof. by rewrite mxE -cx_sum; apply: eq_bigr => i _; rewrite !mxE cxr. Qed.

Definition lu (n : nat) (k : 'I_n -> 'I_(n+n)) (xi : 'rV[CC]_(n+n)) (p : CC -> RR) (j : nat) : R := oapp (fun i : 'I_n => p (xi 0 (k i))) R0 (insub j).
Lemma luE n k xi p (i : 'I_n) : lu n k xi p i = p (xi 0 (k i)). Proof. by rewrite /lu valK. Qed.
Lemma coupe n (xi : 'rV[CC]_(n+n)) : xi = row_mx (rw n (lu n (@lshift n n) xi (@complex.Re _)) (lu n (@lshift n n) xi (@complex.Im _)))
                                              (rw n (lu n (@rshift n n) xi (@complex.Re _)) (lu n (@rshift n n) xi (@complex.Im _))).
Proof.
rewrite -[LHS]hsubmxK; congr row_mx; apply/rowP => j; rewrite !mxE !luE /cx; by case: (xi _ _).
Qed.

Section Modes.
Variable n : nat.
Variables X Y h m : nat -> R.
Notation bxx := (Blocks.bxx X Y). Notation bxy := (Blocks.bxy X Y). Notation byy := (Blocks.byy X Y).
Variables (s o : R) (a1 b1 a2 b2 : nat -> R).
Hypothesis H : row_mx (rw n a1 b1) (rw n a2 b2) *m Q (M n h m bxx) (M n h m bxy) (M n h m byy) (cx s o) = 0.

Lemma deux_e : 2%:R * cx s o = cx (Rmult 2 s) (Rmult 2 o).
Proof. by rewrite mulr_natl mulr2n cxD; congr cx; rewrite double. Qed.
Lemma carre_e : cx s o ^+ 2 = cx (Rminus (Rmult s s) (Rmult o o)) (Rplus (Rmult s o) (Rmult o s)).
Proof. by rewrite expr2 cxM. Qed.

Lemma equations (j : 'I_n) :
  (a1 j + (sm n (fun i => a1 i * bl n h m bxx i j) + sm n (fun i => a2 i * bl n h m bxy i j)) + (2 * s * a2 j - 2 * o * b2 j) - ((s*s - o*o) * a1 j - (s*o + o*s) * b1 j) = 0)%R /\
  (b1 j + (sm n (fun i => b1 i * bl n h m bxx i j) + sm n (fun i => b2 i * bl n h m bxy i j)) + (2 * s * b2 j + 2 * o * a2 j) - ((s*s - o*o) * b1 j + (s*o + o*s) * a1 j) = 0)%R /\
  (a2 j + (sm n (fun i => a1 i * bl n h m bxy i j) + sm n (fun i => a2 i * bl n h m byy i j)) - (2 * s * a1 j - 2 * o * b1 j) - ((s*s - o*o) * a2 j - (s*o + o*s) * b2 j) = 0)%R /\
  (b2 j + (sm n (fun i => b1 i * bl n h m bxy i j) + sm n (fun i => b2 i * bl n h m byy i j)) - (2 * s * b1 j + 2 * o * a1 j) - ((s*s - o*o) * b2 j + (s*o + o*s) * a2 j) = 0)%R.
Proof.
move: H (rwM n h m a1 b1 bxx j) (rwM n h m a2 b2 bxy j) (rwM n h m a1 b1 bxy j) (rwM n h m a2 b2 byy j); rewrite ligne deux_e carre_e.
move: (rw n a1 b1 *m M n h m bxx) (rw n a2 b2 *m M n h m bxy) (rw n a1 b1 *m M n h m bxy) (rw n a2 b2 *m M n h m byy) => T1 T2 T3 T4.
have R1 : rw n a1 b1 0 j = cx (a1 j) (b1 j) by rewrite mxE.
have R2 : rw n a2 b2 0 j = cx (a2 j) (b2 j) by rewrite mxE.
move: (rw n a1 b1) (rw n a2 b2) R1 R2 => r1 r2 R1 R2.
rewrite -[0]hsubmxK => /eq_row_mx [/rowP/(_ j) E1 /rowP/(_ j) E2] K1 K2 K3 K4; move: E1 E2.
rewrite !mxE K1 K2 K3 K4 R1 R2 !cxM !cxD cx0 => /cxP [E1 E2] /cxP [E3 E4].
split; [exact: E1|split; [exact: E2|split; [exact: E3|exact: E4]]].
Qed.
End Modes.

(* from the traces to real functions *)
Section Final.
Variable n : nat.
Variables X Y h m : nat -> R.
Hypothesis hm : forall i, Nat.lt i n -> Rmult (h i) (h i) = m i.
Hypothesis h0 : forall i, Nat.lt i n -> Rlt 0 (h i).
Hypothesis distinct : forall i j, Nat.lt i n -> Nat.lt j n -> i <> j -> Rlt 0 (Plane.r2 X Y i j).
Hypothesis centralX : forall i, Nat.lt i n -> sm n (fun j => od i j (Rmult (m j) (Rmult (Rminus (X j) (X i)) (Plane.w X Y i j)))) = Ropp (X i).
Hypothesis centralY : forall i, Nat.lt i n -> sm n (fun j => od i j (Rmult (m j) (Rmult (Rminus (Y j) (Y i)) (Plane.w X Y i j)))) = Ropp (Y i).
Hypothesis n2 : Nat.le 2 n.
Notation bxx := (Blocks.bxx X Y). Notation bxy := (Blocks.bxy X Y). Notation byy := (Blocks.byy X Y).
Lemma real_mode : Rlt (Blocks.P1 m n X Y) 0 \/ Rlt (Blocks.P2 m n X Y) 0 ->
  exists (s o : R) (a1 b1 a2 b2 : nat -> R), Rlt 0 s /\
  (exists j, Nat.lt j n /\ (a1 j <> R0 \/ b1 j <> R0 \/ a2 j <> R0 \/ b2 j <> R0)) /\
  forall j, Nat.lt j n ->
  (a1 j + (sm n (fun i => a1 i * bl n h m bxx i j) + sm n (fun i => a2 i * bl n h m bxy i j)) + (2 * s * a2 j - 2 * o * b2 j) - ((s*s - o*o) * a1 j - (s*o + o*s) * b1 j) = 0)%R /\
  (b1 j + (sm n (fun i => b1 i * bl n h m bxx i j) + sm n (fun i => b2 i * bl n h m bxy i j)) + (2 * s * b2 j + 2 * o * a2 j) - ((s*s - o*o) * b1 j + (s*o + o*s) * a1 j) = 0)%R /\
  (a2 j + (sm n (fun i => a1 i * bl n h m bxy i j) + sm n (fun i => a2 i * bl n h m byy i j)) - (2 * s * a1 j - 2 * o * b1 j) - ((s*s - o*o) * a2 j - (s*o + o*s) * b2 j) = 0)%R /\
  (b2 j + (sm n (fun i => b1 i * bl n h m bxy i j) + sm n (fun i => b2 i * bl n h m byy i j)) - (2 * s * b1 j + 2 * o * a1 j) - ((s*s - o*o) * b2 j + (s*o + o*s) * a2 j) = 0)%R.
Proof.
move=> H; have [[s o] [xi [s0 x0 E]]] := mode n X Y h m hm h0 distinct centralX centralY n2 H.
exists s, o; rewrite (coupe n xi) in x0 E; move: x0 E.
set a1 := lu n _ xi (@complex.Re _); set b1 := lu n _ xi (@complex.Im _); set a2 := lu n _ xi (@complex.Re _); set b2 := lu n _ xi (@complex.Im _) => x0 E.
exists a1, b1, a2, b2; split; first by apply/RltP. split.
- case: (pickP (fun j : 'I_n => [|| a1 j != 0, b1 j != 0, a2 j != 0 | b2 j != 0])) => [j Hj|none].
    exists j; split; first exact: ltn_o.
    by case/or4P: Hj => /eqP ?; [left|right; left|right; right; left|right; right; right].
  case/eqP: x0; apply/rowP => k; rewrite mxE [RHS]mxE; case: splitP => j _; rewrite mxE; move: (none j) => /norP [/negPn/eqP A1 /norP [/negPn/eqP B1 /norP [/negPn/eqP A2 /negPn/eqP B2]]];
    by rewrite ?A1 ?B1 ?A2 ?B2.
- move=> j /ssrnat.ltP Hj; exact: (equations n X Y h m s o a1 b1 a2 b2 E (Ordinal Hj)).
Qed.
End Final.
