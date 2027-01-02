(* What happens next depends continuously on the state. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Ineq2 Bar Bar2 Rev. Open Scope R_scope.

Definition near (x y : state) d := Rabs (fst x - fst y) < d /\ Rabs (snd x - snd y) < d.
Lemma near_le x y d d' : d <= d' -> near x y d -> near x y d'. Proof. intros L [H1 H2]. split; lra. Qed.
Lemma near_refl x d : 0 < d -> near x x d. Proof. intros H. split; rewrite Rminus_eq_0 by reflexivity; rewrite Rabs_R0; exact H. Qed.
Lemma sq_near a b d : 0 <= d <= 1 -> Rabs (a-b) <= d -> Rabs (a^2-b^2) <= d*(2*Rabs b+1).
Proof.
intros Hd H. replace (a^2-b^2) with ((a-b)*(a+b)) by ring. rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; [exact H|]. replace (a+b) with ((a-b)+2*b) by ring. eapply Rle_trans; [apply Rabs_triang|].
rewrite Rabs_mult, (Rabs_right 2) by lra. lra.
Qed.
Lemma posmin (f : R -> R) a b : a <= b -> (forall u, a <= u <= b -> continuous f u) -> (forall u, a <= u <= b -> 0 < f u) -> exists m, 0 < m /\ forall u, a <= u <= b -> m <= f u.
Proof.
intros ab C P. destruct (continuity_ab_min f a b ab) as (c & H & Hc); [intros u Hu; apply continuity_pt_filterlim; now apply C|]. exists (f c). split; [now apply P|]. intros u Hu. now apply H.
Qed.

Lemma cont_near (f : R -> R) u eps : continuous f u -> 0 < eps -> exists d, 0 < d /\ forall v, Rabs (v-u) < d -> Rabs (f v - f u) < eps.
Proof.
intros C P. destruct (cont_pos (fun v => f v - (f u - eps)) u) as (d1 & p1 & H1); [apply (continuous_minus f (fun _ => f u - eps)); [exact C|apply continuous_const]|lra|].
destruct (cont_pos (fun v => f u + eps - f v) u) as (d2 & p2 & H2); [apply (continuous_minus (fun _ => f u + eps) f); [apply continuous_const|exact C]|lra|].
assert (m1 := Rmin_l d1 d2). assert (m2 := Rmin_r d1 d2). exists (Rmin d1 d2). split; [apply Rmin_pos; lra|]. intros v Hv. specialize (H1 v ltac:(lra)). specialize (H2 v ltac:(lra)). apply Rabs_lt_between. lra.
Qed.

Section Open.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Notation D := (D e). Notation arc := (arc e). Notation st := (st e). Notation fS := (fS e). Notation fX := (fX e). Notation Oe := (Oe e). Notation Ie := (Ie e). Notation Tr := (Tr e). Notation e1 := (e1 e). Notation N0 := (N0 e). Notation M0 := (M0 e).

Lemma st_near y de : 0 < de -> exists d, 0 < d /\ forall x, near x y d -> prn 8 (st x) (st y) de.
Proof.
intros Hde. set (K := 2*Rabs (fst y) + 2*Rabs (snd y) + 2). assert (A1 := Rabs_pos (fst y)). assert (A2 := Rabs_pos (snd y)). assert (Kp : 2 <= K) by (unfold K; lra).
set (d := Rmin 1 (de/K)). assert (d1 := Rmin_l 1 (de/K)). assert (d2 := Rmin_r 1 (de/K)). assert (dp : 0 < d) by (apply Rmin_pos; [lra|apply Rdiv_lt_0_compat; lra]). fold d in d1, d2.
assert (dK : d*K <= de). { apply Rle_trans with (de/K*K); [apply Rmult_le_compat_r; lra|right; field; lra]. } assert (dd : d <= de) by nra.
exists d. split; [exact dp|]. intros x (H1 & H2). assert (S1 := sq_near (fst x) (fst y) d ltac:(lra) ltac:(lra)). assert (S2 := sq_near (snd x) (snd y) d ltac:(lra) ltac:(lra)).
assert (E2 : Rabs (e2 x - e2 y) <= d*(Rabs (snd y)+1/2)) by (unfold e2; replace (snd x^2/2 - 1 - (snd y^2/2 - 1)) with (1/2*(snd x^2-snd y^2)) by field; rewrite Rabs_mult, (Rabs_right (1/2)) by lra; lra).
assert (E1 : Rabs (e1 x - e1 y) <= d*K). { unfold Alt.e1. replace (- e - fst x^2 - e2 x - (- e - fst y^2 - e2 y)) with (-(fst x^2-fst y^2) + -(e2 x - e2 y)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_Ropp. unfold K. nra. }
assert (Z : Rabs 0 <= de) by (rewrite Rabs_R0; lra). unfold prn. apply all8; cbn [Alt.st]; try (rewrite Rminus_eq_0 by reflexivity; exact Z); try lra. apply Rle_trans with (1 := E2). unfold K in dK. nra.
Qed.
Lemma D_open y : D y -> exists d, 0 < d /\ forall x, near x y d -> D x.
Proof.
intros (D1 & D2 & D3). set (m := Rmin (fst y) (Rmin (- e1 y) (- e2 y))). assert (m1 := Rmin_l (fst y) (Rmin (- e1 y) (- e2 y))). assert (m2 := Rmin_r (fst y) (Rmin (- e1 y) (- e2 y))). assert (m3 := Rmin_l (- e1 y) (- e2 y)). assert (m4 := Rmin_r (- e1 y) (- e2 y)).
assert (mp : 0 < m) by (unfold m; repeat apply Rmin_pos; lra). fold m in m1, m2. destruct (st_near y (m/2) ltac:(lra)) as (d & dp & H). exists d. split; [exact dp|]. intros x Hx. specialize (H x Hx).
assert (H4 := H 4%nat ltac:(lia)). assert (H5 := H 5%nat ltac:(lia)). assert (H6 := H 6%nat ltac:(lia)). cbn [Alt.st] in H4, H5, H6. apply Rabs_le_between in H4. apply Rabs_le_between in H5. apply Rabs_le_between in H6. unfold Alt.D. lra.
Qed.

(* the solutions from the neighbours *)
Lemma near_arc y z T k T1 : D y -> 0 < k -> Sol z (-k) (T+k) -> (forall i, (i < 8)%nat -> z 0 i = st y i) -> 0 < T1 <= T -> (forall u, 0 < u <= T1 -> ok (z u)) -> forall eta, 0 < eta ->
  exists d, 0 < d /\ forall x, near x y d -> D x /\ exists z' k', 0 < k' /\ Sol z' (-k') (T+k') /\ (forall i, (i < 8)%nat -> z' 0 i = st x i) /\ (forall u, 0 <= u <= T -> prn 8 (z' u) (z u) eta) /\ (forall u, 0 < u <= T1 -> ok (z' u)).
Proof.
intros Dy kp S Z HT O eta Heta. assert (Dy' := Dy). destruct Dy' as (D1 & D2 & D3). assert (sq : 14/10 < sqrt 2) by (rewrite <- (sqrt_Rsqr (14/10)) by lra; apply sqrt_lt_1; unfold Rsqr; lra).
assert (C : forall i, (i < 8)%nat -> forall u, 0 <= u <= T -> continuous (fun u => z u i) u) by (intros i Hi u Hu; apply (sol_cont 8 (V e) z (-k) (T+k)); [exact S|lra|exact Hi]).
destruct (cont_pos (fun u => z u 2%nat - 1) 0) as (a1 & a1p & H1); [apply (continuous_minus (fun u => z u 2%nat) (fun _ => 1)); [apply C; [lia|lra]|apply continuous_const]|cbv beta; rewrite Z by lia; cbn [Alt.st]; lra|].
destruct (cont_pos (fun u => z u 1%nat - 1/2) 0) as (a2 & a2p & H2); [apply (continuous_minus (fun u => z u 1%nat) (fun _ => 1/2)); [apply C; [lia|lra]|apply continuous_const]|cbv beta; rewrite Z by lia; cbn [Alt.st]; lra|].
destruct (cont_pos (fun u => e1 y/2 - z u 4%nat) 0) as (a3 & a3p & H3); [apply (continuous_minus (fun _ => e1 y/2) (fun u => z u 4%nat)); [apply continuous_const|apply C; [lia|lra]]|cbv beta; rewrite Z by lia; cbn [Alt.st]; lra|].
destruct (cont_pos (fun u => e2 y/2 - z u 5%nat) 0) as (a4 & a4p & H4); [apply (continuous_minus (fun _ => e2 y/2) (fun u => z u 5%nat)); [apply continuous_const|apply C; [lia|lra]]|cbv beta; rewrite Z by lia; cbn [Alt.st]; lra|].
set (a := Rmin T1 (Rmin (Rmin a1 a2) (Rmin a3 a4))). assert (b0 := Rmin_l T1 (Rmin (Rmin a1 a2) (Rmin a3 a4))). assert (b1 := Rmin_r T1 (Rmin (Rmin a1 a2) (Rmin a3 a4))). assert (b2 := Rmin_l (Rmin a1 a2) (Rmin a3 a4)). assert (b3 := Rmin_r (Rmin a1 a2) (Rmin a3 a4)). assert (b4 := Rmin_l a1 a2). assert (b5 := Rmin_r a1 a2). assert (b6 := Rmin_l a3 a4). assert (b7 := Rmin_r a3 a4).
assert (ap : 0 < a) by (unfold a; repeat apply Rmin_pos; lra). fold a in b0, b1. set (h0 := a/2). assert (h0p : 0 < h0 < a) by (unfold h0; lra).
destruct (posmin (fun u => z u 0%nat) h0 T1 ltac:(lra)) as (m0 & m0p & M0'); [intros; apply C; [lia|lra]|intros u Hu; apply O; lra|].
destruct (posmin (fun u => z u 1%nat) h0 T1 ltac:(lra)) as (m1 & m1p & M1'); [intros; apply C; [lia|lra]|intros u Hu; apply (proj1 (proj2 (O u ltac:(lra))))|].
destruct (posmin (fun u => - z u 4%nat) h0 T1 ltac:(lra)) as (m4 & m4p & M4'); [intros; apply (continuous_opp (fun u => z u 4%nat)); apply C; [lia|lra]|intros u Hu; destruct (O u ltac:(lra)) as (_ & _ & ? & _); lra|].
destruct (posmin (fun u => - z u 5%nat) h0 T1 ltac:(lra)) as (m5 & m5p & M5'); [intros; apply (continuous_opp (fun u => z u 5%nat)); apply C; [lia|lra]|intros u Hu; destruct (O u ltac:(lra)) as (_ & _ & _ & ?); lra|].
set (q := Rmin eta (Rmin (Rmin (1/4) (Rmin (- e1 y/4) (- e2 y/4))) (Rmin (Rmin (m0/2) (m1/2)) (Rmin (m4/2) (m5/2))))).
assert (Q : 0 < q /\ q <= eta /\ q <= 1/4 /\ q <= - e1 y/4 /\ q <= - e2 y/4 /\ q <= m0/2 /\ q <= m1/2 /\ q <= m4/2 /\ q <= m5/2).
{ split; [unfold q; repeat apply Rmin_pos; lra|]. unfold q. repeat split; repeat (first [apply Rle_refl | eapply Rle_trans; [apply Rmin_l|] ; solve [repeat (first [apply Rle_refl | eapply Rle_trans; [apply Rmin_l|apply Rle_refl] | eapply Rle_trans; [apply Rmin_r|]])] | eapply Rle_trans; [apply Rmin_r|]]). }
destruct Q as (qp & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8). clearbody q.
destruct (dep 8 (V e) (OV e) z T k ltac:(lra) kp S) as (k' & Hk' & Dp). destruct (Dp q qp) as (de & dep & Dq). destruct (st_near y de dep) as (d1 & d1p & N1). destruct (D_open y Dy) as (d2 & d2p & N2).
assert (r1 := Rmin_l d1 d2). assert (r2 := Rmin_r d1 d2). exists (Rmin d1 d2). split; [apply Rmin_pos; lra|]. intros x Hx. assert (Dx := N2 x (near_le _ _ _ _ r2 Hx)). split; [exact Dx|].
destruct (Dq (st x)) as (z' & S' & Z' & Cl). { intros i Hi. rewrite (Z i Hi). apply (N1 x (near_le _ _ _ _ r1 Hx) i Hi). }
exists z', k'. split; [lra|]. split; [exact S'|]. split; [exact Z'|]. split; [intros u Hu; eapply prn_le; [|apply Cl; lra]; exact q1|].
destruct (first_fail (fun u => ok (z' u)) T1 ltac:(lra)) as [A|(U & HU & A & B)].
- apply (ok_start e x z' k' Dx ltac:(lra)); [eapply sol_inc; [| |exact S']; lra|exact Z'].
- intros u Hu Ou. destruct (ok_open e z' _ _ u S' ltac:(lra) Ou) as (d & dp & Hd). exists d. split; [exact dp|]. intros v Hv. apply Hd. apply Rabs_lt_between'. lra.
- exact A.
- exfalso. assert (Az : arc x z' U) by (split; [lra|]; split; [exists k'; split; [lra|eapply sol_inc; [| |exact S']; lra]|]; auto). specialize (Cl U ltac:(lra)).
  assert (c0 := Cl 0%nat ltac:(lia)). assert (c1 := Cl 1%nat ltac:(lia)). assert (c2 := Cl 2%nat ltac:(lia)). assert (c4 := Cl 4%nat ltac:(lia)). assert (c5 := Cl 5%nat ltac:(lia)). apply Rabs_le_between in c0. apply Rabs_le_between in c1. apply Rabs_le_between in c2. apply Rabs_le_between in c4. apply Rabs_le_between in c5.
  apply B. destruct (Rle_dec h0 U) as [L|L].
  + specialize (M0' U ltac:(lra)). specialize (M1' U ltac:(lra)). specialize (M4' U ltac:(lra)). specialize (M5' U ltac:(lra)). unfold ok. lra.
  + assert (Ra : Rabs (U-0) < a) by (rewrite Rminus_0_r, Rabs_right; lra). specialize (H1 U ltac:(lra)). specialize (H2 U ltac:(lra)). specialize (H3 U ltac:(lra)). specialize (H4 U ltac:(lra)). cbv beta in H1, H2, H3, H4.
    destruct (arc_end e x z' U Az) as (e0 & _). destruct (Req_dec (z' U 0%nat) 0) as [E|E]; [destruct (hit1 e x z' U Dx Az E) as (_ & W & _); lra|unfold ok; lra].
Qed.

(* something which goes wrong just after U *)
Definition bad (z : nat -> R) := z 0%nat < 0 \/ z 1%nat < 0 \/ 0 < z 4%nat \/ 0 < z 5%nat.
Lemma bad_ok z : bad z -> ~ ok z. Proof. intros B (o1 & o2 & o3 & o4). unfold bad in B. lra. Qed.
Lemma bad_near z : bad z -> exists c, 0 < c /\ forall z', prn 8 z' z c -> bad z'.
Proof.
intros [B|[B|[B|B]]].
- exists (- z 0%nat/2). split; [lra|]. intros z' H. specialize (H 0%nat ltac:(lia)). apply Rabs_le_between in H. left. lra.
- exists (- z 1%nat/2). split; [lra|]. intros z' H. specialize (H 1%nat ltac:(lia)). apply Rabs_le_between in H. right; left. lra.
- exists (z 4%nat/2). split; [lra|]. intros z' H. specialize (H 4%nat ltac:(lia)). apply Rabs_le_between in H. right; right; left. lra.
- exists (z 5%nat/2). split; [lra|]. intros z' H. specialize (H 5%nat ltac:(lia)). apply Rabs_le_between in H. right; right; right. lra.
Qed.
Lemma all_near (z : R -> nat -> R) u eps : 0 < eps -> (forall i, (i < 8)%nat -> continuous (fun u => z u i) u) -> exists d, 0 < d /\ forall v, Rabs (v-u) < d -> forall i, (i < 8)%nat -> Rabs (z v i - z u i) < eps.
Proof.
intros He0 C. assert (A : forall n, (n <= 8)%nat -> exists d, 0 < d /\ forall v, Rabs (v-u) < d -> forall i, (i < n)%nat -> Rabs (z v i - z u i) < eps); [|exact (A 8%nat (le_n _))].
induction n as [|n IH]; intros Hn; [exists 1; split; [lra|]; intros; lia|]. destruct (IH ltac:(lia)) as (d & dp & Hd). destruct (cont_near (fun u => z u n) u eps (C n ltac:(lia)) He0) as (d' & dp' & Hd').
assert (m1 := Rmin_l d d'). assert (m2 := Rmin_r d d'). exists (Rmin d d'). split; [apply Rmin_pos; lra|]. intros v Hv i Hi. destruct (Nat.eq_dec i n) as [->|N]; [apply Hd'; lra|apply Hd; [lra|lia]].
Qed.
Lemma event y z U : D y -> arc y z U -> (exists d, 0 < d /\ forall u, U < u < U+d -> bad (z u)) -> forall eta, 0 < eta ->
  exists d, 0 < d /\ forall x, near x y d -> D x /\ exists z' U', arc x z' U' /\ ~ ok (z' U') /\ (forall i, (i < 8)%nat -> Rabs (z' U' i - z U i) < eta) /\ Rabs (U'-U) < eta.
Proof.
intros Dy Az (d0 & d0p & B0) eta Heta. destruct Az as (U0 & (k & kp & S) & Z & O).
destruct (all_near z U (eta/2) ltac:(lra)) as (d1 & d1p & C1); [intros i Hi; apply (sol_cont 8 (V e) z (-k) (U+k)); [exact S|lra|exact Hi]|].
set (a := Rmin eta (Rmin (Rmin d0 d1) (Rmin k U))). assert (a0 := Rmin_l eta (Rmin (Rmin d0 d1) (Rmin k U))). assert (a1 := Rle_trans _ _ _ (Rmin_r eta (Rmin (Rmin d0 d1) (Rmin k U))) (Rmin_l (Rmin d0 d1) (Rmin k U))). assert (a2 := Rle_trans _ _ _ (Rmin_r eta (Rmin (Rmin d0 d1) (Rmin k U))) (Rmin_r (Rmin d0 d1) (Rmin k U))). assert (a3 := Rmin_l d0 d1). assert (a4 := Rmin_r d0 d1). assert (a5 := Rmin_l k U). assert (a6 := Rmin_r k U).
assert (ap : 0 < a) by (unfold a; repeat apply Rmin_pos; lra). fold a in a0, a1, a2. set (h := a/2). assert (hp : 0 < h < a) by (unfold h; lra). assert (Eh : a = 2*h) by (unfold h; field).
destruct (bad_near (z (U+h)) (B0 (U+h) ltac:(lra))) as (c & cp & Bc). set (q := Rmin c (eta/2)). assert (q1 := Rmin_l c (eta/2)). assert (q2 := Rmin_r c (eta/2)). assert (qp : 0 < q) by (apply Rmin_pos; lra). fold q in q1, q2.
destruct (near_arc y z (U+h) h (U-h) Dy ltac:(lra) ltac:(eapply sol_inc; [| |exact S]; lra) Z ltac:(lra) ltac:(intros u Hu; apply O; lra) q qp) as (d & dp & N).
exists d. split; [exact dp|]. intros x Hx. destruct (N x Hx) as (Dx & z' & k' & k'p & S' & Z' & Cl & O'). split; [exact Dx|].
destruct (first_fail (fun u => ok (z' u)) (U+h) ltac:(lra)) as [A|(U' & HU' & A & Bd)].
- apply (ok_start e x z' k' Dx k'p); [eapply sol_inc; [| |exact S']; lra|exact Z'].
- intros u Hu Ou. destruct (ok_open e z' _ _ u S' ltac:(lra) Ou) as (d' & dp' & Hd). exists d'. split; [exact dp'|]. intros v Hv. apply Hd. apply Rabs_lt_between'. lra.
- exfalso. apply (bad_ok (z' (U+h))); [|apply A; lra]. apply Bc. eapply prn_le; [|apply Cl; lra]. exact q1.
- assert (HU2 : U - h < U'). { destruct (Rlt_dec (U-h) U') as [L|L]; [exact L|exfalso; apply Bd, O'; lra]. }
  exists z', U'. split; [split; [lra|]; split; [exists k'; split; [exact k'p|eapply sol_inc; [| |exact S']; lra]|]; auto|]. split; [exact Bd|]. split; [|apply Rabs_lt_between'; lra]. intros i Hi.
  assert (c1 := Cl U' ltac:(lra) i Hi). assert (c2 := C1 U' ltac:(apply Rabs_lt_between'; lra) i Hi). replace (z' U' i - z U i) with ((z' U' i - z U' i) + (z U' i - z U i)) by ring. eapply Rle_lt_trans; [apply Rabs_triang|]. lra.
Qed.

(* ---------- hits ---------- *)
Lemma after_S y z U : D y -> arc y z U -> z U 0%nat = 0 -> exists d, 0 < d /\ forall u, U < u < U+d -> bad (z u).
Proof.
intros Dy Az H. destruct (hit1 e y z U Dy Az H) as (X2 & W1 & _). destruct Az as (U0 & (k & kp & S) & _). assert (Dd := dX1 e z _ _ U S ltac:(lra)). rewrite H, X2, W1 in Dd. assert (sp := s2p).
destruct (der_pos (fun u => - z u 0%nat) U _ (is_derive_opp _ _ _ Dd)) as (d & dp & Hd); [unfold opp; simpl; lra|lra|]. exists d. split; [exact dp|]. intros u Hu. specialize (Hd u Hu). left. lra.
Qed.
Lemma after_X y z U : D y -> arc y z U -> z U 1%nat = 0 -> exists d, 0 < d /\ forall u, U < u < U+d -> bad (z u).
Proof.
intros Dy Az H. destruct (hit2 e y z U Dy Az H) as (X1 & W2 & _). destruct Az as (U0 & (k & kp & S) & _). assert (Dd := dX2 e z _ _ U S ltac:(lra)). rewrite H, X1, W2 in Dd. assert (sp := s2p).
destruct (der_pos (fun u => - z u 1%nat) U _ (is_derive_opp _ _ _ Dd)) as (d & dp & Hd); [unfold opp; simpl; lra|lra|]. exists d. split; [exact dp|]. intros u Hu. specialize (Hd u Hu). right; left. lra.
Qed.
Lemma open_S y y' : D y -> fS y y' -> forall eps, 0 < eps -> exists d, 0 < d /\ forall x, near x y d -> D x /\ exists x', fS x x' /\ near x' y' eps.
Proof.
intros Dy (z & U & Az & H0 & H4 & H5 & ->) eps Heps. destruct (hit1 e y z U Dy Az H0) as (X2 & _).
set (eta := Rmin eps (Rmin 1 (Rmin (- z U 4%nat) (- z U 5%nat)))). assert (n1 := Rmin_l eps (Rmin 1 (Rmin (- z U 4%nat) (- z U 5%nat)))). assert (n2 := Rmin_r eps (Rmin 1 (Rmin (- z U 4%nat) (- z U 5%nat)))). assert (n3 := Rmin_l 1 (Rmin (- z U 4%nat) (- z U 5%nat))). assert (n4 := Rmin_r 1 (Rmin (- z U 4%nat) (- z U 5%nat))). assert (n5 := Rmin_l (- z U 4%nat) (- z U 5%nat)). assert (n6 := Rmin_r (- z U 4%nat) (- z U 5%nat)).
assert (np : 0 < eta) by (unfold eta; repeat apply Rmin_pos; lra). fold eta in n1, n2.
destruct (event y z U Dy Az (after_S y z U Dy Az H0) eta np) as (d & dp & N). exists d. split; [exact dp|]. intros x Hx. destruct (N x Hx) as (Dx & z' & U' & Az' & Bd & Cl & _). split; [exact Dx|].
assert (c1 := Cl 1%nat ltac:(lia)). assert (c4 := Cl 4%nat ltac:(lia)). assert (c5 := Cl 5%nat ltac:(lia)). apply Rabs_lt_between in c1. apply Rabs_lt_between in c4. apply Rabs_lt_between in c5. destruct (arc_end e x z' U' Az') as (e0 & _).
assert (Z0 : z' U' 0%nat = 0) by (destruct (Req_dec (z' U' 0%nat) 0) as [E|E]; [exact E|exfalso; apply Bd; unfold ok; lra]).
exists (z' U' 6%nat, z' U' 3%nat). split; [exists z', U'; split; [exact Az'|]; split; [exact Z0|]; split; [lra|]; split; [lra|reflexivity]|]. split; cbn [fst snd]; eapply Rlt_le_trans; [apply Cl; lia|exact n1|apply Cl; lia|exact n1].
Qed.
Lemma open_X y y' : D y -> fX y y' -> forall eps, 0 < eps -> exists d, 0 < d /\ forall x, near x y d -> D x /\ exists x', fX x x' /\ near x' y' eps.
Proof.
intros Dy (z & U & Az & H0 & H4 & H5 & ->) eps Heps. destruct (hit2 e y z U Dy Az H0) as (X2 & _).
set (eta := Rmin eps (Rmin 1 (Rmin (- z U 4%nat) (- z U 5%nat)))). assert (n1 := Rmin_l eps (Rmin 1 (Rmin (- z U 4%nat) (- z U 5%nat)))). assert (n2 := Rmin_r eps (Rmin 1 (Rmin (- z U 4%nat) (- z U 5%nat)))). assert (n3 := Rmin_l 1 (Rmin (- z U 4%nat) (- z U 5%nat))). assert (n4 := Rmin_r 1 (Rmin (- z U 4%nat) (- z U 5%nat))). assert (n5 := Rmin_l (- z U 4%nat) (- z U 5%nat)). assert (n6 := Rmin_r (- z U 4%nat) (- z U 5%nat)).
assert (np : 0 < eta) by (unfold eta; repeat apply Rmin_pos; lra). fold eta in n1, n2.
destruct (event y z U Dy Az (after_X y z U Dy Az H0) eta np) as (d & dp & N). exists d. split; [exact dp|]. intros x Hx. destruct (N x Hx) as (Dx & z' & U' & Az' & Bd & Cl & _). split; [exact Dx|].
assert (c1 := Cl 0%nat ltac:(lia)). assert (c4 := Cl 4%nat ltac:(lia)). assert (c5 := Cl 5%nat ltac:(lia)). apply Rabs_lt_between in c1. apply Rabs_lt_between in c4. apply Rabs_lt_between in c5. destruct (arc_end e x z' U' Az') as (_ & e0 & _).
assert (Z0 : z' U' 1%nat = 0) by (destruct (Req_dec (z' U' 1%nat) 0) as [E|E]; [exact E|exfalso; apply Bd; unfold ok; lra]).
exists (z' U' 6%nat, z' U' 2%nat). split; [exists z', U'; split; [exact Az'|]; split; [exact Z0|]; split; [lra|]; split; [lra|reflexivity]|]. split; cbn [fst snd]; eapply Rlt_le_trans; [apply Cl; lia|exact n1|apply Cl; lia|exact n1].
Qed.
(* ---------- an electron which leaves ---------- *)
Lemma open_Oe y : D y -> Oe y -> exists d, 0 < d /\ forall x, near x y d -> D x /\ (Oe x \/ exists x', fS x x' /\ N0 x').
Proof.
intros Dy (z & U & Az & H1 & H5 & W). destruct (arc_reg e y z U Dy Az) as (k & kp & S & I & P). assert (U0 : 0 < U) by apply Az. destruct (I U ltac:(lra)) as (I1 & I2 & I3 & I4). assert (PU := P U ltac:(lra)). assert (H4 : z U 4%nat < 0) by nra.
assert (Af : exists d, 0 < d /\ forall u, U < u < U+d -> bad (z u)).
{ destruct (arc_end e y z U Az) as (c0 & _). destruct (Req_dec (z U 0%nat) 0) as [E|E]; [now apply (after_S y)|]. assert (Dd := dE2 e z _ _ U S ltac:(lra)). rewrite H5 in Dd.
  destruct (der_pos (fun u => z u 5%nat) U _ Dd) as (d & dp & Hd); [|exact H5|exists d; split; [exact dp|]; intros u Hu; right; right; right; now apply Hd].
  assert (0 < z U 0%nat) by lra. replace (2*z U 0%nat*z U 1%nat*(0*(z U 2%nat*z U 1%nat + z U 3%nat*z U 0%nat) + e*z U 0%nat*z U 3%nat)) with (2*e*z U 0%nat*z U 0%nat*z U 1%nat*z U 3%nat) by ring. repeat apply Rmult_lt_0_compat; lra. }
set (m := Rmin (Rmin (z U 1%nat) (- z U 4%nat)) (Rmin (z U 3%nat) (33/100*e))). assert (m1 := Rmin_l (Rmin (z U 1%nat) (- z U 4%nat)) (Rmin (z U 3%nat) (33/100*e))). assert (m2 := Rmin_r (Rmin (z U 1%nat) (- z U 4%nat)) (Rmin (z U 3%nat) (33/100*e))). assert (m3 := Rmin_l (z U 1%nat) (- z U 4%nat)). assert (m4 := Rmin_r (z U 1%nat) (- z U 4%nat)). assert (m5 := Rmin_l (z U 3%nat) (33/100*e)). assert (m6 := Rmin_r (z U 3%nat) (33/100*e)).
assert (mp : 0 < m) by (unfold m; repeat apply Rmin_pos; lra). fold m in m1, m2.
destruct (event y z U Dy Az Af m mp) as (d & dp & N). exists d. split; [exact dp|]. intros x Hx. destruct (N x Hx) as (Dx & z' & U' & Az' & Bd & Cl & _). split; [exact Dx|].
assert (c1 := Cl 1%nat ltac:(lia)). assert (c3 := Cl 3%nat ltac:(lia)). assert (c4 := Cl 4%nat ltac:(lia)). assert (c5 := Cl 5%nat ltac:(lia)). apply Rabs_lt_between in c1. apply Rabs_lt_between in c3. apply Rabs_lt_between in c4. apply Rabs_lt_between in c5. destruct (arc_end e x z' U' Az') as (e0 & e1' & e4 & e5).
destruct (Req_dec (z' U' 5%nat) 0) as [E|E]; [left; exists z', U'; split; [exact Az'|]; split; [lra|]; split; [exact E|lra]|right].
assert (Z0 : z' U' 0%nat = 0) by (destruct (Req_dec (z' U' 0%nat) 0) as [E'|E']; [exact E'|exfalso; apply Bd; unfold ok; lra]).
exists (z' U' 6%nat, z' U' 3%nat). split; [exists z', U'; split; [exact Az'|]; split; [exact Z0|]; split; [lra|]; split; [lra|reflexivity]|]. destruct (end_S e x z' U' Dx Az' Z0) as (_ & E2 & _). split; [cbn [snd]; lra|rewrite <- E2; lra].
Qed.
Lemma open_Ie y : D y -> Ie y -> exists d, 0 < d /\ forall x, near x y d -> D x /\ (Ie x \/ exists x', fX x x' /\ N0 x').
Proof.
intros Dy (z & U & Az & H1 & H5 & W). destruct (arc_reg e y z U Dy Az) as (k & kp & S & I & P). assert (U0 : 0 < U) by apply Az. destruct (I U ltac:(lra)) as (I1 & I2 & I3 & I4). assert (PU := P U ltac:(lra)). assert (H4 : z U 5%nat < 0) by nra.
assert (Af : exists d, 0 < d /\ forall u, U < u < U+d -> bad (z u)).
{ destruct (arc_end e y z U Az) as (_ & c0 & _). destruct (Req_dec (z U 1%nat) 0) as [E|E]; [now apply (after_X y)|]. assert (Dd := dE1 e z _ _ U S ltac:(lra)). rewrite H5 in Dd.
  destruct (der_pos (fun u => z u 4%nat) U _ Dd) as (d & dp & Hd); [|exact H5|exists d; split; [exact dp|]; intros u Hu; right; right; left; now apply Hd].
  assert (0 < z U 1%nat) by lra. replace (2*z U 0%nat*z U 1%nat*(0*(z U 2%nat*z U 1%nat + z U 3%nat*z U 0%nat) + e*z U 1%nat*z U 2%nat)) with (2*e*z U 0%nat*z U 1%nat*z U 1%nat*z U 2%nat) by ring. repeat apply Rmult_lt_0_compat; lra. }
set (m := Rmin (Rmin (z U 0%nat) (- z U 5%nat)) (Rmin (z U 2%nat) (33/100*e))). assert (m1 := Rmin_l (Rmin (z U 0%nat) (- z U 5%nat)) (Rmin (z U 2%nat) (33/100*e))). assert (m2 := Rmin_r (Rmin (z U 0%nat) (- z U 5%nat)) (Rmin (z U 2%nat) (33/100*e))). assert (m3 := Rmin_l (z U 0%nat) (- z U 5%nat)). assert (m4 := Rmin_r (z U 0%nat) (- z U 5%nat)). assert (m5 := Rmin_l (z U 2%nat) (33/100*e)). assert (m6 := Rmin_r (z U 2%nat) (33/100*e)).
assert (mp : 0 < m) by (unfold m; repeat apply Rmin_pos; lra). fold m in m1, m2.
destruct (event y z U Dy Az Af m mp) as (d & dp & N). exists d. split; [exact dp|]. intros x Hx. destruct (N x Hx) as (Dx & z' & U' & Az' & Bd & Cl & _). split; [exact Dx|].
assert (c1 := Cl 0%nat ltac:(lia)). assert (c3 := Cl 2%nat ltac:(lia)). assert (c4 := Cl 5%nat ltac:(lia)). assert (c5 := Cl 4%nat ltac:(lia)). apply Rabs_lt_between in c1. apply Rabs_lt_between in c3. apply Rabs_lt_between in c4. apply Rabs_lt_between in c5. destruct (arc_end e x z' U' Az') as (e0 & e1' & e4 & e5).
destruct (Req_dec (z' U' 4%nat) 0) as [E|E]; [left; exists z', U'; split; [exact Az'|]; split; [lra|]; split; [exact E|lra]|right].
assert (Z0 : z' U' 1%nat = 0) by (destruct (Req_dec (z' U' 1%nat) 0) as [E'|E']; [exact E'|exfalso; apply Bd; unfold ok; lra]).
exists (z' U' 6%nat, z' U' 2%nat). split; [exists z', U'; split; [exact Az'|]; split; [exact Z0|]; split; [lra|]; split; [lra|reflexivity]|]. destruct (end_X e x z' U' Dx Az' Z0) as (_ & E2 & _). split; [cbn [snd]; lra|rewrite <- E2; lra].
Qed.
(* ---------- near a triple collision ---------- *)
Lemma fall_end x z U : D x -> arc x z U -> ok (z U) -> z U 2%nat < 0 -> z U 3%nat < 0 -> forall z2 U2, arc x z2 U2 -> ~ ok (z2 U2) ->
  z2 U2 6%nat <= z U 6%nat /\ (0 < z2 U2 0%nat -> z2 U2 2%nat < 0) /\ (0 < z2 U2 1%nat -> z2 U2 3%nat < 0).
Proof.
intros Dx Az Oz W1 W2 z2 U2 A2 B2. assert (U0 : 0 < U) by apply Az. assert (U20 : 0 < U2) by apply A2.
assert (L : U < U2). { destruct (Rlt_dec U U2) as [L|L]; [exact L|exfalso]. apply B2. apply (ok_ext (z U2)); [intros i Hi; symmetry; apply (agree e x z2 U2 z U A2 Az ltac:(lra) U2 ltac:(lra) i Hi)|]. destruct (Req_dec U2 U) as [->|N]; [exact Oz|apply Az; lra]. }
assert (Ag := agree e x z U z2 U2 Az A2 ltac:(lra) U ltac:(lra)). rewrite !Ag in W1, W2 by lia. rewrite (Ag 6%nat) by lia. assert (Oz2 : ok (z2 U)) by (apply (ok_ext (z U)); auto).
destruct (arc_reg e x z2 U2 Dx A2) as (k & kp & S & I & P). assert (O : forall u, U <= u < U2 -> ok (z2 u)) by (intros u Hu; apply A2; lra).
assert (V1 : forall u, U <= u <= U2 -> 0 < z2 u 0%nat -> z2 u 2%nat < 0). { intros u Hu X. apply (w1_stays e He z2 (-k) (U2+k) S I P U u); try lra. intros v Hv. destruct (Req_dec v u) as [->|N]; [exact X|destruct (O v ltac:(lra)); assumption]. }
assert (V2 : forall u, U <= u <= U2 -> 0 < z2 u 1%nat -> z2 u 3%nat < 0). { intros u Hu X. apply (w2_stays e He z2 (-k) (U2+k) S I P U u); try lra. intros v Hv. destruct (Req_dec v u) as [->|N]; [exact X|destruct (O v ltac:(lra)) as (_ & ? & _); assumption]. }
split; [|split; [apply V1; lra|apply V2; lra]]. apply Ropp_le_cancel. apply (incr (fun u => - z2 u 6%nat) (fun u => - (z2 u 6%nat*(z2 u 0%nat*z2 u 1%nat*(z2 u 2%nat*z2 u 1%nat + z2 u 3%nat*z2 u 0%nat)))) U U2 ltac:(lra)).
- intros v Hv. apply (is_derive_opp (fun u => z2 u 6%nat)). apply (drh e z2 (-k) (U2+k) v S). lra.
- intros v Hv. apply (continuous_opp (fun u => z2 u 6%nat)). eapply der_cont. apply (drh e z2 (-k) (U2+k) v S). lra.
- intros v Hv. destruct (O v ltac:(lra)) as (o1 & o2 & _). assert (v1 := V1 v ltac:(lra) o1). assert (v2 := V2 v ltac:(lra) o2). assert (Pv := P v ltac:(lra)).
  replace (- (z2 v 6%nat*(z2 v 0%nat*z2 v 1%nat*(z2 v 2%nat*z2 v 1%nat + z2 v 3%nat*z2 v 0%nat)))) with (z2 v 6%nat*(z2 v 0%nat*z2 v 1%nat*((- z2 v 2%nat)*z2 v 1%nat + (- z2 v 3%nat)*z2 v 0%nat))) by ring.
  apply Rmult_le_pos; [lra|]. apply Rmult_le_pos; [apply Rmult_le_pos; lra|]. apply Rplus_le_le_0_compat; apply Rmult_le_pos; lra.
Qed.
Lemma open_Tr y : D y -> Tr y -> forall eta, 0 < eta -> exists d, 0 < d /\ forall x, near x y d -> D x /\ (Tr x \/ exists x', (fS x x' \/ fX x x') /\ snd x' < 0 /\ fst x' < eta).
Proof.
intros Dy T eta Heta. destruct (T (eta/2) ltac:(lra)) as (z & U & Az & Oz & Rh & W1 & W2). destruct Az as (U0 & (k & kp & S) & Z & O).
set (q := Rmin (eta/2) (Rmin (- z U 2%nat/2) (- z U 3%nat/2))). assert (q1 := Rmin_l (eta/2) (Rmin (- z U 2%nat/2) (- z U 3%nat/2))). assert (q2 := Rmin_r (eta/2) (Rmin (- z U 2%nat/2) (- z U 3%nat/2))). assert (q3 := Rmin_l (- z U 2%nat/2) (- z U 3%nat/2)). assert (q4 := Rmin_r (- z U 2%nat/2) (- z U 3%nat/2)).
assert (qp : 0 < q) by (unfold q; repeat apply Rmin_pos; lra). fold q in q1, q2.
destruct (near_arc y z U k U Dy kp S Z ltac:(lra) ltac:(intros u Hu; destruct (Req_dec u U) as [->|N]; [exact Oz|apply O; lra]) q qp) as (d & dp & N).
exists d. split; [exact dp|]. intros x Hx. destruct (N x Hx) as (Dx & z' & k' & k'p & S' & Z' & Cl & O'). split; [exact Dx|]. specialize (Cl U ltac:(lra)).
assert (c2 := Cl 2%nat ltac:(lia)). assert (c3 := Cl 3%nat ltac:(lia)). assert (c6 := Cl 6%nat ltac:(lia)). apply Rabs_le_between in c2. apply Rabs_le_between in c3. apply Rabs_le_between in c6.
assert (A' : arc x z' U) by (split; [exact U0|]; split; [exists k'; auto|]; split; [exact Z'|intros; apply O'; lra]). assert (OU : ok (z' U)) by (apply O'; lra). assert (F := fall_end x z' U Dx A' OU ltac:(lra) ltac:(lra)).
destruct (five e He x Dx) as [(x' & H)|[(x' & H)|[H|[H|H]]]].
- right. exists x'. split; [now left|]. destruct H as (z2 & U2 & A2 & H0 & H4 & H5 & ->). destruct (hit1 e x z2 U2 Dx A2 H0) as (X2 & _). destruct (F z2 U2 A2 ltac:(intros (o1 & _); lra)) as (f1 & _ & f3). cbn [fst snd]. split; [apply f3; lra|lra].
- right. exists x'. split; [now right|]. destruct H as (z2 & U2 & A2 & H0 & H4 & H5 & ->). destruct (hit2 e x z2 U2 Dx A2 H0) as (X2 & _). destruct (F z2 U2 A2 ltac:(intros (_ & o1 & _); lra)) as (f1 & f2 & _). cbn [fst snd]. split; [apply f2; lra|lra].
- exfalso. destruct H as (z2 & U2 & A2 & H1 & H5 & W). destruct (F z2 U2 A2 ltac:(intros (_ & _ & _ & o1); lra)) as (_ & _ & f3). specialize (f3 H1). lra.
- exfalso. destruct H as (z2 & U2 & A2 & H1 & H5 & W). destruct (F z2 U2 A2 ltac:(intros (_ & _ & o1 & _); lra)) as (_ & f2 & _). specialize (f2 H1). lra.
- now left.
Qed.

(* ---------- only one thing happens ---------- *)
Lemma same_end x z U z2 U2 : arc x z U -> arc x z2 U2 -> ~ ok (z U) -> ~ ok (z2 U2) -> forall i, (i < 8)%nat -> z U i = z2 U2 i.
Proof.
intros A1 A2 B1 B2. assert (K : forall z U z2 U2, arc x z U -> arc x z2 U2 -> ~ ok (z U) -> U < U2 -> False).
{ clear. intros z U z2 U2 A1 A2 B1 L. assert (U0 : 0 < U) by apply A1. apply B1. apply (ok_ext (z2 U)); [intros i Hi; symmetry; apply (agree e x z U z2 U2 A1 A2 ltac:(lra) U ltac:(lra) i Hi)|apply A2; lra]. }
destruct (Rtotal_order U U2) as [L|[->|L]]; [exfalso; eauto| |exfalso; eauto]. assert (U0 : 0 < U2) by apply A1. intros i Hi. apply (agree e x z U2 z2 U2 A1 A2 ltac:(lra) U2 ltac:(lra) i Hi).
Qed.
Lemma S_S x x1 x2 : fS x x1 -> fS x x2 -> x1 = x2.
Proof. intros (z & U & A & H0 & H4 & H5 & ->) (z2 & U2 & A2 & H0' & H4' & H5' & ->). assert (E := same_end x z U z2 U2 A A2 ltac:(intros (o & _); lra) ltac:(intros (o & _); lra)). now rewrite !E by lia. Qed.
Lemma X_X x x1 x2 : fX x x1 -> fX x x2 -> x1 = x2.
Proof. intros (z & U & A & H0 & H4 & H5 & ->) (z2 & U2 & A2 & H0' & H4' & H5' & ->). assert (E := same_end x z U z2 U2 A A2 ltac:(intros (_ & o & _); lra) ltac:(intros (_ & o & _); lra)). now rewrite !E by lia. Qed.
Lemma S_X x x1 x2 : D x -> fS x x1 -> fX x x2 -> False.
Proof. intros Dx (z & U & A & H0 & H4 & H5 & _) (z2 & U2 & A2 & H1' & H4' & H5' & _). assert (E := same_end x z U z2 U2 A A2 ltac:(intros (o & _); lra) ltac:(intros (_ & o & _); lra)). destruct (hit1 e x z U Dx A H0) as (X & _). rewrite (E 1%nat) in X by lia. lra. Qed.
Lemma S_Oe x x1 : fS x x1 -> Oe x -> False.
Proof. intros (z & U & A & H0 & H4 & H5 & _) (z2 & U2 & A2 & H1' & H5' & _). assert (E := same_end x z U z2 U2 A A2 ltac:(intros (o & _); lra) ltac:(intros (_ & _ & _ & o); lra)). rewrite (E 5%nat) in H5 by lia. lra. Qed.
Lemma S_Ie x x1 : fS x x1 -> Ie x -> False.
Proof. intros (z & U & A & H0 & H4 & H5 & _) (z2 & U2 & A2 & H1' & H5' & _). assert (E := same_end x z U z2 U2 A A2 ltac:(intros (o & _); lra) ltac:(intros (_ & _ & o & _); lra)). rewrite (E 4%nat) in H4 by lia. lra. Qed.
Lemma X_Oe x x1 : fX x x1 -> Oe x -> False.
Proof. intros (z & U & A & H0 & H4 & H5 & _) (z2 & U2 & A2 & H1' & H5' & _). assert (E := same_end x z U z2 U2 A A2 ltac:(intros (_ & o & _); lra) ltac:(intros (_ & _ & _ & o); lra)). rewrite (E 5%nat) in H5 by lia. lra. Qed.
Lemma X_Ie x x1 : fX x x1 -> Ie x -> False.
Proof. intros (z & U & A & H0 & H4 & H5 & _) (z2 & U2 & A2 & H1' & H5' & _). assert (E := same_end x z U z2 U2 A A2 ltac:(intros (_ & o & _); lra) ltac:(intros (_ & _ & o & _); lra)). rewrite (E 4%nat) in H4 by lia. lra. Qed.
Lemma Oe_Ie x : D x -> Oe x -> Ie x -> False.
Proof.
intros Dx (z & U & A & H1 & H5 & _) (z2 & U2 & A2 & H1' & H5' & _). assert (E := same_end x z U z2 U2 A A2 ltac:(intros (_ & _ & _ & o); lra) ltac:(intros (_ & _ & o & _); lra)). rewrite <- (E 4%nat) in H5' by lia.
destruct (arc_reg e x z U Dx A) as (k & kp & S & I & P). assert (U0 : 0 < U) by apply A. destruct (I U ltac:(lra)) as (_ & _ & _ & I4). assert (Q := pow2_ge_0 (z U 6%nat)). lra.
Qed.
Lemma Tr_end x z U : D x -> Tr x -> arc x z U -> ok (z U).
Proof.
intros Dx T A. destruct (arc_reg e x z U Dx A) as (k & kp & S & I & P). assert (U0 : 0 < U) by apply A.
destruct (posmin (fun u => z u 6%nat) 0 U ltac:(lra)) as (m & mp & M); [intros u Hu; apply (sol_cont 8 (V e) z (-k) (U+k)); [exact S|lra|lia]|intros u Hu; apply P; lra|].
destruct (T m mp) as (z2 & U2 & A2 & O2 & R2 & _). assert (U20 : 0 < U2) by apply A2. destruct (Rle_dec U2 U) as [L|L].
- exfalso. specialize (M U2 ltac:(lra)). cbv beta in M. rewrite <- (agree e x z2 U2 z U A2 A L U2 ltac:(lra) 6%nat ltac:(lia)) in M. lra.
- apply (ok_ext (z2 U)); [intros i Hi; symmetry; apply (agree e x z U z2 U2 A A2 ltac:(lra) U ltac:(lra) i Hi)|apply A2; lra].
Qed.
Lemma S_Tr x x1 : D x -> fS x x1 -> Tr x -> False. Proof. intros Dx (z & U & A & H0 & _) T. destruct (Tr_end x z U Dx T A). lra. Qed.
Lemma X_Tr x x1 : D x -> fX x x1 -> Tr x -> False. Proof. intros Dx (z & U & A & H0 & _) T. destruct (Tr_end x z U Dx T A) as (_ & ? & _). lra. Qed.
Lemma Oe_Tr x : D x -> Oe x -> Tr x -> False. Proof. intros Dx (z & U & A & H0 & H5 & _) T. destruct (Tr_end x z U Dx T A) as (_ & _ & _ & ?). lra. Qed.
Lemma Ie_Tr x : D x -> Ie x -> Tr x -> False. Proof. intros Dx (z & U & A & H0 & H5 & _) T. destruct (Tr_end x z U Dx T A) as (_ & _ & ? & _). lra. Qed.
End Open.
