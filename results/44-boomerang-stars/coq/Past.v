(* A star which never escapes in the future did not come from infinity either, unless some neighbour escapes: a patch of captured stars would need too much room. *)
From Coq Require Import Reals Lra Lia Psatz Classical ClassicalChoice. From Coquelicot Require Import Coquelicot. Require Import Lips Area Room Sit Air Launch Window Final.
Open Scope R_scope.

(* ---- a square which is a countable union of closed sets: one of them contains a smaller square ---- *)
Definition sq (x0 y0 r x y : R) := Rabs (x-x0) <= r /\ Rabs (y-y0) <= r.
Lemma sq_in x0 y0 r x1 y1 r1 : Rabs (x1-x0) <= r-r1 -> Rabs (y1-y0) <= r-r1 -> forall x y, sq x1 y1 r1 x y -> sq x0 y0 r x y.
Proof. intros A B x y [C D]. split; [replace (x-x0) with ((x-x1)+(x1-x0)) by ring|replace (y-y0) with ((y-y1)+(y1-y0)) by ring]; (eapply Rle_trans; [apply Rabs_triang|lra]). Qed.
Lemma baire (B : nat -> pset) x0 y0 r0 : 0 < r0 -> (forall n x y, sq x0 y0 r0 x y -> ~ B n x y -> exists d, 0 < d /\ forall x' y', sq x y d x' y' -> ~ B n x' y') ->
  (forall x y, sq x0 y0 r0 x y -> exists n, B n x y) -> exists n x1 y1 r1, 0 < r1 /\ (forall x y, sq x1 y1 r1 x y -> sq x0 y0 r0 x y) /\ forall x y, sq x1 y1 r1 x y -> B n x y.
Proof.
intros rp Cl Un. apply NNPP. intro N.
set (ok := fun p : R*R*R => let '(x,y,r) := p in 0 < r /\ forall x' y', sq x y r x' y' -> sq x0 y0 r0 x' y').
set (nx := fun (c : nat*(R*R*R)) (p' : R*R*R) => let '(n,(x,y,r)) := c in let '(x',y',r') := p' in ok (x,y,r) -> 0 < r' /\ Rabs (x'-x) <= r-r' /\ Rabs (y'-y) <= r-r' /\ forall a b, sq x' y' r' a b -> ~ B n a b).
assert (St : forall c, exists p', nx c p').
{ intros (n & ((x & y) & r)). destruct (classic (ok (x,y,r))) as [[r1 I]|K]; [|exists (0,0,0); intro; contradiction].
  assert (F : exists x' y', sq x y (r/2) x' y' /\ ~ B n x' y'). { apply NNPP. intro F. apply N. exists n, x, y, (r/2). split; [lra|split]. intros x' y' [S1 S2]. apply I. split; lra. intros x' y' S. apply NNPP. intro G. apply F. now exists x', y'. }
  destruct F as (x' & y' & [S1 S2] & NB). destruct (Cl n x' y' ltac:(apply I; split; lra) NB) as (d & dp & D). exists (x',y',Rmin d (r/2)). intros _. assert (M1 := Rmin_l d (r/2)). assert (M2 := Rmin_r d (r/2)). split; [apply Rmin_glb_lt; lra|split; [lra|split; [lra|]]]. intros a b [A1 A2]. apply D. split; lra. }
destruct (choice nx St) as (f & Hf). set (s := fix s n := match n with O => (x0,y0,r0) | S n => f (n, s n) end).
set (X := fun n => fst (fst (s n))). set (Y := fun n => snd (fst (s n))). set (Ra := fun n => snd (s n)).
assert (Es : forall n, s n = (X n,Y n,Ra n)) by (intro n; unfold X, Y, Ra; now destruct (s n) as ((? & ?) & ?)).
assert (K : forall n, ok (X n,Y n,Ra n)).
{ induction n as [|n IH]. { split; [exact rp|]. unfold X, Y, Ra. simpl. intros x y H. exact H. }
  assert (T := Hf (n,(X n,Y n,Ra n))). rewrite <- (Es n) in T. change (f (n, s n)) with (s (S n)) in T. rewrite (Es (S n)) in T. unfold nx in T. rewrite (Es n) in T. destruct (T IH) as (T1 & T2 & T3 & _). split; [exact T1|]. intros x y S. apply (proj2 IH). now apply (sq_in _ _ _ _ _ _ T2 T3). }
assert (Ne : forall n, 0 < Ra (S n) /\ Rabs (X (S n)-X n) <= Ra n-Ra (S n) /\ Rabs (Y (S n)-Y n) <= Ra n-Ra (S n) /\ forall a b, sq (X (S n)) (Y (S n)) (Ra (S n)) a b -> ~ B n a b).
{ intro n. assert (T := Hf (n,(X n,Y n,Ra n))). rewrite <- (Es n) in T. change (f (n, s n)) with (s (S n)) in T. rewrite (Es (S n)) in T. unfold nx in T. rewrite (Es n) in T. exact (T (K n)). }
(* nested intervals *)
assert (L : forall Z : nat -> R, (forall n, 0 < Ra n) -> (forall n, Rabs (Z (S n)-Z n) <= Ra n-Ra (S n)) -> exists z, forall n, Rabs (z-Z n) <= Ra n).
{ intros Z Rp NZ. assert (G : forall n k, Rabs (Z (n+k)%nat-Z n) <= Ra n-Ra (n+k)%nat). { intros n k. induction k as [|k IH]; [rewrite Nat.add_0_r, !Rminus_diag_eq, Rabs_R0 by reflexivity; lra|]. rewrite Nat.add_succ_r. replace (Z (S (n+k))-Z n) with ((Z (S (n+k))-Z (n+k)%nat)+(Z (n+k)%nat-Z n)) by ring. eapply Rle_trans; [apply Rabs_triang|]. specialize (NZ (n+k)%nat). lra. }
  assert (G2 : forall n m, Z m-Ra m <= Z n+Ra n). { intros n m. destruct (Nat.le_gt_cases n m) as [l|l]. replace m with (n+(m-n))%nat by lia. specialize (G n (m-n)%nat). apply Rabs_le_between in G. specialize (Rp (n+(m-n))%nat). lra. replace n with (m+(n-m))%nat by lia. specialize (G m (n-m)%nat). apply Rabs_le_between in G. specialize (Rp (m+(n-m))%nat). lra. }
  destruct (completeness (fun z => exists m, z = Z m-Ra m)) as (z & U & V); [exists (Z O+Ra O); intros x (m & ->); apply G2|exists (Z O-Ra O); now exists O|].
  exists z. intro n. apply Rabs_le. split; [assert (T := U (Z n-Ra n) (ex_intro _ n eq_refl)); lra|]. assert (T := V (Z n+Ra n) ltac:(intros x (m & ->); apply G2)). lra. }
assert (Rp : forall n, 0 < Ra n) by (intro n; apply (K n)).
destruct (L X Rp (fun n => proj1 (proj2 (Ne n)))) as (x & Hx). destruct (L Y Rp (fun n => proj1 (proj2 (proj2 (Ne n))))) as (y & Hy).
destruct (Un x y) as (n & Bn). { assert (T := conj (Hx O) (Hy O)). exact T. } exact (proj2 (proj2 (proj2 (Ne n))) x y (conj (Hx (S n)) (Hy (S n))) Bn).
Qed.

Section Past.
Variable e : R.
Hypothesis He : 0 < e < 1.
Notation mot := (motion (rho e) (fz e)).

(* ---- falling from infinity ---- *)
Lemma falling z w b : mot z w -> 0 < z b -> w b < 0 -> 2 < w b^2*z b -> forall s, s <= b -> 0 < z s /\ w s < 0.
Proof.
intros H A B C s Hs. assert (Hr := neg e _ _ (rev e z w H)). assert (L : lau (fun u => -- z (-u)) (fun u => - w (-u)) (-b)). { unfold lau. rewrite !Ropp_involutive. split; [exact A|split; [lra|]]. replace ((- w b)^2) with (w b^2) by ring. exact C. }
destruct (lau_keep e He _ _ (-b) Hr L (-s) ltac:(lra)) as (P & Q & _). cbv beta in P, Q. rewrite !Ropp_involutive in P. rewrite Ropp_involutive in Q. split; [exact P|lra].
Qed.
Lemma speed_bound z w Z b : mot z w -> (forall s, b <= s -> Rabs (z s) <= Z) -> forall s, b <= s -> Rabs (w s) <= MM e+(2*Z+1)/(1-e).
Proof.
intros H B s Hs. set (k := (2*Z+1)/(1-e)). assert (Ek : (1-e)*k = 2*Z+1) by (unfold k; field; lra). assert (Zp : 0 <= Z) by (eapply Rle_trans; [apply Rabs_pos|apply (B s Hs)]). assert (kp : 0 < k) by (unfold k; apply Rdiv_lt_0_compat; lra). assert (Mp := MM1 e He).
assert (T : forall z w, mot z w -> (forall s, b <= s -> Rabs (z s) <= Z) -> w s <= MM e+k).
{ clear -He Hs Ek kp Mp Zp. intros z w H B. apply Rnot_lt_le. intro F.
  assert (W : forall t, s <= t <= s+1 -> k <= w t). { intros t Ht. assert (X := mvt_bound w (fun s => - fz e s (z s)) s t (MM e) ltac:(lra) ltac:(intros; apply H) ltac:(intros x _; cbv beta; rewrite Rabs_Ropp; now apply fzb)). apply Rabs_le_between in X. assert (MM e*(t-s) <= MM e*1) by (apply Rmult_le_compat_l; lra). lra. }
  assert (X := up (fun t => z t-(2*Z+1)*(t-s)) (fun t => rho e t*w t-(2*Z+1)) s (s+1) ltac:(lra)). cbv beta in X.
  assert (Y : z s-(2*Z+1)*(s-s) <= z (s+1)-(2*Z+1)*(s+1-s)). { apply X. intros x _. apply @is_derive_minus; [apply H|]. auto_derive; [exact I|ring]. intros x Hx. assert (R := rho_b e He x). specialize (W x ltac:(lra)). rewrite <- Ek. assert ((1-e)*k <= rho e x*w x) by (apply Rmult_le_compat; lra). lra. }
  assert (B1 := B s Hs). assert (B2 := B (s+1) ltac:(lra)). apply Rabs_le_between in B1. apply Rabs_le_between in B2. lra. }
apply Rabs_le. split; [|now apply (T z w)]. assert (X := T _ _ (neg e z w H)). cbv beta in X. specialize (X ltac:(intros t Ht; rewrite Rabs_Ropp; now apply B)). lra.
Qed.

(* ---- a square of stars which fall from infinity cannot be captured ---- *)
Lemma no_capture b x1 y1 r : 0 < r -> r < x1 -> y1+r < 0 -> (forall x y, sq x1 y1 r x y -> 2 < y^2*x) -> (forall z w, mot z w -> sq x1 y1 r (z b) (w b) -> forall u, b <= u -> ~ thrown z w u) -> False.
Proof.
intros rp X1 Y1 inc calm. assert (pi0 := PI_RGT_0). set (q := (1-e)*-(y1+r)). assert (qp : 0 < q) by (unfold q; apply Rmult_lt_0_compat; lra).
set (r' := Rmin (r/2) (q*(2*PI)/4)). assert (r'p : 0 < r') by (apply Rmin_glb_lt; [lra|]; assert (0 < q*(2*PI)) by (apply Rmult_lt_0_compat; lra); lra). assert (r1 : r' <= r/2) by apply Rmin_l. assert (r2 : r' <= q*(2*PI)/4) by apply Rmin_r.
(* a star of the small square does not come back into it, one or more turns later *)
assert (wander : forall z w n, mot z w -> sq x1 y1 r' (z b) (w b) -> sq x1 y1 r' (z (b+2*PI*INR (S n))) (w (b+2*PI*INR (S n))) -> False).
{ intros z w n H [A1 A2] [B1 B2]. rewrite S_INR in *. set (t := 2*PI*(INR n+1)) in *. assert (Et : t = 2*PI*IZR (Z.of_nat n+1)) by (unfold t; rewrite plus_IZR, <- INR_IZR_INZ; ring). assert (np := pos_INR n). assert (tp : 2*PI <= t) by (unfold t; nra).
  apply Rabs_le_between in A1. apply Rabs_le_between in A2. apply Rabs_le_between in B1. apply Rabs_le_between in B2.
  assert (F : forall s, s <= b -> 0 < z (s+t) /\ w (s+t) < 0). { assert (Hs := shift e z w (Z.of_nat n+1)%Z H). rewrite <- Et in Hs. apply (falling _ _ b Hs); cbv beta; [lra|lra|]. apply inc. split; apply Rabs_le; lra. }
  assert (G : z (b+t) <= z b-q*t). { assert (T := down (fun s => z s+q*(s-b)) (fun s => rho e s*w s+q) b (b+t) ltac:(lra)). cbv beta in T. enough (z (b+t)+q*(b+t-b) <= z b+q*(b-b)) by lra. apply T. intros x _. apply @is_derive_plus; [apply H|]. auto_derive; [exact I|ring].
    intros x Hx. assert (W : w x <= w b). { left. apply (slowing e He z w b x H); [lra|]. intros y Hy. replace y with (y-t+t) by ring. apply F. lra. } assert (R := rho_b e He x). unfold q. assert ((1-e)*-(y1+r) <= rho e x*- w x) by (apply Rmult_le_compat; lra). lra. }
  assert (q*(2*PI) <= q*t) by (apply Rmult_le_compat_l; lra). lra. }
(* each of them is bounded ; so a smaller square is bounded uniformly *)
assert (sub : forall x y, sq x1 y1 r' x y -> sq x1 y1 r x y) by (intros x y [A B]; split; lra).
destruct (baire (fun n x y => forall z w, mot z w -> z b = x -> w b = y -> forall s, b <= s -> Rabs (z s) <= INR n) x1 y1 r' r'p) as (n & x2 & y2 & a & ap & S2 & Bd).
{ intros n x y S N. destruct (start e He b x y) as (z & w & H & E1 & E2).
  assert (X : exists s, b <= s /\ INR n < Rabs (z s)). { apply NNPP. intro X. apply N. intros z' w' H' F1 F2 s Hs. rewrite <- (proj1 (same e He z w z' w' b H H' ltac:(now rewrite E1) ltac:(now rewrite E2) s)). apply Rnot_lt_le. intro Y. apply X. now exists s. }
  destruct X as (s & Hs & Hz). destruct (uniform e He z w b H s s (Rabs (z s)-INR n) (Rle_refl s) ltac:(lra)) as (d & dp & D). exists d. split; [exact dp|]. intros x' y' [D1 D2] Bn. destruct (start e He b x' y') as (z' & w' & H' & F1 & F2).
  specialize (Bn z' w' H' F1 F2 s Hs). specialize (D z' w' ltac:(split; [exact H'|]; rewrite E1, E2, F1, F2, (Rabs_minus_sym x), (Rabs_minus_sym y); now split) s ltac:(lra)). assert (T := Rabs_triang_inv (z s) (z' s)). lra. }
{ intros x y S. destruct (start e He b x y) as (z & w & H & E1 & E2).
  assert (Bz : exists Z, forall s, b <= s -> Rabs (z s) <= Z).
  { apply NNPP. intro N. destruct (near_unbounded e He z w b (r/2) H ltac:(lra)) as (z' & w' & H' & D1 & D2 & u & Hu & Th).
    - intros Z T. apply NNPP. intro F. assert (Ct : forall s, b <= s <= Rmax b T -> continuity_pt (fun s => Rabs (z s)) s) by (intros s _; apply continuity_pt_filterlim; apply (continuous_comp z Rabs); [now apply (zc e z w)|apply continuous_Rabs]).
      destruct (continuity_ab_maj (fun s => Rabs (z s)) b (Rmax b T) (Rmax_l _ _) Ct) as (c & Hc & _). apply N. exists (Rmax Z (Rabs (z c))). intros s Hs. destruct (Rle_dec s (Rmax b T)) as [l|l]; [eapply Rle_trans; [apply Hc; lra|apply Rmax_r]|]. eapply Rle_trans; [|apply Rmax_l]. apply Rnot_lt_le. intro X. apply F. exists s. split; [|exact X]. assert (M := Rmax_r b T). lra.
    - destruct S as [S3 S4]. apply (calm z' w' H') with (u := u); [|exact Hu|exact Th]. rewrite E1 in D1. rewrite E2 in D2. split; [replace (z' b-x1) with ((z' b-x)+(x-x1)) by ring|replace (w' b-y1) with ((w' b-y)+(y-y1)) by ring]; (eapply Rle_trans; [apply Rabs_triang|lra]). }
  destruct Bz as (Z & BZ). destruct (INR_unbounded Z) as (n & Hn). exists n. intros z' w' H' F1 F2 s Hs. rewrite <- (proj1 (same e He z w z' w' b H H' ltac:(now rewrite E1) ltac:(now rewrite E2) s)). specialize (BZ s Hs). lra. }
(* its images, one turn after the other, are disjoint and stay in a box *)
set (W := MM e+(2*INR n+1)/(1-e)). set (F := fun j x y => exists z w, mot z w /\ z (b+2*PI*INR j) = x /\ w (b+2*PI*INR j) = y /\ Rabs (z b-x2) < a /\ Rabs (w b-y2) < a).
assert (np := pos_INR n). assert (Wp : 0 <= W). { unfold W. assert (M := MM1 e He). assert (0 <= (2*INR n+1)/(1-e)) by (apply dpos; lra). lra. }
assert (Fc : forall j, cont (F j) (2*a*a)) by (intro j; apply (area_kept e He b (b+2*PI*INR j) x2 y2 a); [assert (J := pos_INR j); assert (0 <= 2*PI*INR j) by (apply Rmult_le_pos; lra); lra|exact ap|nra]).
assert (Fd : forall i j x y, (i < j)%nat -> F i x y -> F j x y -> False).
{ intros i j x y Hij (z & w & H & E1 & E2 & A1 & A2) (z' & w' & H' & F1 & F2 & B1 & B2). set (k := (j-i)%nat). assert (Ej : 2*PI*INR j = 2*PI*INR i+2*PI*INR k) by (unfold k; rewrite minus_INR by lia; ring).
  assert (Sh := shift e z' w' (Z.of_nat k) H'). rewrite <- INR_IZR_INZ in Sh. assert (S := same e He z w _ _ (b+2*PI*INR i) H Sh). cbv beta in S. destruct (S ltac:(rewrite E1, <- F1; f_equal; rewrite Ej; ring) ltac:(rewrite E2, <- F2; f_equal; rewrite Ej; ring) b) as [G1 G2].
  assert (Kk : k = Datatypes.S (k-1)) by (unfold k; lia). apply (wander z' w' (k-1)%nat H'); [apply S2; split; lra|]. rewrite <- Kk, <- G1, <- G2. apply S2. split; lra. }
assert (Un : forall m, cont (fun x y => exists j, (j < m)%nat /\ F j x y) (INR m*(2*a*a))).
{ induction m as [|m IH]. { exists nil. simpl. split; [exact I|lra]. }
  rewrite S_INR, Rmult_plus_distr_r, Rmult_1_l. apply (cont_add _ (F m) _ _ _ IH (Fc m)).
  - intros x y (j & Hj & Fj) Fm. exact (Fd j m x y Hj Fj Fm).
  - intros x y (j & Hj & Fj). exists j. split; [lia|exact Fj].
  - intros x y Fm. exists m. split; [lia|exact Fm]. }
assert (a2 : 0 < 2*a*a) by nra. destruct (INR_unbounded (4*INR n*W/(2*a*a))) as (m & Hm).
assert (T := box_bound (fun x y => exists j, (j < m)%nat /\ F j x y) (INR n) W (INR m*(2*a*a)) np Wp).
assert (L : INR m*(2*a*a) <= 4*INR n*W).
{ apply T; [|apply Un]. intros x y (j & _ & (z & w & H & E1 & E2 & A1 & A2)). assert (J := pos_INR j). assert (Bj : b <= b+2*PI*INR j) by (assert (0 <= 2*PI*INR j) by (apply Rmult_le_pos; lra); lra).
  assert (BB : forall s, b <= s -> Rabs (z s) <= INR n) by (apply (Bd (z b) (w b) ltac:(split; lra) z w H eq_refl eq_refl)). rewrite <- E1, <- E2. split; [now apply BB|]. now apply (speed_bound z w (INR n) b H BB). }
apply (Rmult_gt_compat_r (2*a*a)) in Hm; [|exact a2]. replace (4*INR n*W/(2*a*a)*(2*a*a)) with (4*INR n*W) in Hm by (field; lra). lra.
Qed.
End Past.
