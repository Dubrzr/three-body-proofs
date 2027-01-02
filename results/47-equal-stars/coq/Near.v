(* Result XLVII. Masses which are almost equal : by compactness, the theorem for n equal masses remains true next to them. *)
From Coq Require Import Reals Lra Lia Arith Classical Epsilon.
From Coquelicot Require Import Coquelicot.
Require Import Sums.
Require Plane Blocks.
Open Scope R_scope.

(* a point : the masses, the coordinates x, the coordinates y *)
Definition pt := ((nat -> R)*((nat -> R)*(nat -> R)))%type.
Definition zm (z : pt) := fst z. Definition zx (z : pt) := fst (snd z). Definition zy (z : pt) := snd (snd z).
Definition near (n : nat) (X Y : nat -> R) (P : pt -> Prop) : Prop :=
  exists d : posreal, forall z : pt, (forall i, (i < n)%nat -> Rabs (zm z i - 1) < d /\ Rabs (zx z i - X i) < d /\ Rabs (zy z i - Y i) < d) -> P z.
Global Instance near_filter n X Y : Filter (near n X Y).
Proof.
constructor.
- exists (mkposreal 1 Rlt_0_1). auto.
- intros P Q [d1 H1] [d2 H2]. assert (L : 0 < Rmin d1 d2) by (apply Rmin_pos; apply cond_pos). exists (mkposreal _ L). intros z Hz.
  assert (L1 := Rmin_l d1 d2). assert (L2 := Rmin_r d1 d2). split; [apply H1|apply H2]; intros i Hi; destruct (Hz i Hi) as (A & B & C); simpl in *; repeat split; lra.
- intros P Q H [d K]. exists d. intros z Hz. apply H, K, Hz.
Qed.

Section Continuity.
Variable n : nat.
Variables X Y : nat -> R.
Definition cv (f : pt -> R) (l : R) : Prop := filterlim f (near n X Y) (locally l).
Lemma cv_c l : cv (fun _ => l) l. Proof. apply filterlim_const. Qed.
Lemma cv_ext f g l : (forall z, f z = g z) -> cv f l -> cv g l. Proof. intros H. apply filterlim_ext. exact H. Qed.
Lemma cv_coord (c : pt -> nat -> R) (t : nat -> R) i : (i < n)%nat -> (forall d z, (forall i, (i < n)%nat -> Rabs (zm z i - 1) < d /\ Rabs (zx z i - X i) < d /\ Rabs (zy z i - Y i) < d) -> Rabs (c z i - t i) < d) -> cv (fun z => c z i) (t i).
Proof. intros Hi H. apply filterlim_locally. intros eps. exists eps. intros z Hz. exact (H eps z Hz). Qed.
Lemma cv_m i : (i < n)%nat -> cv (fun z => zm z i) 1. Proof. intros Hi. apply (cv_coord zm (fun _ => 1) i Hi). intros d z Hz. apply (Hz i Hi). Qed.
Lemma cv_x i : (i < n)%nat -> cv (fun z => zx z i) (X i). Proof. intros Hi. apply (cv_coord zx X i Hi). intros d z Hz. apply (Hz i Hi). Qed.
Lemma cv_y i : (i < n)%nat -> cv (fun z => zy z i) (Y i). Proof. intros Hi. apply (cv_coord zy Y i Hi). intros d z Hz. apply (Hz i Hi). Qed.
Lemma cv_add f g a b : cv f a -> cv g b -> cv (fun z => f z + g z) (a + b).
Proof. intros F G. exact (@filterlim_comp_2 pt R R R (near n X Y) (locally a) (locally b) (locally (a + b)) _ f g Rplus F G (filterlim_plus a b)). Qed.
Lemma cv_mul f g a b : cv f a -> cv g b -> cv (fun z => f z*g z) (a*b).
Proof. intros F G. exact (@filterlim_comp_2 pt R R R (near n X Y) (locally a) (locally b) (locally (a*b)) _ f g Rmult F G (filterlim_mult a b)). Qed.
Lemma cv_sub f g a b : cv f a -> cv g b -> cv (fun z => f z - g z) (a - b).
Proof. intros F G. apply (cv_ext (fun z => f z + (-1)*g z)); [intros; ring|]. replace (a - b) with (a + (-1)*b) by ring. apply cv_add; [exact F|]. apply cv_mul; [apply cv_c|exact G]. Qed.
Lemma cv_inv f a : a <> 0 -> cv f a -> cv (fun z => /f z) (/a).
Proof. intros H F. exact (filterlim_comp _ _ _ f Rinv _ _ _ F (continuous_Rinv a H)). Qed.
Lemma cv_sqrt f a : cv f a -> cv (fun z => sqrt (f z)) (sqrt a).
Proof. intros F. exact (filterlim_comp _ _ _ f sqrt _ _ _ F (continuous_sqrt a)). Qed.
Lemma cv_sm k (f : pt -> nat -> R) l : (forall i, (i < k)%nat -> cv (fun z => f z i) (l i)) -> cv (fun z => sm k (f z)) (sm k l).
Proof. induction k; intros H; simpl; [apply cv_c|]. apply cv_add; [apply IHk; intros; apply H; lia|apply H; lia]. Qed.
Lemma cv_od i j f a : (i <> j -> cv f a) -> cv (fun z => od i j (f z)) (od i j a).
Proof. intros H. unfold od. destruct (Nat.eqb_spec i j) as [E|N]; [apply cv_c|now apply H]. Qed.
Lemma cv_lt f a : a < 0 -> cv f a -> near n X Y (fun z => f z < 0).
Proof.
intros H F. assert (P : 0 < - a) by lra. apply (proj1 (filterlim_locally f a)) with (eps := mkposreal _ P) in F. revert F. apply filter_imp. intros z B.
change (Rabs (f z - a) < - a) in B. apply Rabs_def2 in B. lra.
Qed.
Lemma cv_ne f a : a <> 0 -> cv f a -> near n X Y (fun z => f z <> 0).
Proof.
intros H F. assert (P := Rabs_pos_lt a H). apply (proj1 (filterlim_locally f a)) with (eps := mkposreal _ P) in F. revert F. apply filter_imp. intros z B E.
change (Rabs (f z - a) < Rabs a) in B. rewrite E in B. replace (0 - a) with (- a) in B by ring. rewrite Rabs_Ropp in B. lra.
Qed.

Lemma cv_r2 i j : (i < n)%nat -> (j < n)%nat -> cv (fun z => Plane.r2 (zx z) (zy z) i j) (Plane.r2 X Y i j).
Proof. intros Hi Hj. unfold Plane.r2. apply cv_add; apply cv_mul; apply cv_sub; (apply cv_x || apply cv_y); assumption. Qed.
Hypothesis apart : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 X Y i j.
Lemma cv_w i j : (i < n)%nat -> (j < n)%nat -> i <> j -> cv (fun z => Plane.w (zx z) (zy z) i j) (Plane.w X Y i j).
Proof.
intros Hi Hj N. unfold Plane.w, Plane.r. assert (Q := sqrt_lt_R0 _ (apart i j Hi Hj N)).
assert (K : cv (fun z => /sqrt (Plane.r2 (zx z) (zy z) i j)) (/sqrt (Plane.r2 X Y i j))) by (apply cv_inv; [lra|apply cv_sqrt, cv_r2; assumption]).
repeat apply cv_mul; exact K.
Qed.
Lemma cv_ir2 i j : (i < n)%nat -> (j < n)%nat -> i <> j -> cv (fun z => /Plane.r2 (zx z) (zy z) i j) (/Plane.r2 X Y i j).
Proof. intros Hi Hj N. assert (Q := apart i j Hi Hj N). apply cv_inv; [lra|]. now apply cv_r2. Qed.
Arguments Plane.w : simpl never.
Lemma cv_cs (A B C : pt -> R) a b c : cv A a -> cv B b -> cv C c -> cv (fun z => A z*B z*C z) (a*b*c). Proof. intros. apply cv_mul; [apply cv_mul|]; assumption. Qed.
Lemma cv_dx i j : (i < n)%nat -> (j < n)%nat -> cv (fun z => zx z j - zx z i) (X j - X i). Proof. intros. apply cv_sub; now apply cv_x. Qed.
Lemma cv_dy i j : (i < n)%nat -> (j < n)%nat -> cv (fun z => zy z j - zy z i) (Y j - Y i). Proof. intros. apply cv_sub; now apply cv_y. Qed.
Lemma cv_c2 i j : (i < n)%nat -> (j < n)%nat -> i <> j -> cv (fun z => Plane.c2_ (zx z) (zy z) i j) (Plane.c2_ X Y i j).
Proof. intros Hi Hj N. unfold Plane.c2_. apply cv_mul; [|now apply cv_ir2]. apply cv_sub; apply cv_mul; (now apply cv_dx) || (now apply cv_dy). Qed.
Lemma cv_s2 i j : (i < n)%nat -> (j < n)%nat -> i <> j -> cv (fun z => Plane.s2_ (zx z) (zy z) i j) (Plane.s2_ X Y i j).
Proof. intros Hi Hj N. unfold Plane.s2_. apply cv_mul; [|now apply cv_ir2]. apply cv_mul; [|now apply cv_dy]. apply cv_mul; [apply cv_c|now apply cv_dx]. Qed.
Definition un := fun _ : nat => 1.
Lemma cv_mw i j : (i < n)%nat -> (j < n)%nat -> i <> j -> cv (fun z => zm z j*Plane.w (zx z) (zy z) i j) (un j*Plane.w X Y i j).
Proof. intros Hi Hj N. apply cv_mul; [now apply cv_m|now apply cv_w]. Qed.
Lemma cv_P1 : cv (fun z => Blocks.P1 (zm z) n (zx z) (zy z)) (Blocks.P1 un n X Y).
Proof. unfold Blocks.P1, s2. apply cv_sub; [apply cv_c|]. apply cv_sm. intros i Hi. apply cv_sm. intros j Hj. apply cv_od. intros N. now apply cv_mw. Qed.
Lemma cv_P2 : cv (fun z => Blocks.P2 (zm z) n (zx z) (zy z)) (Blocks.P2 un n X Y).
Proof.
unfold Blocks.P2, Blocks.Tr2, s2. apply cv_add; [apply cv_sub; [apply cv_c|]|apply cv_add].
- apply cv_mul; [apply cv_c|]. apply cv_sm. intros i Hi. apply cv_sm. intros j Hj. apply cv_od. intros N. now apply cv_mw.
- apply cv_mul; [apply cv_c|]. apply cv_sm. intros i Hi. apply cv_sm. intros j Hj. apply cv_od. intros N. apply cv_mul; [apply cv_mul; [exact (cv_m i Hi)|exact (cv_m j Hj)]|apply cv_mul; now apply cv_w].
- apply cv_sm. intros i Hi.
  assert (R0 : cv (fun z => sm n (fun j => od i j (zm z j*Plane.w (zx z) (zy z) i j))) (sm n (fun j => od i j (un j*Plane.w X Y i j)))) by (apply cv_sm; intros j Hj; apply cv_od; intros N; now apply cv_mw).
  assert (R1 : cv (fun z => sm n (fun j => od i j (zm z j*(Plane.w (zx z) (zy z) i j*Plane.c2_ (zx z) (zy z) i j)))) (sm n (fun j => od i j (un j*(Plane.w X Y i j*Plane.c2_ X Y i j))))) by (apply cv_sm; intros j Hj; apply cv_od; intros N; apply cv_mul; [exact (cv_m j Hj)|apply cv_mul; [now apply cv_w|now apply cv_c2]]).
  assert (R2 : cv (fun z => sm n (fun j => od i j (zm z j*(Plane.w (zx z) (zy z) i j*Plane.s2_ (zx z) (zy z) i j)))) (sm n (fun j => od i j (un j*(Plane.w X Y i j*Plane.s2_ X Y i j))))) by (apply cv_sm; intros j Hj; apply cv_od; intros N; apply cv_mul; [exact (cv_m j Hj)|apply cv_mul; [now apply cv_w|now apply cv_s2]]).
  apply cv_add; (apply cv_mul; [apply cv_c|]); [exact (cv_mul _ _ _ _ R0 R0)|apply cv_add; [exact (cv_mul _ _ _ _ R1 R1)|exact (cv_mul _ _ _ _ R2 R2)]].
Qed.
Lemma cv_cx i : (i < n)%nat -> cv (fun z => sm n (fun j => od i j (zm z j*((zx z j - zx z i)*Plane.w (zx z) (zy z) i j))) + zx z i) (sm n (fun j => od i j (un j*((X j - X i)*Plane.w X Y i j))) + X i).
Proof. intros Hi. apply cv_add; [|now apply cv_x]. apply cv_sm. intros j Hj. apply cv_od. intros N. apply cv_mul; [exact (cv_m j Hj)|apply cv_mul; [now apply cv_dx|now apply cv_w]]. Qed.
Lemma cv_cy i : (i < n)%nat -> cv (fun z => sm n (fun j => od i j (zm z j*((zy z j - zy z i)*Plane.w (zx z) (zy z) i j))) + zy z i) (sm n (fun j => od i j (un j*((Y j - Y i)*Plane.w X Y i j))) + Y i).
Proof. intros Hi. apply cv_add; [|now apply cv_y]. apply cv_sm. intros j Hj. apply cv_od. intros N. apply cv_mul; [exact (cv_m j Hj)|apply cv_mul; [now apply cv_dy|now apply cv_w]]. Qed.
End Continuity.

(* ---------- next to one point ---------- *)
Definition bad (n : nat) (rho : R) (m x y : nat -> R) : Prop :=
  (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> rho <= Plane.r2 x y i j) /\
  (forall i, (i < n)%nat -> sm n (fun j => od i j (m j*((x j - x i)*Plane.w x y i j))) = - x i) /\
  (forall i, (i < n)%nat -> sm n (fun j => od i j (m j*((y j - y i)*Plane.w x y i j))) = - y i) /\
  0 <= Blocks.P1 m n x y /\ 0 <= Blocks.P2 m n x y /\ Blocks.P2 m n x y <= Blocks.P1 m n x y*Blocks.P1 m n x y + Blocks.P1 m n x y*Blocks.P1 m n x y.

Lemma P_one n X Y : Blocks.P1 un n X Y = Plane.p1 n X Y /\ Blocks.P2 un n X Y = Plane.p2 n X Y.
Proof.
assert (E : forall f : nat -> nat -> R, s2 n (fun i j => un j*f i j) = s2 n f) by (intros f; apply s2_ext; intros; unfold un; ring).
unfold Blocks.P1, Blocks.P2, Plane.p1, Plane.p2, Blocks.Tr2, Plane.trS2. rewrite !E. split; [reflexivity|]. f_equal. f_equal.
- f_equal. apply s2_ext; intros; unfold un; ring.
- apply sm_ext; intros i _.
  assert (F : forall f : nat -> R, sm n (fun j => od i j (un j*f j)) = sm n (fun j => od i j (f j))) by (intros f; apply sm_ext; intros j _; apply od_ext; intros _; unfold un; ring).
  now rewrite !F.
Qed.

(* what has to be known for n equal masses *)
Definition good (n : nat) : Prop := (2 <= n)%nat /\ forall X Y, (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 X Y i j) ->
  (forall i, (i < n)%nat -> sm n (fun j => od i j ((X j - X i)*Plane.w X Y i j)) = - X i) ->
  (forall i, (i < n)%nat -> sm n (fun j => od i j ((Y j - Y i)*Plane.w X Y i j)) = - Y i) -> Plane.p1 n X Y < 0 \/ Plane.p2 n X Y < 0 \/ Plane.p1 n X Y*Plane.p1 n X Y + Plane.p1 n X Y*Plane.p1 n X Y < Plane.p2 n X Y.

Lemma local n rho X Y : good n -> 0 < rho -> near n X Y (fun z => ~ bad n rho (zm z) (zx z) (zy z)).
Proof.
intros Hn Hr.
destruct (classic (exists i j, (i < n)%nat /\ (j < n)%nat /\ i <> j /\ Plane.r2 X Y i j < rho)) as [(i & j & Hi & Hj & N & L)|F].
{ assert (K := cv_lt n X Y (fun z => Plane.r2 (zx z) (zy z) i j - rho) (Plane.r2 X Y i j - rho) ltac:(lra) (cv_sub n X Y _ _ _ _ (cv_r2 n X Y i j Hi Hj) (cv_c n X Y rho))).
  revert K. apply filter_imp. intros z Lz (B & _). assert (Q := B i j Hi Hj N). lra. }
assert (apart : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 X Y i j).
{ intros i j Hi Hj N. destruct (Rlt_dec (Plane.r2 X Y i j) rho) as [L|L]; [|lra]. exfalso. apply F. now exists i, j. }
destruct (classic (exists i, (i < n)%nat /\ sm n (fun j => od i j (un j*((X j - X i)*Plane.w X Y i j))) + X i <> 0)) as [(i & Hi & L)|FX].
{ assert (K := cv_ne n X Y _ _ L (cv_cx n X Y apart i Hi)). revert K. apply filter_imp. intros z Lz (_ & B & _). apply Lz. rewrite (B i Hi). ring. }
destruct (classic (exists i, (i < n)%nat /\ sm n (fun j => od i j (un j*((Y j - Y i)*Plane.w X Y i j))) + Y i <> 0)) as [(i & Hi & L)|FY].
{ assert (K := cv_ne n X Y _ _ L (cv_cy n X Y apart i Hi)). revert K. apply filter_imp. intros z Lz (_ & _ & B & _). apply Lz. rewrite (B i Hi). ring. }
assert (U : forall Z i, sm n (fun j => od i j ((Z j - Z i)*Plane.w X Y i j)) = sm n (fun j => od i j (un j*((Z j - Z i)*Plane.w X Y i j)))) by (intros Z i; apply sm_ext; intros j _; apply od_ext; intros _; unfold un; ring).
assert (CX : forall i, (i < n)%nat -> sm n (fun j => od i j ((X j - X i)*Plane.w X Y i j)) = - X i).
{ intros i Hi. rewrite U. destruct (Req_dec (sm n (fun j => od i j (un j*((X j - X i)*Plane.w X Y i j))) + X i) 0) as [E|E]; [lra|]. exfalso. apply FX. now exists i. }
assert (CY : forall i, (i < n)%nat -> sm n (fun j => od i j ((Y j - Y i)*Plane.w X Y i j)) = - Y i).
{ intros i Hi. rewrite U. destruct (Req_dec (sm n (fun j => od i j (un j*((Y j - Y i)*Plane.w X Y i j))) + Y i) 0) as [E|E]; [lra|]. exfalso. apply FY. now exists i. }
destruct (P_one n X Y) as [E1 E2].
assert (C1 := cv_P1 n X Y apart). assert (C2 := cv_P2 n X Y apart).
destruct (proj2 Hn X Y apart CX CY) as [L|[L|L]]; [rewrite <- E1 in L; assert (K := cv_lt n X Y _ _ L C1)|rewrite <- E2 in L; assert (K := cv_lt n X Y _ _ L C2)|
  rewrite <- E1, <- E2 in L; assert (K := cv_lt n X Y _ _ (Rlt_minus _ _ L) (cv_sub n X Y _ _ _ _ (cv_add n X Y _ _ _ _ (cv_mul n X Y _ _ _ _ C1 C1) (cv_mul n X Y _ _ _ _ C1 C1)) C2))];
  revert K; apply filter_imp; intros z Lz (_ & _ & _ & B1 & B2 & B3); lra.
Qed.

(* ---------- everywhere at once ---------- *)
Fixpoint mk (N : nat) (f : nat -> R) : Compactness.Tn N R := match N with O => tt | S k => (f k, mk k f) end.
Fixpoint get (N : nat) : Compactness.Tn N R -> nat -> R := match N with O => fun _ _ => 0 | S k => fun t i => if (i =? k)%nat then fst t else get k (snd t) i end.
Lemma bounded_mk N f L : (forall i, (i < N)%nat -> - L <= f i <= L) -> Compactness.bounded_n N (mk N (fun _ => - L)) (mk N (fun _ => L)) (mk N f).
Proof. induction N; intros H; simpl; [exact I|]. split; [apply H; lia|apply IHN; intros; apply H; lia]. Qed.
Lemma close_get N d f : forall t, Compactness.close_n N d (mk N f) t -> forall i, (i < N)%nat -> Rabs (f i - get N t i) < d.
Proof.
induction N; intros t H i Hi; [lia|]. destruct t as [t1 t2]. simpl in H. destruct H as [H1 H2]. simpl. destruct (Nat.eqb_spec i N) as [->|E]; [exact H1|]. apply IHN; [exact H2|lia].
Qed.

Lemma uniform n rho L : good n -> 0 < rho -> exists d : posreal, forall m x y, (forall i, (i < n)%nat -> Rabs (m i - 1) < d /\ - L <= x i <= L /\ - L <= y i <= L) -> ~ bad n rho m x y.
Proof.
intros Hn Hr.
set (px := fun t : Compactness.Tn (n + n) R => get (n + n) t). set (py := fun t : Compactness.Tn (n + n) R => fun i => get (n + n) t (n + i)%nat).
assert (S : forall t, exists d : posreal, forall z : pt, (forall i, (i < n)%nat -> Rabs (zm z i - 1) < d /\ Rabs (zx z i - px t i) < d /\ Rabs (zy z i - py t i) < d) -> ~ bad n rho (zm z) (zx z) (zy z)) by (intros t; exact (local n rho (px t) (py t) Hn Hr)).
set (delta := fun t => proj1_sig (constructive_indefinite_description _ (S t))).
destruct (compactness_value (n + n) (mk (n + n) (fun _ => - L)) (mk (n + n) (fun _ => L)) delta) as [d Hd].
exists d. intros m x y H B. set (f := fun i => if (i <? n)%nat then x i else y (i - n)%nat).
apply (Hd (mk (n + n) f)).
{ apply bounded_mk. intros i Hi. unfold f. destruct (Nat.ltb_spec i n) as [E|E]; [apply (H i E)|apply (H (i - n)%nat ltac:(lia))]. }
intros (t & _ & C & D). assert (Q := proj2_sig (constructive_indefinite_description _ (S t)) (m, (x, y))). fold (delta t) in Q. apply Q; [|exact B].
intros i Hi. unfold zm, zx, zy; simpl. split; [|split].
- apply Rlt_le_trans with d; [apply (H i Hi)|exact D].
- assert (G := close_get (n + n) (delta t) f t C i ltac:(lia)). unfold f in G. destruct (Nat.ltb_spec i n) as [_|E]; [exact G|lia].
- assert (G := close_get (n + n) (delta t) f t C (n + i)%nat ltac:(lia)). unfold f in G. destruct (Nat.ltb_spec (n + i) n) as [E|_]; [lia|]. replace (n + i - n)%nat with i in G by lia. exact G.
Qed.

(* ---------- what p1 >= 0 gives : no collision, and a bounded figure ---------- *)
Lemma sm_abs n f K : (forall i, (i < n)%nat -> Rabs (f i) <= K) -> Rabs (sm n f) <= INR n*K.
Proof.
induction n; intros H; [simpl; rewrite Rabs_R0; lra|]. rewrite S_INR. simpl sm. assert (A := Rabs_triang (sm n f) (f n)). assert (B : Rabs (sm n f) <= INR n*K) by (apply IHn; intros; apply H; lia). assert (C := H n ltac:(lia)). lra.
Qed.
Lemma coord x y i j : Rabs (x j - x i) <= Plane.r x y i j.
Proof.
unfold Plane.r. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr, Plane.r2. assert (Q := Rle_0_sqr (y j - y i)). unfold Rsqr in Q. lra.
Qed.

Lemma bounds n m x y : (1 <= n)%nat -> (forall i, (i < n)%nat -> Rabs (m i - 1) <= 1/2) ->
  (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 x y i j) -> 0 <= Blocks.P1 m n x y ->
  forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> /(4*INR n) <= Plane.r x y i j /\ Plane.r x y i j*Plane.w x y i j <= 16*(INR n*INR n).
Proof.
intros Hn Hm D P i j Hi Hj N. assert (n1 : 1 <= INR n) by (apply (le_INR 1); lia).
assert (Mp : forall i, (i < n)%nat -> 1/2 <= m i) by (intros a Ha; assert (Q := Hm a Ha); apply Rabs_le_between in Q; lra).
assert (Rp : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r x y i j) by (intros; now apply sqrt_lt_R0, D).
assert (Wp : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.w x y i j) by (intros a b Ha Hb Nab; assert (Q := Rinv_0_lt_compat _ (Rp a b Ha Hb Nab)); unfold Plane.w; repeat apply Rmult_lt_0_compat; exact Q).
assert (T : m j*Plane.w x y i j <= 2*INR n).
{ unfold Blocks.P1, s2 in P. apply Rle_trans with (sm n (fun i => sm n (fun j => od i j (m j*Plane.w x y i j)))); [|lra].
  assert (Pos : forall a b, (a < n)%nat -> (b < n)%nat -> 0 <= od a b (m b*Plane.w x y a b)).
  { intros a b Ha Hb. unfold od. destruct (Nat.eqb_spec a b) as [E|E]; [lra|]. assert (Q := Mp b Hb). assert (Q' := Wp a b Ha Hb E). apply Rmult_le_pos; lra. }
  apply Rle_trans with (sm n (fun b => od i b (m b*Plane.w x y i b))).
  - rewrite <- (od_ne i j (m j*Plane.w x y i j) N) at 1. apply (sm_pick n (fun b => od i b (m b*Plane.w x y i b)) j Hj). intros b Hb. now apply Pos.
  - apply (sm_pick n (fun a => sm n (fun b => od a b (m b*Plane.w x y a b))) i Hi). intros a Ha. apply sm_ge0. intros b Hb. now apply Pos. }
assert (W : Plane.w x y i j <= 4*INR n) by (assert (Q := Mp j Hj); assert (Q' := Wp i j Hi Hj N); nra).
assert (R := Rp i j Hi Hj N). set (r := Plane.r x y i j) in *. unfold Plane.w in W |- *. fold r in W |- *.
assert (V : /r <= 4*INR n).
{ destruct (Rle_dec (/r) 1) as [L|L]; [lra|]. assert (Q : 1 < /r) by lra. assert (Q2 : 1 <= /r*/r) by nra. assert (/r <= /r*/r*/r) by nra. lra. }
assert (Ip := Rinv_0_lt_compat _ R). split.
- rewrite <- (Rinv_inv r). apply Rinv_le_contravar; [exact Ip|exact V].
- replace (r*(/r*/r*/r)) with (/r*/r) by (field; lra). nra.
Qed.

(* the theorem : for masses which are almost equal, one of the two traces is negative *)
Theorem almost_equal n : good n -> exists d : R, 0 < d <= 1/2 /\ forall m x y, (forall i, (i < n)%nat -> Rabs (m i - 1) <= d) ->
  (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 x y i j) ->
  (forall i, (i < n)%nat -> sm n (fun j => od i j (m j*((x j - x i)*Plane.w x y i j))) = - x i) ->
  (forall i, (i < n)%nat -> sm n (fun j => od i j (m j*((y j - y i)*Plane.w x y i j))) = - y i) ->
  Blocks.unst m n x y.
Proof.
intros Hn. assert (Hn2 := proj1 Hn). assert (n1 : 1 <= INR n) by (apply (le_INR 1); lia). set (L := INR n*(24*(INR n*INR n))). set (rho := /(4*INR n)*/(4*INR n)).
assert (i0 : 0 < /(4*INR n)) by (apply Rinv_0_lt_compat; lra).
assert (r0 : 0 < rho) by (unfold rho; now apply Rmult_lt_0_compat).
destruct (uniform n rho L Hn r0) as [d Hd]. assert (dp := cond_pos d).
exists (Rmin (d/2) (1/2)). assert (M1 := Rmin_l (d/2) (1/2)). assert (M2 := Rmin_r (d/2) (1/2)). split; [split; [apply Rmin_pos; lra|exact M2]|].
intros m x y Hm D CX CY. destruct (Rlt_dec (Blocks.P1 m n x y) 0) as [A|A]; [now left|right]. destruct (Rlt_dec (Blocks.P2 m n x y) 0) as [B|B]; [now left|right].
destruct (Rlt_dec (Blocks.P1 m n x y*Blocks.P1 m n x y + Blocks.P1 m n x y*Blocks.P1 m n x y) (Blocks.P2 m n x y)) as [C|C]; [exact C|exfalso].
assert (Hm' : forall i, (i < n)%nat -> Rabs (m i - 1) <= 1/2) by (intros i Hi; assert (Q := Hm i Hi); lra).
assert (K := bounds n m x y ltac:(lia) Hm' D ltac:(lra)).
assert (Bx : forall z : nat -> R, (forall i j, Rabs (z j - z i) <= Plane.r x y i j) -> (forall i, (i < n)%nat -> sm n (fun j => od i j (m j*((z j - z i)*Plane.w x y i j))) = - z i) -> forall i, (i < n)%nat -> - L <= z i <= L).
{ intros z Hz CZ i Hi. apply Rabs_le_between. rewrite <- Rabs_Ropp, <- (CZ i Hi). unfold L. apply sm_abs. intros j Hj. unfold od. destruct (Nat.eqb_spec i j) as [E|E]; [rewrite Rabs_R0; nra|].
  destruct (K i j Hi Hj E) as [_ K2]. rewrite !Rabs_mult. assert (Mj : Rabs (m j) <= 3/2) by (assert (Q := Hm' j Hj); apply Rabs_le_between in Q; apply Rabs_le_between; lra).
  assert (wp : 0 <= Plane.w x y i j) by (unfold Plane.w; assert (Q := Rinv_0_lt_compat _ (sqrt_lt_R0 _ (D i j Hi Hj E))); unfold Plane.r; apply Rlt_le; repeat apply Rmult_lt_0_compat; exact Q).
  rewrite (Rabs_right (Plane.w x y i j)) by lra. assert (Q := Hz i j). assert (Q1 := Rabs_pos (m j)). assert (Q2 := Rabs_pos (z j - z i)).
  assert (Q3 : Rabs (z j - z i)*Plane.w x y i j <= Plane.r x y i j*Plane.w x y i j) by (apply Rmult_le_compat_r; lra).
  assert (Q4 : 0 <= Rabs (z j - z i)*Plane.w x y i j) by (now apply Rmult_le_pos).
  apply Rle_trans with (3/2*(Rabs (z j - z i)*Plane.w x y i j)); [now apply Rmult_le_compat_r|]. lra. }
apply (Hd m x y).
- intros i Hi. split; [assert (Q := Hm i Hi); lra|]. split.
  + apply (Bx x); [intros; apply coord|exact CX|exact Hi].
  + apply (Bx y); [|exact CY|exact Hi]. intros a b. assert (Q := coord y x a b). unfold Plane.r in *. replace (Plane.r2 x y a b) with (Plane.r2 y x a b); [exact Q|unfold Plane.r2; ring].
- split; [|split; [exact CX|split; [exact CY|lra]]]. intros i j Hi Hj N. destruct (K i j Hi Hj N) as [K1 _]. rewrite <- Plane.r_sq. unfold rho. apply Rmult_le_compat; lra.
Qed.
