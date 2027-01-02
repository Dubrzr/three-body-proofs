(* The search is right : if it says "true" on a box, every relative equilibrium of the box (with the conditions of order) has p2 < 0, or p1 < 0, or p2 > 2 p1^2. *)
From Coq Require Import PrimFloat Uint63 List Bool Arith ZArith NArith.
From Interval Require Import Interval.Float_full_primfloat Interval.Interval Real.Xreal Float.Basic.
Require Import Lp Heur Low Prog Sums.
Require Cell Plane.
Import ListNotations.
From Coq Require Import Reals Lra Lia.
Open Scope R_scope.
Arguments low : simpl never. Opaque low guess.

(* ---------- 1. sums over the pairs ---------- *)
Fixpoint ls {A} (f : A -> R) (l : list A) : R := match l with nil => 0 | a :: l => f a + ls f l end.
Lemma ls_app {A} (f : A -> R) l l' : ls f (l ++ l') = ls f l + ls f l'. Proof. induction l; simpl; [ring|rewrite IHl; ring]. Qed.
Lemma ls_map {A B} (g : A -> B) (f : B -> R) l : ls f (map g l) = ls (fun a => f (g a)) l. Proof. induction l; simpl; [reflexivity|now rewrite IHl]. Qed.
Lemma ls_ext {A} (f g : A -> R) l : (forall a, In a l -> f a = g a) -> ls f l = ls g l. Proof. induction l; intros H; simpl; [reflexivity|]. rewrite H, IHl; [reflexivity|intros; apply H; now right|now left]. Qed.
Lemma ls_add {A} (f g : A -> R) l : ls (fun a => f a + g a) l = ls f l + ls g l. Proof. induction l; simpl; [ring|rewrite IHl; ring]. Qed.
Lemma ls_scl {A} k (f : A -> R) l : ls (fun a => k*f a) l = k*ls f l. Proof. induction l; simpl; [ring|rewrite IHl; ring]. Qed.
Lemma ls_le {A} (f g : A -> R) l : (forall a, In a l -> f a <= g a) -> ls f l <= ls g l. Proof. induction l; intros H; simpl; [lra|]. assert (f a <= g a) by (apply H; now left). assert (ls f l <= ls g l) by (apply IHl; intros; apply H; now right). lra. Qed.
Lemma ls_seq (f : nat -> R) n : ls f (seq 0 n) = sm n f.
Proof. induction n; [reflexivity|]. rewrite seq_S, ls_app, IHn. simpl. ring. Qed.
Lemma od_diag i x : od i i x = 0. Proof. unfold od. now rewrite Nat.eqb_refl. Qed.
Lemma s2_pl n f : s2 n f = ls (fun q => f (fst q) (snd q) + f (snd q) (fst q)) (pl n).
Proof.
induction n; [reflexivity|]. cbn [pl]. rewrite ls_app, <- IHn, ls_map, ls_seq. unfold s2. cbn [sm fst snd]. rewrite od_diag, Rplus_0_r, sm_add.
rewrite (sm_ext n (fun i => od i n (f i n)) (fun i => f i n)) by (intros; apply od_ne; lia). rewrite (sm_ext n (fun j => od n j (f n j)) (fun j => f n j)) by (intros; apply od_ne; lia). rewrite sm_add. change (fun j => f n j) with (f n). ring.
Qed.
Lemma pl_in n q : In q (pl n) -> (fst q < snd q < n)%nat.
Proof.
induction n; [intros []|]. cbn [pl]. rewrite in_app_iff, in_map_iff. intros [H|(i & <- & H)]; [assert (K := IHn H); lia|]. apply in_seq in H. simpl. lia.
Qed.

(* ---------- 2. folds of intervals ---------- *)
Lemma fold_lb {A} (g : A -> I.type) (f : A -> R) l : (forall a, In a l -> lb (g a) (f a)) -> forall c v, lb c v -> lb (fold_left (fun s a => (s + g a)%iv) l c) (v + ls f l).
Proof.
induction l as [|a l IH]; intros H c v Hc; simpl; [now rewrite Rplus_0_r|]. rewrite <- Rplus_assoc. apply IH; [intros; apply H; now right|]. apply lb_add; [exact Hc|apply H; now left].
Qed.
Lemma fold_has {A} (g : A -> I.type) (f : A -> R) l : (forall a, In a l -> has (g a) (f a)) -> forall c v, has c v -> has (fold_left (fun s a => (s + g a)%iv) l c) (v + ls f l).
Proof.
induction l as [|a l IH]; intros H c v Hc; simpl; [now rewrite Rplus_0_r|]. rewrite <- Rplus_assoc. apply IH; [intros; apply H; now right|]. apply has_add; [exact Hc|apply H; now left].
Qed.

Section Sound.
Variable n : nat.
Variables X Y : nat -> R.
Notation r2 := (Plane.r2 X Y). Notation r := (Plane.r X Y). Notation w := (Plane.w X Y).
Hypothesis n2 : (2 <= n)%nat.
Hypothesis D : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < r2 i j.
Hypothesis CX : forall i, (i < n)%nat -> sm n (fun j => od i j ((X j - X i)*w i j)) = - X i.
Hypothesis CY : forall i, (i < n)%nat -> sm n (fun j => od i j ((Y j - Y i)*w i j)) = - Y i.
Hypothesis S1 : s2 n w <= 2*INR n - 3.
(* the conditions of order *)
Hypothesis X0 : 0 <= X 0%nat.
Hypothesis far : forall i, (1 <= i < n)%nat -> X i*X i + Y i*Y i <= X 0%nat*X 0%nat.
Hypothesis dec : forall i, (1 <= i)%nat -> (S i < n)%nat -> Y (S i) <= Y i.
Hypothesis upp : 0 <= Y 1%nat + Y (Nat.pred n).
Lemma nR : 0 < INR n. Proof. apply lt_0_INR. lia. Qed.

Definition Tq (u t : nat -> R) (mu nu : R) (q : nat*nat) : R := let i := fst q in let j := snd q in Cell.T (u i - u j) (t i - t j) mu nu (2*nu*/INR n) (X j - X i) (Y j - Y i).
Lemma identity u t mu nu : sm n (fun i => u i*X i + t i*Y i) + ls (Tq u t mu nu) (pl n) = mu*ls (fun q => w (fst q) (snd q)) (pl n).
Proof.
assert (N := nR).
set (f := fun i j => w i j*(u i*(X j - X i) + t i*(Y j - Y i))). set (g := fun i j => nu/2*(r2 i j*(w i j - /INR n))).
assert (F : s2 n f = - sm n (fun i => u i*X i + t i*Y i)).
{ unfold s2. transitivity (sm n (fun i => (-1)*(u i*X i + t i*Y i))); [|rewrite sm_scl; ring]. apply sm_ext; intros i Hi.
  rewrite (sm_ext n _ (fun j => u i*od i j ((X j - X i)*w i j) + t i*od i j ((Y j - Y i)*w i j))) by (intros j _; rewrite <- !od_scl, <- od_add; apply od_ext; intros _; unfold f; ring).
  rewrite sm_add, !sm_scl, CX, CY by exact Hi. ring. }
assert (G : s2 n g = 0).
{ unfold g. rewrite s2_scl. rewrite (s2_ext n _ (fun i j => (X j - X i)*(X j - X i)*(w i j - /INR n) + (Y j - Y i)*(Y j - Y i)*(w i j - /INR n))) by (intros; unfold Plane.r2; ring).
  rewrite s2_add, (Plane.virial_part n X Y ltac:(lia) X CX), (Plane.virial_part n X Y ltac:(lia) Y CY). ring. }
rewrite s2_pl in F, G. rewrite (ls_ext (Tq u t mu nu) (fun q => (f (fst q) (snd q) + f (snd q) (fst q)) + ((g (fst q) (snd q) + g (snd q) (fst q)) + mu*w (fst q) (snd q)))).
- rewrite (ls_add (fun q => f (fst q) (snd q) + f (snd q) (fst q)) (fun q => (g (fst q) (snd q) + g (snd q) (fst q)) + mu*w (fst q) (snd q))), (ls_add (fun q => g (fst q) (snd q) + g (snd q) (fst q)) (fun q => mu*w (fst q) (snd q))), F, G, ls_scl. ring.
- intros [i j] H. assert (K := pl_in _ _ H). simpl in K |- *. assert (P := Plane.r_pos n X Y D i j ltac:(lia) ltac:(lia) ltac:(lia)). assert (Q := Plane.r_sq X Y i j).
  unfold Tq, f, g. cbn [fst snd]. rewrite (Plane.w_sym X Y j i), (Plane.r2_sym X Y j i). unfold Cell.T. change ((X j - X i)*(X j - X i) + (Y j - Y i)*(Y j - Y i)) with (r2 i j). fold (r i j). change (/r i j*/r i j*/r i j) with (w i j).
  assert (E : r2 i j*w i j = /r i j) by (rewrite <- Q; unfold Plane.w; field; lra). replace (r2 i j*(w i j - /INR n)) with (/r i j - r2 i j*/INR n) by (rewrite <- E; ring). generalize (/r i j) (w i j) (r2 i j). intros. field. lra.
Qed.

(* ---------- 3. lists of coefficients ---------- *)
Notation d0 := (z0, z0).
Definition Brel (B : list (I.type*I.type)) (u t : nat -> R) : Prop := length B = n /\ forall b, (b < n)%nat -> has (fst (nth b B d0)) (u b) /\ has (snd (nth b B d0)) (t b).
Definition val (u t : nat -> R) : R := sm n (fun b => u b*X b + t b*Y b).
Definition dl (b : nat) (a : R) (k : nat) : R := if (k =? b)%nat then a else 0.
Lemma sm_dl b a (f : nat -> R) : (b < n)%nat -> sm n (fun k => dl b a k*f k) = a*f b.
Proof.
intros Hb. rewrite (sm_ext n _ (fun k => a*f b*(if (k =? b)%nat then 1 else 0))) by (intros k _; unfold dl; destruct (Nat.eqb_spec k b) as [->|N]; ring). rewrite sm_scl, sm_one by exact Hb. ring.
Qed.
Lemma addb_len b u v l : length (addb b u v l) = length l. Proof. revert b. induction l; intros [|b]; simpl; auto. Qed.
Lemma addb_nth b u v l k : (b < length l)%nat -> nth k (addb b u v l) d0 = if (k =? b)%nat then ((fst (nth k l d0) + u)%iv, (snd (nth k l d0) + v)%iv) else nth k l d0.
Proof. revert b k. induction l as [|c l IH]; intros b k H; [simpl in H; lia|]. destruct b, k; simpl; try reflexivity. apply IH. simpl in H. lia. Qed.
Lemma addb_ok B u t b iu iv a a' : Brel B u t -> (b < n)%nat -> has iu a -> has iv a' -> exists u' t', Brel (addb b iu iv B) u' t' /\ val u' t' = val u t + a*X b + a'*Y b.
Proof.
intros [L H] Hb Ha Ha'. exists (fun k => u k + dl b a k), (fun k => t k + dl b a' k). split.
- split; [now rewrite addb_len|]. intros k Hk. rewrite addb_nth by lia. destruct (H k Hk) as [H1 H2]. unfold dl. destruct (k =? b)%nat; simpl; [split; now apply has_add|rewrite !Rplus_0_r; now split].
- unfold val. rewrite (sm_ext n _ (fun k => (u k*X k + t k*Y k) + (dl b a k*X k + dl b a' k*Y k))) by (intros; ring). rewrite sm_add, (sm_add n (fun k => dl b a k*X k) (fun k => dl b a' k*Y k)), !sm_dl by exact Hb. ring.
Qed.
Definition arel (a : aff) (v : R) : Prop := exists c u t, lb (fst a) c /\ Brel (snd a) u t /\ c + val u t <= v.

Variables P inn : I.type.
Hypothesis HP : has P ((2*INR n - 3)/2).
Hypothesis Hinn : has inn (/INR n).
Definition okpd (p : pd) (q : nat*nat) : Prop := pi p = fst q /\ pj p = snd q /\ has (dx p) (X (snd q) - X (fst q)) /\ has (dy p) (Y (snd q) - Y (fst q)) /\ exists c, has (cap p) c /\ /r (fst q) (snd q) <= c.
Definition Uc (c : comb) (i : nat) : R := rv (fst (sgf c i)). Definition Tc (c : comb) (i : nat) : R := rv (snd (sgf c i)).
Notation TT c := (Tq (Uc c) (Tc c) (rv (emu c)) (rv (enu c))).

Lemma pairpart_ok c a v p q : arel a v -> okpd p q -> In q (pl n) -> arel (pairpart inn c a p) (v + TT c q).
Proof.
intros (c0 & u & t & H1 & H2 & H3) (E1 & E2 & Hx & Hy & (cc & Hc & Lc)) Hq. destruct q as [i j]. assert (K := pl_in _ _ Hq). simpl in E1, E2, Hx, Hy, Lc, K. unfold pairpart. rewrite E1, E2. cbv zeta.
set (g := guess c p). set (b1 := rv (fst (fst g))). set (b2 := rv (snd (fst g))). set (a1 := Uc c i - Uc c j). set (a2 := Tc c i - Tc c j). set (nu := rv (enu c)).
set (ia1 := (one (fst (sgf c i)) - one (fst (sgf c j)))%iv). set (ia2 := (one (snd (sgf c i)) - one (snd (sgf c j)))%iv).
assert (A1 : has ia1 a1) by (apply has_sub; apply has_one). assert (A2 : has ia2 a2) by (apply has_sub; apply has_one).
destruct (ub_ok (sqr_ (sq ia1 + sq ia2)%iv) (sqrt (a1*a1 + a2*a2))) as (k & Hk & Lk); [apply has_sqrt, has_add; now apply has_sq|].
set (q := mkR _ _ _ _ _ _ _ _ _).
assert (S0 : 0 < (X j - X i)*(X j - X i) + (Y j - Y i)*(Y j - Y i)) by (apply (D i j); lia).
assert (O : okpar q a1 a2 (rv (emu c)) nu b1 b2 (2*nu*/INR n) cc).
{ split; simpl; try (apply has_one); try assumption.
  - exists k. assert (Q := sqrt_pos (a1*a1 + a2*a2)). assert (Q0 : 0 <= a1*a1 + a2*a2) by nra. assert (Q2 := sqrt_sqrt _ Q0). repeat split; [exact Hk|lra|]. rewrite <- Q2. apply Rmult_le_compat; lra.
  - replace (2*nu*/INR n) with ((nu + nu)*/INR n) by ring. apply has_mul; [apply has_add; apply has_one|exact Hinn]. }
assert (Lo := low_ok depth0 q _ _ _ _ _ _ _ _ (snd g) O (dx p) (dy p) _ _ Hx Hy S0 Lc).
destruct (addb_ok _ u t i (- one (fst (fst g)))%iv (- one (snd (fst g)))%iv (- b1) (- b2) H2 ltac:(lia)) as (u1 & t1 & B1 & V1); [apply has_neg, has_one|apply has_neg, has_one|].
destruct (addb_ok _ u1 t1 j (one (fst (fst g))) (one (snd (fst g))) b1 b2 B1 ltac:(lia)) as (u2 & t2 & B2 & V2); [apply has_one|apply has_one|].
exists (c0 + (Cell.T a1 a2 (rv (emu c)) nu (2*nu*/INR n) (X j - X i) (Y j - Y i) - (b1*(X j - X i) + b2*(Y j - Y i)))), u2, t2. split; [|split; [exact B2|]].
- cbn [fst]. apply lb_add; [exact H1|exact Lo].
- rewrite V2, V1. unfold Tq. cbn [fst snd]. fold a1 a2 nu. lra.
Qed.
Lemma pairs_ok c ps qs : Forall2 okpd ps qs -> (forall q, In q qs -> In q (pl n)) -> forall a v, arel a v -> arel (fold_left (pairpart inn c) ps a) (v + ls (TT c) qs).
Proof.
induction 1 as [|p q ps qs H F IH]; intros I a v A; cbn [fold_left ls]; [now rewrite Rplus_0_r|]. rewrite <- Rplus_assoc. apply IH; [intros; apply I; now right|]. apply pairpart_ok; [exact A|exact H|apply I; now left].
Qed.

Lemma nneg_ok x : nneg x = true -> 0 <= rv x.
Proof.
unfold nneg. intros H. assert (K := I.sign_large_correct (one x)). destruct (I.sign_large (one x)); try discriminate.
- assert (Q := K _ (has_one x)). injection Q. lra.
- destruct (K _ (has_one x)) as [_ L]. exact L.
Qed.
Lemma opart_ok B u t o : Brel B u t -> okcon n o = true -> exists u' t', Brel (opart B o) u' t' /\ val u' t' <= val u t.
Proof.
intros HB H. unfold okcon in H. apply andb_prop in H as [W H]. apply nneg_ok in W. destruct o as [o w]. unfold opart. cbn [fst snd] in *. set (om := rv w) in *. assert (Hw : has (one w) om) by apply has_one. destruct o as [i|k|i a b].
- apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1. apply Nat.ltb_lt in H2.
  destruct (addb_ok B u t i z0 (- one w)%iv 0 (- om) HB ltac:(lia) h0 (has_neg _ _ Hw)) as (u1 & t1 & B1 & V1). destruct (addb_ok _ u1 t1 (S i) z0 (one w) 0 om B1 H2 h0 Hw) as (u2 & t2 & B2 & V2).
  exists u2, t2. split; [exact B2|]. rewrite V2, V1. assert (Q := dec i H1 H2). assert (0 <= om*(Y i - Y (S i))) by (apply Rmult_le_pos; lra). lra.
- apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1. apply Nat.eqb_eq in H2. assert (Ek : k = Nat.pred n) by lia.
  destruct (addb_ok B u t k z0 (- one w)%iv 0 (- om) HB ltac:(lia) h0 (has_neg _ _ Hw)) as (u1 & t1 & B1 & V1). destruct (addb_ok _ u1 t1 1%nat z0 (- one w)%iv 0 (- om) B1 ltac:(lia) h0 (has_neg _ _ Hw)) as (u2 & t2 & B2 & V2).
  exists u2, t2. split; [exact B2|]. rewrite V2, V1, Ek. assert (0 <= om*(Y 1%nat + Y (Nat.pred n))) by (apply Rmult_le_pos; lra). lra.
- apply andb_prop in H as [H1 H2]. apply andb_prop in H1 as [H1 H3]. apply Nat.leb_le in H1. apply Nat.ltb_lt in H3. set (a' := rv a). set (b' := rv b).
  assert (N : 0 < 1 - (a'*a' + b'*b')) by (apply (ipos_ok _ _ H2); apply has_sub; [exact h1|apply has_add; apply has_sq; apply has_one]).
  destruct (addb_ok B u t i (one w * one a)%iv (one w * one b)%iv (om*a') (om*b') HB H3 (has_mul _ _ _ _ Hw (has_one a)) (has_mul _ _ _ _ Hw (has_one b))) as (u1 & t1 & B1 & V1).
  destruct (addb_ok _ u1 t1 0%nat (- one w)%iv z0 (- om) 0 B1 ltac:(lia) (has_neg _ _ Hw) h0) as (u2 & t2 & B2 & V2).
  exists u2, t2. split; [exact B2|]. rewrite V2, V1. assert (Fi := far i ltac:(lia)).
  assert (Q : a'*X i + b'*Y i <= X 0%nat).
  { apply (Cell.abs_sq _ (X 0%nat) X0). apply Rle_trans with ((a'*a' + b'*b')*(X i*X i + Y i*Y i)).
    - assert (Z := Rle_0_sqr (a'*Y i - b'*X i)). unfold Rsqr in Z. lra.
    - apply Rle_trans with (1*(X i*X i + Y i*Y i)); [apply Rmult_le_compat_r; [nra|lra]|lra]. }
  assert (0 <= om*(X 0%nat - (a'*X i + b'*Y i))) by (apply Rmult_le_pos; lra). lra.
Qed.
Lemma oparts_ok l : forallb (okcon n) l = true -> forall B u t, Brel B u t -> exists u' t', Brel (fold_left opart l B) u' t' /\ val u' t' <= val u t.
Proof.
induction l as [|o l IH]; intros H B u t HB; simpl in *; [exists u, t; split; [exact HB|lra]|]. apply andb_prop in H as [H1 H2].
destruct (opart_ok B u t o HB H1) as (u1 & t1 & B1 & V1). destruct (IH H2 _ u1 t1 B1) as (u2 & t2 & B2 & V2). exists u2, t2. split; [exact B2|lra].
Qed.
Lemma w_half : ls (fun q => w (fst q) (snd q)) (pl n) <= (2*INR n - 3)/2.
Proof. assert (E := s2_pl n w). rewrite (ls_ext _ (fun q => 2*w (fst q) (snd q))) in E by (intros; rewrite (Plane.w_sym X Y (snd a)); ring). rewrite ls_scl in E. lra. Qed.
Lemma affine_ok c ps : okcomb n c = true -> Forall2 okpd ps (pl n) -> arel (affine P inn ps c) 0.
Proof.
intros H F. unfold okcomb in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. apply nneg_ok in H1. apply Nat.eqb_eq in H2. set (mu := rv (emu c)) in *. set (P0 := (2*INR n - 3)/2) in *.
assert (A0 : arel ((- (one (emu c) * P))%iv, map (fun v => (one (fst v), one (snd v))) (ev c)) (- (mu*P0) + val (Uc c) (Tc c))).
{ exists (- (mu*P0)), (Uc c), (Tc c). split; [apply lb_has, has_neg, has_mul; [apply has_one|exact HP]|]. split; [|lra]. split; [simpl; now rewrite map_length|]. intros b Hb. cbn [snd].
  set (G := fun v : float*float => (one (fst v), one (snd v))). rewrite (nth_indep (map G (ev c)) d0 (G (0, 0)%float)) by (rewrite map_length; lia). rewrite (map_nth G (ev c) (0, 0)%float b). split; apply has_one. }
assert (A1 := pairs_ok c ps (pl n) F (fun q h => h) _ _ A0). destruct A1 as (c0 & u & t & L & B & V). destruct (oparts_ok (eo c) H3 _ u t B) as (u' & t' & B' & V').
exists c0, u', t'. unfold affine. split; [exact L|]. split; [exact B'|]. assert (Id := identity (Uc c) (Tc c) mu (rv (enu c))). fold (val (Uc c) (Tc c)) in Id. fold mu in V. assert (Wh := w_half). fold P0 in Wh.
assert (mu*ls (fun q => w (fst q) (snd q)) (pl n) <= mu*P0) by (apply Rmult_le_compat_l; assumption). lra.
Qed.

(* ---------- 4. boxes ---------- *)
Definition inb (z : box) : Prop := length z = n /\ forall i, (i < n)%nat -> has (fst (body z i)) (X i) /\ has (snd (body z i)) (Y i).
Definition cv (ax : bool) (b : nat) : R := if ax then Y b else X b.
Lemma pick_ok z b ax : inb z -> (b < n)%nat -> has (pick2 ax (body z b)) (cv ax b). Proof. intros [_ H] Hb. destruct (H b Hb). now destruct ax. Qed.
Lemma setz_len b ax i l : length (setz b ax i l) = length l. Proof. revert b. induction l; intros [|b]; simpl; auto. Qed.
Lemma setz_nth b ax i l k : (b < length l)%nat -> nth k (setz b ax i l) d0 = if (k =? b)%nat then sel ax i i (nth k l d0) else nth k l d0.
Proof. revert b k. induction l as [|c l IH]; intros b k H; [simpl in H; lia|]. destruct b, k; simpl; try reflexivity. apply IH. simpl in H. lia. Qed.
Lemma setz_big b ax i l : (length l <= b)%nat -> setz b ax i l = l. Proof. revert b. induction l as [|c l IH]; intros [|b] H; simpl in *; try reflexivity; [lia|]. now rewrite IH by lia. Qed.
Lemma setz_ok z b ax i : inb z -> ((b < n)%nat -> has i (cv ax b)) -> inb (setz b ax i z).
Proof.
intros [L H] K. destruct (Nat.lt_ge_cases b n) as [Hb|Hb]; [|rewrite setz_big by lia; now split]. split; [now rewrite setz_len|]. intros k Hk. unfold body. rewrite setz_nth by lia. destruct (H k Hk) as [H1 H2].
destruct (Nat.eqb_spec k b) as [->|N]; [|now split]. specialize (K Hb). destruct ax; simpl; now split.
Qed.
Lemma terms_len B z : length B = length z -> length (terms B z) = length z. Proof. revert z. induction B; intros [|c z] H; simpl in *; try discriminate; auto. Qed.
Lemma terms_nth B z k : length B = length z -> (k < length z)%nat -> nth k (terms B z) d0 = ((fst (nth k B d0) * fst (nth k z d0))%iv, (snd (nth k B d0) * snd (nth k z d0))%iv).
Proof. revert z k. induction B as [|b B IH]; intros [|c z] k H Hk; simpl in *; try discriminate; [lia|]. destruct k; [reflexivity|]. apply IH; lia. Qed.
Lemma total_gen l : forall k (f : nat -> R) C c, (forall b, (b < length l)%nat -> has (fst (nth b l d0)) (f (2*(k + b))%nat) /\ has (snd (nth b l d0)) (f (S (2*(k + b))))) -> lb C c ->
  lb (total C l) (c + ls (fun b => f (2*b)%nat + f (S (2*b))) (seq k (length l))).
Proof.
induction l as [|u l IH]; intros k f C c H L; [simpl; now rewrite Rplus_0_r|]. cbn [length seq ls]. rewrite <- Rplus_assoc. unfold total. cbn [fold_left]. apply (IH (S k) f).
- intros b Hb. assert (Q := H (S b) ltac:(simpl; lia)). cbn [nth] in Q. replace (S k + b)%nat with (k + S b)%nat by lia. exact Q.
- apply lb_add; [exact L|]. destruct (H 0%nat ltac:(simpl; lia)) as [H1 H2]. rewrite Nat.add_0_r in H1, H2. apply lb_has. now apply has_add.
Qed.
Lemma total_ok l f g C c : length l = n -> (forall b, (b < n)%nat -> has (fst (nth b l d0)) (f b) /\ has (snd (nth b l d0)) (g b)) -> lb C c -> lb (total C l) (c + sm n (fun b => f b + g b)).
Proof.
intros L H HC. set (h := fun k => if Nat.even k then f (Nat.div2 k) else g (Nat.div2 k)).
assert (E0 : forall b, h (2*b)%nat = f b) by (intros b; unfold h; rewrite Nat.even_mul; cbn [Nat.even orb]; now rewrite Nat.div2_double).
assert (E1 : forall b, h (S (2*b)) = g b) by (intros b; unfold h; rewrite Nat.even_succ, Nat.odd_mul; cbn [Nat.odd negb Nat.even andb]; now rewrite Nat.div2_succ_double).
assert (T := total_gen l 0 h C c). rewrite L in T. rewrite (ls_ext _ (fun b => f b + g b)), ls_seq in T by (intros; now rewrite E0, E1). apply T; [|exact HC]. intros b Hb. cbn [Nat.add]. rewrite E0, E1. now apply H.
Qed.
Lemma excluded_ok z ps c : inb z -> Forall2 okpd ps (pl n) -> excluded P inn z ps c = true -> False.
Proof.
intros [L H] F E. unfold excluded in E. rewrite L in E. apply andb_prop in E as [E1 E2]. cbv zeta in E2. destruct (affine_ok c ps E1 F) as (c0 & u & t & H1 & (Lb & H2) & H3).
assert (Q := total_ok (terms (snd (affine P inn ps c)) z) (fun b => u b*X b) (fun b => t b*Y b) (fst (affine P inn ps c)) c0 ltac:(rewrite terms_len; lia)).
assert (Q1 := lb_pos _ _ E2 (Q ltac:(intros b Hb; rewrite terms_nth by lia; destruct (H b Hb); destruct (H2 b Hb); cbn [fst snd]; split; apply has_mul; assumption) H1)). unfold val in H3. lra.
Qed.
Lemma cut_ok z ps c b ax : inb z -> Forall2 okpd ps (pl n) -> inb (cut P inn z ps c b ax).
Proof.
intros Hz F. assert (Hz' := Hz). destruct Hz' as [L H]. unfold cut. rewrite L. destruct (okcomb n c && (b <? n)%nat) eqn:E; [|exact Hz]. apply andb_prop in E as [E1 Hb]. apply Nat.ltb_lt in Hb. cbv zeta.
destruct (affine_ok c ps E1 F) as (c0 & u & t & H1 & (Lb & H2) & H3). set (B := snd (affine P inn ps c)) in *. set (k := if ax then t b else u b).
assert (Hk : has (pick2 ax (nth b B d0)) k) by (destruct (H2 b Hb); unfold k; now destruct ax).
set (f := fun j => if ax then u j*X j else (if (j =? b)%nat then 0 else u j*X j)). set (g := fun j => if ax then (if (j =? b)%nat then 0 else t j*Y j) else t j*Y j).
assert (Q := total_ok (setz b ax z0 (terms B z)) f g (fst (affine P inn ps c)) c0 ltac:(rewrite setz_len, terms_len; lia)).
assert (Q1 : lb (total (fst (affine P inn ps c)) (setz b ax z0 (terms B z))) (c0 + sm n (fun j => f j + g j))).
{ apply Q; [|exact H1]. intros j Hj. rewrite setz_nth by (rewrite terms_len; lia). rewrite terms_nth by lia. destruct (H j Hj) as [A1 A2]. destruct (H2 j Hj) as [A3 A4]. unfold body in A1, A2. unfold f, g.
  destruct ax, (j =? b)%nat; cbn [sel fst snd]; split; try exact h0; apply has_mul; assumption. }
assert (S : sm n (fun j => f j + g j) = val u t - k*cv ax b).
{ unfold val. rewrite (sm_ext n _ (fun j => (u j*X j + t j*Y j) + dl b (- k) j*cv ax j)) by (intros j _; unfold f, g, dl, k, cv; destruct ax; destruct (Nat.eqb_spec j b) as [->|N]; ring). rewrite sm_add, sm_dl by exact Hb. ring. }
destruct Q1 as (s & Hs & Ls). set (ir := (- total (fst (affine P inn ps c)) (setz b ax z0 (terms B z)))%iv). assert (Hr : has ir (- s)) by (now apply has_neg). assert (Kr : k*cv ax b <= - s) by lra.
assert (Hi := pick_ok z b ax Hz Hb).
destruct (ipos (pick2 ax (nth b B d0))) eqn:E3; [|destruct (ipos (- pick2 ax (nth b B d0))%iv) eqn:E4; [|exact Hz]]; (apply setz_ok; [exact Hz|]; intros _; apply has_meet; [exact Hi|]).
- assert (K := ipos_ok _ _ E3 Hk). apply has_le with (- s*/k); [apply has_mul; [exact Hr|apply has_inv; [lra|exact Hk]]|]. apply (Rmult_le_reg_l k); [exact K|]. replace (k*(- s*/k)) with (- s) by (field; lra). exact Kr.
- assert (K := ipos_ok _ _ E4 (has_neg _ _ Hk)). apply has_ge with (- s*/k); [apply has_mul; [exact Hr|apply has_inv; [lra|exact Hk]]|]. apply (Rmult_le_reg_l (- k)); [exact K|]. replace (- k*(- s*/k)) with (- - s) by (field; lra). lra.
Qed.

(* ---------- 5. the preparation of the pairs ---------- *)
Definition ubv (i : I.type) (x : R) : R := if F.real (I.upper i) then rv (I.upper i) else x.
Lemma ubv_ok i x : has i x -> has (ub i) (ubv i x) /\ x <= ubv i x.
Proof.
intros H. unfold ub, ubv. destruct (F.real (I.upper i)) eqn:E; [|split; [exact H|lra]]. split; [apply has_one|].
assert (K := I.upper_correct i (ne i x H)). rewrite F.real_correct in E. unfold rv, I.convert_bound. destruct (F.toX (I.upper i)) as [|u]; [discriminate|]. simpl.
unfold has in H. destruct (I.convert i) as [|l v]; [discriminate|]. simpl in K. subst v. exact (proj2 H).
Qed.
Section Prep.
Variable z : box.
Hypothesis Hz : inb z.
Notation rs := (map (mkraw z) (pl n)).
Definition lw (q : nat*nat) : R := let e := mkraw z q in let p := /sqrt (ubv (sq (rx e) + sq (ry e))%iv (r2 (fst q) (snd q))) in p*(p*p).
Lemma raw_ok q : In q (pl n) -> has (rx (mkraw z q)) (X (snd q) - X (fst q)) /\ has (ry (mkraw z q)) (Y (snd q) - Y (fst q)) /\ has (rw_ (mkraw z q)) (lw q) /\ 0 <= lw q <= w (fst q) (snd q).
Proof.
intros Hq. assert (K := pl_in _ _ Hq). destruct Hz as [L H]. destruct (H (fst q) ltac:(lia)) as [A1 A2]. destruct (H (snd q) ltac:(lia)) as [A3 A4].
assert (Hx : has (rx (mkraw z q)) (X (snd q) - X (fst q))) by (apply has_sub; assumption). assert (Hy : has (ry (mkraw z q)) (Y (snd q) - Y (fst q))) by (apply has_sub; assumption).
assert (Hs : has (sq (rx (mkraw z q)) + sq (ry (mkraw z q)))%iv (r2 (fst q) (snd q))) by (apply has_add; apply has_sq; assumption).
destruct (ubv_ok _ _ Hs) as [U1 U2]. assert (S0 := D (fst q) (snd q) ltac:(lia) ltac:(lia) ltac:(lia)). set (v := ubv _ _) in *.
assert (Q := sqrt_lt_R0 _ S0). assert (Q' : sqrt (r2 (fst q) (snd q)) <= sqrt v) by (apply sqrt_le_1_alt; exact U2).
split; [exact Hx|]. split; [exact Hy|]. unfold lw. cbv zeta. fold v. set (p := /sqrt v).
assert (Hp : has (inv (sqr_ (ub (sq (rx (mkraw z q)) + sq (ry (mkraw z q)))%iv))) p) by (apply has_inv; [lra|now apply has_sqrt]).
split; [exact (has_mul _ _ _ _ Hp (has_sq _ _ Hp))|]. assert (P0 : 0 < p) by (apply Rinv_0_lt_compat; lra). assert (P1 : p <= /r (fst q) (snd q)) by (apply Rinv_le_contravar; [exact Q|exact Q']).
split; [repeat apply Rmult_le_pos; lra|]. unfold Plane.w. rewrite Rmult_assoc. repeat apply Rmult_le_compat; try lra; repeat apply Rmult_le_pos; lra.
Qed.
Notation SS := (fold_left (fun s e => (s + rw_ e)%iv) rs z0).
Lemma SS_map l : forall c, fold_left (fun s e => (s + rw_ e)%iv) (map (mkraw z) l) c = fold_left (fun s q => (s + rw_ (mkraw z q))%iv) l c.
Proof. induction l as [|q l IH]; intros c; [reflexivity|]. exact (IH _). Qed.
Lemma SS_ok : has SS (ls lw (pl n)).
Proof. rewrite SS_map. assert (Q := fold_has (fun q => rw_ (mkraw z q)) lw (pl n) (fun q h => proj1 (proj2 (proj2 (raw_ok q h)))) z0 0 h0). rewrite Rplus_0_l in Q. exact Q. Qed.
Lemma SS_lt : ipos (SS - P)%iv = true -> False.
Proof.
intros H. assert (K := ipos_ok _ _ H (has_sub _ _ _ _ SS_ok HP)). assert (Q : ls lw (pl n) <= ls (fun q => w (fst q) (snd q)) (pl n)) by (apply ls_le; intros q h; exact (proj2 (proj2 (proj2 (proj2 (raw_ok q h)))))).
assert (W := w_half). lra.
Qed.
Lemma ls_pick {A} (f : A -> R) l a : In a l -> (forall b, In b l -> 0 <= f b) -> f a <= ls f l.
Proof.
induction l as [|b l IH]; intros H K; [destruct H|]. cbn [ls]. assert (B := K b (or_introl eq_refl)). destruct H as [->|H].
- assert (0 <= ls f l) by (clear - K; induction l as [|c l IH]; simpl; [lra|]; assert (0 <= f c) by (apply K; right; now left); assert (0 <= ls f l) by (apply IH; intros b [->|h]; apply K; [now left|right; now right]); lra). lra.
- assert (f a <= ls f l) by (apply IH; [exact H|intros; apply K; now right]). lra.
Qed.
Lemma cap_ok q : In q (pl n) -> exists c, has (capof P SS (rw_ (mkraw z q))) c /\ /r (fst q) (snd q) <= c.
Proof.
intros Hq. assert (K := pl_in _ _ Hq). destruct (raw_ok q Hq) as (_ & _ & H1 & H2). unfold capof. set (u := (P - (SS - rw_ (mkraw z q)))%iv). set (c := one (cbrt (I.upper u))).
assert (Hu : has u ((2*INR n - 3)/2 - (ls lw (pl n) - lw q))) by (apply has_sub; [exact HP|apply has_sub; [exact SS_ok|exact H1]]).
assert (W : w (fst q) (snd q) <= (2*INR n - 3)/2 - (ls lw (pl n) - lw q)).
{ assert (Pk := ls_pick (fun q => w (fst q) (snd q) + (-1)*lw q) (pl n) q Hq ltac:(intros b h; destruct (raw_ok b h) as (_ & _ & _ & B); lra)). rewrite ls_add, ls_scl in Pk. assert (W := w_half). cbv beta in Pk. lra. }
cbv zeta. destruct (ipos (c * sq c - u)%iv) eqn:E; [|exists (/r (fst q) (snd q)); split; [apply has_whole|lra]].
set (v := rv (cbrt (I.upper u))). exists v. assert (Hv : has c v) by apply has_one. split; [exact Hv|].
assert (Q := ipos_ok _ _ E (has_sub _ _ _ _ (has_mul _ _ _ _ Hv (has_sq _ _ Hv)) Hu)). set (p := /r (fst q) (snd q)) in *.
assert (P0 : 0 < p) by (apply Rinv_0_lt_compat, (Plane.r_pos n X Y D); lia). assert (Pw : w (fst q) (snd q) = p*(p*p)) by (unfold Plane.w, p; ring). rewrite Pw in W.
destruct (Rle_dec p v) as [Le|Gt]; [exact Le|exfalso]. assert (v < p) by lra. destruct (Rle_dec 0 v) as [V|V].
- assert (v*(v*v) <= p*(p*p)) by (repeat apply Rmult_le_compat; try lra; repeat apply Rmult_le_pos; lra). lra.
- assert (0 <= (- v)*(v*v)) by (apply Rmult_le_pos; [lra|exact (Rle_0_sqr v)]). assert (0 <= p*(p*p)) by (repeat apply Rmult_le_pos; lra). lra.
Qed.
Lemma model_fields nf i j dx dy c pc : let p := model nf i j dx dy c pc in pi p = i /\ pj p = j /\ Heur.dx p = dx /\ Heur.dy p = dy /\ cap p = c.
Proof.
cbv zeta. unfold model. cbv zeta. destruct (if (1e-9 <? _)%float then _ else _) as [e1 e2]. destruct (if _ && _ then _ else _) as [wa wb]. destruct (range _ _) as [wl wh]. repeat split.
Qed.
Lemma ps_ok nf : Forall2 okpd (map (mkpd nf P SS) rs) (pl n).
Proof.
rewrite map_map. assert (G : forall l, (forall q, In q l -> In q (pl n)) -> Forall2 okpd (map (fun q => mkpd nf P SS (mkraw z q)) l) l); [|apply G; auto].
induction l as [|q l IH]; intros H; [constructor|]. cbn [map]. constructor; [|apply IH; intros; apply H; now right]. assert (Hq := H q (or_introl eq_refl)).
unfold mkpd. set (c := capof P SS (rw_ (mkraw z q))). destruct (model_fields nf (ri (mkraw z q)) (rj (mkraw z q)) (rx (mkraw z q)) (ry (mkraw z q)) c (I.upper c)) as (E1 & E2 & E3 & E4 & E5).
destruct (raw_ok q Hq) as (A1 & A2 & _). unfold okpd. rewrite E1, E2, E3, E4, E5. repeat split; [exact A1|exact A2|exact (cap_ok q Hq)].
Qed.
Lemma ordered_ok : ordered z = true.
Proof.
destruct Hz as [L H]. unfold ordered. rewrite L. destruct (H 0%nat ltac:(lia)) as [A1 _]. destruct (ub_ok _ _ A1) as (u & U1 & U2). repeat (apply andb_true_intro; split).
- apply forallb_forall. intros i Hi. apply in_seq in Hi. apply Bool.negb_true_iff, Bool.not_true_iff_false. intros E. destruct (H i ltac:(lia)) as [B1 B2].
  assert (K := ipos_ok _ _ E (has_sub _ _ _ _ (has_add _ _ _ _ (has_sq _ _ B1) (has_sq _ _ B2)) (has_sq _ _ U1))). assert (Fi := far i ltac:(lia)). assert (X 0%nat*X 0%nat <= u*u) by (apply Rmult_le_compat; lra). lra.
- apply forallb_forall. intros i Hi. apply in_seq in Hi. apply Bool.negb_true_iff, Bool.not_true_iff_false. intros E. destruct (H i ltac:(lia)) as [_ B2]. destruct (H (S i) ltac:(lia)) as [_ B3].
  assert (K := ipos_ok _ _ E (has_sub _ _ _ _ B3 B2)). assert (Q := dec i ltac:(lia) ltac:(lia)). lra.
- apply Bool.negb_true_iff, Bool.not_true_iff_false. intros E. destruct (H 1%nat ltac:(lia)) as [_ B2]. destruct (H (Nat.pred n) ltac:(lia)) as [_ B3]. assert (K := ipos_ok _ _ E (has_neg _ _ (has_add _ _ _ _ B2 B3))). lra.
Qed.
End Prep.

(* ---------- 6. the two sums on a small box ---------- *)
Notation c2 := (Plane.c2_ X Y). Notation s2' := (Plane.s2_ X Y).
Definition concl : Prop := Plane.p1 n X Y < 0 \/ Plane.p2 n X Y < 0 \/ 2*(Plane.p1 n X Y*Plane.p1 n X Y) < Plane.p2 n X Y.
Lemma per_ok z b : inb z -> (b < n)%nat -> has (q1 (per z b)) (sm n (fun j => od b j (w b j))) /\ has (q2 (per z b)) (sm n (fun j => od b j (w b j*c2 b j))) /\ has (q3 (per z b)) (sm n (fun j => od b j (w b j*s2' b j))) /\ has (q4 (per z b)) (sm n (fun j => od b j (w b j*w b j))).
Proof.
intros [L H] Hb. unfold per. rewrite L. rewrite <- !ls_seq. destruct (H b Hb) as [B1 B2].
assert (G : forall l a v1 v2 v3 v4, (forall j, In j l -> (j < n)%nat) -> has (q1 a) v1 -> has (q2 a) v2 -> has (q3 a) v3 -> has (q4 a) v4 ->
  let e := fold_left (fun a j => if (b =? j)%nat then a else let v := body z j in let dx := (fst v - fst (body z b))%iv in let dy := (snd v - snd (body z b))%iv in let p := inv (sqr_ (sq dx + sq dy)%iv) in let w := (p*sq p)%iv in let x := (dx*p)%iv in let y := (dy*p)%iv in
    mk4 (q1 a + w)%iv (q2 a + w*(sq x - sq y))%iv (q3 a + (w + w)*(x*y))%iv (q4 a + sq w)%iv) l a in
  has (q1 e) (v1 + ls (fun j => od b j (w b j)) l) /\ has (q2 e) (v2 + ls (fun j => od b j (w b j*c2 b j)) l) /\ has (q3 e) (v3 + ls (fun j => od b j (w b j*s2' b j)) l) /\ has (q4 e) (v4 + ls (fun j => od b j (w b j*w b j)) l)).
{ induction l as [|j l IH]; intros a v1 v2 v3 v4 I H1 H2 H3 H4; cbv zeta; cbn [fold_left ls]; [rewrite !Rplus_0_r; now repeat split|]. rewrite <- !Rplus_assoc.
  apply IH; try (intros; apply I; now right); unfold od; destruct (Nat.eqb_spec b j) as [->|N]; rewrite ?Rplus_0_r; try assumption; cbv zeta; cbn [q1 q2 q3 q4].
  all: assert (Hj := I j (or_introl eq_refl)); destruct (H j Hj) as [C1 C2]; assert (S0 := D b j Hb Hj N); assert (Q := sqrt_lt_R0 _ S0); assert (Rs := Plane.r_sq X Y b j); assert (Rp := Plane.r_pos n X Y D b j Hb Hj N).
  all: set (dx := (fst (body z j) - fst (body z b))%iv); set (dy := (snd (body z j) - snd (body z b))%iv); assert (Dx : has dx (X j - X b)) by (now apply has_sub); assert (Dy : has dy (Y j - Y b)) by (now apply has_sub).
  all: set (p := inv (sqr_ (sq dx + sq dy)%iv)); assert (Hp : has p (/r b j)) by (apply has_inv; [exact (Rgt_not_eq _ _ Q)|]; apply has_sqrt, has_add; now apply has_sq).
  all: assert (Hw : has (p*sq p)%iv (w b j)) by (unfold Plane.w; rewrite Rmult_assoc; apply has_mul; [exact Hp|now apply has_sq]).
  - now apply has_add.
  - apply has_add; [exact H2|]. apply has_mul; [exact Hw|]. replace (c2 b j) with ((X j - X b)*/r b j*((X j - X b)*/r b j) - (Y j - Y b)*/r b j*((Y j - Y b)*/r b j)) by (unfold Plane.c2_; rewrite <- Rs; field; lra).
    apply has_sub; apply has_sq; now apply has_mul.
  - apply has_add; [exact H3|]. replace (w b j*s2' b j) with ((w b j + w b j)*((X j - X b)*/r b j*((Y j - Y b)*/r b j))) by (unfold Plane.s2_; rewrite <- Rs; field; lra).
    apply has_mul; [now apply has_add|]. apply has_mul; now apply has_mul.
  - apply has_add; [exact H4|now apply has_sq]. }
assert (Q := G (seq 0 n) (mk4 z0 z0 z0 z0) 0 0 0 0 ltac:(intros j Hj; apply in_seq in Hj; lia) h0 h0 h0 h0). cbv zeta in Q. rewrite !Rplus_0_l in Q. exact Q.
Qed.
Lemma small_ok z : inb z -> small z = true -> concl.
Proof.
intros Hz E. unfold small in E. rewrite (proj1 Hz) in E. cbv zeta in E.
set (g1 := fun b => sm n (fun j => od b j (w b j))). set (g2 := fun b => sm n (fun j => od b j (w b j*c2 b j))). set (g3 := fun b => sm n (fun j => od b j (w b j*s2' b j))). set (g4 := fun b => sm n (fun j => od b j (w b j*w b j))).
assert (fm : forall (h : four -> I.type) l c, fold_left (fun s a => (s + h a)%iv) (map (per z) l) c = fold_left (fun s b => (s + h (per z b))%iv) l c) by (intros h l; induction l; intros; cbn [map fold_left]; auto).
assert (A1 : has (fold_left (fun s a => (s + q1 a)%iv) (map (per z) (seq 0 n)) z0) (s2 n w)).
{ rewrite fm. replace (s2 n w) with (0 + ls g1 (seq 0 n)) by (rewrite ls_seq; unfold s2, g1; ring). apply fold_has; [|exact h0]. intros b Hb. apply in_seq in Hb. exact (proj1 (per_ok z b Hz ltac:(lia))). }
set (I1 := fold_left (fun s a => (s + q1 a)%iv) (map (per z) (seq 0 n)) z0) in *.
assert (A2 : has (fold_left (fun s a => (s + (u5_ * q4 a + half*(sq (q1 a) + u9_*(sq (q2 a) + sq (q3 a)))))%iv) (map (per z) (seq 0 n)) z0) (Plane.trS2 n X Y)).
{ rewrite (fm (fun a => (u5_ * q4 a + half*(sq (q1 a) + u9_*(sq (q2 a) + sq (q3 a))))%iv)). replace (Plane.trS2 n X Y) with (0 + ls (fun b => 5*g4 b + /2*(g1 b*g1 b + 9*(g2 b*g2 b + g3 b*g3 b))) (seq 0 n)).
  - apply fold_has; [|exact h0]. intros b Hb. apply in_seq in Hb. destruct (per_ok z b Hz ltac:(lia)) as (B1 & B2 & B3 & B4).
    apply has_add; [apply has_mul; [exact (has_Z 5)|exact B4]|]. apply has_mul; [exact hh|]. apply has_add; [now apply has_sq|]. apply has_mul; [exact (has_Z 9)|]. apply has_add; now apply has_sq.
  - rewrite ls_seq, Rplus_0_l. unfold Plane.trS2, s2. rewrite <- sm_scl, <- sm_add. apply sm_ext; intros b _. fold (g1 b) (g2 b) (g3 b) (g4 b). field. }
set (I2 := fold_left (fun s a => (s + (u5_ * q4 a + half*(sq (q1 a) + u9_*(sq (q2 a) + sq (q3 a)))))%iv) (map (per z) (seq 0 n)) z0) in *.
assert (Hk : has (I.fromZ pr (2*Z.of_nat n - 3)) (2*INR n - 3)) by (rewrite INR_IZR_INZ; replace (2*IZR (Z.of_nat n) - 3) with (IZR (2*Z.of_nat n - 3)) by (rewrite minus_IZR, mult_IZR; reflexivity); apply has_Z).
assert (H1 : has (I.fromZ pr (2*Z.of_nat n - 3) - I1)%iv (Plane.p1 n X Y)) by (now apply has_sub).
assert (H2 : has (I.fromZ pr (2*Z.of_nat n - 3) - u6*I1 + I2)%iv (Plane.p2 n X Y)) by (apply has_add; [apply has_sub; [exact Hk|apply has_mul; [exact h6|exact A1]]|exact A2]).
unfold concl. apply orb_prop in E as [E|E]; [apply orb_prop in E as [E|E]|].
- assert (K := ipos_ok _ _ E (has_neg _ _ H2)). right; left. lra.
- assert (K := ipos_ok _ _ E (has_neg _ _ H1)). left. lra.
- assert (K := ipos_ok _ _ E (has_sub _ _ _ _ H2 (has_mul _ _ _ _ (has_add _ _ _ _ H1 H1) H1))). right; right. lra.
Qed.

(* ---------- 7. the search ---------- *)
Lemma empty_ok i x : has i x -> I.is_empty i = true -> False.
Proof. intros H E. assert (K := I.is_empty_correct i (Xreal x) H). rewrite E in K. try discriminate. try contradiction. Qed.
Lemma ocut_ok z ps c b ax : inb z -> Forall2 okpd ps (pl n) -> inb (ocut P inn z ps c b ax).
Proof. intros H F. destruct c as [c|]; [exact (cut_ok z ps c b ax H F)|exact H]. Qed.
Lemma step_ok z : inb z -> match step P inn z with Done => concl | Go z' _ => inb z' end.
Proof.
intros Hz. unfold step. rewrite (ordered_ok z Hz). cbn [negb]. rewrite (proj1 Hz). cbv zeta.
set (S := fold_left (fun s e => (s + rw_ e)%iv) (map (mkraw z) (pl n)) z0). assert (HS : ipos (S - P)%iv = true -> False) by (exact (SS_lt z Hz)).
set (ps := map (mkpd (PrimFloat.div 1 (I.upper inn)) P S) (map (mkraw z) (pl n))). assert (Hp : Forall2 okpd ps (pl n)) by (exact (ps_ok z Hz _)). clearbody ps.
destruct (ipos (S - P)%iv); [exfalso; exact (HS eq_refl)|]. clear HS. clearbody S.
destruct ((wide z <? 0.25)%float && small z) eqn:E2; [apply andb_prop in E2 as [_ E2]; exact (small_ok z Hz E2)|].
generalize (heur P z ps). intros h. set (bo := pb h). set (ax := pax h). destruct (pex h) as [c|].
- destruct (excluded P inn z ps c) eqn:E3; [exfalso; exact (excluded_ok z ps c Hz Hp E3)|exact Hz].
- assert (H1 := ocut_ok z ps (pc1 h) bo ax Hz Hp). set (z1 := ocut P inn z ps (pc1 h) bo ax) in *. clearbody z1.
  assert (H2 := ocut_ok z1 ps (pc2 h) bo ax H1 Hp). set (z2 := ocut P inn z1 ps (pc2 h) bo ax) in *. clearbody z2.
  destruct (I.is_empty (pick2 ax (body z2 bo))) eqn:E4; [|exact H2].
  exfalso. destruct (Nat.lt_ge_cases bo n) as [Hb|Hb]; [exact (empty_ok _ _ (pick_ok z2 bo ax H2 Hb) E4)|].
  unfold body in E4. rewrite nth_overflow in E4 by (rewrite (proj1 H2); exact Hb). assert (K : has (pick2 ax (I.zero, I.zero)) 0) by (destruct ax; exact h0). exact (empty_ok _ _ K E4).
Qed.
Lemma half_ok z b ax t : inb z -> inb (lefth z b ax t) \/ inb (righth z b ax t).
Proof.
intros Hz. destruct (Nat.lt_ge_cases b n) as [Hb|Hb]; [|left; apply setz_ok; [exact Hz|lia]]. assert (H := pick_ok z b ax Hz Hb).
destruct (Rle_dec (cv ax b) (rv t)) as [L|L]; [left|right]; (apply setz_ok; [exact Hz|]; intros _; apply has_meet; [exact H|]).
- apply has_le with (rv t); [apply has_one|exact L].
- apply has_ge with (rv t); [apply has_one|lra].
Qed.
Theorem search_ok fuel : forall z, inb z -> search fuel P inn z = true -> concl.
Proof.
induction fuel as [|fuel IH]; intros z Hz E; [discriminate|]. cbn [search] in E. assert (K := step_ok z Hz). destruct (step P inn z) as [|z' [[[b ax] t]|]]; [exact K| |exact (IH z' K E)].
apply andb_prop in E as [E1 E2]. destruct (half_ok z' b ax t K) as [H|H]; [exact (IH _ H E1)|exact (IH _ H E2)].
Qed.
End Sound.
Print Assumptions search_ok.
