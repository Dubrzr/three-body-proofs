(* Area without measure theory: how much room is there for disjoint rectangles? Shears, hence motions, do not shrink a set. *)
From Coq Require Import Reals Lra Lia Psatz List Classical FunctionalExtensionality. From Coquelicot Require Import Coquelicot. Require Import Lips. Import ListNotations.
Open Scope R_scope.

Definition pset := R -> R -> Prop.
Record rect := Rect { x1 : R; x2 : R; y1 : R; y2 : R }.
Definition inr (r : rect) (x y : R) := x1 r <= x < x2 r /\ y1 r <= y < y2 r.
Definition area r := (x2 r-x1 r)*(y2 r-y1 r).
(* the rectangles of the list are disjoint and contained in O *)
Fixpoint pack (O : pset) (l : list rect) : Prop := match l with
 | nil => True
 | r :: l => x1 r < x2 r /\ y1 r < y2 r /\ (forall x y, inr r x y -> O x y) /\ pack (fun x y => O x y /\ ~ inr r x y) l end.
Fixpoint tot (l : list rect) : R := match l with nil => 0 | r :: l => area r+tot l end.
Definition cont (O : pset) s := exists l, pack O l /\ s <= tot l.

Lemma pack_mono l : forall O O' : pset, (forall x y, O x y -> O' x y) -> pack O l -> pack O' l.
Proof. induction l as [|r l IH]; intros O O' H; simpl; [trivial|]. intros (A & B & C & D). repeat split; auto. apply (IH (fun x y => O x y /\ ~ inr r x y)); [|exact D]. intros x y [P Q]. auto. Qed.
Lemma pack_app l1 : forall l2 (A B : pset), pack A l1 -> pack B l2 -> (forall x y, A x y -> ~ B x y) -> pack (fun x y => A x y \/ B x y) (l1++l2).
Proof.
induction l1 as [|r l IH]; intros l2 A B; simpl; intros P1 P2 D. { apply (pack_mono l2 B); auto. }
destruct P1 as (E & F & G & H). repeat split; auto. apply (pack_mono _ (fun x y => (A x y /\ ~ inr r x y) \/ B x y)).
- intros x y [[P Q]|P]; [auto|]. split; [auto|]. intro Q. exact (D x y (G x y Q) P).
- apply IH; auto. intros x y [P _]. now apply D.
Qed.
Lemma tot_app l1 l2 : tot (l1++l2) = tot l1+tot l2. Proof. induction l1 as [|r l IH]; simpl; [ring|rewrite IH; ring]. Qed.
Lemma cont_mono (O O' : pset) s s' : (forall x y, O x y -> O' x y) -> s' <= s -> cont O s -> cont O' s'.
Proof. intros H L (l & P & T). exists l. split; [now apply (pack_mono l O)|lra]. Qed.
Lemma cont_add (A B O : pset) s t : cont A s -> cont B t -> (forall x y, A x y -> ~ B x y) -> (forall x y, A x y -> O x y) -> (forall x y, B x y -> O x y) -> cont O (s+t).
Proof. intros (l1 & P1 & T1) (l2 & P2 & T2) D IA IB. exists (l1++l2). split; [|rewrite tot_app; lra]. apply (pack_mono _ (fun x y => A x y \/ B x y)); [intros x y [H|H]; auto|]. now apply pack_app. Qed.

(* ---- a box has no room for more than its area ---- *)
Definition ind a b x := if Rle_dec a x then if Rlt_dec x b then 1 else 0 else 0.
Lemma int_cst (c a b v : R) : v = (b-a)*c -> is_RInt (fun _ => c) a b v. Proof. intros ->. exact (is_RInt_const a b c). Qed.
Lemma ind_int A B a b : A <= a -> a <= b -> b <= B -> is_RInt (ind a b) A B (b-a).
Proof.
intros H1 H2 H3. replace (b-a) with (0+((b-a)+0)) by ring.
apply (is_RInt_Chasles (ind a b) A a B); [|apply (is_RInt_Chasles (ind a b) a b B)].
- apply (is_RInt_ext (fun _ => 0)). { intros x Hx. rewrite Rmin_left, Rmax_right in Hx by lra. unfold ind. destruct (Rle_dec a x); [lra|reflexivity]. }
  apply int_cst; ring.
- apply (is_RInt_ext (fun _ => 1)). { intros x Hx. rewrite Rmin_left, Rmax_right in Hx by lra. unfold ind. destruct (Rle_dec a x); [|lra]. destruct (Rlt_dec x b); [reflexivity|lra]. }
  apply int_cst; ring.
- apply (is_RInt_ext (fun _ => 0)). { intros x Hx. rewrite Rmin_left, Rmax_right in Hx by lra. unfold ind. destruct (Rle_dec a x); [|reflexivity]. destruct (Rlt_dec x b); [lra|reflexivity]. }
  apply int_cst; ring.
Qed.
Fixpoint cnt l x y := match l with nil => 0 | r :: l => ind (x1 r) (x2 r) x*ind (y1 r) (y2 r) y+cnt l x y end.
Fixpoint hgt l x := match l with nil => 0 | r :: l => ind (x1 r) (x2 r) x*(y2 r-y1 r)+hgt l x end.
Lemma ind_in r x y : inr r x y -> ind (x1 r) (x2 r) x*ind (y1 r) (y2 r) y = 1.
Proof. intros [[A B] [C D]]. unfold ind. destruct (Rle_dec (x1 r) x); [|lra]. destruct (Rlt_dec x (x2 r)); [|lra]. destruct (Rle_dec (y1 r) y); [|lra]. destruct (Rlt_dec y (y2 r)); lra. Qed.
Lemma ind_out r x y : ~ inr r x y -> ind (x1 r) (x2 r) x*ind (y1 r) (y2 r) y = 0.
Proof. intros N. unfold ind, inr in *. destruct (Rle_dec (x1 r) x); [|ring]. destruct (Rlt_dec x (x2 r)); [|ring]. destruct (Rle_dec (y1 r) y); [|ring]. destruct (Rlt_dec y (y2 r)); [|ring]. exfalso. apply N. lra. Qed.
Lemma cnt_1 l x y : forall O, pack O l -> (O x y -> cnt l x y <= 1) /\ (~ O x y -> cnt l x y = 0).
Proof.
induction l as [|r l IH]; intros O; simpl; [intros _; split; intros; lra|]. intros (A & B & C & D). destruct (IH _ D) as [P Q].
destruct (classic (inr r x y)) as [I|I].
- rewrite (ind_in r x y I). assert (E : cnt l x y = 0) by (apply Q; tauto). rewrite E. split; [lra|]. intro N. exfalso. apply N. now apply C.
- rewrite (ind_out r x y I). split; intro H; [rewrite Rplus_0_l; apply P; tauto|rewrite Rplus_0_l; apply Q; tauto].
Qed.
Lemma corner a b X : a < b -> (forall x, a <= x < b -> Rabs x <= X) -> -X <= a /\ b <= X.
Proof.
intros L H. split. { assert (T := H a ltac:(lra)). apply Rabs_le_between in T. lra. }
apply Rnot_lt_le. intro N. assert (T := H (Rmax a ((X+b)/2))). assert (M1 := Rmax_l a ((X+b)/2)). assert (M2 := Rmax_r a ((X+b)/2)).
assert (M3 : Rmax a ((X+b)/2) < b) by (apply Rmax_lub_lt; lra). specialize (T ltac:(lra)). apply Rabs_le_between in T. lra.
Qed.
Lemma box_bound (O : pset) X Y s : 0 <= X -> 0 <= Y -> (forall x y, O x y -> Rabs x <= X /\ Rabs y <= Y) -> cont O s -> s <= 4*X*Y.
Proof.
intros XP YP B (l & P & T). apply Rle_trans with (1 := T).
assert (I : forall l (O : pset), (forall x y, O x y -> Rabs x <= X /\ Rabs y <= Y) -> pack O l -> (forall x, is_RInt (fun y => cnt l x y) (-Y) Y (hgt l x)) /\ is_RInt (hgt l) (-X) X (tot l)).
{ clear. intro l. induction l as [|r l IH]; intros O B P.
  - simpl. split; [intro x|]; apply int_cst; ring.
  - simpl in P. destruct P as (A1 & A2 & C & D). destruct (IH (fun x y => O x y /\ ~ inr r x y) ltac:(intros x y [H _]; exact (B x y H)) D) as [I1 I2].
    assert (Cx : -X <= x1 r /\ x2 r <= X). { apply corner; [exact A1|]. intros x Hx. apply (B x (y1 r)). apply C. unfold inr. lra. }
    assert (Cy : -Y <= y1 r /\ y2 r <= Y). { apply corner; [exact A2|]. intros y Hy. apply (B (x1 r) y). apply C. unfold inr. lra. }
    split; [intro x|]; simpl.
    + apply @is_RInt_plus; [|apply I1]. apply (is_RInt_scal (ind (y1 r) (y2 r)) (-Y) Y (ind (x1 r) (x2 r) x)). apply ind_int; lra.
    + apply @is_RInt_plus; [|apply I2]. apply (is_RInt_ext (fun x => scal (y2 r-y1 r) (ind (x1 r) (x2 r) x))). { intros x _. unfold scal; simpl; unfold mult; simpl. ring. }
      replace (area r) with (scal (y2 r-y1 r) (x2 r-x1 r)) by (unfold area, scal; simpl; unfold mult; simpl; ring). apply (is_RInt_scal (ind (x1 r) (x2 r)) (-X) X (y2 r-y1 r)). apply ind_int; lra. }
destruct (I l O B P) as [I1 I2].
assert (H : forall x, hgt l x <= 2*Y). { intro x. apply (is_RInt_le (fun y => cnt l x y) (fun _ => 1) (-Y) Y); [lra|apply I1| |].
  - apply int_cst; ring.
  - intros y _. destruct (cnt_1 l x y O P) as [U V]. destruct (classic (O x y)) as [W|W]; [now apply U|rewrite V by exact W; lra]. }
apply (is_RInt_le (hgt l) (fun _ => 2*Y) (-X) X); [lra|exact I2|apply int_cst; ring|intros; apply H].
Qed.

(* ---- shears ---- *)
Definition swap (O : pset) : pset := fun x y => O y x.
Lemma cont_swap O s : cont O s -> cont (swap O) s.
Proof.
intros (l & P & T). exists (map (fun r => Rect (y1 r) (y2 r) (x1 r) (x2 r)) l). split.
- clear T. revert O P. induction l as [|r l IH]; intros O; simpl; [trivial|]. intros (A & B & C & D). repeat split; auto.
  + intros x y [H1 H2]. apply C. split; assumption.
  + apply (pack_mono _ (swap (fun x y => O x y /\ ~ inr r x y))); [|now apply IH]. intros x y [H1 H2]. split; [exact H1|]. intros [H3 H4]. apply H2. split; assumption.
- apply Rle_trans with (1 := T). right. clear. induction l as [|r l IH]; simpl; [reflexivity|]. rewrite IH. unfold area. simpl. ring.
Qed.
Section Shear.
Variables (g : R -> R) (L : R).
Hypothesis LP : 0 <= L.
Hypothesis gl : forall x x', Rabs (g x-g x') <= L*Rabs (x-x').
Definition shear (O : pset) : pset := fun x y => O x (y-g x).
Lemma shear_rect r eps : x1 r < x2 r -> y1 r < y2 r -> 0 < eps -> exists l, pack (shear (inr r)) l /\ area r-eps <= tot l.
Proof.
destruct r as [a b c d]. unfold area. simpl. intros Hx Hy He.
set (dd := Rmin ((d-c)/(4*(L+1))) (eps/(4*(L+1)*(b-a)))). assert (dp : 0 < dd) by (apply Rmin_glb_lt; apply Rdiv_lt_0_compat; nra).
destruct (archimed_cor1 (dd/(b-a))) as (n & N & NP); [apply Rdiv_lt_0_compat; lra|]. set (h := (b-a)/INR n). assert (nR : 0 < INR n) by (apply lt_0_INR; lia).
assert (hp : 0 < h) by (apply Rdiv_lt_0_compat; lra).
assert (hd : h < dd). { unfold h. apply Rmult_lt_reg_r with (/(b-a)); [apply Rinv_0_lt_compat; lra|]. replace ((b-a)/INR n*/(b-a)) with (/INR n) by (field; lra). exact N. }
assert (h1 : 4*(L+1)*h < d-c). { assert (T := Rlt_le_trans _ _ _ hd (Rmin_l _ _)). apply Rmult_lt_compat_l with (r := 4*(L+1)) in T; [|lra]. replace (4*(L+1)*((d-c)/(4*(L+1)))) with (d-c) in T by (field; lra). exact T. }
assert (h2 : 4*(L+1)*(b-a)*h < eps). { assert (T := Rlt_le_trans _ _ _ hd (Rmin_r _ _)). apply Rmult_lt_compat_l with (r := 4*(L+1)*(b-a)) in T; [|nra]. replace (4*(L+1)*(b-a)*(eps/(4*(L+1)*(b-a)))) with eps in T by (field; lra). exact T. }
assert (K : forall k, exists l, pack (fun x y => a <= x < a+INR k*h /\ c <= y-g x < d) l /\ tot l = INR k*h*(d-c-2*L*h)).
{ induction k as [|k (l & P & T)]. { exists nil. split; [exact I|]. simpl. ring. }
  set (s := a+INR k*h). assert (kp : 0 <= INR k*h) by (apply Rmult_le_pos; [apply pos_INR|lra]).
  exists (Rect s (s+h) (c+g s+L*h) (d+g s-L*h) :: l). split.
  - apply (pack_mono _ (fun x y => (s <= x < s+h /\ c <= y-g x < d) \/ (a <= x < a+INR k*h /\ c <= y-g x < d))).
    { intros x y. rewrite S_INR. fold s. intros [[H1 H2]|[H1 H2]]; split; try assumption; unfold s in *; lra. }
    apply (pack_app [_] l (fun x y => s <= x < s+h /\ c <= y-g x < d)); [|exact P|intros x y [H1 _] [H2 _]; unfold s in H1; lra].
    simpl. repeat split; try (simpl; nra).
    + unfold inr in H. simpl in H. lra.
    + unfold inr in H. simpl in H. lra.
    + unfold inr in H. simpl in H. destruct H as [H1 H2]. assert (G := gl x s). rewrite (Rabs_pos_eq (x-s)) in G by lra. assert (L*(x-s) <= L*h) by (apply Rmult_le_compat_l; lra). apply Rabs_le_between in G. lra.
    + unfold inr in H. simpl in H. destruct H as [H1 H2]. assert (G := gl x s). rewrite (Rabs_pos_eq (x-s)) in G by lra. assert (L*(x-s) <= L*h) by (apply Rmult_le_compat_l; lra). apply Rabs_le_between in G. lra.
  - simpl tot. rewrite T. unfold area. cbn [x1 x2 y1 y2]. rewrite S_INR. ring. }
destruct (K n) as (l & P & T). replace (INR n*h) with (b-a) in P, T by (unfold h; field; lra). exists l. split.
- apply (pack_mono _ _ _ ltac:(intros x y [H1 H2]; split; cbn; [instantiate (1 := fun x y => a <= x < a+(b-a) /\ c <= y-g x < d) in H1; lra|exact H2]) P) || (apply (pack_mono l (fun x y => a <= x < a+(b-a) /\ c <= y-g x < d)); [|exact P]; intros x y [H1 H2]; split; cbn; lra).
- rewrite T. nra.
Qed.
Lemma shear_cont O s s' : cont O s -> s' < s -> cont (shear O) s'.
Proof.
intros (l & P & T) Hs.
assert (K : forall l O eps, pack O l -> 0 < eps -> exists l', pack (shear O) l' /\ tot l-eps <= tot l').
{ clear l O P T s s' Hs. intro l. induction l as [|r l IH]; intros O eps P He. { exists nil. split; [exact I|simpl; lra]. }
  simpl in P. destruct P as (A & B & C & D). destruct (shear_rect r (eps/2) A B ltac:(lra)) as (l1 & P1 & T1). destruct (IH _ (eps/2) D ltac:(lra)) as (l2 & P2 & T2).
  exists (l1++l2). split; [|rewrite tot_app; simpl; lra]. apply (pack_mono _ (fun x y => shear (inr r) x y \/ shear (fun x y => O x y /\ ~ inr r x y) x y)).
  - intros x y [H|[H _]]; [now apply C|exact H].
  - apply pack_app; auto. intros x y H [_ H']. exact (H' H). }
destruct (K l O (s-s') P ltac:(lra)) as (l' & P' & T'). exists l'. split; [exact P'|lra].
Qed.
End Shear.
