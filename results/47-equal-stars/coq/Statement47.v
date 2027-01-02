(* Result XLVII, the whole statement, from Newton's law : n >= 8 stars of the same mass which turn as one block never hold together.
   Next to their motion there is another one, as close as one wants at the start, which goes away exponentially fast. *)
From Coq Require Import Reals Lra Lia Arith.
From Coquelicot Require Import Coquelicot.
Require Import Sums.
Require Plane Blocks Main Reel Near Three Heavy.
Open Scope R_scope.

(* ---------- 1. the words of the statement ---------- *)

(* the distance between two stars i and j, at the places (x i, y i) and (x j, y j) *)
Definition dist (x y : nat -> R) (i j : nat) : R := sqrt ((x j - x i)^2 + (y j - y i)^2).
(* the sum of the numbers f 0, ..., f (n-1), without f i *)
Fixpoint sum_but (i n : nat) (f : nat -> R) : R := match n with O => 0 | S m => sum_but i m f + (if (m =? i)%nat then 0 else f m) end.
(* Newton's law : the acceleration of the star i, pulled by the n-1 others. k is the constant of gravitation, m j the mass of the star j. *)
Definition pull_x (k : R) (m : nat -> R) (n : nat) (x y : nat -> R) (i : nat) : R := k * sum_but i n (fun j => m j*((x j - x i)/(dist x y i j)^3)).
Definition pull_y (k : R) (m : nat -> R) (n : nat) (x y : nat -> R) (i : nat) : R := k * sum_but i n (fun j => m j*((y j - y i)/(dist x y i j)^3)).
(* a motion of n stars ; x i t and y i t are the coordinates of the star i at the time t *)
Definition obeys_newton (k : R) (m : nat -> R) (n : nat) (x y : nat -> R -> R) : Prop := forall i t, (i < n)%nat ->
  is_derive_n (x i) 2 t (pull_x k m n (fun j => x j t) (fun j => y j t) i) /\
  is_derive_n (y i) 2 t (pull_y k m n (fun j => x j t) (fun j => y j t) i).
(* the small deviations (dx, dy) from a motion (x, y) : Newton's law, linearized along this motion *)
Definition small_deviation (k : R) (m : nat -> R) (n : nat) (x y dx dy : nat -> R -> R) : Prop := forall i t, (i < n)%nat -> exists ax ay : R,
  is_derive_n (dx i) 2 t ax /\ is_derive_n (dy i) 2 t ay /\
  is_derive (fun e => pull_x k m n (fun j => x j t + e*dx j t) (fun j => y j t + e*dy j t) i) 0 ax /\
  is_derive (fun e => pull_y k m n (fun j => x j t + e*dx j t) (fun j => y j t + e*dy j t) i) 0 ay.
(* a figure (X, Y) which turns as one block, with the angular velocity w *)
Definition block_x (X Y : nat -> R) (w : R) (i : nat) (t : R) : R := cos (w*t)*X i - sin (w*t)*Y i.
Definition block_y (X Y : nat -> R) (w : R) (i : nat) (t : R) : R := sin (w*t)*X i + cos (w*t)*Y i.

(* ---------- 2. derivatives ---------- *)

Lemma sum_but_sm i n f : sum_but i n f = sm n (fun j => od i j (f j)).
Proof. induction n; [reflexivity|]. simpl. rewrite IHn. unfold od. rewrite (Nat.eqb_sym i n). reflexivity. Qed.

Lemma second f f' t l : (forall x, is_derive f x (f' x)) -> is_derive f' t l -> is_derive_n f 2 t l.
Proof. intros H H'. simpl. apply (is_derive_ext f'); [|exact H']. intros x. symmetry. apply is_derive_unique, H. Qed.

Lemma d_sm n (f : nat -> R -> R) (l : nat -> R) e : (forall j, (j < n)%nat -> is_derive (f j) e (l j)) -> is_derive (fun e => sm n (fun j => f j e)) e (sm n l).
Proof.
induction n; intros H; simpl; [apply @is_derive_const|]. apply (is_derive_plus (fun e => sm n (fun j => f j e)) (f n)); [apply IHn; intros; apply H; lia|apply H; lia].
Qed.

Lemma term A B P Q : 0 < A*A + B*B ->
  is_derive (fun e => (A + e*P)/(sqrt ((A + e*P)^2 + (B + e*Q)^2))^3) 0
    (- (/sqrt (A*A + B*B)*/sqrt (A*A + B*B)*/sqrt (A*A + B*B)*(3*(A*A)*/(A*A + B*B) - 1)*P + /sqrt (A*A + B*B)*/sqrt (A*A + B*B)*/sqrt (A*A + B*B)*(3*(A*B)*/(A*A + B*B))*Q)).
Proof.
intros H. assert (E : (A + 0*P)^2 + (B + 0*Q)^2 = A*A + B*B) by ring. assert (S := sqrt_lt_R0 _ H). assert (S2 : sqrt (A*A + B*B)*sqrt (A*A + B*B) = A*A + B*B) by (apply sqrt_sqrt; lra).
auto_derive.
- repeat split; replace ((A + 0*P)*((A + 0*P)*1) + (B + 0*Q)*((B + 0*Q)*1)) with (A*A + B*B) by ring; [lra|]. apply Rgt_not_eq. repeat apply Rmult_lt_0_compat; lra.
- replace ((A + 0*P)*((A + 0*P)*1) + (B + 0*Q)*((B + 0*Q)*1)) with (A*A + B*B) by ring.
  set (r := sqrt (A*A + B*B)) in *. rewrite <- S2. 
  field. lra.
Qed.

(* the derivative of the pull, in the direction (P, Q) *)
Definition Dx (m : nat -> R) (n : nat) (x y P Q : nat -> R) (i : nat) : R := - sm n (fun j => od i j (m j*(Blocks.bxx x y i j*(P j - P i) + Blocks.bxy x y i j*(Q j - Q i)))).
Definition Dy (m : nat -> R) (n : nat) (x y P Q : nat -> R) (i : nat) : R := - sm n (fun j => od i j (m j*(Blocks.bxy x y i j*(P j - P i) + Blocks.byy x y i j*(Q j - Q i)))).
Lemma sm_opp n f : sm n (fun i => - f i) = - sm n f.
Proof. induction n; simpl; [ring|rewrite IHn; ring]. Qed.
Lemma od_opp i j x : od i j (- x) = - od i j x. Proof. unfold od. destruct (i =? j)%nat; ring. Qed.

Lemma d_pull_x k m n x y P Q i : (i < n)%nat -> (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 x y i j) ->
  is_derive (fun e => pull_x k m n (fun j => x j + e*P j) (fun j => y j + e*Q j) i) 0 (k*Dx m n x y P Q i).
Proof.
intros Hi H. unfold pull_x. apply (is_derive_scal (fun e => sum_but i n (fun j => m j*((x j + e*P j - (x i + e*P i))/(dist (fun j => x j + e*P j) (fun j => y j + e*Q j) i j)^3))) 0 k).
apply (is_derive_ext (fun e => sm n (fun j => od i j (m j*((x j + e*P j - (x i + e*P i))/(dist (fun j => x j + e*P j) (fun j => y j + e*Q j) i j)^3))))); [intros e; symmetry; apply sum_but_sm|].
unfold Dx. rewrite <- sm_opp. apply d_sm. intros j Hj. unfold od. destruct (Nat.eqb_spec i j) as [_|N]; [rewrite Ropp_0; apply @is_derive_const|].
rewrite Ropp_mult_distr_r.
apply (is_derive_scal (fun e => (x j + e*P j - (x i + e*P i))/(dist (fun j => x j + e*P j) (fun j => y j + e*Q j) i j)^3) 0 (m j)).
apply (is_derive_ext (fun e => (x j - x i + e*(P j - P i))/(sqrt ((x j - x i + e*(P j - P i))^2 + (y j - y i + e*(Q j - Q i))^2))^3)).
{ intros e. unfold dist. replace (x j + e*P j - (x i + e*P i)) with (x j - x i + e*(P j - P i)) by ring. replace (y j + e*Q j - (y i + e*Q i)) with (y j - y i + e*(Q j - Q i)) by ring. reflexivity. }
apply term. exact (H i j Hi Hj N).
Qed.
Lemma dist_swap x y i j : dist x y i j = dist y x i j. Proof. unfold dist. f_equal. ring. Qed.
Lemma r2_swap x y i j : Plane.r2 x y i j = Plane.r2 y x i j. Proof. unfold Plane.r2. ring. Qed.
Lemma pull_swap k m n x y i : pull_y k m n x y i = pull_x k m n y x i.
Proof. unfold pull_x, pull_y. f_equal. rewrite !sum_but_sm. apply sm_ext; intros j _. now rewrite dist_swap. Qed.
Lemma w_swap x y i j : Plane.w x y i j = Plane.w y x i j. Proof. unfold Plane.w, Plane.r. now rewrite r2_swap. Qed.
Lemma D_swap m n x y P Q i : Dy m n x y P Q i = Dx m n y x Q P i.
Proof. unfold Dx, Dy. f_equal. apply sm_ext; intros j _. apply od_ext; intros _. unfold Blocks.bxx, Blocks.bxy, Blocks.byy. rewrite (w_swap x y), (r2_swap x y). ring. Qed.
Lemma d_pull_y k m n x y P Q i : (i < n)%nat -> (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 x y i j) ->
  is_derive (fun e => pull_y k m n (fun j => x j + e*P j) (fun j => y j + e*Q j) i) 0 (k*Dy m n x y P Q i).
Proof.
intros Hi H. rewrite D_swap. apply (is_derive_ext (fun e => pull_x k m n (fun j => y j + e*Q j) (fun j => x j + e*P j) i)); [intros e; symmetry; apply pull_swap|].
apply d_pull_x; [exact Hi|]. intros a b Ha Hb N. rewrite <- r2_swap. now apply H.
Qed.

(* ---------- 3. a turn does not change anything ---------- *)

Lemma turn_r2 x y c s i j : c*c + s*s = 1 -> Plane.r2 (fun j => c*x j - s*y j) (fun j => s*x j + c*y j) i j = Plane.r2 x y i j.
Proof. intros H. unfold Plane.r2. transitivity ((c*c + s*s)*((x j - x i)*(x j - x i) + (y j - y i)*(y j - y i))); [ring|rewrite H; ring]. Qed.
Lemma turn_w x y c s i j : c*c + s*s = 1 -> Plane.w (fun j => c*x j - s*y j) (fun j => s*x j + c*y j) i j = Plane.w x y i j.
Proof. intros H. unfold Plane.w, Plane.r. now rewrite turn_r2. Qed.
Lemma turn_Dx m n x y P Q c s i : c*c + s*s = 1 ->
  Dx m n (fun j => c*x j - s*y j) (fun j => s*x j + c*y j) (fun j => c*P j - s*Q j) (fun j => s*P j + c*Q j) i = c*Dx m n x y P Q i - s*Dy m n x y P Q i.
Proof.
intros H. unfold Dx, Dy. rewrite <- !sm_opp, <- !sm_scl, <- sm_sub. apply sm_ext; intros j _. unfold od. destruct (i =? j)%nat; [ring|].
unfold Blocks.bxx, Blocks.bxy, Blocks.byy. rewrite turn_w, turn_r2 by exact H. set (w := Plane.w x y i j). set (q := /Plane.r2 x y i j).
assert (E : (c*x j - s*y j - (c*x i - s*y i))*(c*P j - s*Q j - (c*P i - s*Q i)) + (s*x j + c*y j - (s*x i + c*y i))*(s*P j + c*Q j - (s*P i + c*Q i)) = (x j - x i)*(P j - P i) + (y j - y i)*(Q j - Q i)).
{ transitivity ((c*c + s*s)*((x j - x i)*(P j - P i) + (y j - y i)*(Q j - Q i))); [ring|rewrite H; ring]. }
transitivity (- (m j*w*(3*q*(c*x j - s*y j - (c*x i - s*y i))*((c*x j - s*y j - (c*x i - s*y i))*(c*P j - s*Q j - (c*P i - s*Q i)) + (s*x j + c*y j - (s*x i + c*y i))*(s*P j + c*Q j - (s*P i + c*Q i))) - (c*P j - s*Q j - (c*P i - s*Q i))))); [ring|]. rewrite E. ring.
Qed.
Lemma D_ext m n x y P Q P' Q' i : (i < n)%nat -> (forall j, (j < n)%nat -> P j = P' j) -> (forall j, (j < n)%nat -> Q j = Q' j) -> Dx m n x y P Q i = Dx m n x y P' Q' i.
Proof. intros Hi H1 H2. unfold Dx. f_equal. apply sm_ext; intros j Hj. now rewrite !H1, !H2 by assumption. Qed.
Lemma turn_Dy m n x y P Q c s i : c*c + s*s = 1 ->
  Dy m n (fun j => c*x j - s*y j) (fun j => s*x j + c*y j) (fun j => c*P j - s*Q j) (fun j => s*P j + c*Q j) i = s*Dx m n x y P Q i + c*Dy m n x y P Q i.
Proof.
intros H. unfold Dx, Dy. rewrite <- !sm_opp, <- !sm_scl, <- sm_add. apply sm_ext; intros j _. unfold od. destruct (i =? j)%nat; [ring|].
unfold Blocks.bxx, Blocks.bxy, Blocks.byy. rewrite turn_w, turn_r2 by exact H. set (w := Plane.w x y i j). set (q := /Plane.r2 x y i j).
assert (E : (c*x j - s*y j - (c*x i - s*y i))*(c*P j - s*Q j - (c*P i - s*Q i)) + (s*x j + c*y j - (s*x i + c*y i))*(s*P j + c*Q j - (s*P i + c*Q i)) = (x j - x i)*(P j - P i) + (y j - y i)*(Q j - Q i)).
{ transitivity ((c*c + s*s)*((x j - x i)*(P j - P i) + (y j - y i)*(Q j - Q i))); [ring|rewrite H; ring]. }
transitivity (- (m j*w*(3*q*(s*x j + c*y j - (s*x i + c*y i))*((c*x j - s*y j - (c*x i - s*y i))*(c*P j - s*Q j - (c*P i - s*Q i)) + (s*x j + c*y j - (s*x i + c*y i))*(s*P j + c*Q j - (s*P i + c*Q i))) - (s*P j + c*Q j - (s*P i + c*Q i))))); [ring|]. rewrite E. ring.
Qed.
Lemma lin_Dx m n x y (a b a' b' : nat -> R) E c s i : Dx m n x y (fun j => E*(c*a j - s*b j)) (fun j => E*(c*a' j - s*b' j)) i = E*(c*Dx m n x y a a' i - s*Dx m n x y b b' i).
Proof. unfold Dx. rewrite <- !sm_opp, <- !sm_scl, <- sm_sub, <- sm_scl. apply sm_ext; intros j _. unfold od. destruct (i =? j)%nat; ring. Qed.
Lemma lin_Dy m n x y (a b a' b' : nat -> R) E c s i : Dy m n x y (fun j => E*(c*a j - s*b j)) (fun j => E*(c*a' j - s*b' j)) i = E*(c*Dy m n x y a a' i - s*Dy m n x y b b' i).
Proof. unfold Dy. rewrite <- !sm_opp, <- !sm_scl, <- sm_sub, <- sm_scl. apply sm_ext; intros j _. unfold od. destruct (i =? j)%nat; ring. Qed.

(* ---------- 4. the functions exp(s t) times a turn ---------- *)

Definition fx (s o w a1 b1 a2 b2 t : R) : R := exp (s*t)*(cos (w*t)*(cos (o*t)*a1 - sin (o*t)*b1) - sin (w*t)*(cos (o*t)*a2 - sin (o*t)*b2)).
Definition fy (s o w a1 b1 a2 b2 t : R) : R := exp (s*t)*(sin (w*t)*(cos (o*t)*a1 - sin (o*t)*b1) + cos (w*t)*(cos (o*t)*a2 - sin (o*t)*b2)).
Lemma d_fx s o w a1 b1 a2 b2 t : is_derive (fx s o w a1 b1 a2 b2) t (fx s o w (s*a1 - o*b1 - w*a2) (s*b1 + o*a1 - w*b2) (s*a2 - o*b2 + w*a1) (s*b2 + o*a2 + w*b1) t).
Proof. unfold fx. auto_derive; [exact I|ring]. Qed.
Lemma d_fy s o w a1 b1 a2 b2 t : is_derive (fy s o w a1 b1 a2 b2) t (fy s o w (s*a1 - o*b1 - w*a2) (s*b1 + o*a1 - w*b2) (s*a2 - o*b2 + w*a1) (s*b2 + o*a2 + w*b1) t).
Proof. unfold fy. auto_derive; [exact I|ring]. Qed.
Lemma block_2x X Y w i t : is_derive_n (block_x X Y w i) 2 t (- (w*w)*block_x X Y w i t).
Proof. apply (second _ (fun t => - w*(sin (w*t)*X i + cos (w*t)*Y i))); unfold block_x; intros; auto_derive; try exact I; ring. Qed.
Lemma block_2y X Y w i t : is_derive_n (block_y X Y w i) 2 t (- (w*w)*block_y X Y w i t).
Proof. apply (second _ (fun t => w*(cos (w*t)*X i - sin (w*t)*Y i))); unfold block_y; intros; auto_derive; try exact I; ring. Qed.

(* ---------- 5. the unit of length ---------- *)

Lemma cube_root a : 0 < a -> exists c, 0 < c /\ c*c*c = a.
Proof. intros H. exists (Rpower a (/3)). split; [apply exp_pos|]. rewrite <- !Rpower_plus. replace (/3 + /3 + /3) with 1 by field. now apply Rpower_1. Qed.

Section Scale.
Variables (x y : nat -> R) (c g : R).
Hypothesis c0 : 0 < c.
Hypothesis g1 : g*g = 1.
Definition x' (j : nat) := c*x j. Definition y' (j : nat) := g*c*y j.
Lemma sc_r2 i j : Plane.r2 x' y' i j = c*c*Plane.r2 x y i j.
Proof. unfold Plane.r2, x', y'. transitivity (c*c*((x j - x i)*(x j - x i)) + (g*g)*(c*c*((y j - y i)*(y j - y i)))); [ring|rewrite g1; ring]. Qed.
Lemma sc_r i j : Plane.r x' y' i j = c*Plane.r x y i j.
Proof. unfold Plane.r. rewrite sc_r2, sqrt_mult_alt by (apply Rmult_le_pos; lra). now rewrite sqrt_square by lra. Qed.
Lemma sc_w i j : 0 < Plane.r2 x y i j -> Plane.w x' y' i j = /(c*c*c)*Plane.w x y i j.
Proof. intros H. unfold Plane.w. rewrite sc_r. assert (0 < Plane.r x y i j) by (apply sqrt_lt_R0, H). field. split; lra. Qed.
Lemma sc_bxx i j : 0 < Plane.r2 x y i j -> Blocks.bxx x' y' i j = /(c*c*c)*Blocks.bxx x y i j.
Proof. intros H. unfold Blocks.bxx. rewrite sc_w, sc_r2 by exact H. unfold x'. field. lra. Qed.
Lemma sc_bxy i j : 0 < Plane.r2 x y i j -> Blocks.bxy x' y' i j = g*/(c*c*c)*Blocks.bxy x y i j.
Proof. intros H. unfold Blocks.bxy. rewrite sc_w, sc_r2 by exact H. unfold x', y'. field. lra. Qed.
Lemma sc_byy i j : 0 < Plane.r2 x y i j -> Blocks.byy x' y' i j = /(c*c*c)*Blocks.byy x y i j.
Proof.
intros H. unfold Blocks.byy. rewrite sc_w, sc_r2 by exact H. unfold y'.
transitivity (/(c*c*c)*Plane.w x y i j*(3*((g*g)*(c*c)*((y j - y i)*(y j - y i)))*/(c*c*Plane.r2 x y i j) - 1)); [ring|]. rewrite g1. field. lra.
Qed.
End Scale.

(* ---------- 6. from the two traces to a growing deviation, for any masses ---------- *)

Lemma dist_r x y i j : dist x y i j = Plane.r x y i j. Proof. unfold dist, Plane.r, Plane.r2. f_equal. ring. Qed.
Lemma pull_w k m n x y i : (i < n)%nat -> (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 x y i j) ->
  pull_x k m n x y i = k*sm n (fun j => od i j (m j*((x j - x i)*Plane.w x y i j))).
Proof.
intros Hi D. unfold pull_x. f_equal. rewrite sum_but_sm. apply sm_ext; intros j Hj. apply od_ext; intros N. rewrite dist_r. unfold Plane.w.
assert (0 < Plane.r x y i j) by (apply sqrt_lt_R0, (D i j Hi Hj N)). field. lra.
Qed.

Section Block.
Variables (k : R) (m : nat -> R) (n : nat) (X Y : nat -> R) (w : R).
Hypothesis k0 : 0 < k.
Hypothesis m0 : forall i, (i < n)%nat -> 0 < m i.
Hypothesis w0 : w <> 0.
Hypothesis apart : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> X i <> X j \/ Y i <> Y j.
Hypothesis newton : obeys_newton k m n (block_x X Y w) (block_y X Y w).

Lemma D i j : (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 X Y i j.
Proof.
intros Hi Hj N. unfold Plane.r2. assert (A := Rle_0_sqr (X j - X i)). assert (B := Rle_0_sqr (Y j - Y i)). unfold Rsqr in *.
destruct (apart i j Hi Hj N) as [E|E]; [assert (C : 0 < Rsqr (X j - X i)) by (apply Rlt_0_sqr; intros Z; apply E; lra)|assert (C : 0 < Rsqr (Y j - Y i)) by (apply Rlt_0_sqr; intros Z; apply E; lra)]; unfold Rsqr in C; lra.
Qed.

(* the equation of the figure *)
Lemma at0 i : block_x X Y w i 0 = X i /\ block_y X Y w i 0 = Y i.
Proof. unfold block_x, block_y. rewrite Rmult_0_r, cos_0, sin_0. split; ring. Qed.
Lemma figure i : (i < n)%nat -> pull_x k m n X Y i = - (w*w)*X i /\ pull_y k m n X Y i = - (w*w)*Y i.
Proof.
intros Hi. destruct (newton i 0 Hi) as [N1 N2]. destruct (at0 i) as [Ex Ey].
assert (F : pull_x k m n (fun j => block_x X Y w j 0) (fun j => block_y X Y w j 0) i = pull_x k m n X Y i /\ pull_y k m n (fun j => block_x X Y w j 0) (fun j => block_y X Y w j 0) i = pull_y k m n X Y i).
{ unfold pull_x, pull_y. rewrite !sum_but_sm. split; f_equal; apply sm_ext; intros j Hj; apply od_ext; intros _; unfold dist; destruct (at0 j) as [-> ->]; rewrite Ex, Ey; reflexivity. }
destruct F as [F1 F2]. rewrite F1 in N1. rewrite F2 in N2.
split.
- rewrite <- (is_derive_n_unique _ _ _ _ N1). rewrite (is_derive_n_unique _ _ _ _ (block_2x X Y w i 0)). now rewrite Ex.
- rewrite <- (is_derive_n_unique _ _ _ _ N2). rewrite (is_derive_n_unique _ _ _ _ (block_2y X Y w i 0)). now rewrite Ey.
Qed.

(* the same figure, drawn in the unit of length for which k = 1 and the angular velocity is 1 (seen in a mirror if it was -1) *)
Lemma unit_figure : exists x y : nat -> R,
  (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 x y i j) /\
  (forall i, (i < n)%nat -> sm n (fun j => od i j (m j*((x j - x i)*Plane.w x y i j))) = - x i) /\
  (forall i, (i < n)%nat -> sm n (fun j => od i j (m j*((y j - y i)*Plane.w x y i j))) = - y i) /\
  ((2 <= n)%nat -> Blocks.P1 m n x y < 0 \/ Blocks.P2 m n x y < 0 -> exists (s o : R) (a1 b1 a2 b2 : nat -> R), 0 < s /\
    (exists j, (j < n)%nat /\ (a1 j <> 0 \/ b1 j <> 0 \/ a2 j <> 0 \/ b2 j <> 0)) /\
    forall j, (j < n)%nat ->
    (s*s - o*o)*a1 j - 2*s*o*b1 j - 2*w*(s*a2 j - o*b2 j) - w*w*a1 j = k*Dx m n X Y a1 a2 j /\
    (s*s - o*o)*b1 j + 2*s*o*a1 j - 2*w*(s*b2 j + o*a2 j) - w*w*b1 j = k*Dx m n X Y b1 b2 j /\
    (s*s - o*o)*a2 j - 2*s*o*b2 j + 2*w*(s*a1 j - o*b1 j) - w*w*a2 j = k*Dy m n X Y a1 a2 j /\
    (s*s - o*o)*b2 j + 2*s*o*a2 j + 2*w*(s*b1 j + o*a1 j) - w*w*b2 j = k*Dy m n X Y b1 b2 j).
Proof.
set (v := Rabs w). assert (v0 : 0 < v) by (apply Rabs_pos_lt, w0). set (g := w*/v).
assert (vv : v*v = w*w) by (unfold v; rewrite <- Rabs_mult, Rabs_right; [reflexivity|assert (Q := Rle_0_sqr w); unfold Rsqr in Q; lra]).
assert (g1 : g*g = 1) by (unfold g; transitivity (w*w*/(v*v)); [field; lra|rewrite <- vv; field; lra]).
assert (gv : g*v = w) by (unfold g; field; lra).
destruct (cube_root (v*v*/k)) as (c & c0 & cc). { apply Rmult_lt_0_compat; [nra|now apply Rinv_0_lt_compat]. }
assert (ic : /(c*c*c) = k*/(v*v)) by (rewrite cc; field; lra).
set (x := x' X c). set (y := y' Y c g).
assert (D' : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 x y i j).
{ intros i j Hi Hj N. unfold x, y. rewrite sc_r2 by assumption. apply Rmult_lt_0_compat; [now apply Rmult_lt_0_compat|now apply D]. }
assert (CX : forall i, (i < n)%nat -> sm n (fun j => od i j (m j*((x j - x i)*Plane.w x y i j))) = - x i).
{ intros i Hi. destruct (figure i Hi) as [F _]. rewrite (pull_w k m n X Y i Hi D) in F.
  transitivity (c*/(c*c*c)*sm n (fun j => od i j (m j*((X j - X i)*Plane.w X Y i j)))).
  - rewrite <- sm_scl. apply sm_ext; intros j Hj. rewrite <- od_scl. apply od_ext; intros N. unfold x, y. rewrite sc_w by (auto using D). unfold x'. ring.
  - rewrite ic. transitivity (c*/(v*v)*(k*sm n (fun j => od i j (m j*((X j - X i)*Plane.w X Y i j))))); [ring|]. rewrite F, <- vv. unfold x, x'. field. lra. }
assert (CY : forall i, (i < n)%nat -> sm n (fun j => od i j (m j*((y j - y i)*Plane.w x y i j))) = - y i).
{ intros i Hi. destruct (figure i Hi) as [_ F]. rewrite pull_swap, (pull_w k m n Y X i Hi) in F by (intros a b Ha Hb N; rewrite <- r2_swap; now apply D).
  transitivity (g*c*/(c*c*c)*sm n (fun j => od i j (m j*((Y j - Y i)*Plane.w Y X i j)))).
  - rewrite <- sm_scl. apply sm_ext; intros j Hj. rewrite <- od_scl. apply od_ext; intros N. unfold x, y. rewrite sc_w by (auto using D). rewrite (w_swap Y X). unfold y'. ring.
  - rewrite ic. transitivity (g*c*/(v*v)*(k*sm n (fun j => od i j (m j*((Y j - Y i)*Plane.w Y X i j))))); [ring|]. rewrite F, <- vv. unfold y, y'. field. lra. }
exists x, y. split; [exact D'|]. split; [exact CX|]. split; [exact CY|]. intros n2 P12.
set (h := fun i => sqrt (m i)).
assert (hm : forall i, (i < n)%nat -> h i*h i = m i) by (intros i Hi; apply sqrt_sqrt; assert (Q := m0 i Hi); lra).
assert (h0 : forall i, (i < n)%nat -> 0 < h i) by (intros i Hi; now apply sqrt_lt_R0, m0).
destruct (Reel.real_mode n x y h m hm h0 D' CX CY n2 P12) as (s & o & a1 & b1 & a2 & b2 & s0 & (j0 & Hj0 & nz) & E).
exists (v*s), (v*o), (fun j => /h j*a1 j), (fun j => /h j*b1 j), (fun j => g*(/h j*a2 j)), (fun j => g*(/h j*b2 j)). split; [now apply Rmult_lt_0_compat|]. split.
{ exists j0. split; [exact Hj0|]. assert (gz : g <> 0) by (intros Z; rewrite Z in g1; lra). assert (hz : /h j0 <> 0) by (apply Rinv_neq_0_compat; assert (Q := h0 j0 Hj0); lra).
  destruct nz as [N|[N|[N|N]]]; [left|right; left|right; right; left|right; right; right]; repeat (apply Rmult_integral_contrapositive_currified; [assumption|]); assumption. }
assert (BK : forall (b : nat -> nat -> R) (p : nat -> R) j, (forall i j, b i j = b j i) -> (j < n)%nat -> sm n (fun i => p i*Blocks.bl n h m b i j) = - (h j*sm n (fun i => od j i (m i*(b j i*(/h i*p i - /h j*p j)))))).
{ intros b p j Hs Hj. rewrite <- (Blocks.col n h m hm b (fun i => /h i*p i) j Hs Hj). apply sm_ext; intros i Hi. rewrite <- Rmult_assoc, Rinv_r, Rmult_1_l by (assert (Q := h0 i Hi); lra). reflexivity. }
assert (KX : forall (p q : nat -> R) j, (j < n)%nat -> v*v*(sm n (fun i => p i*Blocks.bl n h m (Blocks.bxx x y) i j) + sm n (fun i => q i*Blocks.bl n h m (Blocks.bxy x y) i j)) = h j*(k*Dx m n X Y (fun i => /h i*p i) (fun i => g*(/h i*q i)) j)).
{ intros p q j Hj. rewrite (BK _ p j (Blocks.bxx_sym x y) Hj), (BK _ q j (Blocks.bxy_sym x y) Hj). unfold Dx. rewrite <- Ropp_plus_distr, <- Rmult_plus_distr_l, <- sm_add.
  transitivity (h j*- (v*v*sm n (fun i => od j i (m i*(Blocks.bxx x y j i*(/h i*p i - /h j*p j))) + od j i (m i*(Blocks.bxy x y j i*(/h i*q i - /h j*q j)))))); [ring|]. f_equal. rewrite Ropp_mult_distr_r_reverse. f_equal. rewrite <- !sm_scl.
  apply sm_ext; intros i Hi. rewrite <- od_add, <- !od_scl. apply od_ext; intros N. unfold x, y. rewrite sc_bxx, sc_bxy, ic by (auto using D).
  transitivity (k*(m i*((v*v*/(v*v))*(Blocks.bxx X Y j i*(/h i*p i - /h j*p j)) + (v*v*/(v*v))*(g*(Blocks.bxy X Y j i*(/h i*q i - /h j*q j)))))); [ring|]. rewrite Rinv_r by nra. ring. }
assert (KY : forall (p q : nat -> R) j, (j < n)%nat -> g*(v*v)*(sm n (fun i => p i*Blocks.bl n h m (Blocks.bxy x y) i j) + sm n (fun i => q i*Blocks.bl n h m (Blocks.byy x y) i j)) = h j*(k*Dy m n X Y (fun i => /h i*p i) (fun i => g*(/h i*q i)) j)).
{ intros p q j Hj. rewrite (BK _ p j (Blocks.bxy_sym x y) Hj), (BK _ q j (Blocks.byy_sym x y) Hj). unfold Dy. rewrite <- Ropp_plus_distr, <- Rmult_plus_distr_l, <- sm_add.
  transitivity (h j*- (g*(v*v)*sm n (fun i => od j i (m i*(Blocks.bxy x y j i*(/h i*p i - /h j*p j))) + od j i (m i*(Blocks.byy x y j i*(/h i*q i - /h j*q j)))))); [ring|]. f_equal. rewrite Ropp_mult_distr_r_reverse. f_equal. rewrite <- !sm_scl.
  apply sm_ext; intros i Hi. rewrite <- od_add, <- !od_scl. apply od_ext; intros N. unfold x, y. rewrite sc_byy, sc_bxy, ic by (auto using D).
  transitivity (k*(m i*((g*g)*(v*v*/(v*v))*(Blocks.bxy X Y j i*(/h i*p i - /h j*p j)) + g*(v*v*/(v*v))*(Blocks.byy X Y j i*(/h i*q i - /h j*q j))))); [ring|]. rewrite g1, Rinv_r by nra. ring. }
intros j Hj. destruct (E j Hj) as (E1 & E2 & E3 & E4). assert (hj := h0 j Hj).
assert (Q1 := KX a1 a2 j Hj). assert (Q2 := KX b1 b2 j Hj). assert (Q3 := KY a1 a2 j Hj). assert (Q4 := KY b1 b2 j Hj).
set (U1 := sm n (fun i => a1 i*Blocks.bl n h m (Blocks.bxx x y) i j) + sm n (fun i => a2 i*Blocks.bl n h m (Blocks.bxy x y) i j)) in *.
set (U2 := sm n (fun i => b1 i*Blocks.bl n h m (Blocks.bxx x y) i j) + sm n (fun i => b2 i*Blocks.bl n h m (Blocks.bxy x y) i j)) in *.
set (U3 := sm n (fun i => a1 i*Blocks.bl n h m (Blocks.bxy x y) i j) + sm n (fun i => a2 i*Blocks.bl n h m (Blocks.byy x y) i j)) in *.
set (U4 := sm n (fun i => b1 i*Blocks.bl n h m (Blocks.bxy x y) i j) + sm n (fun i => b2 i*Blocks.bl n h m (Blocks.byy x y) i j)) in *.
assert (V : forall a b, h j*a = h j*b -> a = b) by (intros a b H; apply (Rmult_eq_reg_l (h j)); [exact H|lra]).
assert (I : forall a, h j*(/h j*a) = a) by (intros a; rewrite <- Rmult_assoc, Rinv_r, Rmult_1_l by lra; reflexivity).
replace U1 with ((s*s - o*o)*a1 j - (s*o + o*s)*b1 j - a1 j - (2*s*a2 j - 2*o*b2 j)) in Q1 by lra.
replace U2 with ((s*s - o*o)*b1 j + (s*o + o*s)*a1 j - b1 j - (2*s*b2 j + 2*o*a2 j)) in Q2 by lra.
replace U3 with ((s*s - o*o)*a2 j - (s*o + o*s)*b2 j - a2 j + (2*s*a1 j - 2*o*b1 j)) in Q3 by lra.
replace U4 with ((s*s - o*o)*b2 j + (s*o + o*s)*a2 j - b2 j + (2*s*b1 j + 2*o*a1 j)) in Q4 by lra.
split; [|split; [|split]]; apply V.
- rewrite <- Q1, <- vv, <- gv. transitivity (v*v*((s*s - o*o)*(h j*(/h j*a1 j)) - (s*o + o*s)*(h j*(/h j*b1 j)) - h j*(/h j*a1 j)) - (g*g)*(v*v)*(2*s*(h j*(/h j*a2 j)) - 2*o*(h j*(/h j*b2 j)))); [ring|rewrite g1, !I; ring].
- rewrite <- Q2, <- vv, <- gv. transitivity (v*v*((s*s - o*o)*(h j*(/h j*b1 j)) + (s*o + o*s)*(h j*(/h j*a1 j)) - h j*(/h j*b1 j)) - (g*g)*(v*v)*(2*s*(h j*(/h j*b2 j)) + 2*o*(h j*(/h j*a2 j)))); [ring|rewrite g1, !I; ring].
- rewrite <- Q3, <- vv, <- gv. transitivity (g*(v*v)*((s*s - o*o)*(h j*(/h j*a2 j)) - (s*o + o*s)*(h j*(/h j*b2 j)) - h j*(/h j*a2 j) + (2*s*(h j*(/h j*a1 j)) - 2*o*(h j*(/h j*b1 j))))); [ring|rewrite !I; ring].
- rewrite <- Q4, <- vv, <- gv. transitivity (g*(v*v)*((s*s - o*o)*(h j*(/h j*b2 j)) + (s*o + o*s)*(h j*(/h j*a2 j)) - h j*(/h j*b2 j) + (2*s*(h j*(/h j*b1 j)) + 2*o*(h j*(/h j*a1 j))))); [ring|rewrite !I; ring].
Qed.
End Block.

(* ---------- 7. the theorems ---------- *)

Lemma pull_ext_x k m n x y x' y' i : (forall j, x j = x' j) -> (forall j, y j = y' j) -> pull_x k m n x y i = pull_x k m n x' y' i.
Proof. intros H1 H2. unfold pull_x. f_equal. rewrite !sum_but_sm. apply sm_ext; intros j _. unfold dist. now rewrite !H1, !H2. Qed.
Lemma pull_ext_y k m n x y x' y' i : (forall j, x j = x' j) -> (forall j, y j = y' j) -> pull_y k m n x y i = pull_y k m n x' y' i.
Proof. intros H1 H2. unfold pull_y. f_equal. rewrite !sum_but_sm. apply sm_ext; intros j _. unfold dist. now rewrite !H1, !H2. Qed.
Lemma is_derive_n_eq2 f t l l' : l' = l -> is_derive_n f 2 t l' -> is_derive_n f 2 t l. Proof. now intros ->. Qed.

(* the figure (X, Y), which turns as one block, does not hold : one of its small deviations is not zero, and is an exponential exp(s t), with s > 0,
   times a function which only turns. In the axes which turn with the figure, the star i has moved by exp(s t) (cos(o t) a_i - sin(o t) b_i), where a_i and b_i are two vectors. *)
Definition breaks (k : R) (m : nat -> R) (n : nat) (X Y : nat -> R) (w : R) : Prop :=
  exists (s o : R) (a1 b1 a2 b2 : nat -> R), 0 < s /\
  (exists j, (j < n)%nat /\ (a1 j <> 0 \/ b1 j <> 0 \/ a2 j <> 0 \/ b2 j <> 0)) /\
  small_deviation k m n (block_x X Y w) (block_y X Y w)
    (fun i t => exp (s*t)*(cos (w*t)*(cos (o*t)*a1 i - sin (o*t)*b1 i) - sin (w*t)*(cos (o*t)*a2 i - sin (o*t)*b2 i)))
    (fun i t => exp (s*t)*(sin (w*t)*(cos (o*t)*a1 i - sin (o*t)*b1 i) + cos (w*t)*(cos (o*t)*a2 i - sin (o*t)*b2 i))).

Lemma deviation (k : R) (m : nat -> R) (n : nat) (X Y : nat -> R) (w s o : R) (a1 b1 a2 b2 : nat -> R) :
  (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 X Y i j) ->
  (forall j, (j < n)%nat ->
    (s*s - o*o)*a1 j - 2*s*o*b1 j - 2*w*(s*a2 j - o*b2 j) - w*w*a1 j = k*Dx m n X Y a1 a2 j /\
    (s*s - o*o)*b1 j + 2*s*o*a1 j - 2*w*(s*b2 j + o*a2 j) - w*w*b1 j = k*Dx m n X Y b1 b2 j /\
    (s*s - o*o)*a2 j - 2*s*o*b2 j + 2*w*(s*a1 j - o*b1 j) - w*w*a2 j = k*Dy m n X Y a1 a2 j /\
    (s*s - o*o)*b2 j + 2*s*o*a2 j + 2*w*(s*b1 j + o*a1 j) - w*w*b2 j = k*Dy m n X Y b1 b2 j) ->
  small_deviation k m n (block_x X Y w) (block_y X Y w)
    (fun i t => exp (s*t)*(cos (w*t)*(cos (o*t)*a1 i - sin (o*t)*b1 i) - sin (w*t)*(cos (o*t)*a2 i - sin (o*t)*b2 i)))
    (fun i t => exp (s*t)*(sin (w*t)*(cos (o*t)*a1 i - sin (o*t)*b1 i) + cos (w*t)*(cos (o*t)*a2 i - sin (o*t)*b2 i))).
Proof.
intros Dd E i t Hi. destruct (E i Hi) as (E1 & E2 & E3 & E4).
assert (CS : cos (w*t)*cos (w*t) + sin (w*t)*sin (w*t) = 1) by (assert (Q := sin2_cos2 (w*t)); unfold Rsqr in Q; lra).
set (c := cos (w*t)) in *. set (z := sin (w*t)) in *.
set (P := fun j => exp (s*t)*(cos (o*t)*a1 j - sin (o*t)*b1 j)). set (Q := fun j => exp (s*t)*(cos (o*t)*a2 j - sin (o*t)*b2 j)).
assert (Dt : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 (fun j => block_x X Y w j t) (fun j => block_y X Y w j t) i j).
{ intros a b Ha Hb Nab. unfold block_x, block_y. fold c z. rewrite turn_r2 by exact CS. now apply Dd. }
exists (k*(c*Dx m n X Y P Q i - z*Dy m n X Y P Q i)), (k*(z*Dx m n X Y P Q i + c*Dy m n X Y P Q i)).
assert (Lx := lin_Dx m n X Y a1 b1 a2 b2 (exp (s*t)) (cos (o*t)) (sin (o*t)) i). assert (Ly := lin_Dy m n X Y a1 b1 a2 b2 (exp (s*t)) (cos (o*t)) (sin (o*t)) i).
fold P Q in Lx, Ly. split; [|split; [|split]].
- apply (is_derive_n_eq2 _ _ _ (fx s o w (s*(s*a1 i - o*b1 i - w*a2 i) - o*(s*b1 i + o*a1 i - w*b2 i) - w*(s*a2 i - o*b2 i + w*a1 i)) (s*(s*b1 i + o*a1 i - w*b2 i) + o*(s*a1 i - o*b1 i - w*a2 i) - w*(s*b2 i + o*a2 i + w*b1 i))
      (s*(s*a2 i - o*b2 i + w*a1 i) - o*(s*b2 i + o*a2 i + w*b1 i) + w*(s*a1 i - o*b1 i - w*a2 i)) (s*(s*b2 i + o*a2 i + w*b1 i) + o*(s*a2 i - o*b2 i + w*a1 i) + w*(s*b1 i + o*a1 i - w*b2 i)) t)).
  + rewrite Lx, Ly. transitivity (exp (s*t)*(c*(cos (o*t)*(k*Dx m n X Y a1 a2 i) - sin (o*t)*(k*Dx m n X Y b1 b2 i)) - z*(cos (o*t)*(k*Dy m n X Y a1 a2 i) - sin (o*t)*(k*Dy m n X Y b1 b2 i)))); [|ring].
    rewrite <- E1, <- E2, <- E3, <- E4. unfold fx. fold c z. ring.
  + apply (second _ (fx s o w (s*a1 i - o*b1 i - w*a2 i) (s*b1 i + o*a1 i - w*b2 i) (s*a2 i - o*b2 i + w*a1 i) (s*b2 i + o*a2 i + w*b1 i))); [intros u; apply (d_fx s o w (a1 i) (b1 i) (a2 i) (b2 i) u)|apply d_fx].
- apply (is_derive_n_eq2 _ _ _ (fy s o w (s*(s*a1 i - o*b1 i - w*a2 i) - o*(s*b1 i + o*a1 i - w*b2 i) - w*(s*a2 i - o*b2 i + w*a1 i)) (s*(s*b1 i + o*a1 i - w*b2 i) + o*(s*a1 i - o*b1 i - w*a2 i) - w*(s*b2 i + o*a2 i + w*b1 i))
      (s*(s*a2 i - o*b2 i + w*a1 i) - o*(s*b2 i + o*a2 i + w*b1 i) + w*(s*a1 i - o*b1 i - w*a2 i)) (s*(s*b2 i + o*a2 i + w*b1 i) + o*(s*a2 i - o*b2 i + w*a1 i) + w*(s*b1 i + o*a1 i - w*b2 i)) t)).
  + rewrite Lx, Ly. transitivity (exp (s*t)*(z*(cos (o*t)*(k*Dx m n X Y a1 a2 i) - sin (o*t)*(k*Dx m n X Y b1 b2 i)) + c*(cos (o*t)*(k*Dy m n X Y a1 a2 i) - sin (o*t)*(k*Dy m n X Y b1 b2 i)))); [|ring].
    rewrite <- E1, <- E2, <- E3, <- E4. unfold fy. fold c z. ring.
  + apply (second _ (fy s o w (s*a1 i - o*b1 i - w*a2 i) (s*b1 i + o*a1 i - w*b2 i) (s*a2 i - o*b2 i + w*a1 i) (s*b2 i + o*a2 i + w*b1 i))); [intros u; apply (d_fy s o w (a1 i) (b1 i) (a2 i) (b2 i) u)|apply d_fy].
- assert (H := d_pull_x k m n _ _ (fun j => c*P j - z*Q j) (fun j => z*P j + c*Q j) i Hi Dt). unfold block_x at 2, block_y at 2 in H. fold c z in H. rewrite (turn_Dx m n X Y P Q c z i CS) in H.
  refine (is_derive_ext _ _ _ _ _ H). intros e. apply pull_ext_x; intros j; unfold P, Q; fold c z; ring.
- assert (H := d_pull_y k m n _ _ (fun j => c*P j - z*Q j) (fun j => z*P j + c*Q j) i Hi Dt). unfold block_x at 2, block_y at 2 in H. fold c z in H. rewrite (turn_Dy m n X Y P Q c z i CS) in H.
  refine (is_derive_ext _ _ _ _ _ H). intros e. apply pull_ext_y; intros j; unfold P, Q; fold c z; ring.
Qed.

(* the same law, when the masses are counted with another unit u *)
Lemma unit_mass k m n u x y i : u <> 0 -> pull_x (k*u) (fun j => m j/u) n x y i = pull_x k m n x y i /\ pull_y (k*u) (fun j => m j/u) n x y i = pull_y k m n x y i.
Proof.
intros H. assert (E : forall z : nat -> R, u*sm n (fun j => od i j (m j/u*z j)) = sm n (fun j => od i j (m j*z j))).
{ intros z. rewrite <- sm_scl. apply sm_ext; intros j _. rewrite <- od_scl. apply od_ext; intros _. field. exact H. }
unfold pull_x, pull_y. rewrite !sum_but_sm, !Rmult_assoc, !E. split; reflexivity.
Qed.
Lemma unit_mass_D k m n u x y P Q i : u <> 0 -> k*u*Dx (fun j => m j/u) n x y P Q i = k*Dx m n x y P Q i /\ k*u*Dy (fun j => m j/u) n x y P Q i = k*Dy m n x y P Q i.
Proof.
intros H. assert (E : forall z : nat -> R, u*sm n (fun j => od i j (m j/u*z j)) = sm n (fun j => od i j (m j*z j))).
{ intros z. rewrite <- sm_scl. apply sm_ext; intros j _. rewrite <- od_scl. apply od_ext; intros _. field. exact H. }
unfold Dx, Dy. rewrite !Rmult_assoc, !Ropp_mult_distr_r_reverse, !E. split; reflexivity.
Qed.

Lemma good_n n : (n = 3 \/ 8 <= n)%nat -> Near.good n.
Proof.
intros [->|H]; split; try lia; intros X Y D CX CY; [now apply Three.three|]. now apply Main.carousel.
Qed.

(* THEOREM 1, for n = 3 and for all n >= 8. Masses which are almost equal : a figure of n stars which turns as one block never holds. *)
Theorem almost_equal_carousel (n : nat) : (n = 3 \/ 8 <= n)%nat -> exists d : R, 0 < d /\
  forall (k u w : R) (m X Y : nat -> R), 0 < k -> 0 < u -> (forall i, (i < n)%nat -> Rabs (m i - u) <= d*u) -> w <> 0 ->
  (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> X i <> X j \/ Y i <> Y j) ->
  obeys_newton k m n (block_x X Y w) (block_y X Y w) ->
  breaks k m n X Y w.
Proof.
intros Hn. destruct (Near.almost_equal n (good_n n Hn)) as (d & [d0 d1] & Hd). exists d. split; [exact d0|].
intros k u w m X Y k0 u0 Hm w0 A N. assert (ku : 0 < k*u) by now apply Rmult_lt_0_compat.
assert (Hm' : forall i, (i < n)%nat -> Rabs (m i/u - 1) <= d).
{ intros i Hi. replace (m i/u - 1) with ((m i - u)*/u) by (field; lra). rewrite Rabs_mult, (Rabs_right (/u)) by (apply Rle_ge, Rlt_le, Rinv_0_lt_compat, u0).
  apply (Rmult_le_reg_r u); [exact u0|]. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. now apply Hm. }
assert (Hp : forall i, (i < n)%nat -> 0 < m i/u) by (intros i Hi; assert (Q := Hm' i Hi); apply Rabs_le_between in Q; lra).
assert (N' : obeys_newton (k*u) (fun j => m j/u) n (block_x X Y w) (block_y X Y w)).
{ intros i t Hi. destruct (N i t Hi) as [N1 N2]. destruct (unit_mass k m n u (fun j => block_x X Y w j t) (fun j => block_y X Y w j t) i ltac:(lra)) as [-> ->]. now split. }
destruct (unit_figure (k*u) (fun j => m j/u) n X Y w ku Hp w0 A N') as (x & y & D1 & CX & CY & K).
destruct (K ltac:(lia) (Hd _ x y Hm' D1 CX CY)) as (s & o & a1 & b1 & a2 & b2 & s0 & nz & E).
exists s, o, a1, b1, a2, b2. split; [exact s0|]. split; [exact nz|]. apply deviation; [exact (D n X Y A)|].
intros j Hj. destruct (E j Hj) as (E1 & E2 & E3 & E4).
destruct (unit_mass_D k m n u X Y a1 a2 j ltac:(lra)) as [U1 U2]. destruct (unit_mass_D k m n u X Y b1 b2 j ltac:(lra)) as [U3 U4].
rewrite <- U1, <- U2, <- U3, <- U4. repeat split; assumption.
Qed.

(* in particular, for equal masses *)
Theorem equal_carousel (n : nat) (k u w : R) (X Y : nat -> R) : (n = 3 \/ 8 <= n)%nat -> 0 < k -> 0 < u -> w <> 0 ->
  (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> X i <> X j \/ Y i <> Y j) ->
  obeys_newton k (fun _ => u) n (block_x X Y w) (block_y X Y w) ->
  breaks k (fun _ => u) n X Y w.
Proof.
intros Hn k0 u0 w0 A N. destruct (almost_equal_carousel n Hn) as (d & d0 & H). apply (H k u w (fun _ => u) X Y); try assumption.
intros i _. replace (u - u) with 0 by ring. rewrite Rabs_R0. apply Rmult_le_pos; lra.
Qed.

(* THEOREM 2, for any masses : if no star is heavier than K times the average, with 6 K <= n^(1/3), the figure does not hold.
   In other words, if it holds, its heaviest star weighs more than n^(1/3)/6 times the average. *)
Theorem a_heavy_star_is_needed (n : nat) (k w K : R) (m X Y : nat -> R) : (2 <= n)%nat -> 0 < k -> (forall i, (i < n)%nat -> 0 < m i) -> w <> 0 ->
  (forall i, (i < n)%nat -> m i <= K*(sm n m/INR n)) -> (6*K)^3 <= INR n ->
  (forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> X i <> X j \/ Y i <> Y j) ->
  obeys_newton k m n (block_x X Y w) (block_y X Y w) ->
  breaks k m n X Y w.
Proof.
intros n2 k0 m0 w0 HK HN A N. assert (n0 : 0 < INR n) by (apply lt_0_INR; lia).
destruct (unit_figure k m n X Y w k0 m0 w0 A N) as (x & y & D1 & CX & CY & E).
assert (P : Blocks.P1 m n x y < 0).
{ apply (Heavy.heavy n m x y m0 n2 D1 CX CY K).
  - intros i Hi. assert (Q := HK i Hi). apply (Rmult_le_compat_r (INR n)) in Q; [|lra]. replace (K*(sm n m/INR n)*INR n) with (K*sm n m) in Q by (field; lra). exact Q.
  - replace (6*K*(6*K)*(6*K)) with ((6*K)^3) by ring. exact HN. }
destruct (E n2 (or_introl P)) as (s & o & a1 & b1 & a2 & b2 & s0 & nz & Eq).
exists s, o, a1, b1, a2, b2. split; [exact s0|]. split; [exact nz|]. apply deviation; [exact (D n X Y A)|exact Eq].
Qed.
Print Assumptions almost_equal_carousel.
Print Assumptions equal_carousel.
Print Assumptions a_heavy_star_is_needed.
