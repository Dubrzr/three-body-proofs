(* Increasing curves of states, and what the next hit does to them. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Bool. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Ineq2 Bar Bar2 Rev Open Alg Var Grow Deriv. Open Scope R_scope.

(* the real number with a given property *)
Definition EP (P : R -> Prop) (y : R) := (exists! r, P r) /\ P y \/ ~ (exists! r, P r) /\ y = 0.
Lemma EP_bd P : Raxioms.bound (EP P).
Proof. destruct (classic (exists! r, P r)) as [(r & Hr & Ur)|N]; [exists r|exists 0]; intros y [[H1 H2]|[H1 H2]]; [rewrite (Ur y H2); lra|exfalso; apply H1; exists r; split; auto|contradiction|lra]. Qed.
Lemma EP_ne P : exists y, EP P y.
Proof. destruct (classic (exists! r, P r)) as [(r & Hr & Ur)|N]; [exists r; left; split; [exists r; split; auto|exact Hr]|exists 0; right; auto]. Qed.
Definition the (P : R -> Prop) : R := proj1_sig (completeness (EP P) (EP_bd P) (EP_ne P)).
Lemma the_ok P : (exists! r, P r) -> P (the P).
Proof.
intros (r & Hr & Ur). unfold the. destruct (completeness _ _ _) as (m & Ub & Lb). cbn. replace m with r; [exact Hr|]. apply Rle_antisym.
- apply Ub. left. split; [exists r; split; auto|exact Hr]. - apply Lb. intros y [[H1 H2]|[H1 H2]]; [rewrite (Ur y H2); lra|exfalso; apply H1; exists r; split; auto].
Qed.

Section Curve.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation D := (D e). Notation arc := (arc e). Notation fS := (fS e). Notation fX := (fX e). Notation Oe := (Oe e). Notation Ie := (Ie e). Notation Tr := (Tr e). Notation e1 := (e1 e). Notation N0 := (N0 e). Notation M0 := (M0 e).
Notation dh := (dh e). Notation hh := (hh e). Notation LH := (LH e).

(* s = true : the same electron hits again ; s = false : the other one hits *)
Definition fl (s : bool) x x' := if s then fS x x' else fX x x'.
Definition lv (s : bool) x := if s then Oe x else Ie x.
Lemma fl_D s x x' : D x -> fl s x x' -> D x'. Proof. destruct s; [apply fS_D|apply fX_D]. Qed.
Lemma fl_fl s x a b : fl s x a -> fl s x b -> a = b. Proof. destruct s; [apply S_S|apply X_X]. Qed.
Lemma fl_neg s x a b : D x -> fl s x a -> fl (negb s) x b -> False. Proof. intros Dx. destruct s; cbn; intros A B; [exact (S_X e He x a b Dx A B)|exact (S_X e He x b a Dx B A)]. Qed.
Lemma fl_lv s s' x a : D x -> fl s x a -> lv s' x -> False. Proof. intros Dx. destruct s, s'; cbn; [apply S_Oe|apply S_Ie|apply X_Oe|apply X_Ie]. Qed.
Lemma fl_Tr s x a : D x -> fl s x a -> Tr x -> False. Proof. destruct s; cbn; [apply S_Tr|apply X_Tr]. Qed.
Lemma lv_Tr s x : D x -> lv s x -> Tr x -> False. Proof. destruct s; cbn; [apply Oe_Tr|apply Ie_Tr]. Qed.
Lemma lv_neg s x : D x -> lv s x -> lv (negb s) x -> False. Proof. intros Dx. destruct s; cbn; intros A B; [exact (Oe_Ie e He x Dx A B)|exact (Oe_Ie e He x Dx B A)]. Qed.
Lemma five' s x : D x -> (exists a, fl s x a) \/ lv s x \/ (exists a, fl (negb s) x a) \/ lv (negb s) x \/ Tr x.
Proof. intros Dx. destruct (five e He x Dx) as [H|[H|[H|[H|H]]]]; destruct s; cbn; tauto. Qed.
Lemma open_fl s y y' : D y -> fl s y y' -> forall eps, 0 < eps -> exists d, 0 < d /\ forall x, near x y d -> D x /\ exists x', fl s x x' /\ near x' y' eps.
Proof. destruct s; [apply open_S|apply open_X]; assumption. Qed.
Lemma open_lv s y : D y -> lv s y -> exists d, 0 < d /\ forall x, near x y d -> D x /\ (lv s x \/ exists x', fl s x x' /\ N0 x').
Proof. destruct s; [apply open_Oe|apply open_Ie]; assumption. Qed.
(* the next state, as a function *)
Definition nx (s : bool) (x : state) : state := (the (fun r => exists w, fl s x (r, w)), the (fun w => exists r, fl s x (r, w))).
Lemma nx_ok s x a : fl s x a -> fl s x (nx s x).
Proof.
intros H. destruct a as [r w]. assert (A : exists w', fl s x (the (fun r => exists w, fl s x (r, w)), w')).
{ apply (the_ok (fun r => exists w, fl s x (r, w))). exists r. split; [now exists w|]. intros r' (w' & H'). assert (E := fl_fl s x _ _ H H'). congruence. }
assert (B : exists r', fl s x (r', the (fun w => exists r, fl s x (r, w)))).
{ apply (the_ok (fun w => exists r, fl s x (r, w))). exists w. split; [now exists r|]. intros w' (r' & H'). assert (E := fl_fl s x _ _ H H'). congruence. }
destruct A as (w' & A). destruct B as (r' & B). assert (E1 := fl_fl s x _ _ H A). assert (E2 := fl_fl s x _ _ H B). unfold nx. injection E1 as E1 _. injection E2 as _ E2. rewrite <- E1, <- E2. exact H.
Qed.
Lemma nx_eq s x a : fl s x a -> nx s x = a. Proof. intros H. exact (fl_fl s x _ _ (nx_ok s x a H) H). Qed.

(* ---------- increasing curves ; o = true : in the direction of the parameter ---------- *)
Definition sg (o : bool) : R := if o then 1 else -1.
Definition incat (o : bool) (g : R -> state) t a b := is_derive (fun t => fst (g t)) t a /\ is_derive (fun t => snd (g t)) t b /\ 0 <= sg o*dh (g t) a b /\ 0 <= sg o*dv (g t) a b /\ (0 < sg o*dh (g t) a b \/ 0 < sg o*dv (g t) a b).
Definition inc (o : bool) (g : R -> state) a b := forall t, a <= t <= b -> D (g t) /\ exists da db, incat o g t da db.
Lemma inc_sub o g a b a' b' : a <= a' -> b' <= b -> inc o g a b -> inc o g a' b'. Proof. intros H1 H2 I t Ht. apply I. lra. Qed.
Lemma dh_opp x a b : dh x (-a) (-b) = - dh x a b. Proof. unfold Deriv.dh, Rdiv. ring. Qed.
Lemma dv_opp x a b : dv x (-a) (-b) = - dv x a b. Proof. unfold dv, Rdiv. ring. Qed.
Lemma LH_opp x a b : LH x (-a) (-b) = LH x a b. Proof. unfold Deriv.LH. rewrite dh_opp, dv_opp. ring. Qed.
Lemma der_rev (f : R -> R) t a : is_derive f t a -> is_derive (fun t => f (-t)) (-t) (-a).
Proof. intros H. evar_last; [apply (is_derive_comp f (fun t => -t)); [rewrite Ropp_involutive; exact H|auto_derive; [exact Logic.I|reflexivity]]|]. unfold scal; simpl; unfold mult; simpl. ring. Qed.
Definition rev (g : R -> state) t := g (-t).
Lemma incat_rev o g t a b : incat o g t a b -> incat (negb o) (rev g) (-t) (-a) (-b).
Proof.
intros (H1 & H2 & H3 & H4 & H5). unfold incat, rev. rewrite Ropp_involutive, dh_opp, dv_opp. split; [exact (der_rev _ _ _ H1)|]. split; [exact (der_rev _ _ _ H2)|]. destruct o; cbn [sg negb] in *; repeat split; lra.
Qed.
Lemma inc_rev o g a b : inc o g a b -> inc (negb o) (rev g) (-b) (-a).
Proof. intros I t Ht. destruct (I (-t) ltac:(lra)) as (D1 & da & db & H). split; [exact D1|]. exists (-da), (-db). replace t with (- - t) by ring. now apply incat_rev. Qed.
Lemma d_vv (g : R -> state) t a b : 0 < fst (g t) -> is_derive (fun t => fst (g t)) t a -> is_derive (fun t => snd (g t)) t b -> is_derive (fun t => vv (g t)) t (dv (g t) a b).
Proof. intros F Da Db. unfold vv. evar_last; [exact (is_derive_div _ _ t _ _ Db Da (Rgt_not_eq _ _ F))|]. unfold minus, plus, opp, mult, scal; simpl. unfold dv. field. lra. Qed.
Lemma d_hh (g : R -> state) t a b : 0 < fst (g t) -> is_derive (fun t => fst (g t)) t a -> is_derive (fun t => snd (g t)) t b -> is_derive (fun t => hh (g t)) t (dh (g t) a b).
Proof.
intros F Da Db. unfold Deriv.hh. assert (D1 : is_derive (fun t => snd (g t)^2/2 - (1-3/10*e)) t (snd (g t)*b)).
{ evar_last; [apply (is_derive_minus (fun t => snd (g t)^2/2) (fun _ => 1-3/10*e)); [apply (is_derive_ext (fun t => /2*snd (g t)^2)); [intros; unfold Rdiv; apply Rmult_comm|apply (is_derive_scal (fun t => snd (g t)^2)); exact (is_derive_pow (fun t => snd (g t)) 2 t b Db)]|apply @is_derive_const]|]. unfold minus, plus, opp, zero; simpl. field. }
evar_last; [exact (is_derive_div _ _ t _ _ D1 (is_derive_pow (fun t => fst (g t)) 2 t a Da) (Rgt_not_eq _ _ (pow_lt _ 2 F)))|]. unfold minus, plus, opp, mult, scal; simpl. unfold Deriv.dh. field. lra.
Qed.
Lemma inc_mono o g a b s t : inc o g a b -> a <= s -> s <= t -> t <= b -> 0 <= sg o*(hh (g t) - hh (g s)) /\ 0 <= sg o*(vv (g t) - vv (g s)).
Proof.
intros I Hs Hst Ht.
assert (K : forall u, s <= u <= t -> exists a b, is_derive (fun t => hh (g t)) u a /\ is_derive (fun t => vv (g t)) u b /\ 0 <= sg o*a /\ 0 <= sg o*b).
{ intros u Hu. destruct (I u ltac:(lra)) as (Du & da & db & H1 & H2 & H3 & H4 & _). exists (dh (g u) da db), (dv (g u) da db). split; [apply d_hh; [apply Du|assumption|assumption]|]. split; [apply d_vv; [apply Du|assumption|assumption]|auto]. }
split.
- assert (M : (fun u => sg o*hh (g u)) s <= (fun u => sg o*hh (g u)) t); [|cbv beta in M; lra].
  apply (incr (fun u => sg o*hh (g u)) (fun u => sg o*Derive (fun t => hh (g t)) u) s t Hst).
  + intros u Hu. destruct (K u ltac:(lra)) as (x & y & H1 & _). apply (is_derive_scal (fun t => hh (g t))). apply Derive_correct. now exists x.
  + intros u Hu. destruct (K u Hu) as (x & y & H1 & _). apply (continuous_scal_r (sg o) (fun t => hh (g t))). exact (der_cont _ _ _ H1).
  + intros u Hu. destruct (K u ltac:(lra)) as (x & y & H1 & _ & H3 & _). rewrite (is_derive_unique (fun t : R => hh (g t)) u x H1). exact H3.
- assert (M : (fun u => sg o*vv (g u)) s <= (fun u => sg o*vv (g u)) t); [|cbv beta in M; lra].
  apply (incr (fun u => sg o*vv (g u)) (fun u => sg o*Derive (fun t => vv (g t)) u) s t Hst).
  + intros u Hu. destruct (K u ltac:(lra)) as (x & y & _ & H1 & _). apply (is_derive_scal (fun t => vv (g t))). apply Derive_correct. now exists y.
  + intros u Hu. destruct (K u Hu) as (x & y & _ & H1 & _). apply (continuous_scal_r (sg o) (fun t => vv (g t))). exact (der_cont _ _ _ H1).
  + intros u Hu. destruct (K u ltac:(lra)) as (x & y & _ & H1 & _ & H3). rewrite (is_derive_unique (fun t : R => vv (g t)) u y H1). exact H3.
Qed.
Lemma inc_near o g a b t d : inc o g a b -> a <= t <= b -> 0 < d -> exists d', 0 < d' /\ forall u, Rabs (u-t) < d' -> near (g u) (g t) d.
Proof. intros I Ht dp. destruct (I t Ht) as (_ & da & db & H1 & H2 & _). exact (near_curve g t da db d H1 H2 dp). Qed.

(* the curve of the next states *)
Definition turn (s o : bool) := if s then o else negb o.
Lemma next_at s o g a b t : inc o g a b -> a <= t <= b -> (exists x', fl s (g t) x') -> forall da db, incat o g t da db ->
  D (nx s (g t)) /\ exists da' db', incat (turn s o) (fun t => nx s (g t)) t da' db' /\ 0 < sg (turn s o)*dh (nx s (g t)) da' db' /\ 0 < sg (turn s o)*dv (nx s (g t)) da' db' /\ (if s then 1 else 1+e/10)*LH (g t) da db <= LH (nx s (g t)) da' db'.
Proof.
intros I Ht (x' & Hx) da db Hi. destruct (I t Ht) as (Dt & _). split; [exact (fl_D s _ _ Dt (nx_ok s _ _ Hx))|].
destruct (open_fl s (g t) x' Dt Hx 1 ltac:(lra)) as (d & dp & Od). destruct (inc_near o g a b t d I Ht dp) as (d' & dp' & Nd).
assert (HG : forall u, Rabs (u-t) < d' -> fl s (g u) (nx s (g u))). { intros u Hu. destruct (Od (g u) (Nd u Hu)) as (_ & y & Hy & _). exact (nx_ok s _ _ Hy). }
destruct Hi as (H1 & H2 & H3 & H4 & H5). destruct o; cbn [sg] in *.
- destruct s; cbn [fl turn negb sg] in *.
  + destruct (dS e He g (fun u => nx true (g u)) t da db Dt H1 H2 ltac:(exists d'; auto) ltac:(lra) ltac:(lra) ltac:(lra)) as (a' & b' & K1 & K2 & K3 & K4 & K5). exists a', b'. split; [unfold incat; cbn [sg]; split; [exact K1|split; [exact K2|split; [lra|split; [lra|left; lra]]]]|]. split; [lra|split; lra].
  + destruct (dX e He g (fun u => nx false (g u)) t da db Dt H1 H2 ltac:(exists d'; auto) ltac:(lra) ltac:(lra) ltac:(lra)) as (a' & b' & K1 & K2 & K3 & K4 & K5). exists a', b'. split; [unfold incat; cbn [sg]; split; [exact K1|split; [exact K2|split; [lra|split; [lra|left; lra]]]]|]. split; [lra|split; lra].
- (* the same with the parameter reversed *)
  assert (E0 : rev g (-t) = g t) by (unfold rev; now rewrite Ropp_involutive).
  assert (HG' : exists d, 0 < d /\ forall u, Rabs (u - -t) < d -> fl s (rev g u) (nx s (rev g u))). { exists d'. split; [exact dp'|]. intros u Hu. unfold rev. apply HG. replace (-u-t) with (-(u - -t)) by ring. now rewrite Rabs_Ropp. }
  assert (R1 := der_rev _ _ _ H1). assert (R2 := der_rev _ _ _ H2). destruct s; cbn [fl turn negb sg] in *.
  + destruct (dS e He (rev g) (fun u => nx true (rev g u)) (-t) (-da) (-db) ltac:(rewrite E0; exact Dt) R1 R2 HG' ltac:(rewrite E0, dh_opp; lra) ltac:(rewrite E0, dv_opp; lra) ltac:(rewrite E0, dh_opp, dv_opp; lra)) as (a' & b' & K1 & K2 & K3 & K4 & K5).
    apply der_rev in K1. apply der_rev in K2. unfold rev in K1, K2. rewrite Ropp_involutive in K1, K2. apply (is_derive_ext _ (fun u => fst (nx true (g u)))) in K1; [|intros; now rewrite Ropp_involutive]. apply (is_derive_ext _ (fun u => snd (nx true (g u)))) in K2; [|intros; now rewrite Ropp_involutive].
    rewrite E0 in K3, K4, K5. rewrite LH_opp in K5. exists (-a'), (-b'). unfold incat; cbn [sg]. rewrite LH_opp, dh_opp, dv_opp. split; [split; [exact K1|split; [exact K2|split; [lra|split; [lra|left; lra]]]]|split; [lra|split; lra]].
  + destruct (dX e He (rev g) (fun u => nx false (rev g u)) (-t) (-da) (-db) ltac:(rewrite E0; exact Dt) R1 R2 HG' ltac:(rewrite E0, dh_opp; lra) ltac:(rewrite E0, dv_opp; lra) ltac:(rewrite E0, dh_opp, dv_opp; lra)) as (a' & b' & K1 & K2 & K3 & K4 & K5).
    apply der_rev in K1. apply der_rev in K2. unfold rev in K1, K2. rewrite Ropp_involutive in K1, K2. apply (is_derive_ext _ (fun u => fst (nx false (g u)))) in K1; [|intros; now rewrite Ropp_involutive]. apply (is_derive_ext _ (fun u => snd (nx false (g u)))) in K2; [|intros; now rewrite Ropp_involutive].
    rewrite E0 in K3, K4, K5. rewrite LH_opp in K5. exists (-a'), (-b'). unfold incat; cbn [sg]. rewrite LH_opp, dh_opp, dv_opp. split; [split; [exact K1|split; [exact K2|split; [lra|split; [lra|left; lra]]]]|split; [lra|split; lra]].
Qed.
Lemma next_inc s o g a b : inc o g a b -> (forall t, a <= t <= b -> exists x', fl s (g t) x') -> inc (turn s o) (fun t => nx s (g t)) a b.
Proof. intros I F t Ht. destruct (I t Ht) as (_ & da & db & Hi). destruct (next_at s o g a b t I Ht (F t Ht) da db Hi) as (D' & da' & db' & H & _). split; [exact D'|]. now exists da', db'. Qed.
End Curve.
