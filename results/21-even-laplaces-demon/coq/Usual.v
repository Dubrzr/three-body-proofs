(* The usual functions can indeed be used by the machine: exp, sin, cos, ln, sqrt, the absolute value. And a question with a deadline is easy for it. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot Outils Fates Machine Serie Ana Flotana. Import ListNotations. Open Scope R_scope.
Lemma ana_an f y : Ana f (y-1) (y+1) y -> analytic_at f y.
Proof. intro H. destruct (ana_petit _ _ _ _ H ltac:(lra) 1 ltac:(lra)) as [r0 [R0 Q]]. set (r := Rmin r0 1). pose proof (Rmin_l r0 1). pose proof (Rmin_r r0 1). assert (r1: 0<r) by (apply Rmin_pos; lra). destruct (Q r ltac:(unfold r in *; lra)) as [g [[Hb Hg] E]]. exists (fun n => co g n*(/r)^n),r. split; auto. intros h Hh. set (v := h*/r).
 assert (Ev: h = r*v) by (unfold v; field; lra). assert (Hv: Rabs v<1). { unfold v. rewrite Rabs_mult,(Rabs_right (/r)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). apply Rmult_lt_reg_r with r; auto. rewrite Rmult_assoc,Rinv_l by lra. lra. } apply Rabs_lt_between in Hh. rewrite Ev,E,Hg by (try exact Hv; rewrite <- Ev; unfold r in *; lra).
 apply (is_series_ext (fun n => co g n*v^n)). intro n. rewrite Rpow_mult_distr. match goal with |- ?a = ?b => change (@eq R a b) end. replace (co g n*(/r)^n*(r^n*v^n)) with (co g n*((/r)^n*r^n)*v^n) by ring. rewrite <- Rpow_mult_distr,Rinv_l,pow1 by lra. ring. unfold PSeries. apply Series_correct. apply ex_pseries_R. apply bd_cv; auto. now exists (Rabs (f y)+1). Qed.
(* une solution d'une equation polynomiale est analytique en le temps *)
Lemma sol_an d p out (f:R->nat->R) i y : okp d p -> (forall i, (i<d)%nat -> (out i<length p+d)%nat) -> forallb puro p = true -> (forall A B, sv d p out f A B) -> (forall T, exists A, forall t i, Rabs t<=T -> (i<d)%nat -> Rabs (f t i)<=A) -> (i<d)%nat -> analytic_at (fun t => f t i) y.
Proof. intros Op Oo Pu S B Hi. apply ana_an. apply (flot_ana d p out Op Oo Pu (fun _ => f) (y-1) (y+1) y ltac:(lra) (fun _ _ => S) (fun s => s)); auto. intros j _. apply ana_c. apply ana_id. Qed.
Lemma exp_an y : analytic_at exp y.
Proof. assert (Op: okp 1 [Fa 1 0]) by (simpl; auto). assert (Oo: forall i, (i<1)%nat -> ((fun _:nat => 0%nat) i<length [Fa 1 0]+1)%nat) by (intros i Hi; simpl; lia). assert (S: forall A B, sv 1 [Fa 1 0] (fun _ => 0%nat) (fun t _ => exp t) A B). { intros A B t _ i _. evar_last. apply is_derive_Reals. apply derivable_pt_lim_exp. unfold ch,champ,evR. cbn. unfold facR. ring. }
 assert (Bo: forall T, exists A, forall t i, Rabs t<=T -> (i<1)%nat -> Rabs (exp t)<=A). { intro T. exists (exp T). intros t i Ht _. rewrite Rabs_right by (apply Rle_ge,Rlt_le,exp_pos). pose proof (Rle_abs t). destruct (Req_dec t T) as [->|N]. lra. apply Rlt_le,exp_increasing. lra. }
 exact (sol_an 1 [Fa 1 0] (fun _ => 0%nat) (fun t _ => exp t) 0 y Op Oo eq_refl S Bo ltac:(lia)). Qed.
Lemma exp_usual : usual exp. Proof. exists []. intros y _. apply exp_an. Qed.
Definition sc (t:R) (i:nat) := match i with O => sin t | _ => cos t end.
Lemma sc_an i y : (i<2)%nat -> analytic_at (fun t => sc t i) y.
Proof. intro Hi. set (o := fun i:nat => match i with O => 2%nat | _ => 0%nat end). assert (Op: okp 2 [Fa (-1) 0]) by (simpl; auto with arith). assert (Oo: forall i, (i<2)%nat -> (o i<length [Fa (-1) 0]+2)%nat) by (intros j Hj; destruct j; simpl; lia).
 assert (S: forall A B, sv 2 [Fa (-1) 0] o sc A B). { intros A B t _ j Hj. destruct j as [|[|j]]; [| |lia]. evar_last. apply is_derive_Reals. apply derivable_pt_lim_sin. reflexivity. evar_last. apply is_derive_Reals. apply derivable_pt_lim_cos. unfold ch,champ,evR. cbn. unfold facR. ring. }
 assert (Bo: forall T, exists A, forall t j, Rabs t<=T -> (j<2)%nat -> Rabs (sc t j)<=A). { intro T. exists 1. intros t j _ _. apply Rabs_le. destruct j; cbn [sc]. pose proof (SIN_bound t). lra. pose proof (COS_bound t). lra. }
 exact (sol_an 2 [Fa (-1) 0] o sc i y Op Oo eq_refl S Bo Hi). Qed.
Lemma sin_usual : usual sin. Proof. exists []. intros y _. exact (sc_an 0 y ltac:(lia)). Qed.
Lemma cos_usual : usual cos. Proof. exists []. intros y _. exact (sc_an 1 y ltac:(lia)). Qed.
Lemma an_loc f g y : (exists d, 0<d /\ forall h, Rabs h<d -> f (y+h) = g (y+h)) -> analytic_at g y -> analytic_at f y.
Proof. intros [d [d0 E]] [c [r [r0 H]]]. exists c,(Rmin d r). split. now apply Rmin_pos. intros h Hh. pose proof (Rmin_l d r). pose proof (Rmin_r d r). rewrite E by lra. apply H. lra. Qed.
Lemma an_cst c y : analytic_at (fun _ => c) y. Proof. apply ana_an,ana_c. Qed.
Lemma neg_cst f c y : y<0 -> (forall x, x<=0 -> f x = c) -> analytic_at f y.
Proof. intros Y H. apply (an_loc f (fun _ => c)); [|apply an_cst]. exists (-y). split. lra. intros h Hh. apply H. apply Rabs_lt_between in Hh. lra. Qed.
Lemma ln_pos y : 0<y -> analytic_at ln y.
Proof. intro Y. set (a := fun n => match n with O => ln y | S n => /y*(-/y)^n/INR (S n) end). exists a,y. split; auto. intros h Hh. pose proof Hh as Hh2. apply Rabs_lt_between in Hh2.
 assert (R0: Rbar_lt (Rabs h) (CV_radius a)). { set (h2 := (Rabs h+y)/2). assert (H2: Rabs h<h2 /\ h2<y) by (unfold h2; lra). apply Rbar_lt_le_trans with (Finite h2). simpl. lra. destruct (CV_radius_bounded a) as [K _]. apply K. exists (Rabs (ln y)+1). pose proof (Rabs_pos h). pose proof (Rabs_pos (ln y)). intro n. destruct n as [|n]. simpl. rewrite Rmult_1_r. lra. unfold a. assert (Pn: 1<=INR (S n)) by (rewrite S_INR; pose proof (pos_INR n); lra).
   replace (/y*(-/y)^n/INR (S n)*h2^S n) with ((h2*/y)*((-/y)^n*h2^n)*/INR (S n)) by (simpl pow; unfold Rdiv; ring). rewrite <- Rpow_mult_distr. rewrite !Rabs_mult,<- RPow_abs,Rabs_mult,Rabs_Ropp. rewrite (Rabs_right h2),(Rabs_right (/y)),(Rabs_right (/INR (S n))) by (try lra; apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). assert (Q: 0<=h2*/y<=1). { split. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat; auto. apply Rmult_le_reg_r with y; auto. rewrite Rmult_assoc,Rinv_l by lra. lra. }
   assert (I1: 0</INR (S n)<=1) by (split; [apply Rinv_0_lt_compat; lra|rewrite <- Rinv_1; apply Rinv_le_contravar; lra]). assert (P1: 0<=(/y*h2)^n<=1). { rewrite (Rmult_comm (/y)). split. apply pow_le. lra. rewrite <- (pow1 n). apply pow_incr. lra. } assert (P2: 0<=h2*/y*(/y*h2)^n<=1) by (split; [apply Rmult_le_pos; lra|]; replace 1 with (1*1) by ring; apply Rmult_le_compat; lra). assert (h2*/y*(/y*h2)^n*/INR (S n)<=1) by (replace 1 with (1*1) by ring; apply Rmult_le_compat; lra). lra. }
 assert (Dg: forall t, Rabs t<=Rabs h -> is_derive (fun t => ln (y+t)-PSeries a t) t 0). { intros t Ht. assert (Tb: Rabs t<y) by lra. apply Rabs_lt_between in Tb. evar_last. apply (is_derive_minus (fun t => ln (y+t)) (PSeries a)). auto_derive. lra. reflexivity. apply is_derive_PSeries. apply Rbar_le_lt_trans with (Finite (Rabs h)); auto. unfold minus,plus,opp; simpl. unfold Rdiv. rewrite Rmult_1_l.
   replace (PSeries (PS_derive a) t) with (/(y+t)). field. lra. symmetry. unfold PSeries. apply is_series_unique. apply (is_series_ext (fun n => /y*(-/y*t)^n)). intro n. unfold PS_derive,a. rewrite Rpow_mult_distr. match goal with |- ?a = ?b => change (@eq R a b) end. field. split. lra. apply not_0_INR. lia.
   replace (/(y+t)) with (/y*/(1- -/y*t)). apply (is_series_scal_l (/y) (fun n => (-/y*t)^n)). apply is_series_geom. rewrite Rabs_mult,Rabs_Ropp,(Rabs_right (/y)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). apply Rmult_lt_reg_l with y; auto. rewrite <- Rmult_assoc,Rinv_r by lra. rewrite Rmult_1_l,Rmult_1_r. apply Rabs_def1; lra. field. split; lra. }
 assert (E: ln (y+h) = PSeries a h). { set (g := fun t => ln (y+t)-PSeries a t) in *. assert (G0: g 0 = 0) by (unfold g; rewrite PSeries_0,Rplus_0_r; simpl; ring). assert (g h = g 0); [|unfold g in *; lra]. destruct (MVT_gen g 0 h (fun _ => 0)) as [c [_ Ec]]. intros x Hx. apply Dg. unfold Rmin,Rmax in Hx. destruct (Rle_dec 0 h). rewrite !Rabs_right by lra. lra. rewrite !Rabs_left by lra. lra.
   intros x Hx. apply continuity_pt_filterlim. apply (ex_derive_continuous g). exists 0. apply Dg. unfold Rmin,Rmax in Hx. destruct (Rle_dec 0 h). rewrite !Rabs_right by lra. lra. destruct (Req_dec x 0) as [->|]. rewrite Rabs_R0. apply Rabs_pos. rewrite !Rabs_left by lra. lra. lra. }
 rewrite E. unfold PSeries. apply Series_correct. apply ex_pseries_R. now apply CV_radius_inside. Qed.
Lemma ln_neg x : x<=0 -> ln x = 0. Proof. intro H. unfold ln. destruct (Rlt_dec 0 x). exfalso. lra. reflexivity. Qed.
Lemma an_ana f y : analytic_at f y -> Ana f (y-1) (y+1) y. Proof. intro H. apply (ana_comp (fun s => s) f); [lra|apply ana_id|exact H]. Qed.
Lemma cas (y:R) l : ~In y (0::l) -> y<0 \/ 0<y. Proof. intro H. destruct (Rtotal_order y 0) as [|[->|]]; auto. exfalso. apply H. now left. Qed.
Lemma ln_usual : usual ln. Proof. exists [0]. intros y Hy. destruct (cas y [] Hy). apply (neg_cst ln 0); auto. apply ln_neg. now apply ln_pos. Qed.
Lemma sqrt_usual : usual sqrt.
Proof. exists [0]. intros y Hy. destruct (cas y [] Hy) as [Y|Y]. apply (neg_cst sqrt 0); auto. intros; now apply sqrt_neg_0.
 apply (an_loc sqrt (fun x => exp (/2*ln x))). exists y. split; auto. intros h Hh. apply Rabs_lt_between in Hh. assert (P: 0<y+h) by lra. rewrite <- (sqrt_square (exp (/2*ln (y+h)))) by (apply Rlt_le,exp_pos). f_equal. rewrite <- exp_plus. replace (/2*ln (y+h)+/2*ln (y+h)) with (ln (y+h)) by field. now rewrite exp_ln.
 apply ana_an. apply (ana_comp (fun x => /2*ln x) exp); [lra| |]. apply (ana_m (fun _ => /2) ln); [lra|apply ana_c|]. apply an_ana. now apply ln_pos. apply exp_an. Qed.
Lemma abs_usual : usual Rabs.
Proof. exists [0]. intros y Hy. destruct (cas y [] Hy) as [Y|Y].
 - apply (an_loc Rabs (fun x => -1*x)). exists (-y). split. lra. intros h Hh. apply Rabs_lt_between in Hh. rewrite Rabs_left by lra. ring. apply ana_an. apply (ana_m (fun _ => -1) (fun x => x)); [lra|apply ana_c|apply ana_id].
 - apply (an_loc Rabs (fun x => x)). exists y. split. lra. intros h Hh. apply Rabs_lt_between in Hh. rewrite Rabs_right by lra. ring. apply ana_an. apply ana_id. Qed.
(* A question with a deadline: at the time T, is the body 3 above the height D? The machine answers it in four steps, and it is right. *)
Definition deadline (T D:R) : machine := Machine nat 0%nat (fun s => match s with 0 => Constant 18 T 1 | 1 => Position 18 2 2 18 2 | 2 => Constant 19 D 3 | 3 => Compare 19 18 4 5 | 4 => Answer true | _ => Answer false end%nat).
Theorem deadline_ok T D x m : (answers (deadline T D) m x true <-> D<pos m 2 T 2%nat) /\ (answers (deadline T D) m x false <-> ~D<pos m 2 T 2%nat).
Proof. set (M := deadline T D). set (h := pos m 2 T 2%nat). assert (E4: fst (after M m x 4) = if Rlt_dec D h then 4%nat else 5%nat) by reflexivity.
 assert (St: forall n, fst (after M m x (4+n)) = if Rlt_dec D h then 4%nat else 5%nat). { induction n as [|n IH]. exact E4. replace (4+S n)%nat with (S (4+n)) by lia. change (after M m x (S (4+n))) with (step M m (after M m x (4+n))). destruct (after M m x (4+n)) as [s g]. cbn [fst] in IH. subst s. destruct (Rlt_dec D h); reflexivity. }
 assert (Pr: forall n yes, program M (fst (after M m x n)) = Answer yes -> (4<=n)%nat). { intros n yes H. destruct n as [|[|[|[|n]]]]; try lia; discriminate H. }
 assert (Q: forall yes, answers M m x yes <-> (if Rlt_dec D h then true else false) = yes). { intro yes. split. intros [n Hn]. pose proof (Pr n yes Hn) as L. replace n with (4+(n-4))%nat in Hn by lia. rewrite St in Hn. destruct (Rlt_dec D h); cbn in Hn; congruence. intros <-. exists 4%nat. rewrite E4. destruct (Rlt_dec D h); reflexivity. }
 rewrite !Q. destruct (Rlt_dec D h) as [L|L]; split; split; intros; auto; try discriminate; try contradiction. Qed.
