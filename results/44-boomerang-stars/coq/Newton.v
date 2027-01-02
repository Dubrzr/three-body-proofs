(* From the eccentric anomaly to the time: the theorem for Newton's law. *)
From Coq Require Import Reals Lra Lia Psatz Classical ClassicalChoice. From Coquelicot Require Import Coquelicot. Require Import Lips Area Room Sit Air Launch Window Final Past Uniform Statement.
Open Scope R_scope.

Section Newton.
Variable e : R.
Hypothesis He : 0 < e < 1.
Notation rho := (rho e). Notation mot := (motion (Sit.rho e) (fz e)).
Definition tm u := u-e*sin u.
Lemma dtm u : is_derive tm u (rho u). Proof. unfold tm, Sit.rho. auto_derive; auto. ring. Qed.
Lemma tm_inc a b : a < b -> tm a < tm b. Proof. intro L. apply (ups tm rho a b L); [intros x _; apply dtm|intros x _; now apply rho_p]. Qed.
Lemma tm_inj a b : tm a = tm b -> a = b. Proof. intro E. destruct (Rtotal_order a b) as [H|[H|H]]; [assert (T := tm_inc a b H); lra|exact H|assert (T := tm_inc b a H); lra]. Qed.
Lemma tm_near u : u-1 < tm u < u+1. Proof. unfold tm. assert (B := SIN_bound u). nra. Qed.
Lemma kepler_ex : exists U, forall t, tm (U t) = t.
Proof.
apply (choice (fun t u => tm u = t)). intro t. assert (C : forall s, continuous (fun s => tm s-t) s) by (intro s; eapply der_cont; apply @is_derive_minus; [apply dtm|apply @is_derive_const]).
assert (A := tm_near (t-1)). assert (B := tm_near (t+1)). destruct (ivt (fun s => tm s-t) (t-1) (t+1) C ltac:(lra) ltac:(nra)) as (c & _ & Z). exists c. lra.
Qed.
Lemma dU U t : (forall t, tm (U t) = t) -> is_derive U t (/rho (U t)).
Proof.
intro H. assert (k : 0 < 1-e) by lra. assert (Rl : forall u, 1-e <= rho u) by (intro u; apply (rho_b e He u)).
apply is_derive_Reals. intros eps ep. assert (dp : 0 < eps*(1-e)^3) by (apply Rmult_lt_0_compat; [exact ep|now apply pow_lt]). exists (mkposreal _ dp). intros h h0 hd. simpl in hd.
destruct (MVT_gen tm (U t) (U (t+h)) rho) as (c & Hc & E); [intros; apply dtm|intros x _; apply continuity_pt_filterlim; eapply der_cont; apply dtm|]. rewrite !H in E. replace (t+h-t) with h in E by ring.
set (x := U (t+h)-U t) in *. assert (rc := Rl c). assert (x0 : x <> 0) by (intro X; rewrite X in E; lra).
assert (Ax : Rabs x*(1-e) <= Rabs h). { rewrite E, Rabs_mult, (Rabs_pos_eq (rho c)) by lra. rewrite Rmult_comm. apply Rmult_le_compat_r; [apply Rabs_pos|lra]. }
replace (x/h) with (/rho c) by (rewrite E; field; split; lra). replace (/rho c-/rho (U t)) with ((rho (U t)-rho c)*(/rho c*/rho (U t))) by (field; split; specialize (Rl (U t)); lra).
assert (D : Rabs (rho (U t)-rho c) <= Rabs x). { assert (T := mvt_abs rho (fun u => e*sin u) c (U t) 1 (fun u => drho e u) ltac:(intro y; assert (S := SIN_bound y); apply Rabs_le; nra)). rewrite Rmult_1_l in T. eapply Rle_trans; [exact T|]. revert Hc. unfold x, Rmin, Rmax. destruct (Rle_dec (U t) (U (t+h))); intro Hc; unfold Rabs; repeat destruct Rcase_abs; lra. }
assert (I1 : forall u, 0 < /rho u <= /(1-e)) by (intro u; split; [apply Rinv_0_lt_compat; specialize (Rl u); lra|apply Rinv_le_contravar; [lra|apply Rl]]).
rewrite Rabs_mult, (Rabs_pos_eq (/rho c*/rho (U t))) by (apply Rmult_le_pos; left; apply I1).
apply Rle_lt_trans with (Rabs x*(/(1-e)*/(1-e))). { apply Rmult_le_compat; [apply Rabs_pos|apply Rmult_le_pos; left; apply I1|exact D|]. destruct (I1 c). destruct (I1 (U t)). apply Rmult_le_compat; lra. }
apply Rmult_lt_reg_r with ((1-e)^3); [now apply pow_lt|]. replace (Rabs x*(/(1-e)*/(1-e))*(1-e)^3) with (Rabs x*(1-e)) by (field; lra). lra.
Qed.

(* distance of the star and of the suns *)
Lemma ellipse u : ((cos u-e)/2)^2+(sqrt (1-e^2)*sin u/2)^2 = (rho u/2)^2.
Proof. assert (S := sin2_cos2 u). unfold Rsqr in S. assert (Q : sqrt (1-e^2)*sqrt (1-e^2) = 1-e^2) by (apply sqrt_sqrt; nra). replace ((sqrt (1-e^2)*sin u/2)^2) with (sqrt (1-e^2)*sqrt (1-e^2)*(sin u*sin u)/4) by field. rewrite Q. replace (sin u*sin u) with (1-cos u*cos u) by lra. unfold Sit.rho. field. Qed.

(* ---- from Newton's law to the equation in u ---- *)
Lemma to_u q v : sitnikov e q v -> mot (fun u => height q (tm u)) (fun u => speed v (tm u)).
Proof.
intros (N & U & KU & G) u. set (t := tm u). assert (Eu : U t = u) by (apply tm_inj; unfold tm at 1; rewrite KU; reflexivity). destruct (G t) as ((A0 & A1 & A2) & (B0 & B1 & B2) & C0 & C1). rewrite Eu in A0, A1.
destruct (N t 2%nat 2%nat ltac:(lia) ltac:(lia)) as (D1 & D2 & _).
assert (chain : forall (g : R -> R) l, is_derive g t l -> is_derive (fun u => g (tm u)) u (rho u*l)) by (intros g l D; apply (is_derive_comp g tm u l (rho u)); [exact D|apply dtm]).
split; [now apply chain|]. replace (- fz e u (height q t)) with (rho u*(pull masses q 2 0 2 t+pull masses q 2 1 2 t+pull masses q 2 2 2 t)); [now apply chain|].
unfold pull. simpl Nat.eqb. cbv iota. unfold dist. fold t. rewrite B0, B1, B2, A0, A1, A2, C0, C1. unfold height. set (z := q 2%nat 2%nat t). unfold masses, fz.
assert (E1 : (0-(cos u-e)/2)^2+(0-sqrt (1-e^2)*sin u/2)^2+(z-0)^2 = Q e u z) by (unfold Q; rewrite <- ellipse; ring).
assert (E2 : (0-- ((cos u-e)/2))^2+(0-- (sqrt (1-e^2)*sin u/2))^2+(z-0)^2 = Q e u z) by (unfold Q; rewrite <- ellipse; ring).
rewrite E1, E2. unfold K. assert (S := sqrt_lt_R0 _ (Qp e He u z)). field. lra.
Qed.
(* ---- and back ---- *)
Lemma of_u z w U : (forall t, tm (U t) = t) -> mot z w -> exists q v, sitnikov e q v /\ (forall t, height q t = z (U t)) /\ forall t, speed v t = w (U t).
Proof.
intros HU H. set (k := sqrt (1-e^2)). assert (Rp : forall u, 0 < rho u) by (intro; now apply rho_p).
set (X := fun t => (cos (U t)-e)/2). set (Y := fun t => k*sin (U t)/2). set (X' := fun t => - sin (U t)/(2*rho (U t))). set (Y' := fun t => k*cos (U t)/(2*rho (U t))).
set (q := fun (i c : nat) (t : R) => match i, c with O, O => X t | O, S O => Y t | S O, O => - X t | S O, S O => - Y t | S (S _), S (S _) => z (U t) | _, _ => 0 end).
set (v := fun (i c : nat) (t : R) => match i, c with O, O => X' t | O, S O => Y' t | S O, O => - X' t | S O, S O => - Y' t | S (S _), S (S _) => w (U t) | _, _ => 0 end).
assert (ch : forall (g : R -> R) t l, is_derive g (U t) l -> is_derive (fun t => g (U t)) t (/rho (U t)*l)) by (intros g t l D; apply (is_derive_comp g U t l (/rho (U t))); [exact D|now apply dU]).
assert (dX : forall t, is_derive X t (X' t)). { intro t. replace (X' t) with (/rho (U t)*(- sin (U t)/2)) by (unfold X'; specialize (Rp (U t)); field; lra). apply (ch (fun u => (cos u-e)/2)). auto_derive; auto. field. }
assert (dY : forall t, is_derive Y t (Y' t)). { intro t. replace (Y' t) with (/rho (U t)*(k*cos (U t)/2)) by (unfold Y'; specialize (Rp (U t)); field; lra). apply (ch (fun u => k*sin u/2)). auto_derive; auto. field. }
assert (SC : forall u, sin u*sin u = 1-cos u*cos u) by (intro u; assert (S := sin2_cos2 u); unfold Rsqr in S; lra).
assert (dX' : forall t, is_derive X' t (- X t/rho (U t)^3)).
{ intro t. set (u := U t). assert (R := Rp u). replace (- X t/rho u^3) with (/rho u*((- cos u*(2*rho u)-- sin u*(2*(e*sin u)))/(2*rho u)^2)).
  2: { unfold X. fold u. replace (- cos u*(2*rho u)-- sin u*(2*(e*sin u))) with (2*(e-cos u)); [field; lra|]. replace (- cos u*(2*rho u)-- sin u*(2*(e*sin u))) with (- cos u*(2*rho u)+2*e*(sin u*sin u)) by ring. rewrite SC. unfold Sit.rho. ring. }
  apply (ch (fun u => - sin u/(2*rho u))). apply (is_derive_div (fun u => - sin u) (fun u => 2*rho u) u (- cos u) (2*(e*sin u))); [auto_derive; auto; ring|apply (is_derive_scal rho), drho|fold u; lra]. }
assert (dY' : forall t, is_derive Y' t (- Y t/rho (U t)^3)).
{ intro t. set (u := U t). assert (R := Rp u). replace (- Y t/rho u^3) with (/rho u*((k*- sin u*(2*rho u)-k*cos u*(2*(e*sin u)))/(2*rho u)^2)).
  2: { unfold Y. fold u. replace (k*- sin u*(2*rho u)-k*cos u*(2*(e*sin u))) with (-2*k*sin u) by (unfold Sit.rho; ring). field. lra. }
  apply (ch (fun u => k*cos u/(2*rho u))). apply (is_derive_div (fun u => k*cos u) (fun u => 2*rho u) u (k*- sin u) (2*(e*sin u))); [auto_derive; auto; ring|apply (is_derive_scal rho), drho|fold u; lra]. }
assert (sq2 : forall a, 0 < a -> sqrt (a^2) = a) by (intros a Ha; apply sqrt_pow2; lra).
(* distances *)
assert (d01 : forall t, dist q 0 1 t = rho (U t) /\ dist q 1 0 t = rho (U t)).
{ intro t. unfold dist, q. assert (El := ellipse (U t)). fold k in El. fold (X t) (Y t) in El. split; [replace ((X t-- X t)^2+(Y t-- Y t)^2+(0-0)^2) with (4*(X t^2+Y t^2)) by ring|replace ((- X t-X t)^2+(- Y t-Y t)^2+(0-0)^2) with (4*(X t^2+Y t^2)) by ring]; rewrite El; replace (4*(rho (U t)/2)^2) with (rho (U t)^2) by field; now apply sq2. }
assert (d2 : forall t, dist q 0 2 t = sqrt (Q e (U t) (z (U t))) /\ dist q 2 0 t = sqrt (Q e (U t) (z (U t))) /\ dist q 1 2 t = sqrt (Q e (U t) (z (U t))) /\ dist q 2 1 t = sqrt (Q e (U t) (z (U t)))).
{ intro t. unfold dist, q. assert (El := ellipse (U t)). fold k in El. fold (X t) (Y t) in El. unfold Q. rewrite <- El. repeat split; f_equal; ring. }
assert (ds : forall t, 0 < sqrt (Q e (U t) (z (U t)))) by (intro t; now apply sqrt_lt_R0, Qp).
assert (dop : forall (g : R -> R) t l, is_derive g t l -> is_derive (fun t => - g t) t (- l)) by (intros g t l D; now apply (is_derive_opp g t l)).
assert (dz : forall t, is_derive (fun _ : R => 0) t 0) by (intro t; apply @is_derive_const).
exists q, v. split; [|split; intro t; reflexivity]. split.
- intros t i c Hi Hc. destruct (d01 t) as [D1 D2]. destruct (d2 t) as (D3 & D4 & D5 & D6). assert (S := ds t). assert (R := Rp (U t)). split; [|split].
  + destruct i as [|[|[|i]]]; [| | |lia]; (destruct c as [|[|[|c]]]; [| | |lia]); simpl; try apply dz; [apply dX|apply dY|apply dop, dX|apply dop, dY|].
    replace (w (U t)) with (/rho (U t)*(rho (U t)*w (U t))) by (field; lra). apply ch. apply H.
  + unfold pull. destruct i as [|[|[|i]]]; [| | |lia]; (destruct c as [|[|[|c]]]; [| | |lia]); cbn [Nat.eqb]; cbv iota; rewrite ?D1, ?D2, ?D3, ?D4, ?D5, ?D6; unfold masses; simpl q; simpl (v _ _).
    * replace (0+/2*(- X t-X t)/rho (U t)^3+0*(0-X t)/sqrt (Q e (U t) (z (U t)))^3) with (- X t/rho (U t)^3) by (field; split; lra). apply dX'.
    * replace (0+/2*(- Y t-Y t)/rho (U t)^3+0*(0-Y t)/sqrt (Q e (U t) (z (U t)))^3) with (- Y t/rho (U t)^3) by (field; split; lra). apply dY'.
    * replace (0+/2*(0-0)/rho (U t)^3+0*(z (U t)-0)/sqrt (Q e (U t) (z (U t)))^3) with 0 by (field; split; lra). apply dz.
    * replace (/2*(X t-- X t)/rho (U t)^3+0+0*(0-- X t)/sqrt (Q e (U t) (z (U t)))^3) with (- (- X t/rho (U t)^3)) by (field; split; lra). apply dop, dX'.
    * replace (/2*(Y t-- Y t)/rho (U t)^3+0+0*(0-- Y t)/sqrt (Q e (U t) (z (U t)))^3) with (- (- Y t/rho (U t)^3)) by (field; split; lra). apply dop, dY'.
    * replace (/2*(0-0)/rho (U t)^3+0+0*(z (U t)-0)/sqrt (Q e (U t) (z (U t)))^3) with 0 by (field; split; lra). apply dz.
    * replace (/2*(X t-0)/sqrt (Q e (U t) (z (U t)))^3+/2*(- X t-0)/sqrt (Q e (U t) (z (U t)))^3+0) with 0 by (field; lra). apply dz.
    * replace (/2*(Y t-0)/sqrt (Q e (U t) (z (U t)))^3+/2*(- Y t-0)/sqrt (Q e (U t) (z (U t)))^3+0) with 0 by (field; lra). apply dz.
    * replace (/2*(0-z (U t))/sqrt (Q e (U t) (z (U t)))^3+/2*(0-z (U t))/sqrt (Q e (U t) (z (U t)))^3+0) with (/rho (U t)*- fz e (U t) (z (U t))) by (unfold fz, K; field; split; lra). apply ch. apply H.
  + intros j Hj Nij. destruct i as [|[|[|i]]]; [| | |lia]; (destruct j as [|[|[|j]]]; [| | |lia]); try (exfalso; now apply Nij); rewrite ?D1, ?D2, ?D3, ?D4, ?D5, ?D6; lra.
- exists U. split; [exact HU|]. intro t. simpl. repeat split; ring.
Qed.

(* ---- starts, fates ---- *)
Variable U : R -> R.
Hypothesis HU : forall t, tm (U t) = t.
Lemma Ut u : U (tm u) = u. Proof. apply tm_inj. apply HU. Qed.
Lemma Unear t : t-1 < U t < t+1. Proof. assert (T := tm_near (U t)). rewrite HU in T. lra. Qed.
Lemma esc z : escapes (fun u => z (tm u)) <-> escapes z.
Proof.
split; intros E Z; destruct (E Z) as (T & F).
- exists (T+1). intros t Ht. assert (N := Unear t). specialize (F (U t) ltac:(lra)). now rewrite HU in F.
- exists (T+1). intros u Hu. apply F. assert (N := tm_near u). lra.
Qed.
Lemma unb z : unbounded z -> unbounded (fun u => z (tm u)).
Proof. intros F Z T. destruct (F Z (T+1)) as (t & Ht & B). exists (U t). rewrite HU. split; [assert (N := Unear t); lra|exact B]. Qed.
Lemma at_start (g : R -> R) t0 : g (tm (U t0)) = g t0. Proof. now rewrite HU. Qed.

Lemma near_boomerang q v t0 a : sitnikov e q v -> unbounded (height q) -> 0 < a -> exists z1 w1 d, Rabs (z1-height q t0) < a /\ Rabs (w1-speed v t0) < a /\ 0 < d /\
  forall q' v', sitnikov e q' v' -> Rabs (height q' t0-z1) < d -> Rabs (speed v' t0-w1) < d -> escapes (height q').
Proof.
intros S F ap. destruct (near_unbounded e He _ _ (U t0) a (to_u q v S) ap (unb _ F)) as (z' & w' & H' & D1 & D2 & u & Hu & Th). rewrite !HU in D1, D2.
destruct (thrown_open e He z' w' u (U t0) H' Th) as (d & dp & D). exists (z' (U t0)), (w' (U t0)), d. split; [exact D1|split; [exact D2|split; [exact dp|]]].
intros q' v' S' E1 E2. assert (L := D (fun u => height q' (tm u)) (fun u => speed v' (tm u)) (to_u q' v' S')). cbv beta in L. rewrite !HU in L. specialize (L ltac:(lra) ltac:(lra)).
apply esc. intro Z. destruct (thrown_far e He _ _ u (to_u q' v' S') L Z) as (T & _ & G). exists T. exact G.
Qed.
End Newton.

Theorem boomerang : boomerang_theorem.
Proof.
intros e He. destruct (kepler_ex e He) as (U & HU).
assert (St : forall t0 z0 w0, exists q v, sitnikov e q v /\ height q t0 = z0 /\ speed v t0 = w0).
{ intros t0 z0 w0. destruct (start e He (U t0) z0 w0) as (z & w & H & E1 & E2). destruct (of_u e He z w U HU H) as (q & v & S & A & B). exists q, v. split; [exact S|]. now rewrite A, B. }
assert (Un : forall t0 q v q' v', sitnikov e q v -> sitnikov e q' v' -> height q t0 = height q' t0 -> speed v t0 = speed v' t0 -> forall t, height q t = height q' t).
{ intros t0 q v q' v' S S' E1 E2 t. assert (T := same e He _ _ _ _ (U t0) (to_u e He q v S) (to_u e He q' v' S')). cbv beta in T. rewrite !HU in T. specialize (T E1 E2 (U t)). rewrite !HU in T. apply T. }
assert (Ne : forall q v, sitnikov e q v -> oscillatory (height q) -> forall t0 a, 0 < a -> exists z1 w1 d, Rabs (z1-height q t0) < a /\ Rabs (w1-speed v t0) < a /\ 0 < d /\
     forall q' v', sitnikov e q' v' -> Rabs (height q' t0-z1) < d -> Rabs (speed v' t0-w1) < d -> escapes (height q')) by (intros q v S [F _] t0 a ap; now apply (near_boomerang e He U HU q v t0 a S F)).
split; [exact St|split; [exact Un|split; [exact Ne|split]]].
- (* nowhere dense *)
  intros t0 x y r rp. destruct (classic (exists a b, Rabs (a-x) < r /\ Rabs (b-y) < r /\ exists q v, sitnikov e q v /\ height q t0 = a /\ speed v t0 = b /\ oscillatory (height q))) as [(a & b & A & B & q & v & S & E1 & E2 & Os)|N].
  + set (g := Rmin (r-Rabs (a-x)) (r-Rabs (b-y))). assert (gp : 0 < g) by (apply Rmin_glb_lt; lra). assert (g1 := Rmin_l (r-Rabs (a-x)) (r-Rabs (b-y))). assert (g2 := Rmin_r (r-Rabs (a-x)) (r-Rabs (b-y))). fold g in g1, g2.
    destruct (Ne q v S Os t0 (g/2) ltac:(lra)) as (z1 & w1 & d & D1 & D2 & dp & D). rewrite E1 in D1. rewrite E2 in D2. exists z1, w1, (Rmin d (g/2)). split; [apply Rmin_glb_lt; lra|]. intros a' b' A' B'. assert (M1 := Rmin_l d (g/2)). assert (M2 := Rmin_r d (g/2)).
    split; [replace (a'-x) with ((a'-z1)+((z1-a)+(a-x))) by ring; eapply Rle_lt_trans; [apply Rabs_triang|]; assert (T := Rabs_triang (z1-a) (a-x)); lra|]. split; [replace (b'-y) with ((b'-w1)+((w1-b)+(b-y))) by ring; eapply Rle_lt_trans; [apply Rabs_triang|]; assert (T := Rabs_triang (w1-b) (b-y)); lra|].
    intros (q' & v' & S' & F1 & F2 & [_ Ne']). apply Ne'. apply (D q' v' S'); [rewrite F1|rewrite F2]; lra.
  + exists x, y, r. split; [exact rp|]. intros a b A B. split; [exact A|split; [exact B|]]. intro X. apply N. now exists a, b.
- (* uniform bound *)
  intros t0 W O C NE.
  destruct (uniform_bound e He (U t0) W O C) as (Z & B).
  { intros z w [H Wz] u Hu Th. destruct (of_u e He z w U HU H) as (q & v & S & A1 & A2). apply (NE q v S); [now rewrite A1, A2|]. apply (esc e He U HU). intro Z. destruct (thrown_far e He z w u H Th Z) as (T & _ & G). exists T. intros r Hr. rewrite A1, (Ut e He U HU). now apply G. }
  exists Z. intros q v S Wq t. assert (I : from e (U t0) W (fun u => height q (tm e u)) (fun u => speed v (tm e u))) by (split; [exact (to_u e He q v S)|cbv beta; rewrite !HU; exact Wq]). assert (X := B _ _ I (U t)). cbv beta in X. now rewrite HU in X.
Qed.
