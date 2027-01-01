(* Boomerang motions: no patch of starting points contains one.
   Abstract form of Theorem A, and its application to the Sitnikov problem. *)
Require Import Reals Lra Lia ZArith Classical.
Open Scope R_scope.

Definition cont01 (f : R -> R) := forall s, 0 <= s <= 1 -> continuity_pt f s.

(* ---------- 1. A continuous quantity that never meets a wall stays in its window ---------- *)
Lemma ivt_seg : forall (f : R -> R) (c y : R), 0 <= c <= 1 -> cont01 f ->
  (f 0 <= y <= f c \/ f c <= y <= f 0) -> exists s, 0 <= s <= c /\ f s = y.
Proof.
  intros f c y Hc Hf H.
  destruct (Req_dec c 0) as [->|Hn]. { exists 0. split; [lra|destruct H; lra]. }
  assert (Hlt : 0 < c) by lra.
  destruct H as [H|H].
  - destruct (Req_dec (f 0) y) as [E|E]. { exists 0; split; [lra|assumption]. }
    destruct (Req_dec (f c) y) as [E'|E']. { exists c; split; [lra|assumption]. }
    destruct (Ranalysis5.IVT_interv (fun s => f s - y) 0 c) as [s [Hs Hs']]; try lra.
    + intros a Ha. apply continuity_pt_minus; [apply Hf; lra|apply continuity_pt_const; intros u v; reflexivity].
    + exists s. split; lra.
  - destruct (Req_dec (f 0) y) as [E|E]. { exists 0; split; [lra|assumption]. }
    destruct (Req_dec (f c) y) as [E'|E']. { exists c; split; [lra|assumption]. }
    destruct (Ranalysis5.IVT_interv (fun s => y - f s) 0 c) as [s [Hs Hs']]; try lra.
    + intros a Ha. apply continuity_pt_minus; [apply continuity_pt_const; intros u v; reflexivity|apply Hf; lra].
    + exists s. split; lra.
Qed.

Lemma window : forall (f : R -> R) (a c : R), 0 <= c <= 1 -> cont01 f ->
  (forall s k, 0 <= s <= c -> f s <> IZR k + a) -> Rabs (f c - f 0) < 1.
Proof.
  intros f a c Hc Hf Hw.
  destruct (archimed (f 0 - a)) as [H1 H2]. set (k := up (f 0 - a)) in *.
  assert (H3 : f 0 <> IZR (k - 1) + a) by (apply Hw; lra).
  rewrite minus_IZR in H3.
  assert (L : IZR k - 1 + a < f 0 < IZR k + a) by lra.
  assert (U : f c < IZR k + a).
  { destruct (Rlt_le_dec (f c) (IZR k + a)) as [h|h]; [exact h|exfalso].
    destruct (ivt_seg f c (IZR k + a) Hc Hf) as [s [Hs Es]]; [left; lra|].
    exact (Hw s k Hs Es). }
  assert (V : IZR k - 1 + a < f c).
  { destruct (Rlt_le_dec (IZR k - 1 + a) (f c)) as [h|h]; [exact h|exfalso].
    destruct (ivt_seg f c (IZR (k-1) + a) Hc Hf) as [s [Hs Es]]; [right; rewrite minus_IZR; lra|].
    exact (Hw s (k-1)%Z Hs Es). }
  apply Rabs_def1; lra.
Qed.

(* first time at which a continuous function is <= y *)
Lemma first_time : forall (g : R -> R) (s1 y : R), 0 <= s1 <= 1 -> cont01 g -> g 0 > y -> g s1 <= y ->
  exists c, 0 <= c <= s1 /\ g c <= y /\ forall s, 0 <= s < c -> g s > y.
Proof.
  intros g s1 y Hs1 Hg H0 H1.
  set (E := fun x => 0 <= x <= s1 /\ forall s, 0 <= s <= x -> g s > y).
  assert (Eb : bound E) by (exists s1; intros x [Hx _]; lra).
  assert (En : exists x, E x). { exists 0. split; [lra|intros s Hs; replace s with 0 by lra; exact H0]. }
  destruct (completeness E Eb En) as [c [Hub Hlub]].
  assert (Hc0 : 0 <= c). { apply Hub. split; [lra|intros s Hs; replace s with 0 by lra; exact H0]. }
  assert (Hc1 : c <= s1) by (apply Hlub; intros x [Hx _]; lra).
  assert (Hbefore : forall s, 0 <= s < c -> g s > y).
  { intros s Hs. destruct (Rlt_le_dec y (g s)) as [h|h]; [exact h|exfalso].
    assert (is_upper_bound E s). { intros x [Hx Hx']. destruct (Rle_dec x s); [assumption|exfalso]. assert (g s > y) by (apply Hx'; lra). lra. }
    specialize (Hlub s H). lra. }
  exists c. split; [lra|split; [|exact Hbefore]].
  destruct (Rle_lt_dec (g c) y) as [h|h]; [exact h|exfalso].
  assert (Hcs : c < s1). { destruct (Req_dec c s1) as [->|]; lra. }
  destruct (Hg c ltac:(lra) (g c - y) ltac:(lra)) as [d [Hd Hd']].
  assert (Ex : E (Rmin s1 (c + d / 2))).
  { split.
    - split; [apply Rmin_glb; lra|apply Rmin_l].
    - intros s Hs. destruct (Rlt_le_dec s c) as [q|q]; [apply Hbefore; lra|].
      destruct (Req_dec s c) as [->|q']; [exact h|].
      assert (B : Rabs (g s - g c) < g c - y).
      { apply (Hd' s). split; [split; [exact I|lra]|]. simpl. unfold R_dist.
        assert (Rmin s1 (c + d / 2) <= c + d / 2) by apply Rmin_r. rewrite Rabs_right; lra. }
      apply Rabs_def2 in B. lra. }
  specialize (Hub _ Ex).
  assert (c < Rmin s1 (c + d / 2)) by (apply Rmin_glb_lt; lra). lra.
Qed.

(* ---------- 2. Along a path of starting points, a long trip keeps its length up to 2 periods ---------- *)
Theorem trip_rigid : forall (t0 t1 : R -> R) (a b A0 : R),
  cont01 t0 -> cont01 t1 ->
  (forall s k, 0 <= s <= 1 -> t1 s - t0 s > A0 -> t0 s <> IZR k + a) ->
  (forall s k, 0 <= s <= 1 -> t1 s - t0 s > A0 -> t1 s <> IZR k + b) ->
  t1 0 - t0 0 > A0 + 2 ->
  forall s, 0 <= s <= 1 -> t1 s - t0 s > t1 0 - t0 0 - 2.
Proof.
  intros t0 t1 a b A0 C0 C1 W0 W1 H0 s1 Hs1.
  destruct (Rlt_le_dec (t1 0 - t0 0 - 2) (t1 s1 - t0 s1)) as [h|h]; [exact h|exfalso].
  assert (Cg : cont01 (fun s => t1 s - t0 s)).
  { intros s Hs. apply continuity_pt_minus; [apply C1|apply C0]; exact Hs. }
  destruct (first_time _ s1 (t1 0 - t0 0 - 2) Hs1 Cg ltac:(cbv beta; lra) h) as [c [Hc [Hc1 Hc2]]].
  cbv beta in Hc1, Hc2.
  (* before c the trip is > A-2 > A0, so the walls act; at c itself by continuity *)
  assert (Long : forall s, 0 <= s <= c -> t1 s - t0 s > A0).
  { intros s [Hs Hs2]. destruct Hs2 as [Hq|Hq]; [specialize (Hc2 s (conj Hs Hq)); lra|subst s].
    destruct (Rlt_le_dec A0 (t1 c - t0 c)) as [k|k]; [exact k|exfalso].
    destruct (Req_dec c 0) as [->|nz]; [lra|].
    assert (cp : 0 < c) by (destruct Hc as [[h1|h1] _]; [exact h1|congruence]).
    destruct (Cg c ltac:(lra) (t1 0 - t0 0 - 2 - (t1 c - t0 c)) ltac:(lra)) as [d [Hd Hd']].
    set (s := Rmax 0 (c - d / 2)).
    assert (S1 : 0 <= s < c) by (unfold s; split; [apply Rmax_l|apply Rmax_lub_lt; lra]).
    assert (B : Rabs ((t1 s - t0 s) - (t1 c - t0 c)) < t1 0 - t0 0 - 2 - (t1 c - t0 c)).
    { apply (Hd' s). split; [split; [exact I|lra]|]. simpl. unfold R_dist.
      assert (c - d / 2 <= s) by apply Rmax_r. rewrite Rabs_left; lra. }
    apply Rabs_def2 in B. specialize (Hc2 s S1). lra. }
  assert (P0 : Rabs (t0 c - t0 0) < 1).
  { apply (window t0 a c); [lra|exact C0|]. intros s k Hs. apply W0; [lra|apply Long; exact Hs]. }
  assert (P1 : Rabs (t1 c - t1 0) < 1).
  { apply (window t1 b c); [lra|exact C1|]. intros s k Hs. apply W1; [lra|apply Long; exact Hs]. }
  apply Rabs_def2 in P0. apply Rabs_def2 in P1. lra.
Qed.

(* ---------- 3. Theorem A, abstract form ---------- *)
Section Patch.
  Variable X : Type.                       (* points of the section z = 0 *)
  Variable phi : X -> X.                   (* next crossing *)
  Variable D0 : X -> Prop.                 (* the starts that come back at least once *)
  Variable tm : nat -> X -> R.             (* time of the n-th crossing, in periods of the pair *)
  Fixpoint it (n : nat) (x : X) : X := match n with O => x | S m => phi (it m x) end.
  Definition trip (n : nat) (x : X) : R := tm (S n) x - tm n x.
  Definition K (x : X) : Prop := forall n, D0 (it n x).       (* never escapes *)

  (* walls: after the first j returns, a trip longer than A0 never starts at phase a, never ends at phase b *)
  Variables (j : nat) (a b A0 : R).
  Hypothesis wall_dep : forall x n k, K x -> (j < n)%nat -> trip n x > A0 -> tm n x <> IZR k + a.
  Hypothesis wall_arr : forall x n k, K x -> (j < n)%nat -> trip n x > A0 -> tm (S n) x <> IZR k + b.

  (* area: monotone, preserved by phi on sets of starts that come back; long trips have small area *)
  Variable area : (X -> Prop) -> R.
  Hypothesis area_mono : forall P Q : X -> Prop, (forall x, P x -> Q x) -> area P <= area Q.
  Definition image (n : nat) (B : X -> Prop) : X -> Prop := fun y => exists x, B x /\ y = it n x.
  Hypothesis area_inv : forall B n, (forall x, B x -> K x) -> area (image n B) = area B.
  Variable T : X -> R.                     (* length of the next trip *)
  Hypothesis T_trip : forall x n, K x -> trip n x = T (it n x).
  Hypothesis long_small : forall eps, eps > 0 -> exists A, area (fun x => D0 x /\ T x > A) < eps.

  (* a patch: any two of its points are joined by a path of the patch along which all crossing times are continuous *)
  Definition patch (B : X -> Prop) : Prop :=
    forall x y, B x -> B y -> exists g : R -> X,
      g 0 = x /\ g 1 = y /\ (forall s, 0 <= s <= 1 -> B (g s)) /\ forall n, cont01 (fun s => tm n (g s)).

  Theorem same_trip : forall B x y n, patch B -> (forall z, B z -> K z) -> B x -> B y -> (j < n)%nat ->
    trip n x > A0 + 2 -> trip n y > trip n x - 2.
  Proof.
    intros B x y n HB HK Bx By Hn Hx.
    destruct (HB x y Bx By) as [g [G0 [G1 [GB Gc]]]].
    assert (H := trip_rigid (fun s => tm n (g s)) (fun s => tm (S n) (g s)) a b A0 (Gc n) (Gc (S n))).
    cbv beta in H. rewrite G0 in H. unfold trip in *. rewrite <- G1. apply H; try lra.
    - intros s k Hs L. apply wall_dep; auto.
    - intros s k Hs L. apply wall_arr; auto.
  Qed.

  Theorem no_boomerang_patch : forall B, patch B -> (forall z, B z -> K z) -> area B > 0 ->
    exists M, forall x n, B x -> (j < n)%nat -> trip n x <= M.
  Proof.
    intros B HB HK Ha. destruct (long_small (area B) Ha) as [A HA].
    exists (Rmax (A0 + 2) (A + 2)). intros x n Bx Hn.
    destruct (Rle_lt_dec (trip n x) (Rmax (A0 + 2) (A + 2))) as [h|h]; [exact h|exfalso].
    assert (H1 : trip n x > A0 + 2) by (eapply Rle_lt_trans; [apply Rmax_l|exact h]).
    assert (H2 : trip n x > A + 2) by (eapply Rle_lt_trans; [apply Rmax_r|exact h]).
    assert (Sub : area (image n B) <= area (fun p => D0 p /\ T p > A)).
    { apply area_mono. intros p [y [By ->]]. split; [apply HK; exact By|].
      rewrite <- T_trip by (apply HK; exact By).
      assert (trip n y > trip n x - 2) by (apply (same_trip B x y n); assumption). lra. }
    rewrite area_inv in Sub by exact HK. lra.
  Qed.

  (* a start whose trips are unbounded lies in no patch of positive area: every such patch around it contains an escape *)
  Definition boomerang (x : X) : Prop := K x /\ forall M, exists n, (j < n)%nat /\ trip n x > M.

  Corollary boomerang_near_escape : forall B x, patch B -> area B > 0 -> B x -> boomerang x ->
    ~ (forall z, B z -> K z).
  Proof.
    intros B x HB Ha Bx [_ Hub] HK. destruct (no_boomerang_patch B HB HK Ha) as [M HM].
    destruct (Hub M) as [n [Hn Hn']]. specialize (HM x n Bx Hn). lra.
  Qed.
End Patch.

(* ---------- 4. The Sitnikov problem: where the two walls come from ---------- *)
Section Sitnikov.
  (* a point (v,t): speed v > 0 and time t (in periods) of a crossing of the plane z = 0 *)
  Variable vstar : R -> R.                                     (* escape speed *)
  Hypothesis vstar_per : forall t k, vstar (t + IZR k) = vstar t.
  Variable T : R * R -> R.
  Variable phi : R * R -> R * R.
  Definition D0 (p : R * R) := 0 < fst p < vstar (snd p).
  Definition D1 (p : R * R) := 0 < fst p < vstar (- snd p).
  Hypothesis phi_time : forall p, D0 p -> snd (phi p) = snd p + T p.
  Hypothesis phi_img : forall p, D0 p -> D1 (phi p).
  Hypothesis T_per : forall v t k, T (v, t + IZR k) = T (v, t).
  Hypothesis T_rev : forall p, D0 p -> T (fst (phi p), - snd (phi p)) = T p.   (* time reversal *)
  (* below any speed smaller than the escape speed, the trips at a given phase are bounded *)
  Hypothesis T_bd : forall t v1, v1 < vstar t -> exists A, forall v, 0 < v <= v1 -> T (v, t) <= A.
  (* the lemma on the pair: the escape speed is not an even function of time *)
  Variable ta : R.
  Hypothesis uneven : vstar (- ta) < vstar ta.

  Notation itn := (it (R * R) phi).
  Definition tim (n : nat) (p : R * R) := snd (itn n p).
  Notation KK := (K (R * R) phi D0).

  Lemma walls_exist : exists A0, 
     (forall x n k, KK x -> (0 < n)%nat -> trip (R * R) tim n x > A0 -> tim n x <> IZR k + ta) /\
     (forall x n k, KK x -> (0 < n)%nat -> trip (R * R) tim n x > A0 -> tim (S n) x <> IZR k + - ta).
  Proof.
    destruct (T_bd ta (vstar (- ta)) uneven) as [A HA]. exists A. split.
    - intros x n k Hx Hn L E. destruct n as [|m]; [lia|].
      assert (D : D0 (itn m x)) by apply Hx. assert (I := phi_img _ D).
      change (phi (itn m x)) with (itn (S m) x) in I.
      unfold trip, tim in L. simpl it in L. rewrite (phi_time (phi (itn m x))) in L by exact (Hx (S m)).
      unfold tim in E. simpl it in E. simpl it in I. destruct (phi (itn m x)) as [v t]. unfold D1 in I. simpl in *.
      subst t. rewrite Rplus_comm in L. rewrite (Rplus_comm (IZR k) ta) in L. rewrite T_per in L.
      replace (- (IZR k + ta)) with (- ta + IZR (- k)) in I by (rewrite opp_IZR; lra). rewrite vstar_per in I.
      assert (T (v, ta) <= A) by (apply HA; lra). lra.
    - intros x n k Hx Hn L E. 
      assert (D : D0 (itn n x)) by apply Hx. assert (R1 := T_rev _ D). assert (D' : D0 (itn (S n) x)) by apply Hx.
      unfold trip, tim in L. simpl it in L. rewrite (phi_time (itn n x)) in L by exact D.
      unfold tim in E. simpl it in E, D'. destruct (phi (itn n x)) as [v t]. unfold D0 in D'. simpl in *.
      subst t. replace (- (IZR k + - ta)) with (ta + IZR (- k)) in R1 by (rewrite opp_IZR; lra). rewrite T_per in R1.
      replace (IZR k + - ta) with (- ta + IZR k) in D' by lra. rewrite vstar_per in D'.
      assert (T (v, ta) <= A) by (apply HA; lra). lra.
  Qed.

  (* area on the section, trips longer than A, and patches, as in the abstract part *)
  Variable area : (R * R -> Prop) -> R.
  Hypothesis area_mono : forall P Q : R * R -> Prop, (forall x, P x -> Q x) -> area P <= area Q.
  Hypothesis area_inv : forall B n, (forall x, B x -> KK x) -> area (image (R * R) phi n B) = area B.
  Hypothesis long_small : forall eps, eps > 0 -> exists A, area (fun x => D0 x /\ T x > A) < eps.

  Theorem sitnikov_patch : forall B, patch (R * R) tim B -> (forall p, B p -> KK p) -> area B > 0 ->
    exists M, forall p n, B p -> (0 < n)%nat -> trip (R * R) tim n p <= M.
  Proof.
    intros B HB HK Ha. destruct walls_exist as [A0 [W1 W2]].
    assert (TT : forall x n, KK x -> trip (R * R) tim n x = T (itn n x)).
    { intros x n Hx. unfold trip, tim. simpl it. rewrite phi_time by apply Hx. lra. }
    exact (no_boomerang_patch (R * R) phi D0 tim 0%nat ta (- ta) A0 W1 W2 area area_mono area_inv T TT long_small B HB HK Ha).
  Qed.

  (* every patch around a boomerang contains a start which escapes *)
  Theorem sitnikov_boomerang : forall B p, patch (R * R) tim B -> area B > 0 -> B p ->
    boomerang (R * R) phi D0 tim 0%nat p -> exists q, B q /\ ~ KK q.
  Proof.
    intros B p HB Ha Bp [_ Hub].
    destruct (classic (exists q, B q /\ ~ KK q)) as [h|h]; [exact h|exfalso].
    assert (HK : forall q, B q -> KK q).
    { intros q Bq. destruct (classic (KK q)) as [k|k]; [exact k|]. exfalso. apply h. exists q. split; assumption. }
    destruct (sitnikov_patch B HB HK Ha) as [M HM]. destruct (Hub M) as [n [Hn Hn']]. specialize (HM p n Bp Hn). lra.
  Qed.
End Sitnikov.

(* ---------- 5. Of two bodies launched together from the plane, the faster stays ahead ---------- *)
Section Ahead.
  Variables (r z1 z2 w1 w2 : R -> R) (tau : R).
  Hypothesis Htau : 0 < tau.
  Hypothesis Hr : forall t, 0 < r t.
  Definition pull (z rho : R) := / ((z * z + rho * rho) * sqrt (z * z + rho * rho)).
  Hypothesis Dz1 : forall t, 0 <= t <= tau -> derivable_pt_lim z1 t (w1 t).
  Hypothesis Dz2 : forall t, 0 <= t <= tau -> derivable_pt_lim z2 t (w2 t).
  Hypothesis Dw1 : forall t, 0 <= t <= tau -> derivable_pt_lim w1 t (- z1 t * pull (z1 t) (r t)).
  Hypothesis Dw2 : forall t, 0 <= t <= tau -> derivable_pt_lim w2 t (- z2 t * pull (z2 t) (r t)).
  Hypothesis start1 : z1 0 = 0.  Hypothesis start2 : z2 0 = 0.
  Hypothesis faster : w1 0 < w2 0.
  Hypothesis up1 : forall t, 0 < t <= tau -> 0 < z1 t.

  Lemma pull_decr : forall a b rho, 0 < rho -> 0 < a < b -> pull b rho < pull a rho.
  Proof.
    intros a b rho Hrho Hab. unfold pull.
    assert (P : 0 < a * a + rho * rho) by nra. assert (Q : a * a + rho * rho < b * b + rho * rho) by nra.
    assert (S1 : 0 < sqrt (a * a + rho * rho)) by (apply sqrt_lt_R0; exact P).
    assert (S2 : sqrt (a * a + rho * rho) < sqrt (b * b + rho * rho)) by (apply sqrt_lt_1; lra).
    apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; apply Rmult_lt_0_compat; lra|].
    apply Rmult_gt_0_lt_compat; lra.
  Qed.

  Let W (t : R) := z1 t * w2 t - z2 t * w1 t.
  Lemma DW : forall t, 0 <= t <= tau -> derivable_pt_lim W t (z1 t * z2 t * (pull (z1 t) (r t) - pull (z2 t) (r t))).
  Proof.
    intros t Ht. unfold W.
    replace (z1 t * z2 t * (pull (z1 t) (r t) - pull (z2 t) (r t))) with
      ((w1 t * w2 t + z1 t * (- z2 t * pull (z2 t) (r t))) - (w2 t * w1 t + z2 t * (- z1 t * pull (z1 t) (r t)))) by ring.
    apply derivable_pt_lim_minus; apply derivable_pt_lim_mult; auto.
  Qed.

  (* a function with positive derivative at 0 and value 0 there is positive just after 0 *)
  Lemma start_up : exists d, 0 < d /\ forall t, 0 < t < d -> z1 t < z2 t.
  Proof.
    assert (D : derivable_pt_lim (fun t => z2 t - z1 t) 0 (w2 0 - w1 0)) by (apply derivable_pt_lim_minus; [apply Dz2|apply Dz1]; lra).
    destruct (D ((w2 0 - w1 0) / 2) ltac:(lra)) as [d Hd]. exists d. split; [apply cond_pos|].
    intros t Ht. specialize (Hd t ltac:(lra) ltac:(rewrite Rabs_right; lra)).
    rewrite Rplus_0_l, start1, start2 in Hd. apply Rabs_def2 in Hd. destruct Hd as [_ Hd].
    assert (Q : (z2 t - z1 t - (0 - 0)) / t > (w2 0 - w1 0) / 2) by lra.
    assert (z2 t - z1 t - (0 - 0) = (z2 t - z1 t - (0 - 0)) / t * t) by (field; lra). nra.
  Qed.

  Theorem faster_stays_ahead : forall t, 0 < t <= tau -> z1 t < z2 t.
  Proof.
    destruct start_up as [d [Hd Hd']].
    intros s1 Hs1. destruct (Rlt_le_dec (z1 s1) (z2 s1)) as [h|h]; [exact h|exfalso].
    (* c : supremum of the times up to which z1 < z2 *)
    set (E := fun x => 0 <= x <= s1 /\ forall s, 0 < s <= x -> z1 s < z2 s).
    assert (Eb : bound E) by (exists s1; intros x [Hx _]; lra).
    assert (E0 : E 0) by (split; [lra|intros s Hs; lra]).
    destruct (completeness E Eb (ex_intro _ 0 E0)) as [c [Hub Hlub]].
    assert (Hc1 : c <= s1) by (apply Hlub; intros x [Hx _]; lra).
    assert (Hcd : 0 < c).
    { assert (M : E (Rmin s1 (d / 2))).
      { split; [split; [apply Rmin_glb; lra|apply Rmin_l]|]. intros s Hs. apply Hd'.
        assert (Rmin s1 (d / 2) <= d / 2) by apply Rmin_r. lra. }
      apply Hub in M. assert (0 < Rmin s1 (d / 2)) by (apply Rmin_glb_lt; lra). lra. }
    assert (Hbefore : forall s, 0 < s < c -> z1 s < z2 s).
    { intros s Hs. destruct (Rlt_le_dec (z1 s) (z2 s)) as [k|k]; [exact k|exfalso].
      assert (is_upper_bound E s). { intros x [Hx Hx']. destruct (Rle_dec x s); [assumption|exfalso].
        assert (z1 s < z2 s) by (apply Hx'; lra). lra. }
      specialize (Hlub s H). lra. }
    assert (C : forall f f', derivable_pt_lim f c f' -> continuity_pt f c)
      by (intros f f' H; apply derivable_continuous_pt; exists f'; exact H).
    assert (Cd : continuity_pt (fun t => z2 t - z1 t) c).
    { apply continuity_pt_minus; eapply C; [apply Dz2|apply Dz1]; lra. }
    assert (Eq : z2 c - z1 c = 0).
    { destruct (Rtotal_order (z2 c - z1 c) 0) as [k|[k|k]]; [exfalso|exact k|exfalso].
      - destruct (Cd (- (z2 c - z1 c)) ltac:(lra)) as [e [He He']]. set (s := Rmax (c / 2) (c - e / 2)).
        assert (S1 : 0 < s < c) by (unfold s; split; [eapply Rlt_le_trans; [|apply Rmax_l]; lra|apply Rmax_lub_lt; lra]).
        assert (B : Rabs ((z2 s - z1 s) - (z2 c - z1 c)) < - (z2 c - z1 c)).
        { apply (He' s). split; [split; [exact I|lra]|]. simpl. unfold R_dist.
          assert (c - e / 2 <= s) by apply Rmax_r. rewrite Rabs_left; lra. }
        apply Rabs_def2 in B. specialize (Hbefore s S1). lra.
      - assert (Hcs : c < s1). { destruct (Req_dec c s1) as [->|]; lra. }
        destruct (Cd (z2 c - z1 c) ltac:(lra)) as [e [He He']].
        assert (Ex : E (Rmin s1 (c + e / 2))).
        { split; [split; [apply Rmin_glb; lra|apply Rmin_l]|]. intros s Hs.
          destruct (Rlt_le_dec s c) as [q|q]; [apply Hbefore; lra|]. destruct (Req_dec s c) as [->|q']; [lra|].
          assert (B : Rabs ((z2 s - z1 s) - (z2 c - z1 c)) < z2 c - z1 c).
          { apply (He' s). split; [split; [exact I|lra]|]. simpl. unfold R_dist.
            assert (Rmin s1 (c + e / 2) <= c + e / 2) by apply Rmin_r. rewrite Rabs_right; lra. }
          apply Rabs_def2 in B. lra. }
        specialize (Hub _ Ex). assert (c < Rmin s1 (c + e / 2)) by (apply Rmin_glb_lt; lra). lra. }
    (* W(c) > 0 by the mean value theorem *)
    destruct (MVT_cor2 W (fun t => z1 t * z2 t * (pull (z1 t) (r t) - pull (z2 t) (r t))) 0 c Hcd) as [x [Hx1 Hx2]].
    { intros t Ht. apply DW. lra. }
    assert (W0 : W 0 = 0) by (unfold W; rewrite start1, start2; ring).
    assert (Wc : W c > 0).
    { rewrite W0 in Hx1. assert (A1 : 0 < z1 x) by (apply up1; lra). assert (A2 : z1 x < z2 x) by (apply Hbefore; lra).
      assert (A3 := pull_decr (z1 x) (z2 x) (r x) (Hr x) (conj A1 A2)).
      assert (0 < z1 x * z2 x * (pull (z1 x) (r x) - pull (z2 x) (r x))) by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat|]; lra).
      nra. }
    assert (Zc : 0 < z1 c) by (apply up1; lra).
    assert (S : w1 c < w2 c). { unfold W in Wc. replace (z2 c) with (z1 c) in Wc by lra. nra. }
    (* but z2 - z1 decreases to 0 at c *)
    assert (D : derivable_pt_lim (fun t => z2 t - z1 t) c (w2 c - w1 c)) by (apply derivable_pt_lim_minus; [apply Dz2|apply Dz1]; lra).
    destruct (D ((w2 c - w1 c) / 2) ltac:(lra)) as [e He]. assert (Hep := cond_pos e).
    set (k := - Rmin (c / 2) (e / 2)).
    assert (K0 : 0 < Rmin (c / 2) (e / 2)) by (apply Rmin_glb_lt; lra).
    assert (K1 : Rmin (c / 2) (e / 2) <= c / 2) by apply Rmin_l. assert (K2 : Rmin (c / 2) (e / 2) <= e / 2) by apply Rmin_r.
    specialize (He k ltac:(unfold k; lra) ltac:(unfold k; rewrite Rabs_left; lra)).
    rewrite Eq in He. apply Rabs_def2 in He. destruct He as [_ He].
    assert (Q : z1 (c + k) < z2 (c + k)) by (apply Hbefore; unfold k; lra).
    assert (F : z2 (c + k) - z1 (c + k) - 0 = (z2 (c + k) - z1 (c + k) - 0) / k * k) by (field; unfold k; lra).
    assert (k < 0) by (unfold k; lra). nra.
  Qed.
End Ahead.
Print Assumptions sitnikov_boomerang.
Print Assumptions faster_stays_ahead.
