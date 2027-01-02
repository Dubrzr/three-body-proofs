(* From the regular equations to Newton's equations : reading the curve with its own clock. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Run Rev Open Curve Exist Limit Uniq Alg Grow Phys Flight Atom. Require Motion. Open Scope R_scope.

Lemma cont_eps (f : R -> R) t : (forall eps, 0 < eps -> exists d, 0 < d /\ forall s, Rabs (s-t) < d -> Rabs (f s - f t) < eps) -> continuous f t.
Proof. intros H. apply filterlim_locally. intros eps. destruct (H eps (cond_pos eps)) as (d & dp & Hd). exists (mkposreal d dp). intros s Hs. apply Hd. exact Hs. Qed.

Section Clock.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Notation Fo := (Motion.Fo e).
Definition good (z : R -> nat -> R) A B := Sol z A B /\ (forall u, A < u < B -> inv (z u)) /\ (forall u, A < u < B -> 0 < z u 6%nat).
Lemma good_sub z A B A' B' : A <= A' -> B' <= B -> good z A B -> good z A' B'.
Proof. intros a b (S & I & P). split; [exact (sol_inc 8 (V e) z A B A' B' a b S)|]. split; intros u Hu; [apply I|apply P]; lra. Qed.
Lemma g7 z A B u : good z A B -> A < u < B -> is_derive (fun u => z u 7%nat) u (kk (z u)).
Proof. intros (S & _) Hu. exact (dt e z A B u S Hu). Qed.
Lemma kk_pos z A B u : good z A B -> A < u < B -> 0 <= kk (z u).
Proof. intros (_ & _ & P) Hu. unfold kk. assert (p := P u Hu). apply Rmult_le_pos; [apply Rmult_le_pos; [lra|apply pow_le; lra]|apply pow2_ge_0]. Qed.
Lemma clock_le z A B u v : good z A B -> A < u -> u <= v -> v < B -> z u 7%nat <= z v 7%nat.
Proof. intros G a b c. apply (incr (fun u => z u 7%nat) (fun u => kk (z u)) u v b); [intros w Hw; apply (g7 z A B w G); lra|intros w Hw; apply (der_cont _ _ _ (g7 z A B w G ltac:(lra)))|intros w Hw; apply (kk_pos z A B w G); lra]. Qed.
Lemma off1 z A B m : good z A B -> A < m < B -> z m 0%nat = 0 -> exists d, 0 < d /\ forall u, m < u < m+d -> z u 0%nat <> 0.
Proof.
intros (S & I & P) Hm Z. assert (D1 := dX1 e z A B m S Hm). destruct (I m Hm) as (i1 & i2 & _). rewrite Z in D1, i1, i2. assert (X2 : z m 1%nat^2 = 1) by lra. assert (W : z m 2%nat^2 = 2) by lra.
assert (E : z m 1%nat*(z m 1%nat^3*z m 2%nat - 0^3*z m 3%nat) = z m 2%nat) by (transitivity ((z m 1%nat^2)^2*z m 2%nat); [ring|rewrite X2; ring]). rewrite E in D1.
destruct (Rtotal_order (z m 2%nat) 0) as [L|[L|L]]; [|rewrite L in W; lra|].
- assert (D2 := is_derive_opp _ _ _ D1). destruct (der_pos (fun u => opp (z u 0%nat)) m _ D2) as (d & dp & Hd); [unfold opp; simpl; lra|unfold opp; simpl; rewrite Z; ring|]. exists d. split; [exact dp|]. intros u Hu. specialize (Hd u Hu). unfold opp in Hd; simpl in Hd. lra.
- destruct (der_pos (fun u => z u 0%nat) m _ D1 L Z) as (d & dp & Hd). exists d. split; [exact dp|]. intros u Hu. specialize (Hd u Hu). cbv beta in Hd. lra.
Qed.
Lemma good_exch z A B : good z A B -> good (fun u => exch (z u)) A B.
Proof. intros (S & I & P). split; [exact (exch_sol e z A B S)|]. split; intros u Hu; [apply exch_inv; now apply I|exact (P u Hu)]. Qed.
Lemma off2 z A B m : good z A B -> A < m < B -> z m 1%nat = 0 -> exists d, 0 < d /\ forall u, m < u < m+d -> z u 1%nat <> 0.
Proof. intros G Hm Z. exact (off1 (fun u => exch (z u)) A B m (good_exch z A B G) Hm Z). Qed.
Lemma good_cont z A B i u : good z A B -> A < u < B -> (i < 8)%nat -> continuous (fun u => z u i) u.
Proof. intros (S & _) Hu Hi. exact (sol_cont 8 (V e) z A B i u S Hu Hi). Qed.
Lemma not0_near (f : R -> R) m : continuous f m -> f m <> 0 -> exists d, 0 < d /\ forall u, Rabs (u-m) < d -> f u <> 0.
Proof.
intros C N. destruct (Rtotal_order (f m) 0) as [L|[L|L]]; [|contradiction|].
- destruct (cont_pos (fun u => - f u) m (continuous_opp f m C) ltac:(lra)) as (d & dp & Hd). exists d. split; [exact dp|]. intros u Hu. specialize (Hd u Hu). cbv beta in Hd. lra.
- destruct (cont_pos f m C L) as (d & dp & Hd). exists d. split; [exact dp|]. intros u Hu. specialize (Hd u Hu). lra.
Qed.
Lemma clock_lt z A B u v : good z A B -> A < u -> u < v -> v < B -> z u 7%nat < z v 7%nat.
Proof.
intros G a b c. destruct (Rlt_le_dec (z u 7%nat) (z v 7%nat)) as [L|L]; [exact L|exfalso]. set (m := (u+v)/2). assert (Hm : u < m < v) by (unfold m; lra).
assert (K : forall w, u < w < v -> kk (z w) = 0).
{ intros w Hw. assert (Cst : forall s, u < s < v -> z s 7%nat = z w 7%nat). { intros s Hs. assert (q1 := clock_le z A B u s G a ltac:(lra) ltac:(lra)). assert (q2 := clock_le z A B s v G ltac:(lra) ltac:(lra) c). assert (q3 := clock_le z A B u w G a ltac:(lra) ltac:(lra)). assert (q4 := clock_le z A B w v G ltac:(lra) ltac:(lra) c). lra. }
  assert (D1 := g7 z A B w G ltac:(lra)). assert (D0 : is_derive (fun u => z u 7%nat) w 0).
  { apply (is_derive_ext_loc (fun _ => z w 7%nat)); [|apply @is_derive_const]. assert (hp : 0 < Rmin (w-u) (v-w)) by (apply Rmin_pos; lra). exists (mkposreal _ hp). intros s Hs. symmetry. apply Cst. assert (h1 := Rmin_l (w-u) (v-w)). assert (h2 := Rmin_r (w-u) (v-w)). assert (H : Rabs (s-w) < Rmin (w-u) (v-w)) by exact Hs. apply Rabs_def2 in H. lra. }
  rewrite <- (is_derive_unique _ _ _ D1). exact (is_derive_unique _ _ _ D0). }
destruct G as (S & I & P). assert (G : good z A B) by (split; [exact S|split; [exact I|exact P]]).
assert (K' : forall w, u < w < v -> z w 0%nat = 0 \/ z w 1%nat = 0).
{ intros w Hw. specialize (K w Hw). assert (p := P w ltac:(lra)). unfold kk in K. assert (p3 : 0 < z w 6%nat^3) by (now apply pow_lt). apply Rmult_integral. destruct (Req_dec (z w 0%nat*z w 1%nat) 0) as [E|N]; [exact E|exfalso]. assert (0 < (z w 0%nat*z w 1%nat)^2) by (now apply pow2_gt_0). assert (0 < 2*z w 6%nat^3*(z w 0%nat*z w 1%nat)^2) by (apply Rmult_lt_0_compat; lra). lra. }
destruct (I m ltac:(lra)) as (i1 & _). destruct (K' m Hm) as [Z|Z].
- destruct (off1 z A B m G ltac:(lra) Z) as (d & dp & Hd). destruct (not0_near (fun u => z u 1%nat) m (good_cont z A B 1 m G ltac:(lra) ltac:(lia))) as (d' & dp' & Hd'); [intros Z'; cbv beta in Z'; rewrite Z, Z' in i1; lra|].
  set (h := Rmin (Rmin d d') (v-m)/2). assert (h1 := Rmin_l (Rmin d d') (v-m)). assert (h2 := Rmin_r (Rmin d d') (v-m)). assert (h3 := Rmin_l d d'). assert (h4 := Rmin_r d d'). assert (hp : 0 < Rmin (Rmin d d') (v-m)) by (repeat apply Rmin_pos; lra).
  destruct (K' (m+h)) as [Q|Q]; [unfold h; lra|apply (Hd (m+h)); [unfold h; lra|exact Q]|apply (Hd' (m+h)); [rewrite Rabs_right; unfold h; lra|exact Q]].
- destruct (off2 z A B m G ltac:(lra) Z) as (d & dp & Hd). destruct (not0_near (fun u => z u 0%nat) m (good_cont z A B 0 m G ltac:(lra) ltac:(lia))) as (d' & dp' & Hd'); [intros Z'; cbv beta in Z'; rewrite Z, Z' in i1; lra|].
  set (h := Rmin (Rmin d d') (v-m)/2). assert (h1 := Rmin_l (Rmin d d') (v-m)). assert (h2 := Rmin_r (Rmin d d') (v-m)). assert (h3 := Rmin_l d d'). assert (h4 := Rmin_r d d'). assert (hp : 0 < Rmin (Rmin d d') (v-m)) by (repeat apply Rmin_pos; lra).
  destruct (K' (m+h)) as [Q|Q]; [unfold h; lra|apply (Hd' (m+h)); [rewrite Rabs_right; unfold h; lra|exact Q]|apply (Hd (m+h)); [unfold h; lra|exact Q]].
Qed.
Lemma near_time z A B u0 h : good z A B -> A < u0 < B -> 0 < h -> exists d, 0 < d /\ forall t, Rabs (t - z u0 7%nat) < d -> exists u, A < u < B /\ Rabs (u-u0) < h /\ z u 7%nat = t.
Proof.
intros G Hu hp. set (k := Rmin h (Rmin (u0-A) (B-u0))/2). assert (k1 := Rmin_l h (Rmin (u0-A) (B-u0))). assert (k2 := Rmin_r h (Rmin (u0-A) (B-u0))). assert (k3 := Rmin_l (u0-A) (B-u0)). assert (k4 := Rmin_r (u0-A) (B-u0)). assert (k5 : 0 < Rmin h (Rmin (u0-A) (B-u0))) by (repeat apply Rmin_pos; lra).
assert (K : 0 < k /\ k < h /\ k < u0-A /\ k < B-u0) by (unfold k; lra). destruct K as (kp & q1 & q2 & q3). assert (L1 := clock_lt z A B (u0-k) u0 G ltac:(lra) ltac:(lra) ltac:(lra)). assert (L2 := clock_lt z A B u0 (u0+k) G ltac:(lra) ltac:(lra) ltac:(lra)).
exists (Rmin (z u0 7%nat - z (u0-k) 7%nat) (z (u0+k) 7%nat - z u0 7%nat)). split; [apply Rmin_pos; lra|]. intros t Ht. assert (m1 := Rmin_l (z u0 7%nat - z (u0-k) 7%nat) (z (u0+k) 7%nat - z u0 7%nat)). assert (m2 := Rmin_r (z u0 7%nat - z (u0-k) 7%nat) (z (u0+k) 7%nat - z u0 7%nat)). apply Rabs_def2 in Ht.
destruct (IVT_interv (fun u => z u 7%nat - t) (u0-k) (u0+k)) as (u & Hu' & E); [intros u Hu'; apply continuity_pt_filterlim; apply (continuous_minus (fun u => z u 7%nat) (fun _ => t)); [apply (good_cont z A B 7 u G); [lra|lia]|apply continuous_const]|lra|cbv beta; lra|cbv beta; lra|].
cbv beta in E. exists u. split; [lra|]. split; [apply Rabs_def1; lra|lra].
Qed.
Lemma cl z A B u0 (f F : R -> R) : good z A B -> A < u0 < B -> (forall u, A < u < B -> f (z u 7%nat) = F u) -> continuous F u0 -> continuous f (z u0 7%nat).
Proof.
intros G Hu E C. apply cont_eps. intros eps ep. destruct (cont_near F u0 eps C ep) as (h & hp & Hh). destruct (near_time z A B u0 h G Hu hp) as (d & dp & Hd). exists d. split; [exact dp|]. intros t Ht. destruct (Hd t Ht) as (u & Hu' & L & <-). rewrite !E by lra. now apply Hh.
Qed.
Lemma dl z A B u0 (f F P : R -> R) : good z A B -> A < u0 < B -> (forall u, A < u < B -> f (z u 7%nat) = F u) -> (forall u, A < u < B -> is_derive F u (P u*kk (z u))) -> continuous P u0 -> is_derive f (z u0 7%nat) (P u0).
Proof.
intros G Hu E D1 C. apply is_derive_Reals. intros eps ep. destruct (cont_near P u0 (eps/2) C ltac:(lra)) as (h & hp & Hh). destruct (near_time z A B u0 h G Hu hp) as (d & dp & Hd). exists (mkposreal d dp). intros s Ns Hs. cbn [pos] in Hs.
destruct (Hd (z u0 7%nat + s)) as (v & Hv & L & Ev); [replace (z u0 7%nat + s - z u0 7%nat) with s by ring; exact Hs|]. rewrite <- Ev, !E by assumption.
assert (Key : forall a b, A < a -> a <= b -> b < B -> (forall w, a <= w <= b -> Rabs (w-u0) < h) -> (P u0 - eps/2)*(z b 7%nat - z a 7%nat) <= F b - F a <= (P u0 + eps/2)*(z b 7%nat - z a 7%nat)).
{ intros a b Ha ab Hb Hw. assert (Cw : forall w, a <= w <= b -> P u0 - eps/2 <= P w <= P u0 + eps/2) by (intros w Hw'; assert (q := Hh w (Hw w Hw')); apply Rabs_def2 in q; lra).
  assert (K1 : F a - (P u0 - eps/2)*z a 7%nat <= F b - (P u0 - eps/2)*z b 7%nat).
  { apply (incr (fun w => F w - (P u0 - eps/2)*z w 7%nat) (fun w => P w*kk (z w) - (P u0 - eps/2)*kk (z w)) a b ab).
    - intros w Hw'. apply (is_derive_minus F (fun w => (P u0 - eps/2)*z w 7%nat)); [apply D1; lra|apply is_derive_scal; apply (g7 z A B w G); lra].
    - intros w Hw'. apply (continuous_minus F (fun w => (P u0 - eps/2)*z w 7%nat)); [exact (der_cont _ _ _ (D1 w ltac:(lra)))|apply (continuous_scal_r (P u0 - eps/2) (fun w => z w 7%nat)); apply (good_cont z A B 7 w G); [lra|lia]].
    - intros w Hw'. assert (q := kk_pos z A B w G ltac:(lra)). assert (q' := Cw w ltac:(lra)). nra. }
  assert (K2 : (P u0 + eps/2)*z a 7%nat - F a <= (P u0 + eps/2)*z b 7%nat - F b).
  { apply (incr (fun w => (P u0 + eps/2)*z w 7%nat - F w) (fun w => (P u0 + eps/2)*kk (z w) - P w*kk (z w)) a b ab).
    - intros w Hw'. apply (is_derive_minus (fun w => (P u0 + eps/2)*z w 7%nat) F); [apply is_derive_scal; apply (g7 z A B w G); lra|apply D1; lra].
    - intros w Hw'. apply (continuous_minus (fun w => (P u0 + eps/2)*z w 7%nat) F); [apply (continuous_scal_r (P u0 + eps/2) (fun w => z w 7%nat)); apply (good_cont z A B 7 w G); [lra|lia]|exact (der_cont _ _ _ (D1 w ltac:(lra)))].
    - intros w Hw'. assert (q := kk_pos z A B w G ltac:(lra)). assert (q' := Cw w ltac:(lra)). nra. }
  lra. }
apply Rabs_def2 in L. destruct (Rle_dec u0 v) as [O|O].
- assert (sp : 0 < s). { assert (q := clock_le z A B u0 v G ltac:(lra) O ltac:(lra)). lra. }
  destruct (Key u0 v ltac:(lra) O ltac:(lra)) as (k1 & k2); [intros w Hw; apply Rabs_def1; lra|]. replace (z v 7%nat - z u0 7%nat) with s in k1, k2 by lra.
  assert (J1 : P u0 - eps/2 <= (F v - F u0)/s) by (apply Rle_div_r; lra). assert (J2 : (F v - F u0)/s <= P u0 + eps/2) by (apply Rle_div_l; lra). apply Rabs_def1; lra.
- assert (sn : 0 < - s). { assert (q := clock_le z A B v u0 G ltac:(lra) ltac:(lra) ltac:(lra)). lra. }
  destruct (Key v u0 ltac:(lra) ltac:(lra) ltac:(lra)) as (k1 & k2); [intros w Hw; apply Rabs_def1; lra|]. replace (z u0 7%nat - z v 7%nat) with (-s) in k1, k2 by lra.
  replace ((F v - F u0)/s) with ((F u0 - F v)/(-s)) by (field; lra). assert (J1 : P u0 - eps/2 <= (F u0 - F v)/(-s)) by (apply Rle_div_r; lra). assert (J2 : (F u0 - F v)/(-s) <= P u0 + eps/2) by (apply Rle_div_l; lra). apply Rabs_def1; lra.
Qed.
End Clock.
