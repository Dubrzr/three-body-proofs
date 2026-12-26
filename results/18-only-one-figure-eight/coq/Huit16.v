(* Un douzieme de huit dont le depart est dans la petite boite donne un zero des trois quantites lues. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Huit5 Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Val Ech Point2 Repere Pasok Pasok3 Coupe Depart ProgH Huit1 Huit2 Huit3 Huit4 Huit10 Huit11 Huit12 Huit13 Huit14. Import ListNotations. Open Scope R_scope.
Definition eg12 (x x':vec) := forall i, (i<12)%nat -> x i = x' i.
Lemma Gv_ext x x' i : eg12 x x' -> Gv x i = Gv x' i.
Proof. intro H. unfold eg12 in H. destruct i as [|[|i]]; ouvre; rewrite ?(H 0%nat),?(H 1%nat),?(H 2%nat),?(H 3%nat),?(H 4%nat),?(H 5%nat),?(H 6%nat),?(H 7%nat),?(H 8%nat),?(H 10%nat),?(H 11%nat) by lia; reflexivity. Qed.
Lemma etd_ext U x x' X : eg12 x x' -> etd U x X -> etd U x' X. Proof. intros H E i Hi. rewrite <- (H i Hi). now apply E. Qed.
Fixpoint dur (l:list step) : R := match l with [] => 0 | c::l => hc c*sgr c+dur l end.
Lemma solF_inc f A B A' B' : A<=A' -> B'<=B -> solF f A B -> solF f A' B'. Proof. intros a b H t Ht. apply H. lra. Qed.
Lemma solF_dec f A B s : solF f A B -> solF (fun t => f (t-s)) (A+s) (B+s).
Proof. intros H t Ht i Hi. eapply dval. apply (is_derive_comp (fun u => f u i) (fun t => t-s) t (Fh (f (t-s)) i) 1). apply (H (t-s) ltac:(lra) i Hi). auto_derive; auto; ring. change (scal 1 (Fh (f (t-s)) i)) with (1*Fh (f (t-s)) i). ring. Qed.
Section S.
Variables (z:R->vec)(A B:R). Hypothesis Sz : solF z A B.
(* la solution donnee suit la serie de Taylor de chaque pas *)
Lemma z_et c X V w u v x s : bonpas c = true -> ser c X = Some (V,w) -> Rabs u<=1 -> Rabs v<=1 -> RX X u v x -> A<s<B -> eg12 (z s) x -> forall si, 0<=si<1 -> s+hc c*si<B -> eg12 (z (s+hc c*si)) (et c x si).
Proof. intros Bp Se bu bv Ix Hs E si Hsi Hr i Hi. pose proof (hc0 c Bp) as h0. set (h := hc c) in *. assert (P: 0<=h*si<h) by (split; [apply Rmult_le_pos; lra|nra]).
 pose proof (solF_dec _ _ _ s (et_sol c X V w u v x Bp Se bu bv Ix)) as Q. fold h in Q. set (A' := Rmax A (s-h)). set (B' := Rmin B (s+h)). assert (HA: A<=A' /\ s-h<=A') by (unfold A'; split; [apply Rmax_l|apply Rmax_r]). assert (HB: B'<=B /\ B'<=s+h) by (unfold B'; split; [apply Rmin_l|apply Rmin_r]).
 assert (Is: A'<s<B') by (unfold A',B'; split; [apply Rmax_lub_lt; lra|apply Rmin_glb_lt; lra]). assert (It: A'<s+h*si<B') by (unfold A',B'; split; [apply Rmax_lub_lt; lra|apply Rmin_glb_lt; lra]).
 assert (a1: -h+s<=A') by lra. assert (a2: B'<=h+s) by lra. rewrite (uniF z _ A' B' s (solF_inc _ _ _ _ _ (proj1 HA) (proj1 HB) Sz) (solF_inc _ _ _ A' B' a1 a2 Q) Is) with (t := s+h*si); auto. replace ((s+h*si-s)/h) with si by (field; lra). reflexivity.
 intros j Hj. cbv beta. replace ((s-s)/h) with 0 by (field; lra). rewrite et0. now apply E. Qed.
Variables (T:R). Hypotheses (A0:A<0)(T0:0<T)(HT:T<B)(Z1:dpR (z T) = 0)(NEG:forall t, 0<=t<T -> ~dpR (z t)<0)(SYM:cotesym (z T)).
Lemma RX_inv X u v x s : RX X u v x -> eg12 (z s) x -> Inv z u v s X.
Proof. intros [L I] E. split. exact L. intros u2 H2. apply (etd_ext _ x). intros i Hi. symmetry. now apply E. now apply I. Qed.
Lemma suiv l : forall X C X' C' s u v x, 0<=s<T -> eg12 (z s) x -> Rabs u<=1 -> Rabs v<=1 -> RX X u v x -> suiteD l X C = Some (X',C') -> 0<=s+dur l<T /\ eg12 (z (s+dur l)) (etl l x) /\ RX X' u v (etl l x).
Proof. induction l as [|c l IH]; intros X C X' C' s u v x Hs E bu bv Ix S; cbn [suiteD etl dur] in *. - injection S as <- <-. rewrite Rplus_0_r. auto.
 - destruct (ser c X) as [[V w]|] eqn:Se; [|discriminate]. destruct (serD c (map plat X++C)) as [[V2 w2]|] eqn:Sd; [|discriminate]. destruct (bonpas c) eqn:Bp; [|discriminate]. destruct (constS c) eqn:Cs; [|discriminate]. destruct (bonS (fin (sS c) 0%bigZ)) eqn:Bs; [|discriminate]. cbn [andb] in S. destruct (monte (sD c) (fin (sS c) 0%bigZ) V w deux) eqn:M; [|discriminate].
   pose proof (sg01 c Cs Bs) as s01. pose proof (hc0 c Bp) as h0. set (h := hc c) in *. assert (hs: 0<h*sgr c) by (apply Rmult_lt_0_compat; lra).
   destruct (Rlt_dec (s+h*sgr c) T) as [lt|ge].
   + destruct (IH _ _ _ _ (s+h*sgr c) u v (et c x (sgr c)) ltac:(lra) (z_et c X V w u v x s Bp Se bu bv Ix ltac:(lra) E (sgr c) ltac:(lra) ltac:(fold h; lra)) bu bv (RX_pas c X V w u v x Bp Cs Bs Se bu bv Ix) S) as [K1 [K2 K3]]. replace (s+(h*sgr c+dur l)) with (s+h*sgr c+dur l) by ring. auto.
   + exfalso. set (th := (T-s)/(h*sgr c)). assert (Hth: 0<=th<=1). { unfold th. split. apply Rle_mult_inv_pos; lra. apply (Rmult_le_reg_r (h*sgr c)); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
     assert (Et: s+h*(sgr c*th) = T) by (unfold th; field; split; lra). pose proof (monte_ok z A B u v (solF_h _ _ _ Sz) A0 bu bv c X V w s Bp Se (RX_inv X u v x s Ix E) ltac:(lra) (sD c) _ (sgr c) deux ltac:(intros u2 H2; now apply dsg) s01 M couvre2 th Hth) as Q. fold h in Q. rewrite Et in Q. specialize (Q HT). lra. Qed.
Lemma Gv0 : is2R (z T) = 0 -> forall i, (i<3)%nat -> Gv (z T) i = 0. Proof. intros I i Hi. destruct SYM as [W _]. destruct i as [|[|i]]; assumption. Qed.
Theorem arc_boite k M u0 v0 : matrice k = Some (true,M) -> Rabs u0<=1 -> Rabs v0<=1 -> eg12 (z 0) (depv (pk k u0) (lk k v0)) ->
 exists u, cube u /\ u 0%nat = u0 /\ u 1%nat = v0 /\ T = dur (bpas k)+hc (bfin k)*sB k (u 2%nat) /\ (forall i, (i<3)%nat -> GB k u i = 0).
Proof. intros HM bu bv E0. unfold matrice in HM. destruct (suiteD (bpas k) (debut (bp k) (bdp k) (bl k) (bdl k)) col0) as [[X C]|] eqn:Su; [|discriminate]. destruct (ser (bfin k) X) as [[V w]|] eqn:Se; [|discriminate]. destruct (serD (bfin k) (map plat X++C)) as [[V2 w2]|] eqn:Sd; [|discriminate]. cbv zeta in HM.
 injection HM as HB _. apply andb_true_iff in HB as [HB S2]. unfold fenB in HB. cbv zeta in HB. apply andb_true_iff in HB as [HB Ng]. apply andb_true_iff in HB as [HB Mo]. apply andb_true_iff in HB as [HB Ep]. apply andb_true_iff in HB as [HB Bl]. apply andb_true_iff in HB as [HB Bm]. apply andb_true_iff in HB as [Bp Cs].
 destruct (suiv (bpas k) _ _ _ _ 0 u0 v0 _ ltac:(lra) E0 bu bv (RX0 k u0 v0 bu bv) Su) as [K1 [K2 K3]]. rewrite Rplus_0_l in K1,K2. fold (etB k u0 v0) in K2,K3. set (s := dur (bpas k)) in *. set (y := etB k u0 v0) in *. set (c := bfin k) in *.
 pose proof (hc0 c Bp) as h0. set (h := hc c) in *. pose proof (eB0 k Ep) as e0. pose proof (sBm k Cs Bm) as sm. pose proof (sBp k Cs Bl) as sp. fold c in sm,sp. set (e := eB k) in *. set (si := sgr c) in *.
 assert (HM': forall u2, Rabs u2<=1 -> Poly2.dans (U3 u0 v0 u2) (si-e) (tsu (fin (sS c) 0%bigZ) (cst (beps k)))) by (intros u2 H2; apply d_su; [now apply dsg|apply d_cst]).
 assert (HP: Poly2.dans (U3 u0 v0 0) (si+e) (tad (fin (sS c) 0%bigZ) (cst (beps k)))) by (apply d_ad; [now apply dsg|apply d_cst]).
 pose proof (z_et c X V w u0 v0 y s Bp Se bu bv K3 ltac:(lra) K2) as ZE. fold h in ZE.
 destruct (Rle_dec T (s+h*(si-e))) as [c1|n1].
 { exfalso. assert (hs: 0<h*(si-e)) by (apply Rmult_lt_0_compat; lra). set (th := (T-s)/(h*(si-e))). assert (Hth: 0<=th<=1). { unfold th. split. apply Rle_mult_inv_pos; lra. apply (Rmult_le_reg_r (h*(si-e))); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
   assert (Et: s+h*((si-e)*th) = T) by (unfold th; field; split; lra). pose proof (monte_ok z A B u0 v0 (solF_h _ _ _ Sz) A0 bu bv c X V w s Bp Se (RX_inv X u0 v0 y s K3 K2) ltac:(lra) (sD c) _ (si-e) cinq HM' sm Mo couvre5 th Hth) as Q. fold h in Q. rewrite Et in Q. specialize (Q HT). lra. }
 destruct (Rlt_dec (s+h*(si+e)) T) as [c2|n2].
 { exfalso. assert (0<=h*(si+e)) by (apply Rmult_le_pos; lra). apply (NEG (s+h*(si+e))). lra. pose proof (et_ok c X V w u0 v0 y Bp Se bu bv K3 (sD c) 0 (si+e) _ z01 ltac:(rewrite Rabs_right; lra) HP) as Q. pose proof (nega_ok _ (U3b u0 v0 0 bu bv z01) _ _ (dpr_ok _ (U3b u0 v0 0 bu bv z01) (sD c) _ _ Q) Ng) as N. pose proof (Gv_ext _ _ 0 (ZE (si+e) ltac:(lra) ltac:(lra))) as G. cbn [Gv] in G. rewrite G. exact N. }
 set (u2 := ((T-s)/h-si)/e). assert (E1: s+h*(si+e*u2) = T) by (unfold u2; field; split; lra). assert (H2: Rabs u2<=1). { assert (L1: h*(si-e)<h*(si+e*u2)) by lra. assert (L2: h*(si+e*u2)<=h*(si+e)) by lra. apply Rmult_lt_reg_l in L1; auto. apply Rmult_le_reg_l in L2; auto. apply Rabs_le. split; apply (Rmult_le_reg_l e); lra. }
 pose proof (sB1 k Cs Bm Bl Ep u2 H2) as s1. assert (Es: sB k u2 = si+e*u2) by reflexivity. pose proof (ZE (sB k u2) ltac:(lra) ltac:(rewrite Es; lra)) as ZT. rewrite Es,E1 in ZT. rewrite <- Es in ZT.
 pose proof (et_ok c X V w u0 v0 y Bp Se bu bv K3 (sD c) u2 (sB k u2) (fenS k) H2 ltac:(rewrite Rabs_right; lra) (sBd k Cs u0 v0 u2 H2)) as Q. assert (ZT': eg12 (et c y (sB k u2)) (z T)) by (intros i Hi; symmetry; now apply ZT). assert (Qz: etd (U3 u0 v0 u2) (z T) (vals (sD c) (fenS k) V w)) by exact (etd_ext _ _ _ _ ZT' Q).
 pose proof (U3b u0 v0 u2 bu bv H2) as HU. unfold som2 in S2. apply andb_true_iff in S2 as [S2 _]. apply andb_true_iff in S2 as [S1 S3]. apply orb_true_iff in S1,S3.
 assert (I2: is2R (z T) = 0). { destruct SYM as [_ [[I O]|[[I O]|[I O]]]]; [exfalso|exact I|exfalso]. destruct S1 as [S1|S1]. exact (nonn_ok _ HU _ _ (is1_ok _ _ _ Qz) S1 I). exact (nonn_ok _ HU _ _ (op1_ok _ HU (sD c) _ _ Qz) S1 O). destruct S3 as [S3|S3]. exact (nonn_ok _ HU _ _ (is3_ok _ _ _ Qz) S3 I). exact (nonn_ok _ HU _ _ (op3_ok _ HU (sD c) _ _ Qz) S3 O). }
 exists (fun i => match i with O => u0 | 1%nat => v0 | _ => u2 end). refine (conj _ (conj eq_refl (conj eq_refl (conj _ _)))).
 - intros [|[|i]] Hi; auto.
 - change (T = s+h*sB k u2). rewrite Es. lra.
 - intros i Hi. change (Gv (et c y (sB k u2)) i = 0). rewrite <- (Gv_ext _ _ i ZT). now apply Gv0. Qed.
End S.
