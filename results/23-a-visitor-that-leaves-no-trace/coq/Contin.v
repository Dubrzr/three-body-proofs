(* Le mouvement special depend continument de la masse. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Speciale Limite23 Famille. Open Scope R_scope.
Definition U3 := prod_UniformSpace R_UniformSpace (prod_UniformSpace R_UniformSpace R_UniformSpace).
Lemma cinv (U:UniformSpace) (f:U->R) x : continuous f x -> f x<>0 -> continuous (fun y => /f y) x.
Proof. intros C N. apply (continuous_comp f Rinv x C). apply (ex_derive_continuous (V:=R_NormedModule)). auto_derive; auto. Qed.
Lemma csq (U:UniformSpace) (f:U->R) x : continuous f x -> continuous (fun y => sqrt (f y)) x. Proof. intro C. apply (continuous_comp f sqrt x C). apply continuous_sqrt. Qed.
Lemma cpl (U:UniformSpace) (f g:U->R) x : continuous f x -> continuous g x -> continuous (fun y => f y+g y) x. Proof. apply (continuous_plus (V:=R_NormedModule)). Qed.
Lemma cmu (U:UniformSpace) (f g:U->R) x : continuous f x -> continuous g x -> continuous (fun y => f y*g y) x. Proof. apply (continuous_mult (K:=R_AbsRing)). Qed.
Lemma cmo (U:UniformSpace) (f g:U->R) x : continuous f x -> continuous g x -> continuous (fun y => f y-g y) x. Proof. apply (continuous_minus (V:=R_NormedModule)). Qed.
Lemma cco (U:UniformSpace) c (x:U) : continuous (fun _ => c:R) x. Proof. apply continuous_const. Qed.
Section E.
Variable e : R. Hypothesis He : 0<e<1/2.
Notation Inv := (Inv e). Notation Inc := (Inc e). Notation sg := (sg e).
Lemma c_p (q:U3) : continuous (fun q:U3 => fst q) q. Proof. apply continuous_fst. Qed.
Lemma c_v (q:U3) : continuous (fun q:U3 => fst (snd q)) q. Proof. apply (continuous_comp (fun q:U3 => snd q) (fun y => fst y)). apply continuous_snd. apply continuous_fst. Qed.
Lemma c_m (q:U3) : continuous (fun q:U3 => snd (snd q)) q. Proof. apply (continuous_comp (fun q:U3 => snd q) (fun y => snd y)). apply continuous_snd. apply continuous_snd. Qed.
Lemma St_c z p1 v1 m1 i : -1<v1 -> 0<m1 -> (i<8)%nat -> forall h, 0<h -> exists d, 0<d /\ forall p v m, Rabs (p-p1)<d -> Rabs (v-v1)<d -> Rabs (m-m1)<d -> Rabs (St e z p v m i-St e z p1 v1 m1 i)<h.
Proof. intros V M Hi h h0. set (g := fun q:U3 => St e z (fst q) (fst (snd q)) (snd (snd q)) i). assert (C: continuous g (p1,(v1,m1))).
 { unfold g. pose proof (c_p (p1,(v1,m1))) as Cp. pose proof (c_v (p1,(v1,m1))) as Cv. pose proof (c_m (p1,(v1,m1))) as Cm. assert (C1: continuous (fun q:U3 => 1+fst (snd q)) (p1,(v1,m1))) by (apply cpl; auto; apply cco).
   assert (C0: continuous (fun q:U3 => /(1+fst (snd q))) (p1,(v1,m1))) by (apply cinv; auto; simpl; lra).
   assert (R0: 0</(1+v1)) by (apply Rinv_0_lt_compat; lra). assert (Cr2: continuous (fun q:U3 => (/(1+fst (snd q)))^2+z^2) (p1,(v1,m1))). { apply cpl; [|apply cco]. simpl. apply cmu; auto. apply cmu; auto. apply cco. }
   assert (Ck: continuous (fun q:U3 => Kr (/(1+fst (snd q))) z) (p1,(v1,m1))). { unfold Kr. apply (cinv U3 (fun q => sqrt ((/(1+fst (snd q)))^2+z^2))). now apply csq. simpl fst. simpl snd. apply Rgt_not_eq,sqrt_lt_R0. pose proof (pow2_ge_0 z). nra. }
   revert i Hi g. apply (c8 (fun i => let g := fun q:U3 => St e z (fst q) (fst (snd q)) (snd (snd q)) i in continuous (fun q:U3 => St e z (fst q) (fst (snd q)) (snd (snd q)) i) (p1,(v1,m1)))); cbv zeta; cbn [St]; auto; try apply cco.
   apply (csq U3 (fun q => 2*(2+snd (snd q))/snd (snd q)*En e z (fst q) (fst (snd q)) (snd (snd q)))). apply cmu. apply cmu. apply cmu. apply cco. apply cpl; auto. apply cco. apply cinv; auto. simpl. lra.
   unfold En. apply cmo. apply cpl. apply cco. apply cmu; auto. apply cmu; auto. apply cco. apply cmu; [|apply cco]. simpl. apply cpl; (apply cmu; [auto|apply cmu; [auto|apply cco]]). }
 destruct (proj1 (filterlim_locally g (g (p1,(v1,m1)))) C (mkposreal h h0)) as [d Hd]. exists d. split. apply cond_pos. intros p v m Hp Hv Hm. apply (Hd (p,(v,m))). split. exact Hp. split. exact Hv. exact Hm. Qed.
(* une famille d'etats continue en m, sur ]0,2] *)
Definition Cf (X:R->vec) m1 := forall D, 0<D -> exists d, 0<d /\ forall m, 0<m<=2 -> Rabs (m-m1)<d -> forall i, (i<8)%nat -> Rabs (X m i-X m1 i)<=D.
Lemma huit (P:nat->R->Prop) : (forall i d d', d'<=d -> P i d -> P i d') -> (forall i, (i<8)%nat -> exists d, 0<d /\ P i d) -> exists d, 0<d /\ forall i, (i<8)%nat -> P i d.
Proof. intros Mo H. assert (G: forall n, (n<=8)%nat -> exists d, 0<d /\ forall i, (i<n)%nat -> P i d). { induction n as [|n IH]; intro Hn. exists 1. split. lra. intros; lia. destruct IH as [d [d0 Hd]]. lia. destruct (H n ltac:(lia)) as [d' [d0' Hd']]. exists (Rmin d d'). split. now apply Rmin_pos.
  intros i Hi. destruct (Nat.eq_dec i n) as [->|N]. apply (Mo n d'); auto. apply Rmin_r. apply (Mo i d). apply Rmin_l. apply Hd. lia. } apply (G 8%nat). lia. Qed.
Theorem flot_cf X m1 : 0<m1<=2 -> (forall m, 0<m<=2 -> Inv (X m)) -> Cf X m1 -> forall T h, 0<T -> 0<h -> exists d, 0<d /\ forall m, 0<m<=2 -> Rabs (m-m1)<d -> forall t, -T<=t<=T -> forall i, (i<8)%nat -> Rabs (mv (X m) t i-mv (X m1) t i)<=h.
Proof. intros M1 J C T h T0 h0. destruct (taille 8 (X m1)) as [R0 [R00 HR]]. destruct (mv_cont e He (R0+1) T ltac:(lra) T0) as [K [K0 HK]]. set (D := Rmin 1 (h/(K+1))). assert (H1: 0<h/(K+1)) by (apply Rmult_lt_0_compat; [auto|apply Rinv_0_lt_compat; lra]).
 assert (D0: 0<D /\ D<=1 /\ D<=h/(K+1)) by (unfold D; split; [apply Rmin_pos; lra|split; [apply Rmin_l|apply Rmin_r]]). destruct (C D ltac:(lra)) as [d [d0 Hd]]. exists d. split; auto. intros m Hm Hmm t Ht i Hi. specialize (Hd m Hm Hmm).
 eapply Rle_trans. apply (HK (X m) (X m1) D); auto; try lra. intros j Hj. specialize (Hd j Hj). specialize (HR j Hj). replace (X m j) with ((X m j-X m1 j)+X m1 j) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. intros j Hj. specialize (HR j Hj). lra.
 apply Rle_trans with (K*(h/(K+1))). apply Rmult_le_compat_l; lra. replace (K*(h/(K+1))) with (h*(K/(K+1))) by (field; lra). rewrite <- (Rmult_1_r h) at 2. apply Rmult_le_compat_l. lra. apply Rmult_le_reg_r with (K+1). lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. Qed.
Lemma D0_cf a m1 : 0<m1<=2 -> Cf (D0 e a) m1.
Proof. intros M1 D D1. destruct (huit (fun i d => forall m, 0<m<=2 -> Rabs (m-m1)<d -> Rabs (D0 e a m i-D0 e a m1 i)<=D)) as [d [d0 Hd]].
 - intros i d d' Hdd H m Hm Hmm. apply H; auto. lra. - intros i Hi. destruct (St_c (-a) 0 0 m1 i ltac:(lra) ltac:(lra) Hi D D1) as [d [d0 Hd]]. exists d. split; auto. intros m Hm Hmm. apply Rlt_le. apply Hd; auto; rewrite Rminus_0_r,Rabs_R0; auto.
 - exists d. split; auto. Qed.
Theorem pc_cont a m1 : 8<=a -> 0<m1<=2 -> forall h, 0<h -> exists d, 0<d /\ forall m, 0<m<=2 -> Rabs (m-m1)<d -> Rabs (pc e a m-pc e a m1)<=h /\ Rabs (vc e a m-vc e a m1)<=h.
Proof. intros a8 M1 h h0. pose proof (sg0 e He) as S0. pose proof (D0_inc e He a m1 ltac:(lra) M1) as Ix. destruct (Tcx_ok e He _ Ix ltac:(unfold D0; cbn [St]; lra)) as [[A1 [A2 A3]] _]. set (x := D0 e a m1) in *. set (T := Tcx x) in *.
 assert (Q0: 0<5/sg) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]). set (k := Rmin 6 (h/(1+5/sg))). assert (H1: 0<h/(1+5/sg)) by (apply Rmult_lt_0_compat; [auto|apply Rinv_0_lt_compat; lra]).
 assert (k0: 0<k /\ k<=6 /\ k<=h/(1+5/sg)) by (unfold k; split; [apply Rmin_pos; lra|split; [apply Rmin_l|apply Rmin_r]]).
 destruct (flot_cf (D0 e a) m1 M1 (fun m Hm => proj1 (D0_inc e He a m ltac:(lra) Hm)) (D0_cf a m1 M1) (T+1) k ltac:(lra) ltac:(lra)) as [d [d0 Hd]]. exists d. split; auto. intros m Hm Hmm. specialize (Hd m Hm Hmm). fold x in Hd.
 pose proof (D0_inc e He a m ltac:(lra) Hm) as Iy. unfold pc,vc. fold x. fold T. set (y := D0 e a m) in *. assert (Hy: forall t, 0<=t<=T -> mv y t 2%nat<=-2). { intros t Ht. specialize (A3 t Ht). specialize (Hd t ltac:(lra) 2%nat ltac:(lia)). apply Rabs_le_between in Hd. lra. }
 pose proof (Hd T ltac:(lra) 1%nat ltac:(lia)) as Q1. pose proof (Hd T ltac:(lra) 2%nat ltac:(lia)) as Q2. pose proof (Hd T ltac:(lra) 4%nat ltac:(lia)) as Q4. rewrite A2 in Q2.
 destruct (croise e He y T k Iy) as [C1 [C2 _]]; auto. unfold y,D0; cbn [St]; lra. replace (mv y T 2%nat+8) with (mv y T 2%nat--8) by ring. exact Q2.
 assert (Fk: k+5/sg*k<=h). { replace (k+5/sg*k) with ((1+5/sg)*k) by ring. apply Rle_trans with ((1+5/sg)*(h/(1+5/sg))). apply Rmult_le_compat_l; lra. right. field. split; lra. }
 rewrite Rabs_minus_sym in Q1,Q4. split. rewrite Rabs_minus_sym. eapply Rle_trans; [apply (tri _ _ _ _ _ Q1 C1)|exact Fk]. replace (mv y (Tcx y) 4%nat-1-(mv x T 4%nat-1)) with (-(mv x T 4%nat-mv y (Tcx y) 4%nat)) by ring. rewrite Rabs_Ropp. eapply Rle_trans; [apply (tri _ _ _ _ _ Q4 C2)|exact Fk]. Qed.
End E.
