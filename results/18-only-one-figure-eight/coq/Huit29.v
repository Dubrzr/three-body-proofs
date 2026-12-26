(* Le huit entier, partie 3 : on tourne le plan pour mettre l'axe sur l'axe des x, et on lit la courbe commune. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Mono ProgH Huit3 Huit5 Huit11 Huit13 Huit14 Huit16 Huit18 Huit22 Huit23 Huit24 Huit27 Huit28. Require Import Statement9. Import ListNotations. Open Scope R_scope.
Notation vec := (nat->R).
(* tourner un mouvement *)
Section Rot.
Variables (cs sn:R). Hypothesis cs1 : cs*cs+sn*sn = 1.
Definition rot (m:motion) : motion := Motion (fun i t => cs*x m i t+sn*y m i t) (fun i t => -sn*x m i t+cs*y m i t) (fun i t => cs*vx m i t+sn*vy m i t) (fun i t => -sn*vx m i t+cs*vy m i t).
Lemma dist_rot m i j t : dist (rot m) i j t = dist m i j t.
Proof. unfold dist. cbn [x y rot]. f_equal. transitivity ((cs*cs+sn*sn)*((x m j t-x m i t)^2+(y m j t-y m i t)^2)). ring. rewrite cs1. ring. Qed.
Lemma newton_rot m A B : newton m A B -> newton (rot m) A B.
Proof. intros N t Ht. destruct (N t Ht) as [N1 N2]. split. intros i j Hi Hj Hij. rewrite dist_rot. now apply N1. intros i Hi. destruct (N2 i Hi) as [d1 [d2 [d3 d4]]]. cbn [x y vx vy rot].
 split; [apply dadd; apply dsca; assumption|split; [apply dadd; apply dsca; assumption|split]].
 - eapply dval. apply dadd; apply dsca; eassumption. destruct Hi as [->|[->| ->]]; cbn [force]; unfold pull; rewrite !dist_rot; cbn [x y rot]; unfold Rdiv; ring.
 - eapply dval. apply dadd; apply dsca; eassumption. destruct Hi as [->|[->| ->]]; cbn [force]; unfold pull; rewrite !dist_rot; cbn [x y rot]; unfold Rdiv; ring. Qed.
Lemma aligned_rot m t : aligned (rot m) t -> aligned m t.
Proof. unfold aligned. cbn [x y rot]. intro H. rewrite <- H. transitivity ((cs*cs+sn*sn)*((x m 2 t-x m 1 t)*(y m 3 t-y m 1 t)-(y m 2 t-y m 1 t)*(x m 3 t-x m 1 t))). rewrite cs1. ring. ring. Qed.
End Rot.
Lemma newton_ech m A B : newton m A B -> newton (ech12 m) A B.
Proof. intros N t Ht. destruct (N t Ht) as [N1 N2]. split. intros i j Hi Hj Hij. rewrite dist_ech. apply N1; auto using sw_body. now apply sw_inj. intros i Hi. destruct (N2 (swap_1_and_2 i) (sw_body i Hi)) as [d1 [d2 [d3 d4]]]. cbn [x y vx vy ech12]. split; [exact d1|split; [exact d2|split]].
 change (is_derive (vx m (swap_1_and_2 i)) t (force (ech12 m) (fun i => x m (swap_1_and_2 i)) i t)). now rewrite force_ech. change (is_derive (vy m (swap_1_and_2 i)) t (force (ech12 m) (fun i => y m (swap_1_and_2 i)) i t)). now rewrite force_ech. Qed.
Lemma aligned_ech m t : aligned (ech12 m) t -> aligned m t. Proof. unfold aligned. cbn [x y ech12 swap_1_and_2]. lra. Qed.
Section H.
Variables (z:R->vec)(a B T0 p q:R). Hypothesis H : douzieme z a B T0 p q.
Notation la := (q*q).
Let Sz : solF z a B. Proof. apply H. Qed. Let a0 : a<0. Proof. apply H. Qed. Let t0 : 0<T0. Proof. apply H. Qed. Let tB : T0<B. Proof. apply H. Qed. Let q0 : 0<q. Proof. apply H. Qed.
Let Z0 : eg12 (z 0) (depv p la). Proof. apply H. Qed.
Let Dl : forall t, 0<t<=T0 -> 0<Huit6delR (z t). Proof. apply H. Qed.
Notation v := (z T0).
Definition n1 := 2*v 0%nat+v 2%nat. Definition n2 := 2*v 1%nat+v 3%nat. Definition NN := n1*n1+la*(n2*n2).
Definition al := (n1*n1-la*(n2*n2))/NN. Definition be := 2*(n1*n2)/NN.
Lemma apx : n1*v 2%nat+la*(n2*v 3%nat) = 0 /\ n1*v 4%nat+la*(n2*v 5%nat) = 0 /\ v 2%nat*(v 4%nat+2*v 6%nat)+la*(v 3%nat*(v 5%nat+2*v 7%nat)) = 0 /\ v 10%nat = v 8%nat.
Proof. destruct (douzieme_arc z a B T0 p q H) as [E _]. pose proof H as HH. destruct HH as [_ [_ [_ [_ [_ [_ [D [W0 [I2 [I1 _]]]]]]]]]]. assert (AB: a<0<B) by lra. assert (HT: a<T0<B) by lra. pose proof (Dl T0 ltac:(lra)) as P.
 pose proof (mou_apex z a B p q Sz AB Z0 T0 HT D W0 I2 I1 ltac:(lra)) as [s1 [s2 s3]]. cbn [x y vx vy mou] in s2,s3. unfold mx,my,mu_,mv in s2,s3. cbv zeta in s2,s3. unfold is2R in I2.
 assert (i1: (1=1 \/ 1=2 \/ 1=3)%nat) by auto. assert (i3: (3=1 \/ 3=2 \/ 3=3)%nat) by auto. pose proof (inv1 z a B p q Sz AB Z0 1 T0 i1 HT) as v1. pose proof (inv1 z a B p q Sz AB Z0 3 T0 i3 HT) as v3. pose proof (ie_pos z a B p q Sz AB Z0 1 T0 i1 HT) as p1. unfold ie in v1,v3,p1. cbn [Nat.add] in v1,v3,p1. replace (v 10%nat) with (v 8%nat) in v3 by lra. assert (R13: ro q 1 v = ro q 3 v) by (apply (Rmult_eq_reg_l (v 8%nat*v 8%nat)); [lra|apply Rgt_not_eq; now apply Rmult_lt_0_compat]). unfold ro in R13. unfold n1,n2. repeat split; lra. Qed.
Lemma NNp : 0<NN.
Proof. pose proof (Dl T0 ltac:(lra)) as P. unfold NN. assert (l0: 0<la) by (now apply Rmult_lt_0_compat). destruct (Req_dec n1 0) as [E1|E1]. destruct (Req_dec n2 0) as [E2|E2]. exfalso. unfold Huit6delR in P. unfold n1,n2 in *. assert (F1: v 2%nat = -2*v 0%nat) by lra. assert (F2: v 3%nat = -2*v 1%nat) by lra. rewrite F1,F2 in P. lra.
 pose proof (Rsqr_pos_lt _ E2) as Q. unfold Rsqr in Q. pose proof (Rmult_lt_0_compat _ _ l0 Q). pose proof (Rle_0_sqr n1) as Q1. unfold Rsqr in Q1. lra. pose proof (Rsqr_pos_lt _ E1) as Q. unfold Rsqr in Q. pose proof (Rle_0_sqr n2) as Q2. unfold Rsqr in Q2. pose proof (Rmult_le_pos _ _ (Rlt_le _ _ l0) Q2). lra. Qed.
Lemma N1 : al*al+la*(be*be) = 1. Proof. pose proof NNp as P. unfold al,be. unfold NN in *. field. lra. Qed.
Lemma perp u w : n1*u+la*(n2*w) = 0 -> rx al be la u w = -u /\ ry al be u w = -w.
Proof. intro E. pose proof NNp as P. split; apply (Rmult_eq_reg_r NN); try lra; unfold rx,ry,al,be.
 - transitivity ((n1*n1-la*(n2*n2))*u+2*n1*(la*(n2*w))). field. lra. replace (la*(n2*w)) with (-(n1*u)) by lra. unfold NN. ring.
 - transitivity (2*n2*(n1*u)-(n1*n1-la*(n2*n2))*w). field. lra. replace (n1*u) with (-(la*(n2*w))) by lra. unfold NN. ring. Qed.
Lemma para u w : u*n2 = w*n1 -> rx al be la u w = u /\ ry al be u w = w.
Proof. intro E. pose proof NNp as P. split; apply (Rmult_eq_reg_r NN); try lra; unfold rx,ry,al,be.
 - transitivity ((n1*n1-la*(n2*n2))*u+2*la*n2*(w*n1)). field. lra. rewrite <- E. unfold NN. ring.
 - transitivity (2*n1*(u*n2)-(n1*n1-la*(n2*n2))*w). field. lra. rewrite E. unfold NN. ring. Qed.
Lemma rxa u w u' w' : rx al be la (u+u') (w+w') = rx al be la u w+rx al be la u' w' /\ ry al be (u+u') (w+w') = ry al be u w+ry al be u' w'. Proof. unfold rx,ry. split; ring. Qed.
Lemma rxk k u w : rx al be la (k*u) (k*w) = k*rx al be la u w /\ ry al be (k*u) (k*w) = k*ry al be u w. Proof. unfold rx,ry. split; ring. Qed.
Lemma ZT : eg12 (CC al be la v) v.
Proof. destruct apx as [e1 [e2 [e3 e4]]]. destruct (perp _ _ e1) as [c1 c2]. destruct (perp _ _ e2) as [d1 d2]. destruct (para n1 n2 ltac:(ring)) as [m1 m2].
 set (k := v 4%nat+2*v 6%nat) in *. set (l := v 5%nat+2*v 7%nat) in *.
 assert (Q2p: 0<v 2%nat*v 2%nat+la*(v 3%nat*v 3%nat)). { assert (AB: a<0<B) by lra. assert (HT: a<T0<B) by lra. exact (ro_pos z a B p q Sz AB Z0 2 T0 ltac:(auto) HT). }
 assert (Kl: k*n2 = l*n1). { apply Rminus_diag_uniq. apply (Rmult_eq_reg_l (v 2%nat*v 2%nat+la*(v 3%nat*v 3%nat))); [|lra]. rewrite Rmult_0_r.
  transitivity (n2*v 2%nat*(v 2%nat*k+la*(v 3%nat*l))-l*v 2%nat*(n1*v 2%nat+la*(n2*v 3%nat))+(n1*v 2%nat+la*(n2*v 3%nat))*(k*v 3%nat)-n1*v 3%nat*(v 2%nat*k+la*(v 3%nat*l))). ring. rewrite e1,e3. ring. }
 destruct (para k l Kl) as [k1_ k2_].
 assert (A0: v 0%nat+v 2%nat = 1/2*n1+1/2*v 2%nat) by (unfold n1; field). assert (A1: v 1%nat+v 3%nat = 1/2*n2+1/2*v 3%nat) by (unfold n2; field).
 assert (B0: v 4%nat+v 6%nat = 1/2*v 4%nat+1/2*k) by (unfold k; field). assert (B1: v 5%nat+v 7%nat = 1/2*v 5%nat+1/2*l) by (unfold l; field).
 intros i Hi. cas i 12%nat; try lia; cbn [CC].
 - rewrite A0,A1. rewrite (proj1 (rxa _ _ _ _)),!(proj1 (rxk _ _ _)),m1,c1. unfold n1. field.
 - rewrite A0,A1. rewrite (proj2 (rxa _ _ _ _)),!(proj2 (rxk _ _ _)),m2,c2. unfold n2. field.
 - rewrite c1. ring. - rewrite c2. ring. - rewrite d1. ring. - rewrite d2. ring.
 - rewrite B0,B1. rewrite (proj1 (rxa _ _ _ _)),!(proj1 (rxk _ _ _)),d1,k1_. unfold k. field.
 - rewrite B0,B1. rewrite (proj2 (rxa _ _ _ _)),!(proj2 (rxk _ _ _)),d2,k2_. unfold l. field.
 - exact e4. - reflexivity. - symmetry. exact e4. - reflexivity. Qed.
(* l'axe, dans le vrai plan *)
Definition nu := sqrt NN. Definition cs := n1/nu. Definition sn := q*n2/nu.
Lemma nup : 0<nu. Proof. apply sqrt_lt_R0,NNp. Qed. Lemma nu2 : nu*nu = NN. Proof. apply sqrt_sqrt. pose proof NNp. lra. Qed.
Lemma cs1 : cs*cs+sn*sn = 1. Proof. pose proof nup as P. unfold cs,sn. transitivity (NN/(nu*nu)). unfold NN. field. lra. rewrite nu2. field. pose proof NNp. lra. Qed.
Lemma al_cs : al = cs*cs-sn*sn. Proof. pose proof nup as P. unfold cs,sn. transitivity ((n1*n1-la*(n2*n2))/(nu*nu)). rewrite nu2. reflexivity. field. lra. Qed.
Lemma be_cs : q*be = 2*(cs*sn). Proof. pose proof nup as P. unfold cs,sn. transitivity (q*(2*(n1*n2))/(nu*nu)). rewrite nu2. unfold be. unfold Rdiv. ring. field. lra. Qed.
Definition Rx (u w:R) := cs*u+sn*(q*w). Definition Ry (u w:R) := -sn*u+cs*(q*w).
Lemma Rrx u w : Rx (rx al be la u w) (ry al be u w) = Rx u w /\ Ry (rx al be la u w) (ry al be u w) = -Ry u w.
Proof. unfold Rx,Ry,rx,ry. pose proof cs1 as c1. pose proof al_cs as ha. pose proof be_cs as hb. split.
 - transitivity (cs*(al*u+(q*be)*(q*w))+sn*((q*be)*u-al*(q*w))). ring. rewrite ha,hb. transitivity ((cs*cs+sn*sn)*(cs*u+sn*(q*w))). ring. rewrite c1. ring.
 - transitivity (-sn*(al*u+(q*be)*(q*w))+cs*((q*be)*u-al*(q*w))). ring. rewrite ha,hb. transitivity ((cs*cs+sn*sn)*(sn*u-cs*(q*w))). ring. rewrite c1. ring. Qed.
Theorem huit_entier : exists m X Y P, figure_eight m X Y P.
Proof. destruct (global z a B T0 al be la p N1 Sz a0 t0 tB Z0 ZT) as [F [SF [Fz [FA FL]]]]. set (W := 2*T0) in *. set (M := rot cs sn (ech12 (mou F q))).
 assert (F0: eg12 (F 0) (depv p la)) by (apply (eg_tr _ _ _ (Fz 0 ltac:(lra))); exact Z0).
 (* positions des trois corps, dans les anciens noms, axes tournes *)
 set (P1 := fun x:vec => ((x 0%nat-x 2%nat)/3+x 2%nat,(x 1%nat-x 3%nat)/3+x 3%nat)). set (P2 := fun x:vec => ((x 0%nat-x 2%nat)/3-x 0%nat,(x 1%nat-x 3%nat)/3-x 1%nat)). set (P3 := fun x:vec => ((x 0%nat-x 2%nat)/3,(x 1%nat-x 3%nat)/3)).
 set (xi := fun c:R*R => Rx (fst c) (snd c)). set (et_ := fun c:R*R => Ry (fst c) (snd c)).
 assert (M3: forall t, x M 3 t = xi (P3 (F t)) /\ y M 3 t = et_ (P3 (F t))) by (intro t; split; reflexivity).
 assert (M2: forall t, x M 2 t = xi (P1 (F t)) /\ y M 2 t = et_ (P1 (F t))) by (intro t; split; reflexivity).
 assert (M1: forall t, x M 1 t = xi (P2 (F t)) /\ y M 1 t = et_ (P2 (F t))) by (intro t; split; reflexivity).
 (* l'effet de L sur les positions *)
 assert (mo: forall u w u' w', u' = -rx al be la u w -> w' = -ry al be u w -> Rx u' w' = -Rx u w /\ Ry u' w' = Ry u w). { intros u w u' w' -> ->. destruct (Rrx u w) as [r1 r2]. split. transitivity (-Rx (rx al be la u w) (ry al be u w)). unfold Rx. ring. rewrite r1. ring. transitivity (-Ry (rx al be la u w) (ry al be u w)). unfold Ry. ring. rewrite r2. ring. }
 assert (L3_: forall t, xi (P3 (F (t+W))) = -xi (P2 (F t)) /\ et_ (P3 (F (t+W))) = et_ (P2 (F t))). { intro t. unfold xi,et_,P3,P2. cbn [fst snd]. rewrite !(FL t _) by lia. unfold LL,CC,AA. apply mo; unfold rx,ry; field. }
 assert (L1_: forall t, xi (P1 (F (t+W))) = -xi (P3 (F t)) /\ et_ (P1 (F (t+W))) = et_ (P3 (F t))). { intro t. unfold xi,et_,P3,P1. cbn [fst snd]. rewrite !(FL t _) by lia. unfold LL,CC,AA. apply mo; unfold rx,ry; field. }
 assert (L2_: forall t, xi (P2 (F (t+W))) = -xi (P1 (F t)) /\ et_ (P2 (F (t+W))) = et_ (P1 (F t))). { intro t. unfold xi,et_,P2,P1. cbn [fst snd]. rewrite !(FL t _) by lia. unfold LL,CC,AA. apply mo; unfold rx,ry; field. }
 assert (A3: forall t, xi (P3 (F (-t))) = -xi (P3 (F t)) /\ et_ (P3 (F (-t))) = -et_ (P3 (F t))). { intro t. unfold xi,et_,P3. cbn [fst snd]. rewrite !(FA t _) by lia. unfold AA,Rx,Ry. split; field. }
 assert (Q2: forall t, xi (P3 (F (t+2*W))) = xi (P1 (F t)) /\ et_ (P3 (F (t+2*W))) = et_ (P1 (F t))). { intro t. replace (t+2*W) with (t+W+W) by ring. destruct (L3_ (t+W)) as [g1 g2]. destruct (L2_ t) as [h1 h2]. rewrite g1,g2,h1,h2. split; ring. }
 assert (Q3: forall t, xi (P3 (F (t+3*W))) = -xi (P3 (F t)) /\ et_ (P3 (F (t+3*W))) = et_ (P3 (F t))). { intro t. replace (t+3*W) with (t+W+2*W) by ring. destruct (Q2 (t+W)) as [g1 g2]. destruct (L1_ t) as [h1 h2]. rewrite g1,g2,h1,h2. split; ring. }
 assert (Q4: forall t, xi (P3 (F (t+4*W))) = xi (P2 (F t)) /\ et_ (P3 (F (t+4*W))) = et_ (P2 (F t))). { intro t. replace (t+4*W) with (t+W+3*W) by ring. destruct (Q3 (t+W)) as [g1 g2]. destruct (L3_ t) as [h1 h2]. rewrite g1,g2,h1,h2. split; ring. }
 exists M,(x M 3%nat),(y M 3%nat),(6*W). assert (W0: 0<W) by (unfold W; lra). split; [lra|split; [|split; [|split; [|split; [|split]]]]].
 - intros A B'. apply newton_rot; [exact cs1|]. apply newton_ech. pose proof (mou_newton F (Rmin A (-1)) (Rmax B' 1) p q (SF _ _) ltac:(split; [eapply Rle_lt_trans; [apply Rmin_r|lra]|eapply Rlt_le_trans; [|apply Rmax_r]; lra]) F0) as N. intros t Ht. apply N. split. eapply Rle_lt_trans; [apply Rmin_l|lra]. eapply Rlt_le_trans; [|apply Rmax_l]; lra.
 - intro t. replace (t+6*W/2) with (t+3*W) by field. destruct (M3 t) as [-> ->]. destruct (M3 (t+3*W)) as [-> ->]. apply Q3.
 - intro t. replace (-t+6*W/2) with (-t+3*W) by field. destruct (M3 t) as [-> ->]. destruct (M3 (-t+3*W)) as [-> ->]. destruct (Q3 (-t)) as [-> ->]. destruct (A3 t) as [-> ->]. split; ring.
 - intro t. replace (t+6*W/3) with (t+2*W) by field. replace (t+2*(6*W)/3) with (t+4*W) by field. destruct (M3 t) as [-> ->]. destruct (M3 (t+2*W)) as [-> ->]. destruct (M3 (t+4*W)) as [-> ->]. destruct (Q2 t) as [-> ->]. destruct (Q4 t) as [-> ->]. unfold xi,et_,P1,P2,P3,Rx,Ry. cbn [fst snd]. split; field.
 - intro t. replace (t+6*W/3) with (t+2*W) by field. replace (t+2*(6*W)/3) with (t+4*W) by field. destruct (M3 (t+2*W)) as [-> ->]. destruct (M3 (t+4*W)) as [-> ->]. destruct (Q2 t) as [-> ->]. destruct (Q4 t) as [-> ->]. destruct (M2 t) as [-> ->]. destruct (M1 t) as [-> ->]. repeat split.
 - intros t Ht Al. apply (aligned_rot cs sn cs1),aligned_ech in Al. pose proof (mou_aligned F q q0 t Al) as Z. replace (6*W/6) with W in Ht by field.
   assert (Dx: forall u w, eg12 u w -> Huit6delR u = Huit6delR w) by (intros u w E; unfold Huit6delR; rewrite !(E _) by lia; reflexivity).
   destruct (Rle_dec t T0) as [L|N].
   + rewrite (Dx _ _ (Fz t ltac:(lra))) in Z. pose proof (Dl t ltac:(lra)). lra.
   + set (s := W-t). assert (Hs: 0<s<=T0) by (unfold s,W in *; lra). assert (E: eg12 (F t) (CC al be la (z s))). { replace t with (-s+W) by (unfold s; ring). apply (eg_tr _ _ _ (FL (-s))). unfold LL. apply CC_ext. apply (eg_tr _ (AA (AA (F s)))). apply AA_ext. apply FA. apply (eg_tr _ _ _ (AA2 (F s))). apply Fz. lra. }
     rewrite (Dx _ _ E) in Z. pose proof (Dl s Hs) as Q. assert (D: Huit6delR (CC al be la (z s)) = (al*al+la*(be*be))*Huit6delR (z s)) by (unfold Huit6delR,CC,rx,ry; ring). rewrite D,N1 in Z. lra. Qed.
End H.
