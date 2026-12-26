(* Le huit entier est unique : a l'unite de longueur pres, deux huits sont la meme courbe, aux symetries d'axes pres. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Flot Huit18 Huit20 Huit25. Require Import Statement9. Open Scope R_scope.
Definition des_deux (s:nat->nat) := s = (fun i => i) \/ s = sw.
Lemma sem_dist m m' T T' s i j : 0<=T -> semblable m m' T T' s -> body i -> body j -> exists c, 0<c /\ forall i j, body i -> body j -> dist m' (s i) (s j) T' = c^2*dist m i j T.
Proof. intros T0 [c [a [b [e [dx [dy [c0 [cs [He [ET K]]]]]]]]]] _ _. exists c. split. exact c0. clear i j. intros i j Hi Hj. destruct (K T i ltac:(lra) Hi) as [xi [yi _]]. destruct (K T j ltac:(lra) Hj) as [xj [yj _]]. rewrite <- ET in *. unfold dist. rewrite xi,yi,xj,yj.
 assert (Q: forall w, c^2*sqrt w = sqrt (c^2*c^2*w)) by (intro w; rewrite sqrt_mult_alt by (apply Rle_0_sqr); rewrite sqrt_square by (apply pow2_ge_0); reflexivity). rewrite Q. f_equal. assert (ee: e*e = 1) by (destruct He as [->| ->]; ring). set (u := x m j T-x m i T). set (v := y m j T-y m i T).
 transitivity (c^2*c^2*((a*u-b*v)^2+e*e*(b*u+a*v)^2)). unfold u,v. ring. rewrite ee. transitivity (c^2*c^2*((a*a+b*b)*(u^2+v^2))). ring. rewrite cs. ring. Qed.
Section U.
Hypothesis SEUL : forall m A B T m' A' B' T', eight_arc m A B T -> eight_arc m' A' B' T' -> exists s, des_deux s /\ semblable m m' T T' s.
Hypothesis EXI : exists m A B T, eight_arc m A B T /\ dist m 1 3 T<>dist m 2 3 T.
Lemma bs s i : des_deux s -> body i -> body (s i). Proof. intros [->| ->] H. exact H. now apply sw_body. Qed.
Lemma pas_equi m A B T : eight_arc m A B T -> dist m 1 2 T = dist m 1 3 T -> dist m 1 2 T = dist m 2 3 T -> False.
Proof. intros H E1 E2. destruct EXI as [m0 [A0 [B0 [T0 [H0 N]]]]]. destruct (SEUL _ _ _ _ _ _ _ _ H H0) as [s [Ds S]]. assert (T1: 0<=T) by (destruct H as [_ [q _]]; lra). destruct (sem_dist m m0 T T0 s 1 1 T1 S b1 b1) as [c [c0 K]]. pose proof (K 1%nat 2%nat b1 b2) as k12. pose proof (K 1%nat 3%nat b1 b3) as k13. pose proof (K 2%nat 3%nat b2 b3) as k23. rewrite <- E1 in k13. rewrite <- E2 in k23. destruct Ds as [->| ->]; cbn [sw] in *; apply N; congruence. Qed.
Theorem huit_seul m X Y P m' X' Y' P' : huit m X Y P -> huit m' X' Y' P' -> exists c sx sy, 0<c /\ (sx = 1 \/ sx = -1) /\ (sy = 1 \/ sy = -1) /\ P' = c^3*P /\ forall t, X' (c^3*t) = sx*(c^2*X t) /\ Y' (c^3*t) = sy*(c^2*Y t).
Proof. intros H H'. pose proof (arc m X Y P H) as G. pose proof (arc m' X' Y' P' H') as G'. assert (P0: 0<P) by apply H. assert (P0': 0<P') by apply H'.
 (* au sommet, c'est le corps 1 qui est sur l'axe *)
 assert (iso: forall m X Y P, huit m X Y P -> dist m 1 2 (P/12) = dist m 1 3 (P/12) /\ y m 1 (P/12) = 0 /\ x m 2 (P/12) = x m 3 (P/12)). { intros n X0 Y0 Q Hn. destruct (xT n X0 Y0 Q Hn (Q/12)) as [e1 [e2 [e3 e4]]]. replace (Q/6-Q/12) with (Q/12) in e1,e2,e3,e4 by field. assert (y1: y n 1%nat (Q/12) = 0) by lra. split; [|split; lra]. unfold dist. f_equal. rewrite e3,y1. replace (y n 3%nat (Q/12)) with (-y n 2%nat (Q/12)) by lra. ring. }
 destruct (iso _ _ _ _ H) as [I1 [I2 I3]]. destruct (iso _ _ _ _ H') as [I1' [I2' I3']].
 destruct (SEUL _ _ _ _ _ _ _ _ G G') as [s [Ds S]].
 assert (Es: s = (fun i => i)). { destruct Ds as [Q|Q]; [exact Q|exfalso]. rewrite Q in S. destruct (sem_dist m m' (P/12) (P'/12) sw 1 1 ltac:(lra) S b1 b1) as [c [c0 K]]. pose proof (K 1%nat 2%nat b1 b2) as k12. pose proof (K 1%nat 3%nat b1 b3) as k13. cbn [sw] in k12,k13. rewrite <- I1 in k13. assert (E: dist m' 2 1 (P'/12) = dist m' 1 2 (P'/12)) by apply dist_sy. apply (pas_equi m' _ _ _ G' I1'). rewrite <- E. congruence. }
 rewrite Es in S. destruct S as [c [a [b [e [dx [dy [c0 [cs [He [ET K]]]]]]]]]]. cbv beta in K. assert (c2: 0<c^2) by (now apply pow_lt). assert (c3: 0<c^3) by (now apply pow_lt).
 assert (EP: P' = c^3*P) by lra.
 assert (S4 := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))). assert (S4' := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 H')))))). assert (S3 := proj1 (proj2 (proj2 (proj2 (proj2 H))))). assert (S3' := proj1 (proj2 (proj2 (proj2 (proj2 H'))))).
 assert (som0: forall n X0 Y0 Q u, huit n X0 Y0 Q -> x n 1%nat u+x n 2%nat u+x n 3%nat u = 0 /\ y n 1%nat u+y n 2%nat u+y n 3%nat u = 0). { intros n X0 Y0 Q u Hn. destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hn))))) u) as [g3 [h3 [g2 [h2 [g1 h1]]]]]. destruct (proj1 (proj2 (proj2 (proj2 (proj2 Hn)))) u) as [k l]. rewrite g1,g2,g3,h1,h2,h3. split; lra. }
 (* le centre reste en place *)
 assert (dx0: dx = 0). { destruct (K 0 1%nat ltac:(lra) b1) as [k1 _]. destruct (K 0 2%nat ltac:(lra) b2) as [k2 _]. destruct (K 0 3%nat ltac:(lra) b3) as [k3 _]. destruct (som0 _ _ _ _ 0 H) as [s1 s2]. destruct (som0 _ _ _ _ (c^3*0) H') as [s1' _]. assert (Q: 3*dx = -(c^2*(a*(x m 1%nat 0+x m 2%nat 0+x m 3%nat 0)-b*(y m 1%nat 0+y m 2%nat 0+y m 3%nat 0)))) by lra. rewrite s1,s2 in Q. lra. }
 assert (dy0: dy = 0). { destruct (K 0 1%nat ltac:(lra) b1) as [_ [k1 _]]. destruct (K 0 2%nat ltac:(lra) b2) as [_ [k2 _]]. destruct (K 0 3%nat ltac:(lra) b3) as [_ [k3 _]]. destruct (som0 _ _ _ _ 0 H) as [s1 s2]. destruct (som0 _ _ _ _ (c^3*0) H') as [_ s1']. assert (Q: 3*dy = -(c^2*(e*(b*(x m 1%nat 0+x m 2%nat 0+x m 3%nat 0)+a*(y m 1%nat 0+y m 2%nat 0+y m 3%nat 0))))) by lra. rewrite s1,s2 in Q. lra. }
 (* les axes aussi *)
 assert (xn: x m 1%nat (P/12)<>0). { intro Z. destruct (som0 _ _ _ _ (P/12) H) as [s1 _]. apply (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 G))))) (P/12) ltac:(lra)). unfold aligned. replace (x m 2%nat (P/12)) with 0 by lra. replace (x m 3%nat (P/12)) with 0 by lra. rewrite Z. ring. }
 assert (e2: e*e = 1) by (destruct He as [->| ->]; ring).
 assert (b0: b = 0). { destruct (K (P/12) 1%nat ltac:(lra) b1) as [_ [k _]]. rewrite <- ET in k. rewrite I2,I2',dy0 in k. assert (Q: c^2*(e*(b*x m 1%nat (P/12))) = 0) by lra. apply Rmult_integral in Q as [Q|Q]; [lra|]. apply Rmult_integral in Q as [Q|Q]; [rewrite Q in e2; lra|]. apply Rmult_integral in Q as [Q|Q]; [exact Q|now elim xn]. }
 rewrite b0,dx0,dy0 in K. rewrite b0 in cs. assert (Ha: a = 1 \/ a = -1). { assert (Q: (a-1)*(a+1) = 0) by lra. apply Rmult_integral in Q as [Q|Q]; [left|right]; lra. }
 set (R := fun t => X' (c^3*t) = a*(c^2*X t) /\ Y' (c^3*t) = e*a*(c^2*Y t)).
 (* sur les trois douziemes parcourus *)
 assert (R3: forall t, 0<=t<=P/12 -> R t). { intros t Ht. destruct (K t 3%nat Ht b3) as [k [l _]]. destruct (S4 t) as [g3 [h3 _]]. destruct (S4' (c^3*t)) as [g3' [h3' _]]. rewrite g3,h3,g3' in k. rewrite g3,h3,h3' in l. split; lra. }
 assert (R2: forall t, P/3<=t<=P/3+P/12 -> R t). { intros t Ht. destruct (K (t-P/3) 2%nat ltac:(lra) b2) as [k [l _]]. destruct (S4 (t-P/3)) as [_ [_ [g2 [h2 _]]]]. destruct (S4' (c^3*(t-P/3))) as [_ [_ [g2' [h2' _]]]]. replace (t-P/3+P/3) with t in g2,h2 by ring. replace (c^3*(t-P/3)+P'/3) with (c^3*t) in g2',h2' by (rewrite EP; field). rewrite g2,h2,g2' in k. rewrite g2,h2,h2' in l. split; lra. }
 assert (R1: forall t, 2*P/3<=t<=2*P/3+P/12 -> R t). { intros t Ht. destruct (K (t-2*P/3) 1%nat ltac:(lra) b1) as [k [l _]]. destruct (S4 (t-2*P/3)) as [_ [_ [_ [_ [g1 h1]]]]]. destruct (S4' (c^3*(t-2*P/3))) as [_ [_ [_ [_ [g1' h1']]]]]. replace (t-2*P/3+2*P/3) with t in g1,h1 by ring. replace (c^3*(t-2*P/3)+2*P'/3) with (c^3*t) in g1',h1' by (rewrite EP; field). rewrite g1,h1,g1' in k. rewrite g1,h1,h1' in l. split; lra. }
 (* les symetries *)
 assert (Ra: forall t, R (t+P/2) <-> R t). { intro t. destruct (proj1 (proj2 (proj2 H)) t) as [q1 q2]. destruct (proj1 (proj2 (proj2 H')) (c^3*t)) as [q1' q2']. replace (c^3*t+P'/2) with (c^3*(t+P/2)) in q1',q2' by (rewrite EP; field). unfold R. rewrite q1,q2,q1',q2'. split; intros [u v]; split; lra. }
 assert (Rb: forall t, R (-t+P/2) -> R t). { intro t. destruct (proj1 (proj2 (proj2 (proj2 H))) t) as [q1 q2]. destruct (proj1 (proj2 (proj2 (proj2 H'))) (c^3*t)) as [q1' q2']. replace (-(c^3*t)+P'/2) with (c^3*(-t+P/2)) in q1',q2' by (rewrite EP; field). unfold R. rewrite q1,q2,q1',q2'. intros [u v]; split; lra. }
 assert (Rc: forall t, 0<=t<=P/2 -> R t). { intros t Ht. destruct (Rle_dec t (P/12)). apply R3; lra. destruct (Rle_dec t (P/6)). apply Rb,R2; lra. destruct (Rle_dec t (P/4)). apply (proj1 (Ra t)),R1; lra. destruct (Rle_dec t (P/3)). apply Rb. apply (proj1 (Ra (-t+P/2))),R1; lra. destruct (Rle_dec t (P/3+P/12)). apply R2; lra. apply Rb,R3; lra. }
 assert (Rn: forall n t, R (t+INR n*(P/2)) <-> R t). { induction n as [|n IH]; intro t. cbn [INR]. replace (t+0*(P/2)) with t by ring. reflexivity. rewrite S_INR. replace (t+(INR n+1)*(P/2)) with (t+INR n*(P/2)+P/2) by ring. rewrite Ra. apply IH. }
 assert (Rt: forall t, 0<=t -> R t). { intros t Ht. destruct (archimed (t/(P/2))) as [q1 q2]. set (z := up (t/(P/2))) in *. assert (z1: (0<z)%Z). { apply lt_IZR. assert (0<=t/(P/2)) by (apply Rle_mult_inv_pos; lra). lra. } set (n := Z.to_nat (z-1)). assert (En: INR n = IZR z-1) by (unfold n; rewrite INR_IZR_INZ,Z2Nat.id by lia; rewrite minus_IZR; reflexivity).
   assert (B: INR n*(P/2)<=t<=INR n*(P/2)+P/2). { rewrite En. assert (Et: t/(P/2)*(P/2) = t) by (field; lra). set (w := t/(P/2)) in *. assert (v1: (IZR z-1)*(P/2)<=w*(P/2)) by (apply Rmult_le_compat_r; lra). assert (v2: w*(P/2)<=IZR z*(P/2)) by (apply Rmult_le_compat_r; lra). lra. }
   replace t with (t-INR n*(P/2)+INR n*(P/2)) by ring. apply Rn. apply Rc. lra. }
 exists c,a,(e*a). split; [exact c0|split; [exact Ha|split; [|split; [exact EP|]]]]. destruct Ha as [->| ->]; destruct He as [->| ->]; [left|right|right|left]; ring.
 intro t. change (R t). destruct (Rle_dec 0 t) as [L|L]. now apply Rt. apply Rb. apply Rt. lra. Qed.
End U.
