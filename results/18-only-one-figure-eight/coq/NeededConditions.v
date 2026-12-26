(* The conditions of the theorem are needed: two weaker statements are false. *)
From Coq Require Import Reals Lra Lia. From Coquelicot Require Import Coquelicot.
Require Import Statement9 Flot Huit18 Huit20 Huit21 Huit25 Huit26 TheFigureEight. Open Scope R_scope.
(* 1. one cannot leave out the exchange of the bodies 1 and 2 *)
Theorem the_exchange_is_needed : exists m A B T m' A' B' T', eight_arc m A B T /\ eight_arc m' A' B' T' /\ ~same_arc m m' T T' same_names.
Proof. destruct il_existe as [m [A [B [T [H N]]]]]. exists m,A,B,T,(ech12 m),A,B,T. split; [exact H|split; [now apply arc_ech|]]. intro S. assert (T0: 0<=T) by (destruct H as [_ [q _]]; lra).
 destruct (sem_dist m (ech12 m) T T same_names 1 1 T0 S b1 b1) as [c [c0 K]]. pose proof (K 1%nat 3%nat b1 b3) as k13. pose proof (K 2%nat 3%nat b2 b3) as k23. unfold same_names in k13,k23. rewrite dist_ech in k13,k23. cbn [swap_1_and_2] in k13,k23. assert (n13: 0<=dist m 1 3 T) by apply sqrt_pos. assert (n23: 0<=dist m 2 3 T) by apply sqrt_pos. assert (c2: 0<c^2) by (now apply pow_lt).
 apply N. assert (E: (dist m 1 3 T-dist m 2 3 T)*(1+c^2) = 0) by lra. apply Rmult_integral in E as [E|E]; lra. Qed.
(* 2. nor the condition that the bodies are not aligned in between *)
Definition loose_arc (m:motion) (A B T:R) := A<0 /\ 0<T /\ T<B /\ newton m A B /\ crossing m 0 /\ (symmetric_apex m 1 2 3 T \/ symmetric_apex m 2 1 3 T \/ symmetric_apex m 3 1 2 T).
Lemma quarter m X Y P : figure_eight m X Y P -> symmetric_apex m 3 1 2 (P/4).
Proof. intro H. pose proof (proj1 (proj2 (proj2 (proj2 H)))) as S2. pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))) as S4.
 assert (E: forall u, x m 3 u = 1*x m 3 (P/2-u) /\ y m 3 u = -1*y m 3 (P/2-u) /\ x m 1 u = 1*x m 2 (P/2-u) /\ y m 1 u = -1*y m 2 (P/2-u)).
 { intro u. destruct (S4 u) as [g3 [h3 [_ [_ [g1 h1]]]]]. destruct (S4 (P/2-u)) as [k3 [l3 [k2 [l2 _]]]]. rewrite g3,h3,g1,h1,k3,l3,k2,l2. destruct (S2 (P/2-u)) as [c d]. replace (-(P/2-u)+P/2) with u in c,d by ring. destruct (S2 (P/2-u+P/3)) as [e f]. destruct (perio m X Y P H (-(P/2-u+P/3)+P/2)) as [i j]. replace (-(P/2-u+P/3)+P/2+P) with (u+2*P/3) in i,j by field. repeat split; lra. }
 destruct (E (P/4)) as [e1 [e2 [e3 e4]]]. replace (P/2-P/4) with (P/4) in e1,e2,e3,e4 by field. assert (y3: y m 3%nat (P/4) = 0) by lra.
 assert (V3: vx m 3%nat (P/4) = 0). { destruct (der m X Y P H 3%nat (P/4) b3) as [d1 _]. destruct (der m X Y P H 3%nat (P/2-P/4) b3) as [d2 _]. pose proof (miroir _ _ 1 (P/2) (P/4) _ _ (fun u => proj1 (E u)) d1 d2) as Q. replace (P/2-P/4) with (P/4) in Q by field. lra. }
 assert (V1: vy m 1%nat (P/4) = vy m 2%nat (P/4)). { destruct (der m X Y P H 1%nat (P/4) b1) as [_ d1]. destruct (der m X Y P H 2%nat (P/2-P/4) b2) as [_ d2]. pose proof (miroir _ _ (-1) (P/2) (P/4) _ _ (fun u => proj2 (proj2 (proj2 (E u)))) d1 d2) as Q. replace (P/2-P/4) with (P/4) in Q by field. lra. }
 unfold symmetric_apex. split; [|split].
 - unfold dist. f_equal. rewrite e3,e4,y3. ring. - rewrite V3,y3. replace (2*0-y m 1%nat (P/4)-y m 2%nat (P/4)) with 0 by lra. ring. - rewrite V1,e3. ring. Qed.
Theorem the_condition_on_alignments_is_needed : exists m A B T m' A' B' T', loose_arc m A B T /\ loose_arc m' A' B' T' /\ ~(same_arc m m' T T' same_names \/ same_arc m m' T T' swap_1_and_2).
Proof. destruct (the_figure_eight_exists 1 ltac:(lra)) as [m [X [Y H]]]. pose proof (arc m X Y 1 H) as G. destruct G as [g1 [g2 [g3 [g4 [g5 [g6 g7]]]]]]. exists m,(-1),(1/12+1),(1/12),m,(-1),2,(1/4). split; [repeat (split; [assumption|]); exact g6|split].
 - split; [lra|split; [lra|split; [lra|split; [apply H|split; [exact g5|right; right; exact (quarter m X Y 1 H)]]]]].
 - (* at the time 1/6 the big arc has an alignment; the small one has none *)
  assert (Al: aligned m (1/6)). { pose proof (proj1 (proj2 (proj2 H))) as S1. pose proof (proj1 (proj2 (proj2 (proj2 H)))) as S2. pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))) as S4. destruct (S4 (1/6)) as [k3 [l3 [k2 [l2 [k1 l1]]]]]. unfold aligned. rewrite k1,k2,k3,l1,l2,l3.
   destruct (S2 (1/6)) as [a b]. replace (-(1/6)+1/2) with (1/3) in a,b by field. destruct (impair m X Y 1 H (1/3)) as [c d]. destruct (S1 (-(1/3))) as [e f]. replace (-(1/3)+1/2) with (1/6) in e,f by field.
   (* q(1/6) = (x,y), q(1/2) = 0, q(5/6) = -(..) *)
   destruct (S1 (1/6+1/3)) as [i j]. destruct (S1 0) as [i0 j0]. destruct (impair m X Y 1 H 0) as [z0 z1]. rewrite Ropp_0 in z0,z1. replace (0+1/2) with (1/6+1/3) in i0,j0 by field. destruct (S1 (1/3)) as [u w]. replace (1/3+1/2) with (1/6+2*1/3) in u,w by field. rewrite u,w,i0,j0. assert (X0: X 0 = 0) by lra. assert (Y0: Y 0 = 0) by lra. rewrite X0,Y0. rewrite a,b. ring. }
  intro Q. assert (R: exists s, (s = same_names \/ s = swap_1_and_2) /\ same_arc m m (1/12) (1/4) s) by (destruct Q as [Q|Q]; [exists same_names|exists swap_1_and_2]; auto). clear Q. destruct R as [s [Hs [c [a [b [e [dx [dy [c0 [cs [He [ET K]]]]]]]]]]]]. assert (c3: c^3 = 3) by lra. rewrite c3 in K. apply (g7 (1/18) ltac:(lra)).
  replace (1/6) with (3*(1/18)) in Al by field. destruct (K (1/18) 1%nat ltac:(lra) b1) as [x1 [y1 _]]. destruct (K (1/18) 2%nat ltac:(lra) b2) as [x2 [y2 _]]. destruct (K (1/18) 3%nat ltac:(lra) b3) as [x3 [y3 _]].
  assert (Al': (x m (s 2%nat) (3*(1/18))-x m (s 1%nat) (3*(1/18)))*(y m (s 3%nat) (3*(1/18))-y m (s 1%nat) (3*(1/18)))-(y m (s 2%nat) (3*(1/18))-y m (s 1%nat) (3*(1/18)))*(x m (s 3%nat) (3*(1/18))-x m (s 1%nat) (3*(1/18))) = 0) by (unfold aligned in Al; destruct Hs as [->| ->]; unfold same_names; cbn [swap_1_and_2]; lra).
  rewrite x1,x2,x3,y1,y2,y3 in Al'. unfold aligned. set (t := 1/18) in *. assert (c4: c^2*c^2*e<>0) by (repeat apply Rmult_integral_contrapositive_currified; try (apply pow_nonzero; lra); destruct He; lra).
  apply (Rmult_eq_reg_l (c^2*c^2*e)); [|exact c4]. rewrite Rmult_0_r. rewrite <- Al'. transitivity (c^2*c^2*e*((a*a+b*b)*((x m 2%nat t-x m 1%nat t)*(y m 3%nat t-y m 1%nat t)-(y m 2%nat t-y m 1%nat t)*(x m 3%nat t-x m 1%nat t)))). rewrite cs. ring. ring. Qed.
