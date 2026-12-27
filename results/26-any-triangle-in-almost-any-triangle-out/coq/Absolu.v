(* Des positions relatives aux positions des trois astres, dans le repere ou le centre de masse est immobile. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Fam26 Exact Triangles. Open Scope R_scope.
(* un angle pour chaque rotation *)
Lemma phi_ c s : c^2+s^2 = 1 -> exists phi, cos phi = c /\ sin phi = s.
Proof. intro H. assert (Hc: -1<=c<=1) by nra. destruct (Rle_or_lt 0 s) as [S0|S0].
 - exists (acos c). split. now apply cos_acos. rewrite sin_acos by lra. replace (1-c²) with (s^2) by (unfold Rsqr; lra). now apply sqrt_pow2.
 - exists (-acos c). split. rewrite cos_neg. now apply cos_acos. rewrite sin_neg,sin_acos by lra. replace (1-c²) with ((-s)^2) by (unfold Rsqr; lra). rewrite sqrt_pow2; lra. Qed.
Section Ab.
Variables m1 m2 m3 g E : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3) (Hg : 0<g).
Notation MM := (m1+m2+m3).
Variables a1 a2 b1 b2 w1 w2 u1 u2 : R->R. Hypothesis G : Glob m1 m2 m3 g E a1 a2 b1 b2 w1 w2 u1 u2.
(* i = 0, 1, 2 *)
Definition ens (x1 x2 y1 y2:R->R) (i:nat) (t:R) : point := fun j =>
 let a := match j with 0%nat => x1 t | _ => x2 t end in let b := match j with 0%nat => y1 t | _ => y2 t end in
 match i with 0%nat => a-(m1*a+m3*b)/MM | 1%nat => -((m1*a+m3*b)/MM) | _ => b-(m1*a+m3*b)/MM end.
Definition mvt := Motion (ens a1 a2 b1 b2) (ens w1 w2 u1 u2).
Lemma d01 t : dist (pos mvt 0 t) (pos mvt 1 t) = nr (a1 t) (a2 t). Proof. unfold dist,nr. cbn. f_equal. ring. Qed.
Lemma d21 t : dist (pos mvt 2 t) (pos mvt 1 t) = nr (b1 t) (b2 t). Proof. unfold dist,nr. cbn. f_equal. ring. Qed.
Lemma d02 t : dist (pos mvt 0 t) (pos mvt 2 t) = nr (a1 t-b1 t) (a2 t-b2 t). Proof. unfold dist,nr. cbn. f_equal. ring. Qed.
Lemma dsym a b : dist a b = dist b a. Proof. unfold dist. f_equal. ring. Qed.
Lemma dq_ (x y x' y':R->R) t X' Y' j k : is_derive x t X' -> is_derive y t Y' -> is_derive (fun t => k*x t+j*y t) t (k*X'+j*Y').
Proof. intros H1 H2. apply (is_derive_plus (fun t => k*x t) (fun t => j*y t)); now apply is_derive_scal. Qed.
Theorem newton_abs : newton (g*m1) (g*m2) (g*m3) mvt /\ no_collision mvt /\ forall t, energy (g*m1) (g*m2) (g*m3) mvt t = g*E/2.
Proof. assert (HM: 0<MM) by lra. split; [|split].
 - intros t j Hj. destruct (G t) as [[N1 [N2 N3]] [[D1 [D2 [D3 D4]]] [[F1 [F2 [F3 F4]]] _]]]. unfold pull.
   assert (Li: forall (x y f:R->R) x' y' l k1 k2, is_derive x t x' -> is_derive y t y' -> (forall t, f t = k1*x t+k2*y t) -> l = k1*x'+k2*y' -> is_derive f t l). { intros x y f x' y' l k1 k2 Dx Dy Ef ->. apply (is_derive_ext (fun t => k1*x t+k2*y t)). intro s. now rewrite Ef. apply (is_derive_plus (fun t => k1*x t) (fun t => k2*y t)); now apply is_derive_scal. }
   rewrite !(dsym (pos mvt 1 t) (pos mvt 0 t)),!(dsym (pos mvt 2 t) (pos mvt 0 t)),!(dsym (pos mvt 1 t) (pos mvt 2 t)),d01,d21,d02. set (n1 := nr (a1 t) (a2 t)) in *. set (n2 := nr (b1 t) (b2 t)) in *. set (n3 := nr (a1 t-b1 t) (a2 t-b2 t)) in *.
   destruct j as [|[|j]]; [| |lia]; cbn; (split; [|split; [|split; [|split; [|split]]]]).
   + apply (Li a1 b1 _ _ _ _ ((m2+m3)/MM) (-m3/MM) D1 D3); intros; field; lra. + apply (Li w1 u1 _ _ _ _ ((m2+m3)/MM) (-m3/MM) F1 F3); intros; field; repeat split; lra.
   + apply (Li a1 b1 _ _ _ _ (-m1/MM) (-m3/MM) D1 D3); intros; field; lra. + apply (Li w1 u1 _ _ _ _ (-m1/MM) (-m3/MM) F1 F3); intros; field; repeat split; lra.
   + apply (Li a1 b1 _ _ _ _ (-m1/MM) ((m1+m2)/MM) D1 D3); intros; field; lra. + apply (Li w1 u1 _ _ _ _ (-m1/MM) ((m1+m2)/MM) F1 F3); intros; field; repeat split; lra.
   + apply (Li a2 b2 _ _ _ _ ((m2+m3)/MM) (-m3/MM) D2 D4); intros; field; lra. + apply (Li w2 u2 _ _ _ _ ((m2+m3)/MM) (-m3/MM) F2 F4); intros; field; repeat split; lra.
   + apply (Li a2 b2 _ _ _ _ (-m1/MM) (-m3/MM) D2 D4); intros; field; lra. + apply (Li w2 u2 _ _ _ _ (-m1/MM) (-m3/MM) F2 F4); intros; field; repeat split; lra.
   + apply (Li a2 b2 _ _ _ _ (-m1/MM) ((m1+m2)/MM) D2 D4); intros; field; lra. + apply (Li w2 u2 _ _ _ _ (-m1/MM) ((m1+m2)/MM) F2 F4); intros; field; repeat split; lra.
 - intro t. destruct (G t) as [[N1 [N2 N3]] _]. rewrite (dsym (pos mvt 1 t) (pos mvt 2 t)),d01,d21,d02. auto.
 - intro t. destruct (G t) as [[N1 [N2 N3]] [_ [_ En]]]. unfold energy. rewrite (dsym (pos mvt 1 t) (pos mvt 2 t)),d01,d21,d02. rewrite <- En. unfold square,kin. cbn. field. repeat split; lra. Qed.
(* les limites *)
Lemma draws_abs s V : (s=1\/s=-1) -> (forall j, (j<2)%nat -> m1*V 0%nat j+m2*V 1%nat j+m3*V 2%nat j = 0) -> Tend a1 w1 s (V 0%nat 0%nat-V 1%nat 0%nat) -> Tend a2 w2 s (V 0%nat 1%nat-V 1%nat 1%nat) -> Tend b1 u1 s (V 2%nat 0%nat-V 1%nat 0%nat) -> Tend b2 u2 s (V 2%nat 1%nat-V 1%nat 1%nat) -> draws mvt s V.
Proof. intros Hs Hc T1 T2 T3 T4. assert (HM: 0<MM) by lra.
 assert (Li: forall (x y x' y' f f':R->R) l l' L k1 k2, Rabs k1<=1 -> Rabs k2<=1 -> Tend x x' s l -> Tend y y' s l' -> (forall t, f t = k1*x t+k2*y t) -> (forall t, f' t = k1*x' t+k2*y' t) -> L = k1*l+k2*l' -> forall eps, 0<eps -> exists T, forall t, T<=t -> Rabs (f' (s*t)-L)<=eps /\ Rabs (f (s*t)/(s*t)-L)<=eps).
 { intros x y x' y' f f' l l' L k1 k2 K1 K2 H1 H2 Ef Ef' -> eps He. destruct (H1 (eps/2) ltac:(lra)) as [S1 Q1]. destruct (H2 (eps/2) ltac:(lra)) as [S2 Q2]. exists (Rmax S1 S2). intros t Ht. pose proof (Rmax_l S1 S2). pose proof (Rmax_r S1 S2). destruct (Q1 t ltac:(lra)) as [A1 A2]. destruct (Q2 t ltac:(lra)) as [A3 A4]. rewrite Ef,Ef'.
   assert (Cb: forall p q, Rabs p<=eps/2 -> Rabs q<=eps/2 -> Rabs (k1*p+k2*q)<=eps). { intros p q Hp Hq. eapply Rle_trans. apply Rabs_triang. rewrite !Rabs_mult. pose proof (Rabs_pos p). pose proof (Rabs_pos q). pose proof (Rabs_pos k1). pose proof (Rabs_pos k2). nra. }
   split. replace (k1*x' (s*t)+k2*y' (s*t)-(k1*l+k2*l')) with (k1*(x' (s*t)-l)+k2*(y' (s*t)-l')) by ring. now apply Cb. replace ((k1*x (s*t)+k2*y (s*t))/(s*t)-(k1*l+k2*l')) with (k1*(x (s*t)/(s*t)-l)+k2*(y (s*t)/(s*t)-l')) by (unfold Rdiv; ring). now apply Cb. }
 assert (Bk: forall p, -MM<=p<=MM -> Rabs (p/MM)<=1). { intros p Hp. unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/MM)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). apply Rmult_le_reg_r with MM; auto. rewrite Rmult_assoc,Rinv_l by lra. rewrite Rmult_1_l,Rmult_1_r. apply Rabs_le. lra. }
 pose proof (Hc 0%nat ltac:(lia)) as C0. pose proof (Hc 1%nat ltac:(lia)) as C1.
 assert (Vv: forall x y z, m1*x+m2*y+m3*z = 0 -> x = (m2+m3)/MM*(x-y)+-m3/MM*(z-y) /\ y = -m1/MM*(x-y)+-m3/MM*(z-y) /\ z = -m1/MM*(x-y)+(m1+m2)/MM*(z-y)).
 { intros x y z H. assert (Hy: y = -(m1*x+m3*z)/m2) by (apply Rmult_eq_reg_l with m2; [|lra]; replace (m2*(-(m1*x+m3*z)/m2)) with (-(m1*x+m3*z)) by (field; lra); lra). rewrite Hy. repeat split; field; lra. }
 destruct (Vv _ _ _ C0) as [v1 [v2 v3]]. destruct (Vv _ _ _ C1) as [v4 [v5 v6]].
 intros i j Hi Hj eps He. destruct j as [|[|j]]; [| |lia]; (destruct i as [|[|[|i]]]; [| | |lia]).
 - apply (Li a1 b1 w1 u1 (fun t => pos mvt 0 t 0%nat) (fun t => vel mvt 0 t 0%nat) _ _ _ ((m2+m3)/MM) (-m3/MM)) with (3:=T1) (4:=T3); auto; try (apply Bk; lra); intros; cbn; field; lra.
 - apply (Li a1 b1 w1 u1 (fun t => pos mvt 1 t 0%nat) (fun t => vel mvt 1 t 0%nat) _ _ _ (-m1/MM) (-m3/MM)) with (3:=T1) (4:=T3); auto; try (apply Bk; lra); intros; cbn; field; lra.
 - apply (Li a1 b1 w1 u1 (fun t => pos mvt 2 t 0%nat) (fun t => vel mvt 2 t 0%nat) _ _ _ (-m1/MM) ((m1+m2)/MM)) with (3:=T1) (4:=T3); auto; try (apply Bk; lra); intros; cbn; field; lra.
 - apply (Li a2 b2 w2 u2 (fun t => pos mvt 0 t 1%nat) (fun t => vel mvt 0 t 1%nat) _ _ _ ((m2+m3)/MM) (-m3/MM)) with (3:=T2) (4:=T4); auto; try (apply Bk; lra); intros; cbn; field; lra.
 - apply (Li a2 b2 w2 u2 (fun t => pos mvt 1 t 1%nat) (fun t => vel mvt 1 t 1%nat) _ _ _ (-m1/MM) (-m3/MM)) with (3:=T2) (4:=T4); auto; try (apply Bk; lra); intros; cbn; field; lra.
 - apply (Li a2 b2 w2 u2 (fun t => pos mvt 2 t 1%nat) (fun t => vel mvt 2 t 1%nat) _ _ _ (-m1/MM) ((m1+m2)/MM)) with (3:=T2) (4:=T4); auto; try (apply Bk; lra); intros; cbn; field; lra. Qed.
End Ab.
