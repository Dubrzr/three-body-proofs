(* L'assemblage pour des masses comparables, et la ligne droite. *)
From Coq Require Import Reals Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep Milieu Triangles Absolu Paire Couvre Dense Ouvert. Open Scope R_scope.
Lemma nul a b : a^2+b^2<=0 -> a = 0 /\ b = 0. Proof. intro H. split; nra. Qed.
Lemma sqrt_p x : 0<sqrt x -> 0<x. Proof. intro H. destruct (Rle_or_lt x 0); auto. rewrite sqrt_neg_0 in H; lra. Qed.
Definition tri (m:nat->R) h A := triangle (m 0%nat) (m 1%nat) (m 2%nat) h A.
Definition join (m:nat->R) h A B := joined (m 0%nat) (m 1%nat) (m 2%nat) h A B.
Definition But (m:nat->R) h A B := forall eta, 0<eta -> exists B' d, tri m h B' /\ close eta B' B /\ 0<d /\ forall C, tri m h C -> close d C B' -> join m h A C.
(* ce que l'on sait d'un triangle d'energie h *)
Lemma faits m h A : tri m h A -> (forall j, (j<2)%nat -> m 0%nat*A 0%nat j+m 1%nat*A 1%nat j+m 2%nat*A 2%nat j = 0) /\ m 0%nat*square (A 0%nat)+m 1%nat*square (A 1%nat)+m 2%nat*square (A 2%nat) = 2*h /\
 (0<(A 0%nat 0%nat-A 1%nat 0%nat)^2+(A 0%nat 1%nat-A 1%nat 1%nat)^2 /\ 0<(A 0%nat 0%nat-A 2%nat 0%nat)^2+(A 0%nat 1%nat-A 2%nat 1%nat)^2 /\ 0<(A 1%nat 0%nat-A 2%nat 0%nat)^2+(A 1%nat 1%nat-A 2%nat 1%nat)^2).
Proof. intros [H1 [H2 [H3 [H4 H5]]]]. split. exact H1. split. rewrite <- H2. field. unfold dist in *. split; [|split]; now apply sqrt_p. Qed.
(* l'energie, vue d'une paire et du troisieme corps *)
Lemma autres ma mb mc a0 a1 a2 b0 b1 b2 E : ma*a0+mb*a1+mc*a2 = 0 -> ma*b0+mb*b1+mc*b2 = 0 -> ma*(a0^2+b0^2)+mb*(a1^2+b1^2)+mc*(a2^2+b2^2) = E -> ma*mb*((a0-a1)^2+(b0-b1)^2) = (ma+mb)*E-mc*(ma+mb+mc)*(a2^2+b2^2).
Proof. intros H1 H2 H3. rewrite <- H3. assert (Ha: ma*a0+mb*a1 = -(mc*a2)) by lra. assert (Hb: ma*b0+mb*b1 = -(mc*b2)) by lra. transitivity ((ma+mb)*(ma*(a0^2+b0^2)+mb*(a1^2+b1^2))-((ma*a0+mb*a1)^2+(ma*b0+mb*b1)^2)). ring. rewrite Ha,Hb. ring. Qed.
Theorem base m h A B : 0<m 0%nat -> 0<m 1%nat -> 0<m 2%nat -> 0<h -> tri m h A -> tri m h B -> va (m 0%nat) (m 1%nat) (m 2%nat) (2*h) (square (A 2%nat)) (square (B 0%nat)) -> But m h A B.
Proof. intros M0 M1 M2 Hh TA TB [HX [HY HD]] eta He. destruct (faits m h A TA) as [A1 [A2 [A3 [A4 A5]]]]. destruct (faits m h B TB) as [B1 [B2 [B3 [B4 B5]]]]. unfold tri,join in *. set (m0 := m 0%nat) in *. set (m1 := m 1%nat) in *. set (m2 := m 2%nat) in *. clearbody m0 m1 m2. set (E := 2*h) in *. assert (E0: 0<E) by (unfold E; lra).
 pose proof (A1 0%nat ltac:(lia)) as a0. pose proof (A1 1%nat ltac:(lia)) as a1. pose proof (B1 0%nat ltac:(lia)) as b0. pose proof (B1 1%nat ltac:(lia)) as b1. unfold square in *. set (MM := m0+m1+m2).
 set (q1 := A 2%nat 0%nat) in *. set (q2 := A 2%nat 1%nat) in *. set (y1 := A 0%nat 0%nat-A 1%nat 0%nat) in *. set (y2 := A 0%nat 1%nat-A 1%nat 1%nat) in *.
 set (c1 := B 0%nat 0%nat) in *. set (c2 := B 0%nat 1%nat) in *. set (e1 := B 2%nat 0%nat-B 1%nat 0%nat) in *. set (e2 := B 2%nat 1%nat-B 1%nat 1%nat) in *.
 assert (Hy: m0*m1*(y1^2+y2^2) = (m0+m1)*E-m2*MM*(q1^2+q2^2)) by now apply autres.
 assert (Hee: m1*m2*(e1^2+e2^2) = (m1+m2)*E-m0*MM*(c1^2+c2^2)). { rewrite (Rmult_comm m1 m2). unfold e1,e2. rewrite (autres m2 m1 m0 (B 2%nat 0%nat) (B 1%nat 0%nat) c1 (B 2%nat 1%nat) (B 1%nat 1%nat) c2 E); [unfold MM; ring|lra|lra|lra]. }
 assert (Pp: forall x y, 0<x -> 0<y -> 0<x*y) by (intros; now apply Rmult_lt_0_compat). pose proof (Pp _ _ M0 M1) as m01. pose proof (Pp _ _ M1 M2) as m12_. pose proof (Pp _ _ M0 M2) as m02. assert (HM: 0<MM) by (unfold MM; lra).
 assert (HR: 0<=(q1^2+q2^2)*(y1^2+y2^2)-d0 m0 m1 m2 q1 q2 y1 y2 c1 c2^2). { assert (Ey: y1^2+y2^2 = ((m0+m1)*E-m2*MM*(q1^2+q2^2))/(m0*m1)) by (rewrite <- Hy; field; lra). unfold d0. rewrite Ey.
   match goal with |- 0 <= ?x => replace x with (((m0+m1)/(2*(m0*m1)*m2))^2*Dd m0 m1 m2 E (q1^2+q2^2) (c1^2+c2^2)) by (unfold Dd,MM; field; repeat split; lra) end. apply Rmult_le_pos. apply pow2_ge_0. exact HD. }
 assert (He0: 0<e1^2+e2^2) by (unfold e1,e2; replace ((B 2%nat 0%nat-B 1%nat 0%nat)^2+(B 2%nat 1%nat-B 1%nat 1%nat)^2) with ((B 1%nat 0%nat-B 2%nat 0%nat)^2+(B 1%nat 1%nat-B 2%nat 1%nat)^2) by ring; exact B5).
 assert (Sq: forall k x y, 0<k -> 0<x^2+y^2 -> 0<(k*x)^2+(k*y)^2) by (intros k x y Hk Hxy; replace ((k*x)^2+(k*y)^2) with (k*k*(x^2+y^2)) by ring; apply Pp; auto).
 assert (Hv3: 0<(MM*q1+m0*y1)^2+(MM*q2+m0*y2)^2). { replace (MM*q1+m0*y1) with ((m0+m1)*-(A 1%nat 0%nat-q1)) by (unfold y1,MM; lra). replace (MM*q2+m0*y2) with ((m0+m1)*-(A 1%nat 1%nat-q2)) by (unfold y2,MM; lra). apply Sq. lra. replace ((-(A 1%nat 0%nat-q1))^2+(-(A 1%nat 1%nat-q2))^2) with ((A 1%nat 0%nat-q1)^2+(A 1%nat 1%nat-q2)^2) by ring. exact A5. }
 assert (Hv4: 0<(MM*q1-m1*y1)^2+(MM*q2-m1*y2)^2). { replace (MM*q1-m1*y1) with ((m0+m1)*-(A 0%nat 0%nat-q1)) by (unfold y1,MM; lra). replace (MM*q2-m1*y2) with ((m0+m1)*-(A 0%nat 1%nat-q2)) by (unfold y2,MM; lra). apply Sq. lra. replace ((-(A 0%nat 0%nat-q1))^2+(-(A 0%nat 1%nat-q2))^2) with ((A 0%nat 0%nat-q1)^2+(A 0%nat 1%nat-q2)^2) by ring. exact A4. }
 set (et := eta*((m1+m2)/MM)). assert (r_: 0<(m1+m2)/MM<=1) by (split; [apply Rdiv_lt_0_compat; lra|apply Rmult_le_reg_r with MM; auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l by lra; unfold MM; lra]). assert (et0: 0<et) by (unfold et; apply Pp; lra). assert (et1: et<=eta) by (unfold et; rewrite <- (Rmult_1_r eta) at 2; apply Rmult_le_compat_l; lra).
 destruct (dense_ m0 m1 m2 E q1 q2 y1 y2 c1 c2 e1 e2 M0 M1 M2 HX HY Hy Hee A3 He0 HR Hv3 Hv4 et et0) as [b1_ [b2_ [e1_ [e2_ [[N1 [N2 [N3 N4]]] [[P1 [P2 P3]] Bn]]]]]].
 set (cc := fun i:nat => match i with 0%nat => b1_ | 1%nat => b2_ | 2%nat => e1_ | _ => e2_ end). destruct (ouvert_ m0 m1 m2 q1 q2 y1 y2 M0 M1 M2 HX cc P1 Bn) as [d [d0_ Hd]].
 exists (fun i j => match i,j with 0%nat,0%nat => b1_ | 0%nat,_ => b2_ | 1%nat,0%nat => (-m0*b1_-m2*e1_)/(m1+m2) | 1%nat,_ => (-m0*b2_-m2*e2_)/(m1+m2) | _,0%nat => (-m0*b1_+m1*e1_)/(m1+m2) | _,_ => (-m0*b2_+m1*e2_)/(m1+m2) end),(d/2). split; [|split; [|split]].
 - (* c'est un triangle de la bonne energie *) destruct Bn as [W1 [W2 [k [s [Hk Bn]]]]]. cbv zeta in Bn. destruct Bn as [_ [[Ep1 Ep2] [_ [_ [C6 C7]]]]]. rewrite Ep1,Ep2 in C6,C7. split; [|split; [|split; [|split]]].
   + intros [|[|j]] Hj; [| |lia]; field; lra. + unfold square. transitivity ((m0*MM*(b1_^2+b2_^2)+m1*m2*(e1_^2+e2_^2))/(m1+m2)/2). unfold MM. field. lra. rewrite P3. unfold E,MM. field. lra.
   + unfold dist. apply sqrt_lt_R0. replace ((b1_-(-m0*b1_-m2*e1_)/(m1+m2))^2+(b2_-(-m0*b2_-m2*e2_)/(m1+m2))^2) with (((MM*b1_+m2*e1_)^2+(MM*b2_+m2*e2_)^2)*/((m1+m2)*(m1+m2))) by (unfold MM; field; lra). apply Pp; [|apply Rinv_0_lt_compat; apply Pp; lra]. destruct (Rle_or_lt ((MM*b1_+m2*e1_)^2+(MM*b2_+m2*e2_)^2) 0) as [L|L]; [|lra]. exfalso. apply C6. destruct (nul _ _ L) as [Z1 Z2]. unfold cx. transitivity (W1*(s*(MM*b1_+m2*e1_)+k*(MM*b2_+m2*e2_))-W2*(k*(MM*b1_+m2*e1_)-s*(MM*b2_+m2*e2_))). unfold MM. ring. rewrite Z1,Z2. ring.
   + unfold dist. apply sqrt_lt_R0. replace ((b1_-(-m0*b1_+m1*e1_)/(m1+m2))^2+(b2_-(-m0*b2_+m1*e2_)/(m1+m2))^2) with (((MM*b1_-m1*e1_)^2+(MM*b2_-m1*e2_)^2)*/((m1+m2)*(m1+m2))) by (unfold MM; field; lra). apply Pp; [|apply Rinv_0_lt_compat; apply Pp; lra]. destruct (Rle_or_lt ((MM*b1_-m1*e1_)^2+(MM*b2_-m1*e2_)^2) 0) as [L|L]; [|lra]. exfalso. apply C7. destruct (nul _ _ L) as [Z1 Z2]. unfold cx. transitivity (W1*(s*(MM*b1_-m1*e1_)+k*(MM*b2_-m1*e2_))-W2*(k*(MM*b1_-m1*e1_)-s*(MM*b2_-m1*e2_))). unfold MM. ring. rewrite Z1,Z2. ring.
   + unfold dist. apply sqrt_lt_R0. replace (((-m0*b1_-m2*e1_)/(m1+m2)-(-m0*b1_+m1*e1_)/(m1+m2))^2+((-m0*b2_-m2*e2_)/(m1+m2)-(-m0*b2_+m1*e2_)/(m1+m2))^2) with (e1_^2+e2_^2) by (field; lra). exact P2.
 - (* il est pres de B *) assert (Dm: forall ka kb u v u' v' x, 0<=ka -> 0<=kb -> ka+kb<=MM -> Rabs (u'-u)<=et -> Rabs (v'-v)<=et -> x = (-ka*u+kb*v)/(m1+m2) -> Rabs ((-ka*u'+kb*v')/(m1+m2)-x)<=eta).
   { intros ka kb u v u' v' x K1 K2 K3 Hu Hv ->. replace ((-ka*u'+kb*v')/(m1+m2)-(-ka*u+kb*v)/(m1+m2)) with ((-ka*(u'-u)+kb*(v'-v))*/(m1+m2)) by (field; lra). rewrite Rabs_mult,(Rabs_right (/(m1+m2))) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). apply Rmult_le_reg_r with (m1+m2). lra. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. apply Rle_trans with (ka*et+kb*et). apply ab2; apply abm; auto. rewrite Rabs_Ropp,Rabs_right; lra. rewrite Rabs_right; lra. apply Rle_trans with (MM*et). rewrite <- Rmult_plus_distr_r. apply Rmult_le_compat_r; lra. right. unfold et. field. lra. }
   assert (Dn: forall ka kb u v u' v' x, 0<=ka -> 0<=kb -> ka+kb<=MM -> Rabs (u'-u)<=et -> Rabs (v'-v)<=et -> x = (-ka*u-kb*v)/(m1+m2) -> Rabs ((-ka*u'-kb*v')/(m1+m2)-x)<=eta).
   { intros ka kb u v u' v' x K1 K2 K3 Hu Hv ->. replace ((-ka*u'-kb*v')/(m1+m2)-(-ka*u-kb*v)/(m1+m2)) with ((-ka*(u'-u)+-kb*(v'-v))*/(m1+m2)) by (field; lra). rewrite Rabs_mult,(Rabs_right (/(m1+m2))) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). apply Rmult_le_reg_r with (m1+m2). lra. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. apply Rle_trans with (ka*et+kb*et). apply ab2; apply abm; auto; rewrite Rabs_Ropp,Rabs_right; lra. apply Rle_trans with (MM*et). rewrite <- Rmult_plus_distr_r. apply Rmult_le_compat_r; lra. right. unfold et. field. lra. }
   assert (Dv: forall x y k, 0<k -> k*x = y -> x = y/k) by (intros x y k Hk <-; field; lra).
   intros [|[|[|i]]] [|[|j]] Hi Hj; try lia. eapply Rle_trans; [exact N1|exact et1]. eapply Rle_trans; [exact N2|exact et1].
   apply (Dn m0 m2 c1 e1); auto; try (unfold MM; lra). apply Dv. lra. unfold e1. lra. apply (Dn m0 m2 c2 e2); auto; try (unfold MM; lra). apply Dv. lra. unfold e2. lra.
   apply (Dm m0 m1 c1 e1); auto; try (unfold MM; lra). apply Dv. lra. unfold e1. lra. apply (Dm m0 m1 c2 e2); auto; try (unfold MM; lra). apply Dv. lra. unfold e2. lra.
 - lra.
 - (* tous les voisins conviennent *) intros C TC HC. apply (bonne_joined m0 m1 m2 h M0 M1 M2 Hh A C TA TC). change (Bon m0 m1 m2 q1 q2 y1 y2 (C 0%nat 0%nat) (C 0%nat 1%nat) (C 2%nat 0%nat-C 1%nat 0%nat) (C 2%nat 1%nat-C 1%nat 1%nat)).
   pose proof (HC 0%nat 0%nat ltac:(lia) ltac:(lia)) as h1. pose proof (HC 0%nat 1%nat ltac:(lia) ltac:(lia)) as h2. pose proof (HC 1%nat 0%nat ltac:(lia) ltac:(lia)) as h3. pose proof (HC 1%nat 1%nat ltac:(lia) ltac:(lia)) as h4. pose proof (HC 2%nat 0%nat ltac:(lia) ltac:(lia)) as h5. pose proof (HC 2%nat 1%nat ltac:(lia) ltac:(lia)) as h6. cbv beta iota in *.
   assert (F1: (-m0*b1_+m1*e1_)/(m1+m2)-(-m0*b1_-m2*e1_)/(m1+m2) = e1_) by (field; lra). assert (F2: (-m0*b2_+m1*e2_)/(m1+m2)-(-m0*b2_-m2*e2_)/(m1+m2) = e2_) by (field; lra). apply ab_ in h1,h2,h3,h4,h5,h6.
   apply Hd; cbn [cc]; apply Rabs_le; lra. Qed.
(* changer les numeros *)
Lemma tri_t f m h A : (f = t01 \/ f = t12) -> tri m h A -> tri (fun i => m (f i)) h (fun i => A (f i)).
Proof. intros Hf [H1 [H2 [H3 [H4 H5]]]]. unfold tri. assert (D: forall a b, dist a b = dist b a) by apply dsym. split; [|split]. intros j Hj. specialize (H1 j Hj). destruct Hf as [->| ->]; cbn; lra. rewrite <- H2. destruct Hf as [->| ->]; cbn; field. destruct Hf as [->| ->]; cbn; repeat split; auto; rewrite D; auto. Qed.
Lemma ff_ f i : (f = t01 \/ f = t12) -> f (f i) = i. Proof. intros [->| ->]; destruct i as [|[|[|i]]]; reflexivity. Qed.
Lemma f3 f i : (f = t01 \/ f = t12) -> (i<3)%nat -> (f i<3)%nat. Proof. intros [->| ->]; destruct i as [|[|[|i]]]; cbn; lia. Qed.
Lemma but_t f m h A B : (f = t01 \/ f = t12) -> But (fun i => m (f i)) h (fun i => A (f i)) (fun i => B (f i)) -> But m h A B.
Proof. intros Hf H eta He. destruct (H eta He) as [B' [d [T [C [d0_ J]]]]]. exists (fun i => B' (f i)),d. split. { apply (tri_t f) in T; auto. unfold tri in *. rewrite !ff_ in T by auto. exact T. } split. intros i j Hi Hj. specialize (C (f i) j (f3 f i Hf Hi) Hj). cbv beta in C. rewrite ff_ in C by auto. exact C. split. auto.
 intros C' TC HC. apply (joined_t f m h A C' Hf). apply J. now apply tri_t. intros i j Hi Hj. specialize (HC (f i) j (f3 f i Hf Hi) Hj). cbv beta in HC. rewrite ff_ in HC by auto. exact HC. Qed.
Lemma cotes_ m h A : 0<m 0%nat -> 0<m 1%nat -> 0<m 2%nat -> tri m h A -> cotes (m 0%nat) (m 1%nat) (m 2%nat) (2*h) (square (A 0%nat)) (square (A 1%nat)) (square (A 2%nat)).
Proof. intros M0 M1 M2 TA. destruct (faits m h A TA) as [A1 [A2 [A3 [A4 A5]]]]. set (m0 := m 0%nat) in *. set (m1 := m 1%nat) in *. set (m2 := m 2%nat) in *. clearbody m0 m1 m2. pose proof (A1 0%nat ltac:(lia)) as a0. pose proof (A1 1%nat ltac:(lia)) as a1. unfold square in *.
 set (x0 := A 0%nat 0%nat) in *. set (z0 := A 0%nat 1%nat) in *. set (x1 := A 1%nat 0%nat) in *. set (z1 := A 1%nat 1%nat) in *. set (x2 := A 2%nat 0%nat) in *. set (z2 := A 2%nat 1%nat) in *.
 assert (P: forall a b, 0<=a^2+b^2) by (intros; pose proof (pow2_ge_0 a); pose proof (pow2_ge_0 b); lra).
 assert (Z: forall a b c d, 0<(a-c)^2+(b-d)^2 -> 0<(a^2+b^2)+(c^2+d^2)). { intros a b c d H. pose proof (P a b). pose proof (P c d). destruct (Rle_or_lt ((a^2+b^2)+(c^2+d^2)) 0) as [L|L]; auto. exfalso. destruct (nul a b ltac:(lra)) as [-> ->]. destruct (nul c d ltac:(lra)) as [-> ->]. lra. }
 assert (G: forall mi mj mk a b c d e f, mi*a+mj*c+mk*e = 0 -> mi*b+mj*d+mk*f = 0 -> mi*(a^2+b^2)+mj*(c^2+d^2)+mk*(e^2+f^2) = 2*h -> 0<=Dd mi mk mj (2*h) (c^2+d^2) (a^2+b^2)).
 { intros mi mj mk a b c d e f H1 H2 H3. assert (E1: mk*(2*h-mi*(a^2+b^2)-mj*(c^2+d^2)) = (mi*a+mj*c)^2+(mi*b+mj*d)^2). { rewrite <- H3. replace (mi*a+mj*c) with (-(mk*e)) by lra. replace (mi*b+mj*d) with (-(mk*f)) by lra. ring. }
   unfold Dd. rewrite E1. replace (4*mi^2*mj^2*(c^2+d^2)*(a^2+b^2)-((mi*a+mj*c)^2+(mi*b+mj*d)^2-mi^2*(a^2+b^2)-mj^2*(c^2+d^2))^2) with ((2*mi*mj*(a*d-b*c))^2) by ring. apply pow2_ge_0. }
 split. auto. split. split; [|split]; apply Z; assumption. split. exact A2. split; [|split]. apply (G m0 m2 m1 x0 z0 x2 z2 x1 z1); lra. apply (G m0 m1 m2 x0 z0 x1 z1 x2 z2); lra. apply (G m1 m2 m0 x1 z1 x2 z2 x0 z0); lra. Qed.
(* Masses comparables : le produit de deux masses ne depasse jamais la troisieme multipliee par la somme des trois. C'est le cas des qu'aucun des trois astres n'est plus leger que 42 % d'un autre,
   ou pour deux astres egaux et un troisieme aussi lourd que l'on veut. Alors deux rencontres suffisent. *)
Definition comparable (m0 m1 m2:R) := m0*m1<=m2*(m0+m1+m2) /\ m0*m2<=m1*(m0+m1+m2) /\ m1*m2<=m0*(m0+m1+m2).
Theorem comparable_triangle : forall m0 m1 m2 h, 0<m0 -> 0<m1 -> 0<m2 -> comparable m0 m1 m2 -> 0<h -> forall A B, triangle m0 m1 m2 h A -> triangle m0 m1 m2 h B -> forall eta, 0<eta ->
 exists B' d, triangle m0 m1 m2 h B' /\ close eta B' B /\ 0<d /\ forall C, triangle m0 m1 m2 h C -> close d C B' -> joined m0 m1 m2 h A C.
Proof. intros mm0 mm1 mm2 h M0 M1 M2 [K2 [K1 K0]] Hh A B TA TB. set (m := fun i:nat => match i with 0%nat => mm0 | 1%nat => mm1 | _ => mm2 end). change (But m h A B). change (tri m h A) in TA. change (tri m h B) in TB. pose proof (cotes_ m h A M0 M1 M2 TA) as CA. pose proof (cotes_ m h B M0 M1 M2 TB) as CB.
 set (pos_ := fun m:nat->R => 0<m 0%nat /\ 0<m 1%nat /\ 0<m 2%nat).
 assert (Pt: forall f m, (f = t01 \/ f = t12) -> pos_ m -> pos_ (fun i => m (f i))) by (intros f m' [->| ->] [p0 [p1 p2]]; unfold pos_; cbn; auto).
 set (V := fun (m:nat->R) (A B:nat->point) j k i => va (m i) (m k) (m j) (2*h) (square (A j)) (square (B i))).
 assert (P20: forall m A B, pos_ m -> tri m h A -> tri m h B -> V m A B 2%nat 1%nat 0%nat -> But m h A B) by (intros m' A0 B0 [p0 [p1 p2]] T1 T2 W; now apply base).
 assert (Go: forall f j k i, (f = t01 \/ f = t12) -> (forall m A B, pos_ m -> tri m h A -> tri m h B -> V m A B (f j) (f k) (f i) -> But m h A B) -> forall m A B, pos_ m -> tri m h A -> tri m h B -> V m A B j k i -> But m h A B).
 { intros f j k i Hf H m' A0 B0 Hp T1 T2 W. apply (but_t f); auto. apply H; auto; try (now apply tri_t). unfold V. rewrite !ff_ by auto. exact W. }
 pose proof (Go t12 1%nat 2%nat 0%nat (or_intror eq_refl) P20) as P10. pose proof (Go t01 2%nat 0%nat 1%nat (or_introl eq_refl) P20) as P21. pose proof (Go t01 0%nat 2%nat 1%nat (or_introl eq_refl) P10) as P01. pose proof (Go t12 1%nat 0%nat 2%nat (or_intror eq_refl) P21) as P12. pose proof (Go t01 0%nat 1%nat 2%nat (or_introl eq_refl) P12) as P02.
 assert (Hp: pos_ m) by (split; auto). destruct (couvre _ _ _ _ _ _ _ _ _ _ M0 M1 M2 K2 K1 K0 CA CB) as [W|[W|[W|[W|[W|W]]]]]; [apply P20|apply P02|apply P10|apply P01|apply P21|apply P12]; auto. Qed.
(* du triangle equilateral a la ligne, pour trois masses egales *)
Lemma eq_li M h A B : 0<M -> 0<h -> triangle M M M h A -> triangle M M M h B -> equilateral A -> middle (B 0%nat) (B 1%nat) (B 2%nat) -> joined M M M h A B.
Proof. intros HM Hh TA TB [Q1 Q2] Mi. apply bonne_joined; auto. destruct (faits (fun _ => M) h A TA) as [A1 [A2 [A3 [A4 A5]]]]. destruct (faits (fun _ => M) h B TB) as [B1 [B2 _]]. cbv beta in *. set (E := 2*h/M). assert (E0: 0<E) by (apply Rdiv_lt_0_compat; lra). assert (Cm: forall x y, M*x = M*y -> x = y) by (intros; apply Rmult_eq_reg_l with M; lra).
 assert (a0: A 0%nat 0%nat+A 1%nat 0%nat+A 2%nat 0%nat = 0) by (apply Cm; pose proof (A1 0%nat ltac:(lia)); lra). assert (a1: A 0%nat 1%nat+A 1%nat 1%nat+A 2%nat 1%nat = 0) by (apply Cm; pose proof (A1 1%nat ltac:(lia)); lra). assert (b0: B 0%nat 0%nat+B 1%nat 0%nat+B 2%nat 0%nat = 0) by (apply Cm; pose proof (B1 0%nat ltac:(lia)); lra). assert (b1: B 0%nat 1%nat+B 1%nat 1%nat+B 2%nat 1%nat = 0) by (apply Cm; pose proof (B1 1%nat ltac:(lia)); lra).
 assert (A2': square (A 0%nat)+square (A 1%nat)+square (A 2%nat) = E) by (unfold E; rewrite <- A2; field; lra). assert (B2': square (B 0%nat)+square (B 1%nat)+square (B 2%nat) = E) by (unfold E; rewrite <- B2; field; lra). clear A1 A2 B1 B2. pose proof (Mi 0%nat ltac:(lia)) as i0. pose proof (Mi 1%nat ltac:(lia)) as i1. unfold square in *. unfold dist in Q1,Q2. apply sqrt_inj in Q1; try lra. apply sqrt_inj in Q2; try lra.
 change (Bon M M M (A 2%nat 0%nat) (A 2%nat 1%nat) (A 0%nat 0%nat-A 1%nat 0%nat) (A 0%nat 1%nat-A 1%nat 1%nat) (B 0%nat 0%nat) (B 0%nat 1%nat) (B 2%nat 0%nat-B 1%nat 0%nat) (B 2%nat 1%nat-B 1%nat 1%nat)).
 set (a00 := A 0%nat 0%nat) in *. set (a01 := A 0%nat 1%nat) in *. set (a10 := A 1%nat 0%nat) in *. set (a11 := A 1%nat 1%nat) in *. set (q1 := A 2%nat 0%nat) in *. set (q2 := A 2%nat 1%nat) in *. set (c1 := B 0%nat 0%nat) in *. set (c2 := B 0%nat 1%nat) in *. set (d1 := B 1%nat 0%nat) in *. set (d2 := B 1%nat 1%nat) in *. set (f1 := B 2%nat 0%nat) in *. set (f2 := B 2%nat 1%nat) in *.
 assert (d10: d1 = 0) by lra. assert (d20: d2 = 0) by lra. assert (f10: f1 = -c1) by lra. assert (f20: f2 = -c2) by lra. rewrite d10,d20,f10,f20 in *.
 assert (e10: a10 = -a00-q1) by lra. assert (e11: a11 = -a01-q2) by lra. rewrite e10,e11 in *. set (y1 := a00-(-a00-q1)). set (y2 := a01-(-a01-q2)).
 assert (Yq: y1*q1+y2*q2 = 0) by (unfold y1,y2; lra). assert (X3: 3*(q1^2+q2^2) = E) by lra. assert (Y3: y1^2+y2^2 = E) by (unfold y1,y2; lra). assert (C2: 2*(c1^2+c2^2) = E) by lra. clear Q1 Q2 A2' A3 A4 A5 B2'.
 set (X := q1^2+q2^2) in *. assert (X0: 0<X) by lra. set (S := y1*q2-y2*q1). assert (SS: S*S = 3*(X*X)). { transitivity ((y1^2+y2^2)*X-(y1*q1+y2*q2)^2). unfold S,X. ring. rewrite Yq,Y3,<- X3. ring. }
 set (g := sqrt 2). assert (g0: 0<g) by (apply sqrt_lt_R0; lra). assert (gg: g*g = 2) by (apply sqrt_sqrt; lra). assert (gX: 0<g*X) by now apply Rmult_lt_0_compat. assert (XX: 0<X*X) by now apply Rmult_lt_0_compat.
 set (W1 := -q1-g*q2). set (W2 := -q2+g*q1).
 assert (p1_: (M*W1-M*q1)/(M+M) = (W1-q1)/2) by (field; lra). assert (p2_: (M*W2-M*q2)/(M+M) = (W2-q2)/2) by (field; lra). set (p1 := (W1-q1)/2) in *. set (p2 := (W2-q2)/2) in *.
 assert (nW: W1^2+W2^2 = 3*X) by (unfold W1,W2; transitivity ((1+g*g)*X); [unfold X; ring|rewrite gg; ring]). assert (nP: p1^2+p2^2 = c1^2+c2^2). { transitivity ((4+g*g)*X/4). unfold p1,p2,W1,W2,X. field. rewrite gg. lra. }
 destruct (rot_ c1 c2 p1 p2 ltac:(lra) nP) as [Hk [Ek1 Ek2]]. set (k := (c1*p1+c2*p2)/(c1^2+c2^2)) in *. set (s := (c1*p2-c2*p1)/(c1^2+c2^2)) in *. clearbody k s.
 exists W1,W2,k,s. cbv zeta. rewrite p1_,p2_. split. exact Hk. split. rewrite nW. lra. split. split; assumption.
 assert (z1_: k*(-c1-0)-s*(-c2-0) = -p1) by (rewrite Ek1; ring). assert (z2_: s*(-c1-0)+k*(-c2-0) = -p2) by (rewrite Ek2; ring). rewrite z1_,z2_. unfold cx.
 assert (Fa: forall c x t, 0<c -> x<>0 -> t = c*x -> t<>0). { intros c x t Hc' Hx -> F. apply Rmult_integral in F. destruct F; lra. } assert (M2_: 0<M*M) by now apply Rmult_lt_0_compat.
 split; [split; [|split; [|split]]|split; [|split]].
 - replace (W1*q2-W2*q1) with (-(g*X)) by (unfold W1,W2,X; ring). lra.
 - replace (W1*y2-W2*y1) with (S-g*(y1*q1+y2*q2)) by (unfold W1,W2,S; ring). rewrite Yq. intro Z. assert (S = 0) by lra. rewrite H in SS. lra.
 - apply (Fa (M*M) (-2*S-3*(g*X)-g*(y1*q1+y2*q2)) _ M2_); [|unfold W1,W2,S,X; ring]. rewrite Yq. intro Z. assert (Z1: 2*S = -3*(g*X)) by lra. assert (Z2: (2*S)*(2*S) = 9*((g*g)*(X*X))) by (rewrite Z1; ring). rewrite gg in Z2. lra.
 - apply (Fa (M*M) (2*S-3*(g*X)+g*(y1*q1+y2*q2)) _ M2_); [|unfold W1,W2,S,X; ring]. rewrite Yq. intro Z. assert (Z1: 2*S = 3*(g*X)) by lra. assert (Z2: (2*S)*(2*S) = 9*((g*g)*(X*X))) by (rewrite Z1; ring). rewrite gg in Z2. lra.
 - apply (Fa M (-2*(g*X)) _ HM); [lra|unfold p1,p2,W1,W2,X; field].
 - apply (Fa M (g*X) _ HM); [lra|unfold p1,p2,W1,W2,X; field].
 - apply (Fa M (2*(g*X)) _ HM); [lra|unfold p1,p2,W1,W2,X; field]. Qed.
Lemma eq_t f A : (f = t01 \/ f = t12) -> equilateral A -> equilateral (fun i => A (f i)).
Proof. intros Hf [H1 H2]. assert (D: forall a b, dist a b = dist b a) by apply dsym. unfold equilateral. destruct Hf as [->| ->]; cbn. rewrite (D (A 1%nat) (A 0%nat)). split; congruence. rewrite (D (A 2%nat) (A 1%nat)). split; congruence. Qed.
Theorem equilateral_to_line : equilateral_to_line_statement.
Proof. intros M h HM Hh A B TA TB HA. assert (U: forall f, f = t01 \/ f = t12 -> middle (B (f 0%nat)) (B (f 1%nat)) (B (f 2%nat)) -> joined M M M h A B).
 { intros f Hf Mi. apply (joined_t f (fun _ => M) h A B Hf). apply (eq_li M h (fun i => A (f i)) (fun i => B (f i)) HM Hh); [now apply (tri_t f (fun _ => M))|now apply (tri_t f (fun _ => M))|now apply eq_t|exact Mi]. }
 intros [Mi|[Mi|Mi]]. exact (U t01 (or_introl eq_refl) Mi). exact (eq_li M h A B HM Hh TA TB HA Mi). exact (U t12 (or_intror eq_refl) Mi). Qed.
Theorem comparable_42 : forall m0 m1 m2, 0<m0 -> 0<m1 -> 0<m2 -> 42/100*m1<=m0 -> 42/100*m2<=m0 -> 42/100*m0<=m1 -> 42/100*m2<=m1 -> 42/100*m0<=m2 -> 42/100*m1<=m2 -> comparable m0 m1 m2.
Proof. intros m0 m1 m2 M0 M1 M2 H1 H2 H3 H4 H5 H6. assert (K: forall x y z, 0<x -> 0<y -> 0<z -> 42/100*x<=z -> 42/100*y<=z -> x*y<=z*(x+y+z)).
 { intros x y z Hx Hy Hz A B. assert (P: 0<=(z-42/100*x)*(z-42/100*y)) by (apply Rmult_le_pos; lra). destruct (Rle_or_lt x z); [nra|]. destruct (Rle_or_lt y z); [nra|]. assert (Q: 0<=(100/42*z-x)*(y-z)) by (apply Rmult_le_pos; lra). assert (Q': 0<=(100/42*z-y)*(x-z)) by (apply Rmult_le_pos; lra). nra. }
 unfold comparable. pose proof (K m0 m1 m2 M0 M1 M2 H5 H6). pose proof (K m0 m2 m1 M0 M2 M1 H3 H4). pose proof (K m1 m2 m0 M1 M2 M0 H1 H2). lra. Qed.
Theorem comparable_twins : forall m M, 0<m -> m<=M -> comparable M m m.
Proof. intros m M Hm H. assert (0<=(M-m)*m) by (apply Rmult_le_pos; lra). assert (0<m*m) by now apply Rmult_lt_0_compat. unfold comparable. split; [|split]; nra. Qed.
