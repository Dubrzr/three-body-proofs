(* L'assemblage final, pour trois astres egaux. *)
From Coq Require Import Reals Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep Milieu Triangles Absolu Paire Couvre Dense Ouvert. Open Scope R_scope.
Lemma nul a b : a^2+b^2<=0 -> a = 0 /\ b = 0. Proof. intro H. split; nra. Qed.
Lemma sqrt_p x : 0<sqrt x -> 0<x. Proof. intro H. destruct (Rle_or_lt x 0); auto. rewrite sqrt_neg_0 in H; lra. Qed.
(* ce que l'on sait d'un triangle d'energie h *)
Lemma faits M h A : 0<M -> triangle M M M h A -> let E := 2*h/M in (forall j, (j<2)%nat -> A 0%nat j+A 1%nat j+A 2%nat j = 0) /\ square (A 0%nat)+square (A 1%nat)+square (A 2%nat) = E /\
 (0<(A 0%nat 0%nat-A 1%nat 0%nat)^2+(A 0%nat 1%nat-A 1%nat 1%nat)^2 /\ 0<(A 0%nat 0%nat-A 2%nat 0%nat)^2+(A 0%nat 1%nat-A 2%nat 1%nat)^2 /\ 0<(A 1%nat 0%nat-A 2%nat 0%nat)^2+(A 1%nat 1%nat-A 2%nat 1%nat)^2).
Proof. intros HM [H1 [H2 [H3 [H4 H5]]]] E. split. intros j Hj. specialize (H1 j Hj). apply Rmult_eq_reg_l with M; lra. split. unfold E. rewrite <- H2. field. lra. unfold dist in *. split; [|split]; now apply sqrt_p. Qed.
Lemma autres a0 a1 a2 b0 b1 b2 E : a0+a1+a2 = 0 -> b0+b1+b2 = 0 -> (a0^2+b0^2)+(a1^2+b1^2)+(a2^2+b2^2) = E -> (a0-a1)^2+(b0-b1)^2 = 2*E-3*(a2^2+b2^2).
Proof. intros H1 H2 H3. assert (a2 = -a0-a1) by lra. assert (b2 = -b0-b1) by lra. subst. ring. Qed.
Definition But M h A B := forall eta, 0<eta -> exists B' d, triangle M M M h B' /\ close eta B' B /\ 0<d /\ forall C, triangle M M M h C -> close d C B' -> joined M M M h A C.
Definition xi_ (h M:R) (A:nat->point) i := square (A i)/(2*h/M).
Theorem base M h A B : 0<M -> 0<h -> triangle M M M h A -> triangle M M M h B -> va (xi_ h M A 2) (xi_ h M B 0) -> But M h A B.
Proof. intros HM Hh TA TB [V1 [V2 V3]] eta He. destruct (faits M h A HM TA) as [A1 [A2 [A3 [A4 A5]]]]. destruct (faits M h B HM TB) as [B1 [B2 [B3 [B4 B5]]]]. unfold xi_ in V1,V2,V3. set (E := 2*h/M) in *. assert (E0: 0<E) by (apply Rdiv_lt_0_compat; lra). cbv zeta in *.
 pose proof (A1 0%nat ltac:(lia)) as a0. pose proof (A1 1%nat ltac:(lia)) as a1. pose proof (B1 0%nat ltac:(lia)) as b0. pose proof (B1 1%nat ltac:(lia)) as b1. unfold square in *.
 set (q1 := A 2%nat 0%nat) in *. set (q2 := A 2%nat 1%nat) in *. set (y1 := A 0%nat 0%nat-A 1%nat 0%nat) in *. set (y2 := A 0%nat 1%nat-A 1%nat 1%nat) in *.
 set (c1 := B 0%nat 0%nat) in *. set (c2 := B 0%nat 1%nat) in *. set (e1 := B 2%nat 0%nat-B 1%nat 0%nat) in *. set (e2 := B 2%nat 1%nat-B 1%nat 1%nat) in *.
 assert (Hy: y1^2+y2^2 = 2*E-3*(q1^2+q2^2)) by now apply autres. assert (Hee: e1^2+e2^2 = 2*E-3*(c1^2+c2^2)). { apply (autres (B 2%nat 0%nat) (B 1%nat 0%nat) c1 (B 2%nat 1%nat) (B 1%nat 1%nat) c2); unfold c1,c2 in *; lra. }
 assert (Ps: forall x, 1/6<=x/E -> 0<x). { intros x Hx. assert (0<x/E) by lra. replace x with (x/E*E) by (field; lra). now apply Rmult_lt_0_compat. } pose proof (Ps _ V1) as HX. pose proof (Ps _ V2) as HY.
 assert (HR: 0<=(q1^2+q2^2)*(2*E-3*(q1^2+q2^2))-(E-(q1^2+q2^2)-2*(c1^2+c2^2))^2). { set (X := q1^2+q2^2) in *. set (Y := c1^2+c2^2) in *. replace (X*(2*E-3*X)-(E-X-2*Y)^2) with (E^2*-Q (X/E) (Y/E)) by (unfold Q; field; lra). apply Rmult_le_pos. apply pow2_ge_0. lra. }
 assert (He0: 0<e1^2+e2^2) by (unfold e1,e2; replace ((B 2%nat 0%nat-B 1%nat 0%nat)^2+(B 2%nat 1%nat-B 1%nat 1%nat)^2) with ((B 1%nat 0%nat-B 2%nat 0%nat)^2+(B 1%nat 1%nat-B 2%nat 1%nat)^2) by ring; exact B5).
 assert (Hv3: 0<(3*q1+y1)^2+(3*q2+y2)^2). { replace (3*q1+y1) with (-2*(A 1%nat 0%nat-q1)) by (unfold y1; lra). replace (3*q2+y2) with (-2*(A 1%nat 1%nat-q2)) by (unfold y2; lra). replace ((-2*(A 1%nat 0%nat-q1))^2+(-2*(A 1%nat 1%nat-q2))^2) with (4*((A 1%nat 0%nat-q1)^2+(A 1%nat 1%nat-q2)^2)) by ring. lra. }
 assert (Hv4: 0<(3*q1-y1)^2+(3*q2-y2)^2). { replace (3*q1-y1) with (-2*(A 0%nat 0%nat-q1)) by (unfold y1; lra). replace (3*q2-y2) with (-2*(A 0%nat 1%nat-q2)) by (unfold y2; lra). replace ((-2*(A 0%nat 0%nat-q1))^2+(-2*(A 0%nat 1%nat-q2))^2) with (4*((A 0%nat 0%nat-q1)^2+(A 0%nat 1%nat-q2)^2)) by ring. lra. }
 destruct (dense_ E q1 q2 y1 y2 c1 c2 e1 e2 HX HY Hy Hee A3 He0 HR Hv3 Hv4 eta He) as [b1_ [b2_ [e1_ [e2_ [[N1 [N2 [N3 N4]]] [[P1 [P2 P3]] Bn]]]]]].
 set (cc := fun i:nat => match i with 0%nat => b1_ | 1%nat => b2_ | 2%nat => e1_ | _ => e2_ end). destruct (ouvert_ E q1 q2 y1 y2 HX Hy cc P1 Bn) as [d [d0 Hd]].
 exists (fun i j => match i,j with 0%nat,0%nat => b1_ | 0%nat,_ => b2_ | 1%nat,0%nat => (-b1_-e1_)/2 | 1%nat,_ => (-b2_-e2_)/2 | _,0%nat => (-b1_+e1_)/2 | _,_ => (-b2_+e2_)/2 end),(d/2). split; [|split; [|split]].
 - (* c'est un triangle de la bonne energie *) destruct Bn as [W1 [W2 [k [s [Hk Bn]]]]]. cbv zeta in Bn. destruct Bn as [_ [[Ep1 Ep2] [_ [_ [C6 C7]]]]]. split; [|split; [|split; [|split]]].
   + intros [|[|j]] Hj; [| |lia]; field. + unfold square. transitivity (M*(3*(b1_^2+b2_^2)+(e1_^2+e2_^2))/4). field. rewrite P3. unfold E. field. lra.
   + unfold dist. apply sqrt_lt_R0. replace ((b1_-(-b1_-e1_)/2)^2+(b2_-(-b2_-e2_)/2)^2) with (((3*b1_+e1_)^2+(3*b2_+e2_)^2)/4) by field. destruct (Rle_or_lt ((3*b1_+e1_)^2+(3*b2_+e2_)^2) 0) as [L|L]; [|lra]. exfalso. apply C6. destruct (nul _ _ L) as [Z1 Z2]. rewrite Ep1,Ep2. unfold cx. transitivity (W1*(s*(3*b1_+e1_)+k*(3*b2_+e2_))-W2*(k*(3*b1_+e1_)-s*(3*b2_+e2_))). ring. rewrite Z1,Z2. ring.
   + unfold dist. apply sqrt_lt_R0. replace ((b1_-(-b1_+e1_)/2)^2+(b2_-(-b2_+e2_)/2)^2) with (((3*b1_-e1_)^2+(3*b2_-e2_)^2)/4) by field. destruct (Rle_or_lt ((3*b1_-e1_)^2+(3*b2_-e2_)^2) 0) as [L|L]; [|lra]. exfalso. apply C7. destruct (nul _ _ L) as [Z1 Z2]. rewrite Ep1,Ep2. unfold cx. transitivity (W1*(s*(3*b1_-e1_)+k*(3*b2_-e2_))-W2*(k*(3*b1_-e1_)-s*(3*b2_-e2_))). ring. rewrite Z1,Z2. ring.
   + unfold dist. apply sqrt_lt_R0. replace (((-b1_-e1_)/2-(-b1_+e1_)/2)^2+((-b2_-e2_)/2-(-b2_+e2_)/2)^2) with (e1_^2+e2_^2) by field. exact P2.
 - (* il est pres de B *) assert (Dm: forall u v u' v' x, Rabs (u'-u)<=eta -> Rabs (v'-v)<=eta -> x = (-u+v)/2 -> Rabs ((-u'+v')/2-x)<=eta). { intros u v u' v' x Hu Hv ->. apply ab_ in Hu,Hv. apply Rabs_le. lra. }
   assert (Dn: forall u v u' v' x, Rabs (u'-u)<=eta -> Rabs (v'-v)<=eta -> x = (-u-v)/2 -> Rabs ((-u'-v')/2-x)<=eta). { intros u v u' v' x Hu Hv ->. apply ab_ in Hu,Hv. apply Rabs_le. lra. }
   intros [|[|[|i]]] [|[|j]] Hi Hj; try lia. exact N1. exact N2. apply (Dn c1 e1); auto; unfold e1; lra. apply (Dn c2 e2); auto; unfold e2; lra. apply (Dm c1 e1); auto; unfold e1; lra. apply (Dm c2 e2); auto; unfold e2; lra.
 - lra.
 - (* tous les voisins conviennent *) intros C TC HC. apply bonne_joined; auto. change (Bon q1 q2 y1 y2 (C 0%nat 0%nat) (C 0%nat 1%nat) (C 2%nat 0%nat-C 1%nat 0%nat) (C 2%nat 1%nat-C 1%nat 1%nat)).
   pose proof (HC 0%nat 0%nat ltac:(lia) ltac:(lia)) as h1. pose proof (HC 0%nat 1%nat ltac:(lia) ltac:(lia)) as h2. pose proof (HC 1%nat 0%nat ltac:(lia) ltac:(lia)) as h3. pose proof (HC 1%nat 1%nat ltac:(lia) ltac:(lia)) as h4. pose proof (HC 2%nat 0%nat ltac:(lia) ltac:(lia)) as h5. pose proof (HC 2%nat 1%nat ltac:(lia) ltac:(lia)) as h6. cbv beta iota in *. apply ab_ in h1,h2,h3,h4,h5,h6.
   apply Hd; cbn [cc]; apply Rabs_le; lra. Qed.
(* changer les numeros *)
Lemma tri_t f M h A : (f = t01 \/ f = t12) -> triangle M M M h A -> triangle M M M h (fun i => A (f i)).
Proof. intros Hf [H1 [H2 [H3 [H4 H5]]]]. assert (D: forall a b, dist a b = dist b a) by apply dsym. split; [|split]. intros j Hj. specialize (H1 j Hj). destruct Hf as [->| ->]; cbn; lra. rewrite <- H2. destruct Hf as [->| ->]; cbn; field. destruct Hf as [->| ->]; cbn; repeat split; auto; rewrite D; auto. Qed.
Lemma ff_ f i : (f = t01 \/ f = t12) -> f (f i) = i. Proof. intros [->| ->]; destruct i as [|[|[|i]]]; reflexivity. Qed.
Lemma f3 f i : (f = t01 \/ f = t12) -> (i<3)%nat -> (f i<3)%nat. Proof. intros [->| ->]; destruct i as [|[|[|i]]]; cbn; lia. Qed.
Lemma but_t f M h A B : (f = t01 \/ f = t12) -> But M h (fun i => A (f i)) (fun i => B (f i)) -> But M h A B.
Proof. intros Hf H eta He. destruct (H eta He) as [B' [d [T [C [d0 J]]]]]. exists (fun i => B' (f i)),d. split. now apply tri_t. split. intros i j Hi Hj. specialize (C (f i) j (f3 f i Hf Hi) Hj). cbv beta in C. rewrite ff_ in C by auto. exact C. split. auto.
 intros C' TC HC. apply (joined_t f); auto. apply J. now apply tri_t. intros i j Hi Hj. specialize (HC (f i) j (f3 f i Hf Hi) Hj). cbv beta in HC. rewrite ff_ in HC by auto. exact HC. Qed.
Lemma cotes_ M h A : 0<M -> 0<h -> triangle M M M h A -> cotes (xi_ h M A 0) (xi_ h M A 1) (xi_ h M A 2).
Proof. intros HM Hh TA. destruct (faits M h A HM TA) as [A1 [A2 [A3 [A4 A5]]]]. unfold xi_. set (E := 2*h/M) in *. assert (E0: 0<E) by (apply Rdiv_lt_0_compat; lra). cbv zeta in *. pose proof (A1 0%nat ltac:(lia)) as a0. pose proof (A1 1%nat ltac:(lia)) as a1. unfold square in *.
 pose proof (autres _ _ _ _ _ _ E a0 a1 A2) as T2. pose proof (autres (A 0%nat 0%nat) (A 2%nat 0%nat) (A 1%nat 0%nat) (A 0%nat 1%nat) (A 2%nat 1%nat) (A 1%nat 1%nat) E ltac:(lra) ltac:(lra) ltac:(lra)) as T1. pose proof (autres (A 1%nat 0%nat) (A 2%nat 0%nat) (A 0%nat 0%nat) (A 1%nat 1%nat) (A 2%nat 1%nat) (A 0%nat 1%nat) E ltac:(lra) ltac:(lra) ltac:(lra)) as T0.
 assert (P: forall a b, 0<=a^2+b^2) by (intros; pose proof (pow2_ge_0 a); pose proof (pow2_ge_0 b); lra).
 assert (S: forall x, 0<=x -> 0<2*E-3*x -> 0<=x/E<=2/3). { intros x H1 H2. split. apply Rmult_le_pos; auto. apply Rlt_le. now apply Rinv_0_lt_compat. apply Rmult_le_reg_r with E; auto. replace (x/E*E) with x by (field; lra). lra. }
 split; [|split]. split; [|split]; apply S; auto; lra. transitivity ((A 0%nat 0%nat^2+A 0%nat 1%nat^2+(A 1%nat 0%nat^2+A 1%nat 1%nat^2)+(A 2%nat 0%nat^2+A 2%nat 1%nat^2))/E). field. lra. rewrite A2. field. lra.
 set (a := A 0%nat 0%nat) in *. set (b := A 0%nat 1%nat) in *. set (a' := A 1%nat 0%nat) in *. set (b' := A 1%nat 1%nat) in *. assert (c1: A 2%nat 0%nat = -a-a') by lra. assert (c2: A 2%nat 1%nat = -b-b') by lra. rewrite c1,c2 in *.
 assert (E2: 0<E^2) by now apply pow_lt.
 assert (Fi: forall X Y, E^2*Q (X/E) (Y/E) = -(4*(a*b'-b*a')^2) -> Q (X/E) (Y/E)<=0). { intros X Y H. destruct (Rle_or_lt (Q (X/E) (Y/E)) 0); auto. assert (0<E^2*Q (X/E) (Y/E)) by now apply Rmult_lt_0_compat. pose proof (pow2_ge_0 (a*b'-b*a')). lra. }
 assert (Hr: forall X Y, E^2*Q (X/E) (Y/E) = (2*Y-(E-X))^2-X*(2*E-3*X)) by (intros; unfold Q; field; lra).
 split; [|split]; apply Fi; rewrite Hr,<- A2; ring. Qed.
Theorem any_triangle : any_triangle_statement.
Proof. intros M h HM Hh A B TA TB. change (But M h A B). pose proof (cotes_ M h A HM Hh TA) as CA. pose proof (cotes_ M h B HM Hh TB) as CB.
 assert (P20: forall A B, triangle M M M h A -> triangle M M M h B -> va (xi_ h M A 2) (xi_ h M B 0) -> But M h A B) by (intros; now apply base).
 assert (P10: forall A B, triangle M M M h A -> triangle M M M h B -> va (xi_ h M A 1) (xi_ h M B 0) -> But M h A B) by (intros A0 B0 T1 T2 V; apply (but_t t12); auto; apply P20; [now apply tri_t; auto|now apply tri_t; auto|exact V]).
 assert (P21: forall A B, triangle M M M h A -> triangle M M M h B -> va (xi_ h M A 2) (xi_ h M B 1) -> But M h A B) by (intros A0 B0 T1 T2 V; apply (but_t t01); auto; apply P20; [now apply tri_t; auto|now apply tri_t; auto|exact V]).
 assert (P01: forall A B, triangle M M M h A -> triangle M M M h B -> va (xi_ h M A 0) (xi_ h M B 1) -> But M h A B) by (intros A0 B0 T1 T2 V; apply (but_t t01); auto; apply P10; [now apply tri_t; auto|now apply tri_t; auto|exact V]).
 assert (P12: forall A B, triangle M M M h A -> triangle M M M h B -> va (xi_ h M A 1) (xi_ h M B 2) -> But M h A B) by (intros A0 B0 T1 T2 V; apply (but_t t12); auto; apply P21; [now apply tri_t; auto|now apply tri_t; auto|exact V]).
 assert (P02: forall A B, triangle M M M h A -> triangle M M M h B -> va (xi_ h M A 0) (xi_ h M B 2) -> But M h A B) by (intros A0 B0 T1 T2 V; apply (but_t t01); auto; apply P12; [now apply tri_t; auto|now apply tri_t; auto|exact V]).
 destruct (couvre _ _ _ _ _ _ CA CB) as [V|[V|[V|[V|[V|V]]]]]; auto. Qed.
(* du triangle equilateral a la ligne *)
Lemma eq_li M h A B : 0<M -> 0<h -> triangle M M M h A -> triangle M M M h B -> equilateral A -> middle (B 0%nat) (B 1%nat) (B 2%nat) -> joined M M M h A B.
Proof. intros HM Hh TA TB [Q1 Q2] Mi. apply bonne_joined; auto. destruct (faits M h A HM TA) as [A1 [A2 [A3 [A4 A5]]]]. destruct (faits M h B HM TB) as [B1 [B2 _]]. set (E := 2*h/M) in *. assert (E0: 0<E) by (apply Rdiv_lt_0_compat; lra). cbv zeta in *.
 pose proof (A1 0%nat ltac:(lia)) as a0. pose proof (A1 1%nat ltac:(lia)) as a1. pose proof (B1 0%nat ltac:(lia)) as b0. pose proof (B1 1%nat ltac:(lia)) as b1. pose proof (Mi 0%nat ltac:(lia)) as m0. pose proof (Mi 1%nat ltac:(lia)) as m1. unfold square in *. unfold dist in Q1,Q2. apply sqrt_inj in Q1; try lra. apply sqrt_inj in Q2; try lra.
 change (Bon (A 2%nat 0%nat) (A 2%nat 1%nat) (A 0%nat 0%nat-A 1%nat 0%nat) (A 0%nat 1%nat-A 1%nat 1%nat) (B 0%nat 0%nat) (B 0%nat 1%nat) (B 2%nat 0%nat-B 1%nat 0%nat) (B 2%nat 1%nat-B 1%nat 1%nat)).
 set (a00 := A 0%nat 0%nat) in *. set (a01 := A 0%nat 1%nat) in *. set (a10 := A 1%nat 0%nat) in *. set (a11 := A 1%nat 1%nat) in *. set (q1 := A 2%nat 0%nat) in *. set (q2 := A 2%nat 1%nat) in *. set (c1 := B 0%nat 0%nat) in *. set (c2 := B 0%nat 1%nat) in *. set (d1 := B 1%nat 0%nat) in *. set (d2 := B 1%nat 1%nat) in *. set (f1 := B 2%nat 0%nat) in *. set (f2 := B 2%nat 1%nat) in *.
 assert (d10: d1 = 0) by lra. assert (d20: d2 = 0) by lra. assert (f10: f1 = -c1) by lra. assert (f20: f2 = -c2) by lra. rewrite d10,d20,f10,f20 in *.
 assert (e10: a10 = -a00-q1) by lra. assert (e11: a11 = -a01-q2) by lra. rewrite e10,e11 in *. set (y1 := a00-(-a00-q1)). set (y2 := a01-(-a01-q2)).
 (* les longueurs *)
 assert (Yq: y1*q1+y2*q2 = 0) by (unfold y1,y2; lra). assert (X3: 3*(q1^2+q2^2) = E) by lra. assert (Y3: y1^2+y2^2 = E) by (unfold y1,y2; lra). assert (C2: 2*(c1^2+c2^2) = E) by lra. clear Q1 Q2 A2 A3 A4 A5 B2.
 set (X := q1^2+q2^2) in *. assert (X0: 0<X) by lra. set (S := y1*q2-y2*q1). assert (SS: S*S = 3*(X*X)). { transitivity ((y1^2+y2^2)*X-(y1*q1+y2*q2)^2). unfold S,X. ring. rewrite Yq,Y3,<- X3. ring. }
 set (g := sqrt 2). assert (g0: 0<g) by (apply sqrt_lt_R0; lra). assert (gg: g*g = 2) by (apply sqrt_sqrt; lra). assert (gX: 0<g*X) by now apply Rmult_lt_0_compat.
 set (W1 := -q1-g*q2). set (W2 := -q2+g*q1). set (p1 := (W1-q1)/2). set (p2 := (W2-q2)/2).
 assert (nW: W1^2+W2^2 = 3*X) by (unfold W1,W2; transitivity ((1+g*g)*X); [unfold X; ring|rewrite gg; ring]). assert (nP: p1^2+p2^2 = c1^2+c2^2). { transitivity ((4+g*g)*X/4). unfold p1,p2,W1,W2,X. field. rewrite gg. lra. }
 destruct (rot_ c1 c2 p1 p2 ltac:(lra) nP) as [Hk [Ek1 Ek2]]. set (k := (c1*p1+c2*p2)/(c1^2+c2^2)) in *. set (s := (c1*p2-c2*p1)/(c1^2+c2^2)) in *. clearbody k s.
 exists W1,W2,k,s. cbv zeta. fold p1 p2. split. exact Hk. split. rewrite nW. lra. split. split; assumption.
 assert (z1_: k*(-c1-0)-s*(-c2-0) = -p1) by (rewrite Ek1; ring). assert (z2_: s*(-c1-0)+k*(-c2-0) = -p2) by (rewrite Ek2; ring). rewrite z1_,z2_. unfold cx.
 split; [split; [|split; [|split]]|split; [|split]].
 - replace (W1*q2-W2*q1) with (-(g*X)) by (unfold W1,W2,X; ring). lra.
 - replace (W1*y2-W2*y1) with (S-g*(y1*q1+y2*q2)) by (unfold W1,W2,S; ring). rewrite Yq. intro Z. assert (S = 0) by lra. rewrite H in SS. assert (0<X*X) by now apply Rmult_lt_0_compat. lra.
 - match goal with |- ?x<>0 => replace x with (-2*S-3*(g*X)-g*(y1*q1+y2*q2)) by (unfold W1,W2,S,X; ring) end. rewrite Yq. intro Z. assert (Z1: 2*S = -3*(g*X)) by lra. assert (Z2: (2*S)*(2*S) = 9*((g*g)*(X*X))) by (rewrite Z1; ring). rewrite gg in Z2. assert (0<X*X) by now apply Rmult_lt_0_compat. lra.
 - match goal with |- ?x<>0 => replace x with (2*S-3*(g*X)+g*(y1*q1+y2*q2)) by (unfold W1,W2,S,X; ring) end. rewrite Yq. intro Z. assert (Z1: 2*S = 3*(g*X)) by lra. assert (Z2: (2*S)*(2*S) = 9*((g*g)*(X*X))) by (rewrite Z1; ring). rewrite gg in Z2. assert (0<X*X) by now apply Rmult_lt_0_compat. lra.
 - match goal with |- ?x<>0 => replace x with (-2*(g*X)) by (unfold p1,p2,W1,W2,X; field) end. lra.
 - match goal with |- ?x<>0 => replace x with (g*X) by (unfold p1,p2,W1,W2,X; field) end. lra.
 - match goal with |- ?x<>0 => replace x with (2*(g*X)) by (unfold p1,p2,W1,W2,X; field) end. lra. Qed.
Lemma eq_t f A : (f = t01 \/ f = t12) -> equilateral A -> equilateral (fun i => A (f i)).
Proof. intros Hf [H1 H2]. assert (D: forall a b, dist a b = dist b a) by apply dsym. unfold equilateral. destruct Hf as [->| ->]; cbn. rewrite (D (A 1%nat) (A 0%nat)). split; congruence. rewrite (D (A 2%nat) (A 1%nat)). split; congruence. Qed.
Theorem equilateral_to_line : equilateral_to_line_statement.
Proof. intros M h HM Hh A B TA TB HA. assert (U: forall f, f = t01 \/ f = t12 -> middle (B (f 0%nat)) (B (f 1%nat)) (B (f 2%nat)) -> joined M M M h A B).
 { intros f Hf Mi. apply (joined_t f M h A B Hf). apply (eq_li M h (fun i => A (f i)) (fun i => B (f i)) HM Hh); [now apply tri_t|now apply tri_t|now apply eq_t|exact Mi]. }
 intros [Mi|[Mi|Mi]]. exact (U t01 (or_introl eq_refl) Mi). exact (eq_li M h A B HM Hh TA TB HA Mi). exact (U t12 (or_intror eq_refl) Mi). Qed.
Print Assumptions any_triangle.
Print Assumptions equilateral_to_line.
