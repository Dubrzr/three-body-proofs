(* Trois astres egaux : une condition suffisante, ouverte, pour que l'on puisse aller exactement du triangle A au triangle B. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Fam26 Milieu Exact Carrefour Triangles Absolu. Open Scope R_scope.
Definition cx (a1 a2 b1 b2:R) := a1*b2-a2*b1.
(* W est la vitesse de 0 par rapport a 1 entre les deux rencontres ; (k,s) est la rotation qui amene B dans le repere du milieu *)
Definition Bonne (A B:nat->point) := exists W1 W2 k s, k^2+s^2 = 1 /\
 let y1 := A 0%nat 0%nat-A 1%nat 0%nat in let y2 := A 0%nat 1%nat-A 1%nat 1%nat in let q1 := A 2%nat 0%nat in let q2 := A 2%nat 1%nat in
 let e1 := B 2%nat 0%nat-B 1%nat 0%nat in let e2 := B 2%nat 1%nat-B 1%nat 1%nat in let z1 := k*e1-s*e2 in let z2 := s*e1+k*e2 in
 let p1 := (W1-q1)/2 in let p2 := (W2-q2)/2 in
 W1^2+W2^2 = y1^2+y2^2 /\ (p1 = k*B 0%nat 0%nat-s*B 0%nat 1%nat /\ p2 = s*B 0%nat 0%nat+k*B 0%nat 1%nat) /\
 (cx W1 W2 q1 q2<>0 /\ cx W1 W2 y1 y2<>0 /\ cx (3*q1+W1) (3*q2+W2) (3*q1+y1) (3*q2+y2)<>0 /\ cx (3*q1+W1) (3*q2+W2) (3*q1-y1) (3*q2-y2)<>0) /\
 (cx (3*q1+W1) (3*q2+W2) z1 z2<>0 /\ cx W1 W2 (3*p1+z1) (3*p2+z2)<>0 /\ cx W1 W2 (3*p1-z1) (3*p2-z2)<>0).
Theorem bonne_joined M h A B : 0<M -> 0<h -> triangle M M M h A -> triangle M M M h B -> Bonne A B -> joined M M M h A B.
Proof. intros HM Hh [TA1 [TA2 _]] [TB1 [TB2 _]] [W1 [W2 [k [s [Hk H]]]]]. cbv zeta in H. pose proof (TA1 0%nat ltac:(lia)) as a0. pose proof (TA1 1%nat ltac:(lia)) as a1. pose proof (TB1 0%nat ltac:(lia)) as b0. pose proof (TB1 1%nat ltac:(lia)) as b1.
 assert (Cm: forall x y z, M*x+M*y+M*z = 0 -> x+y+z = 0) by (intros x y z E; apply Rmult_eq_reg_l with M; lra). apply Cm in a0,a1,b0,b1. clear Cm.
 set (E := 2*h/M). assert (E0: 0<E) by (apply Rdiv_lt_0_compat; lra). assert (nA: square (A 0%nat)+square (A 1%nat)+square (A 2%nat) = E) by (unfold E; rewrite <- TA2; field; lra). assert (nB: square (B 0%nat)+square (B 1%nat)+square (B 2%nat) = E) by (unfold E; rewrite <- TB2; field; lra). unfold square in nA,nB.
 set (A00 := A 0%nat 0%nat) in *. set (A01 := A 0%nat 1%nat) in *. set (A10 := A 1%nat 0%nat) in *. set (A11 := A 1%nat 1%nat) in *. set (A20 := A 2%nat 0%nat) in *. set (A21 := A 2%nat 1%nat) in *.
 set (B00 := B 0%nat 0%nat) in *. set (B01 := B 0%nat 1%nat) in *. set (B10 := B 1%nat 0%nat) in *. set (B11 := B 1%nat 1%nat) in *. set (B20 := B 2%nat 0%nat) in *. set (B21 := B 2%nat 1%nat) in *.
 destruct H as [HW [[Hp1 Hp2] [[C1 [C2 [C3 C4]]] [C5 [C6 C7]]]]]. unfold cx in *.
 set (z1 := k*(B20-B10)-s*(B21-B11)) in *. set (z2 := s*(B20-B10)+k*(B21-B11)) in *. set (p1 := (W1-A20)/2) in *. set (p2 := (W2-A21)/2) in *.
 set (e := sqrt E). assert (e0: 0<e) by now apply sqrt_lt_R0. assert (ee: e*e = E) by (apply sqrt_sqrt; lra). assert (ie: 0</e) by now apply Rinv_0_lt_compat.
 assert (Rp: p1^2+p2^2 = B00^2+B01^2) by (rewrite Hp1,Hp2; transitivity ((k^2+s^2)*(B00^2+B01^2)); [ring|rewrite Hk; ring]). assert (Rz: z1^2+z2^2 = (B20-B10)^2+(B21-B11)^2) by (unfold z1,z2; transitivity ((k^2+s^2)*((B20-B10)^2+(B21-B11)^2)); [ring|rewrite Hk; ring]).
 assert (eA1: A10 = -A00-A20) by lra. assert (eA2: A11 = -A01-A21) by lra. assert (eB1: B10 = -B00-B20) by lra. assert (eB2: B11 = -B01-B21) by lra.
 assert (W1e: W1 = 2*p1+A20) by (unfold p1; field). assert (W2e: W2 = 2*p2+A21) by (unfold p2; field).
 assert (Nz: forall x t, x<>0 -> t = x*(/e*/e) -> t<>0). { intros x t Hx -> F. apply Rmult_integral in F. destruct F as [F|F]; auto. assert (0</e*/e) by now apply Rmult_lt_0_compat. lra. }
 assert (Nz2: forall x t, x<>0 -> t = x*(/e*/e)/2 -> t<>0). { intros x t Hx Ht. apply (Nz (x/2)). lra. rewrite Ht. field. lra. }
 assert (Nz4: forall x t, x<>0 -> t = x*(/e*/e)/4 -> t<>0). { intros x t Hx Ht. apply (Nz (x/4)). lra. rewrite Ht. field. lra. }
 destruct (carrefour 1 1 1 (p1/e) (p2/e) (A20/e) (A21/e) ((A00-A10)/e) ((A01-A11)/e) (z1/e) (z2/e)) with (g:=M) (E:=E) as [c [t [f1 [f2 [g1 [g2 [f1' [f2' [g1' [g2' [Hc [Gl [[T1 [T2 [T3 T4]]] [T5 [T6 [T7 T8]]]]]]]]]]]]]]]]; try lra.
 - unfold dd. (* energie *) assert (Q: 2*(p1*A20+p2*A21) = E-2*(p1^2+p2^2)-2*(A20^2+A21^2)).
   { assert (Q1: W1^2+W2^2 = 2*E-3*(A20^2+A21^2)) by (rewrite HW,<- nA,eA1,eA2; ring). rewrite W1e,W2e in Q1. assert (Q2: W1^2+W2^2 = 2*E-3*(A20^2+A21^2)) by (rewrite W1e,W2e; exact Q1). assert (Q3: (2*p1+A20)^2+(2*p2+A21)^2 = 4*(p1^2+p2^2)+4*(p1*A20+p2*A21)+(A20^2+A21^2)) by ring. lra. }
   transitivity ((2*(p1*A20+p2*A21))/(2*(e*e))). field. lra. rewrite Q,ee. replace E with (e*e) by auto. field. lra.
 - apply (Nz2 (W1*A21-W2*A20)); auto. rewrite W1e,W2e. field. lra.
 - unfold mW. transitivity (((A00-A10)^2+(A01-A11)^2)/(e*e)). field. lra. rewrite <- HW,W1e,W2e. field. lra.
 - apply (Nz (W1*(A01-A11)-W2*(A00-A10))); auto. unfold mW. rewrite W1e,W2e. field. lra.
 - unfold mP. (* |z| = |P| *)
   assert (Q1: W1^2+W2^2 = 2*E-3*(A20^2+A21^2)) by (rewrite HW,<- nA,eA1,eA2; ring). assert (Q3: (z1^2+z2^2) = 2*E-3*(p1^2+p2^2)) by (rewrite Rz,Rp,<- nB,eB1,eB2; ring). rewrite W1e,W2e in Q1.
   transitivity ((z1^2+z2^2)/(e*e)). field. lra. transitivity (((2*A20+p1)^2+(2*A21+p2)^2)/(e*e)); [|field; lra]. f_equal. lra.
 - apply (Nz2 ((3*A20+W1)*z2-(3*A21+W2)*z1)); auto. unfold mP. rewrite W1e,W2e. field. lra.
 - apply (Nz2 (W1*(3*p2+z2)-W2*(3*p1+z1))); auto. unfold mW,wB. rewrite W1e,W2e. field. lra.
 - apply (Nz2 (W1*(3*p2-z2)-W2*(3*p1-z1))); auto. unfold mW,wB. rewrite W1e,W2e. field. lra.
 - apply (Nz4 ((3*A20+W1)*(3*A21+(A01-A11))-(3*A21+W2)*(3*A20+(A00-A10)))); auto. unfold mP,uA. rewrite W1e,W2e. field. lra.
 - apply (Nz4 ((3*A20+W1)*(3*A21-(A01-A11))-(3*A21+W2)*(3*A20-(A00-A10)))); auto. unfold mP,uA. rewrite W1e,W2e. field. lra.
 - fold e in T1,T2,T3,T4,T5,T6,T7,T8. destruct (phi_ (c*k-t*s) (t*k+c*s)) as [phi [Ec Es]]. replace ((c*k-t*s)^2+(t*k+c*s)^2) with ((c^2+t^2)*(k^2+s^2)) by ring. rewrite Hc,Hk; ring.
   destruct (newton_abs 1 1 1 M E ltac:(lra) ltac:(lra) ltac:(lra) f1 f2 g1 g2 f1' f2' g1' g2' Gl) as [N1 [N2 N3]]. rewrite Rmult_1_r in N1,N3.
   assert (Ti: forall g g' s l l', l = l' -> Tend g g' s l -> Tend g g' s l') by (intros g1_ g2_ s1 l l' ->; auto).
   exists (mvt 1 1 1 f1 f2 g1 g2 f1' f2' g1' g2'),phi. split. exact N1. split. exact N2. split. intro r. rewrite N3. unfold E. field. lra. split.
   + apply (draws_abs 1 1 1 ltac:(lra) ltac:(lra) ltac:(lra) f1 f2 g1 g2 f1' f2' g1' g2' (-1) A (or_intror eq_refl)).
     * intros [|[|j]] Hj; [fold A00 A10 A20|fold A01 A11 A21|lia]; lra.
     * fold A00 A10. eapply Ti; [|exact T1]. field. lra. * fold A01 A11. eapply Ti; [|exact T2]. field. lra.
     * fold A20 A10. eapply Ti; [|exact T3]. unfold uA. rewrite eA1. field. lra. * fold A21 A11. eapply Ti; [|exact T4]. unfold uA. rewrite eA2. field. lra.
   + apply (draws_abs 1 1 1 ltac:(lra) ltac:(lra) ltac:(lra) f1 f2 g1 g2 f1' f2' g1' g2' 1 (turned phi B) (or_introl eq_refl)).
     * intros [|[|j]] Hj; [| |lia]; unfold turned; fold B00 B10 B20 B01 B11 B21; rewrite eB1,eB2; ring.
     * unfold turned. fold B00 B10 B01 B11. rewrite Ec,Es. eapply Ti; [|exact T5]. unfold wB. rewrite Hp1,Hp2. unfold z1,z2. rewrite eB1,eB2. field. lra.
     * unfold turned. fold B00 B10 B01 B11. rewrite Ec,Es. eapply Ti; [|exact T6]. unfold wB. rewrite Hp1,Hp2. unfold z1,z2. rewrite eB1,eB2. field. lra.
     * unfold turned. fold B20 B10 B21 B11. rewrite Ec,Es. eapply Ti; [|exact T7]. unfold z1,z2. field. lra.
     * unfold turned. fold B20 B10 B21 B11. rewrite Ec,Es. eapply Ti; [|exact T8]. unfold z1,z2. field. lra. Qed.
(* changer les numeros des astres *)
Definition t01 (i:nat) := match i with 0%nat => 1%nat | 1%nat => 0%nat | _ => i end. Definition t12 (i:nat) := match i with 1%nat => 2%nat | 2%nat => 1%nat | _ => i end.
Lemma joined_t (f:nat->nat) M h A B : (f = t01 \/ f = t12) -> joined M M M h (fun i => A (f i)) (fun i => B (f i)) -> joined M M M h A B.
Proof. intros Hf [q [phi [Nw [Nc [En [D1 D2]]]]]]. assert (Df: forall s V, draws q s (fun i => V (f i)) -> draws (Motion (fun i => pos q (f i)) (fun i => vel q (f i))) s V).
 { intros s V D i j Hi Hj eps He. assert (Hi': (f i<3)%nat) by (destruct Hf as [->| ->]; destruct i as [|[|[|i]]]; cbn; lia). destruct (D (f i) j Hi' Hj eps He) as [T H]. assert (ff: f (f i) = i) by (destruct Hf as [->| ->]; destruct i as [|[|[|i]]]; cbn; auto; lia). exists T. cbv beta in H. rewrite ff in H. exact H. }
 exists (Motion (fun i => pos q (f i)) (fun i => vel q (f i))),phi. split; [|split; [|split; [|split]]].
 - intros t j Hj. destruct (Nw t j Hj) as [a1 [a2 [a3 [a4 [a5 a6]]]]]. destruct Hf as [->| ->]; cbn; (split; [|split; [|split; [|split; [|split]]]]); auto; rewrite Rplus_comm; auto.
 - intro t. destruct (Nc t) as [n1 [n2 n3]]. rewrite dsym in n1. destruct Hf as [->| ->]; cbn; [|rewrite dsym in n1; rewrite dsym in n3]; auto.
 - intro t. rewrite <- (En t). unfold energy. destruct Hf as [->| ->]; cbn; [rewrite (dsym (pos q 1 t) (pos q 0 t))|rewrite (dsym (pos q 2 t) (pos q 1 t))]; unfold Rdiv; ring.
 - now apply Df. - apply (Df 1 (turned phi B)). exact D2. Qed.
