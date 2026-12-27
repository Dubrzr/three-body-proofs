(* Trois masses quelconques : une condition suffisante, ouverte, pour que l'on puisse aller exactement du triangle A au triangle B.
   q = A2, y = A0-A1 (l'arrivee) ; b = B0, e = B2-B1 (le depart) ; W est la vitesse de 0 par rapport a 1 entre les deux rencontres ;
   (k,s) est la rotation qui amene B dans le repere du milieu. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Triangles Absolu Deux26. Open Scope R_scope.
Definition cx (a1 a2 b1 b2:R) := a1*b2-a2*b1.
Definition Bon m0 m1 m2 q1 q2 y1 y2 b1 b2 e1 e2 := exists W1 W2 k s, k^2+s^2 = 1 /\
 let MM := m0+m1+m2 in let z1 := k*e1-s*e2 in let z2 := s*e1+k*e2 in let p1 := (m1*W1-m2*q1)/(m0+m1) in let p2 := (m1*W2-m2*q2)/(m0+m1) in let u1 := MM*q1+m0*W1 in let u2 := MM*q2+m0*W2 in
 W1^2+W2^2 = y1^2+y2^2 /\ (p1 = k*b1-s*b2 /\ p2 = s*b1+k*b2) /\
 (cx W1 W2 q1 q2<>0 /\ cx W1 W2 y1 y2<>0 /\ cx u1 u2 (MM*q1+m0*y1) (MM*q2+m0*y2)<>0 /\ cx u1 u2 (MM*q1-m1*y1) (MM*q2-m1*y2)<>0) /\
 (cx u1 u2 z1 z2<>0 /\ cx W1 W2 (MM*p1+m2*z1) (MM*p2+m2*z2)<>0 /\ cx W1 W2 (MM*p1-m1*z1) (MM*p2-m1*z2)<>0).
Definition Bonne m0 m1 m2 (A B:nat->point) := Bon m0 m1 m2 (A 2%nat 0%nat) (A 2%nat 1%nat) (A 0%nat 0%nat-A 1%nat 0%nat) (A 0%nat 1%nat-A 1%nat 1%nat) (B 0%nat 0%nat) (B 0%nat 1%nat) (B 2%nat 0%nat-B 1%nat 0%nat) (B 2%nat 1%nat-B 1%nat 1%nat).
(* tourner deux fois *)
Lemma turned_joined m0 m1 m2 h A B k s : k^2+s^2 = 1 -> joined m0 m1 m2 h A (fun i j => match j with 0%nat => k*B i 0%nat-s*B i 1%nat | _ => s*B i 0%nat+k*B i 1%nat end) -> joined m0 m1 m2 h A B.
Proof. intros H [q [phi [N [C [En [D1 D2]]]]]]. destruct (phi_ (cos phi*k-sin phi*s) (sin phi*k+cos phi*s)) as [ps [E1 E2]]. { transitivity ((Rsqr (sin phi)+Rsqr (cos phi))*(k^2+s^2)). unfold Rsqr. ring. rewrite sin2_cos2,H. ring. }
 exists q,ps. repeat (split; [assumption|]). intros i j Hi Hj eps He. destruct (D2 i j Hi Hj eps He) as [T HT]. exists T. intros t Ht. specialize (HT t Ht). replace (turned ps B i j) with (turned phi (fun i j => match j with 0%nat => k*B i 0%nat-s*B i 1%nat | _ => s*B i 0%nat+k*B i 1%nat end) i j). exact HT. unfold turned. rewrite E1,E2. destruct j as [|j]; ring. Qed.
Section Bj.
Variables m0 m1 m2 h : R. Hypotheses (M0 : 0<m0) (M1 : 0<m1) (M2 : 0<m2) (Hh : 0<h).
Notation MM := (m0+m1+m2).
Lemma croise_dist a1 a2 b1 b2 c1 c2 : (a1-b1)*(c2-b2)-(a2-b2)*(c1-b1)<>0 -> 0<(a1-b1)^2+(a2-b2)^2 /\ 0<(a1-c1)^2+(a2-c2)^2 /\ 0<(b1-c1)^2+(b2-c2)^2.
Proof. intro H. assert (S: forall x y, (x = 0 -> y = 0 -> False) -> 0<x^2+y^2). { intros x y F. destruct (Rle_or_lt (x^2+y^2) 0) as [L|L]; auto. exfalso. apply F; nra. }
 split; [|split]; apply S; intros E1 E2; apply H. rewrite E1,E2. ring. replace c1 with a1 by lra. replace c2 with a2 by lra. ring. replace c1 with b1 by lra. replace c2 with b2 by lra. ring. Qed.
Theorem bonne_joined A B : triangle m0 m1 m2 h A -> triangle m0 m1 m2 h B -> Bonne m0 m1 m2 A B -> joined m0 m1 m2 h A B.
Proof. intros TA TB [W1 [W2 [k [s [Hk H]]]]]. cbv zeta in H. destruct H as [HW [[Hp1 Hp2] [[C1 [C2 [C3 C4]]] [C5 [C6 C7]]]]]. apply (turned_joined m0 m1 m2 h A B k s Hk).
 assert (TA' := TA). assert (TB' := TB). destruct TA' as [TA1 [TA2 [TA3 [TA4 TA5]]]]. destruct TB' as [TB1 [TB2 [TB3 [TB4 TB5]]]]. pose proof (TA1 0%nat ltac:(lia)) as a0. pose proof (TA1 1%nat ltac:(lia)) as a1. pose proof (TB1 0%nat ltac:(lia)) as b0. pose proof (TB1 1%nat ltac:(lia)) as b1. unfold square in TA2,TB2.
 set (B' := fun i j => match j with 0%nat => k*B i 0%nat-s*B i 1%nat | _ => s*B i 0%nat+k*B i 1%nat end). unfold cx in *.
 set (A00 := A 0%nat 0%nat) in *. set (A01 := A 0%nat 1%nat) in *. set (A10 := A 1%nat 0%nat) in *. set (A11 := A 1%nat 1%nat) in *. set (q1 := A 2%nat 0%nat) in *. set (q2 := A 2%nat 1%nat) in *.
 set (B00 := B 0%nat 0%nat) in *. set (B01 := B 0%nat 1%nat) in *. set (B10 := B 1%nat 0%nat) in *. set (B11 := B 1%nat 1%nat) in *. set (B20 := B 2%nat 0%nat) in *. set (B21 := B 2%nat 1%nat) in *.
 set (z1 := k*(B20-B10)-s*(B21-B11)) in *. set (z2 := s*(B20-B10)+k*(B21-B11)) in *.
 assert (Sl: forall m x y z, 0<m -> m*x+y+z = 0 -> x = -(y+z)/m) by (intros m x y z Hm E; apply Rmult_eq_reg_l with m; [|lra]; replace (m*(-(y+z)/m)) with (-(y+z)) by (field; lra); lra).
 assert (eA1: A10 = -(m0*A00+m2*q1)/m1) by (apply (Sl m1); lra). assert (eA2: A11 = -(m0*A01+m2*q2)/m1) by (apply (Sl m1); lra). assert (eB1: B10 = -(m0*B00+m2*B20)/m1) by (apply (Sl m1); lra). assert (eB2: B11 = -(m0*B01+m2*B21)/m1) by (apply (Sl m1); lra).
 set (U := fun i j => match i,j with 0%nat,0%nat => (m1*W1-m2*q1)/(m0+m1) | 0%nat,_ => (m1*W2-m2*q2)/(m0+m1) | 1%nat,0%nat => (-m2*q1-m0*W1)/(m0+m1) | 1%nat,_ => (-m2*q2-m0*W2)/(m0+m1) | _,0%nat => q1 | _,_ => q2 end).
 assert (S01: 0<m0+m1) by lra. assert (S12: 0<m1+m2) by lra. assert (Mp: 0<MM) by lra. assert (Pp: forall x y, 0<x -> 0<y -> 0<x/y) by (intros; now apply Rdiv_lt_0_compat).
 assert (Nk: forall c x t, x<>0 -> 0<c -> t = c*x -> t<>0). { intros c x t Hx Hc -> F. apply Rmult_integral in F. destruct F; lra. }
 assert (Ne: forall a b t, a-b = t -> t<>0 -> a<>b) by (intros a b t Ht N E; apply N; lra). assert (Neg: forall a b t, a-b = -t -> t<>0 -> a<>b) by (intros a b t Ht N E; apply N; lra).
 assert (TU: triangle m0 m1 m2 h U). { split; [|split].
  - intros [|[|j]] Hj; [| |lia]; cbn; field; lra.
  - unfold square. cbn. transitivity ((m0*m1/(m0+m1)*(W1^2+W2^2)+m2*MM/(m0+m1)*(q1^2+q2^2))/2). field. lra. rewrite HW. rewrite <- TA2,eA1,eA2. field. lra.
  - unfold dist. destruct (croise_dist (U 0%nat 0%nat) (U 0%nat 1%nat) (U 1%nat 0%nat) (U 1%nat 1%nat) (U 2%nat 0%nat) (U 2%nat 1%nat)) as [N1 [N2 N3]].
    { apply (Nk (MM/(m0+m1)) _ _ C1). now apply Pp. cbn. field. lra. } split; [|split]; apply sqrt_lt_R0; assumption. }
 assert (Bd: forall i, forall i', (B' i 0%nat-B' i' 0%nat)^2+(B' i 1%nat-B' i' 1%nat)^2 = (B i 0%nat-B i' 0%nat)^2+(B i 1%nat-B i' 1%nat)^2). { intros i i'. unfold B'. cbn. transitivity ((k^2+s^2)*((B i 0%nat-B i' 0%nat)^2+(B i 1%nat-B i' 1%nat)^2)). ring. rewrite Hk. ring. }
 assert (TBr: triangle m0 m1 m2 h B'). { split; [|split; [|split; [|split]]].
  - intros [|[|j]] Hj; [| |lia]; unfold B'; fold B00 B01 B10 B11 B20 B21. transitivity (k*(m0*B00+m1*B10+m2*B20)-s*(m0*B01+m1*B11+m2*B21)). ring. rewrite b0,b1. ring. transitivity (s*(m0*B00+m1*B10+m2*B20)+k*(m0*B01+m1*B11+m2*B21)). ring. rewrite b0,b1. ring.
  - unfold square,B'. fold B00 B01 B10 B11 B20 B21. rewrite <- TB2. transitivity ((k^2+s^2)*((m0*(B00^2+B01^2)+m1*(B10^2+B11^2)+m2*(B20^2+B21^2))/2)). field. rewrite Hk. ring.
  - unfold dist in *. now rewrite Bd. - unfold dist in *. now rewrite Bd. - unfold dist in *. now rewrite Bd. }
 apply (two_encounters m0 m1 m2 h M0 M1 M2 Hh A U B' TA TU TBr).
 - intros [|[|j]] Hj; [reflexivity|reflexivity|lia].
 - intros [|[|j]] Hj; [exact Hp1|exact Hp2|lia].
 - unfold parallel. eapply Ne; [|apply (Nk (MM/(m0+m1)) _ _ C1); [now apply Pp|reflexivity]]. cbn. field. lra.
 - unfold parallel. fold A00 A01 A10 A11. eapply Ne; [|exact C2]. cbn. field. lra.
 - unfold parallel. fold A10 A11 q1 q2. eapply Ne; [|apply (Nk (/((m0+m1)*(m0+m1))) _ _ C3); [apply Rinv_0_lt_compat; now apply Rmult_lt_0_compat|reflexivity]]. cbn. rewrite eA1,eA2. field. lra.
 - unfold parallel. fold A00 A01 q1 q2. eapply Ne; [|apply (Nk (/((m0+m1)*(m0+m1))) _ _ C4); [apply Rinv_0_lt_compat; now apply Rmult_lt_0_compat|reflexivity]]. cbn. rewrite eA1,eA2. field. lra.
 - unfold parallel. eapply Ne; [|apply (Nk (/(m0+m1)) _ _ C5); [now apply Rinv_0_lt_compat|reflexivity]]. unfold B',z1,z2. fold B00 B01 B10 B11 B20 B21. cbn. field. lra.
 - assert (V1: k*B00-s*B01-(k*B10-s*B11) = (MM*(k*B00-s*B01)+m2*z1)/(m1+m2)) by (unfold z1; rewrite eB1,eB2; field; lra). assert (V2: s*B00+k*B01-(s*B10+k*B11) = (MM*(s*B00+k*B01)+m2*z2)/(m1+m2)) by (unfold z2; rewrite eB1,eB2; field; lra).
   unfold parallel. eapply Ne; [|apply (Nk (/(m1+m2)) _ _ C6); [now apply Rinv_0_lt_compat|reflexivity]]. unfold B'. fold B00 B01 B10 B11 B20 B21. rewrite V1,V2. rewrite <- Hp1,<- Hp2. cbn. field. lra.
 - assert (V1: k*B00-s*B01-(k*B20-s*B21) = (MM*(k*B00-s*B01)-m1*z1)/(m1+m2)) by (unfold z1; rewrite eB1,eB2; field; lra). assert (V2: s*B00+k*B01-(s*B20+k*B21) = (MM*(s*B00+k*B01)-m1*z2)/(m1+m2)) by (unfold z2; rewrite eB1,eB2; field; lra).
   unfold parallel. eapply Ne; [|apply (Nk (/(m1+m2)) _ _ C7); [now apply Rinv_0_lt_compat|reflexivity]]. unfold B'. fold B00 B01 B10 B11 B20 B21. rewrite V1,V2. rewrite <- Hp1,<- Hp2. cbn. field. lra. Qed.
End Bj.
(* changer les numeros des astres *)
Definition t01 (i:nat) := match i with 0%nat => 1%nat | 1%nat => 0%nat | _ => i end. Definition t12 (i:nat) := match i with 1%nat => 2%nat | 2%nat => 1%nat | _ => i end.
Lemma joined_t (f:nat->nat) (m:nat->R) h A B : (f = t01 \/ f = t12) -> joined (m (f 0%nat)) (m (f 1%nat)) (m (f 2%nat)) h (fun i => A (f i)) (fun i => B (f i)) -> joined (m 0%nat) (m 1%nat) (m 2%nat) h A B.
Proof. intros Hf [q [phi [Nw [Nc [En [D1 D2]]]]]]. assert (Df: forall s V, draws q s (fun i => V (f i)) -> draws (Motion (fun i => pos q (f i)) (fun i => vel q (f i))) s V).
 { intros s V D i j Hi Hj eps He. assert (Hi': (f i<3)%nat) by (destruct Hf as [->| ->]; destruct i as [|[|[|i]]]; cbn; lia). destruct (D (f i) j Hi' Hj eps He) as [T H]. assert (ff: f (f i) = i) by (destruct Hf as [->| ->]; destruct i as [|[|[|i]]]; cbn; auto; lia). exists T. cbv beta in H. rewrite ff in H. exact H. }
 exists (Motion (fun i => pos q (f i)) (fun i => vel q (f i))),phi. split; [|split; [|split; [|split]]].
 - intros t j Hj. destruct (Nw t j Hj) as [a1 [a2 [a3 [a4 [a5 a6]]]]]. destruct Hf as [->| ->]; cbn in *; (split; [|split; [|split; [|split; [|split]]]]); auto; rewrite Rplus_comm; auto.
 - intro t. destruct (Nc t) as [n1 [n2 n3]]. rewrite dsym in n1. destruct Hf as [->| ->]; cbn; [|rewrite dsym in n1; rewrite dsym in n3]; auto.
 - intro t. rewrite <- (En t). unfold energy. destruct Hf as [->| ->]; cbn; [rewrite (dsym (pos q 1 t) (pos q 0 t))|rewrite (dsym (pos q 2 t) (pos q 1 t))]; unfold Rdiv; ring.
 - now apply Df. - apply (Df 1 (turned phi B)). exact D2. Qed.
