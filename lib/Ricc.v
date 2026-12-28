(* Question 7 : quand la taille croit assez vite (v^2 >= 6,4), le triangle s'aligne avant d'avoir grandi d'un facteur fixe.
   Partie 1 : les inegalites, a un instant donne. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Champ Flot Bloc4 Lien2 Aire Mono. Import ListNotations. Open Scope R_scope.
(* une distance : u = r/cote, p = (cote/r)^2 <= 2 *)
Lemma une u p : 0<u -> p*(u*u) = 1 -> 0<p<=2 -> 0<=u*u*u-41/10*u-55/100*p+365/100.
Proof. intros U E P. assert (H: 1<=2*(u*u)) by nra. assert (u1: 7/10<=u) by nra. apply Rmult_le_reg_l with (u*u). nra. rewrite Rmult_0_r. replace (u*u*(u*u*u-41/10*u-55/100*p+365/100)) with (u*u*u*u*u-41/10*u*u*u+365/100*u*u-55/100*(p*(u*u))) by ring. rewrite E.
 replace (u*u*u*u*u-41/10*u*u*u+365/100*u*u-55/100*1) with ((u-1)*(u-1)*(u*(u*u)+2*(u*u)-11/10*u-55/100)) by field. apply Rmult_le_pos; [apply Rle_0_sqr|]. assert (u*(1/2)<=u*(u*u)) by (apply Rmult_le_compat_l; lra). nra. Qed.
Lemma puiss3 a b c : 0<a -> 0<b -> 0<c -> (a+b+c)*(a+b+c)*(a+b+c)<=9*(a*a*a+b*b*b+c*c*c).
Proof. intros A B C. assert (K: forall x y, 0<x -> 0<y -> 0<=(x+y)*((x-y)*(x-y))) by (intros; apply Rmult_le_pos; [lra|apply Rle_0_sqr]). pose proof (K a b A B). pose proof (K b c B C). pose proof (K a c A C).
 assert (0<=(a+b+c)*((a-b)*(a-b)+(b-c)*(b-c)+(a-c)*(a-c))). { apply Rmult_le_pos. lra. pose proof (Rle_0_sqr (a-b)). pose proof (Rle_0_sqr (b-c)). pose proof (Rle_0_sqr (a-c)). unfold Rsqr in *. lra. }
 assert (Q: 9*(a*a*a+b*b*b+c*c*c)-(a+b+c)*(a+b+c)*(a+b+c) = 3*((a+b)*((a-b)*(a-b))+(b+c)*((b-c)*(b-c))+(a+c)*((a-c)*(a-c)))+(a+b+c)*((a-b)*(a-b)+(b-c)*(b-c)+(a-c)*(a-c))) by ring. lra. Qed.
Lemma somme3 a b c p q s : 0<a -> 0<b -> 0<c -> p*(a*a) = 1 -> q*(b*b) = 1 -> s*(c*c) = 1 -> p+q+s = 3 -> 3<=a+b+c.
Proof. intros A B C P Q S E. assert (K: forall u p, 0<u -> p*(u*u) = 1 -> 3-p<=2*u). { intros u p0 U H. apply Rmult_le_reg_l with (u*u). nra. replace (u*u*(3-p0)) with (3*(u*u)-p0*(u*u)) by ring. rewrite H. assert (0<=(u-1)*(u-1)*(2*u+1)) by (apply Rmult_le_pos; [apply Rle_0_sqr|lra]). nra. } pose proof (K a p A P). pose proof (K b q B Q). pose proof (K c s C S). lra. Qed.
(* l'inegalite de Riccati *)
Definition cR := 9/50.
Lemma ric_alg N V S v q : 64/10<=v -> v<=2*V -> 41/10*V-93/10<=S -> V*V*V<=9*S -> 3<=V -> 0<=q<=3/100 ->
 ((N-7/8)*(N-7/8)+cR*cR)/2 <= N*N-(2-(V/(2*v)-q/v))*N+((V-q)/v+S/(2*v)).
Proof. intros v0 v1 S1 S2 V3 Q. assert (v00: 0<v) by lra. set (A := V/(2*v)-q/v). set (C := (V-q)/v+S/(2*v)).
 assert (H: 0<=2*C-49/64-cR*cR-(9/8-A)*(9/8-A)).
 { apply Rmult_le_reg_l with (v*v). nra. rewrite Rmult_0_r. replace (v*v*(2*C-49/64-cR*cR-(9/8-A)*(9/8-A))) with (2*V*v-2*q*v+S*v-(49/64+cR*cR)*(v*v)-(9/8*v-V/2+q)*(9/8*v-V/2+q)) by (unfold A,C; field; lra). unfold cR.
   replace (2*V*v-2*q*v+S*v-(49/64+9/50*(9/50))*(v*v)-(9/8*v-V/2+q)*(9/8*v-V/2+q)) with (25/8*(V*v)+S*v-V*V/4-(2+1/32+81/2500)*(v*v)-q*(17/4*v-V+q)) by field.
   assert (B: q*(17/4*v-V+q)<=3/100*(17/4*v)) by nra.
   destruct (Rle_dec V 20) as [K|K].
   - assert (S*v>=(41/10*V-93/10)*v) by nra. assert (P: 0<=(v-64/10)*(2*V-v)) by nra. nra.
   - assert (20<=V) by lra. assert (V*V<=S*(9/20)) by nra. assert (400<=V*V) by nra. assert (v*v<=2*(V*v)) by nra. assert (S*v>=20/9*(V*V)*v) by nra. assert ((V*V)*v>=(V*V)*(64/10)) by nra. assert ((V*V)*v>=20*(V*v)) by nra. nra. }
 assert (0<=(N-(9/8-A))*(N-(9/8-A))) by apply Rle_0_sqr. nra. Qed.
Section P.
Variables (y:nat->R)(h:R). Hypotheses (C:cotes y)(J:J3y y = 0)(E:T6y y = 6*(Uy y-h))(h0:0<=h).
Lemma Wpos : 0<Wy y.
Proof. destruct C as [p1 [p2 [p3 [c1 [c2 c3]]]]]. unfold Wy. assert (K: forall m e, 0<e -> m*(e*e) = 1 -> 0<m) by (intros m e He Hm; apply Rmult_lt_reg_r with (e*e); [nra|lra]). pose proof (K _ _ p1 c1). pose proof (K _ _ p2 c2). pose proof (K _ _ p3 c3). lra. Qed.
Definition ry := sqrt (Wy y/3).
Lemma ry_p : 0<ry. Proof. unfold ry. apply sqrt_lt_R0. pose proof Wpos. lra. Qed.
Lemma ry2 : 3*(ry*ry) = Wy y. Proof. unfold ry. rewrite sqrt_sqrt. lra. pose proof Wpos. lra. Qed.
(* V = r U, S = r^3 S3 *)
Definition Vy := ry*Uy y. Definition Sy := ry*ry*ry*S3y y.
Lemma VS : 3<=Vy /\ 41/10*Vy-93/10<=Sy /\ Vy*Vy*Vy<=9*Sy.
Proof. pose proof ry_p as r0. pose proof ry2 as r2. destruct C as [p1 [p2 [p3 [c1 [c2 c3]]]]]. set (r := ry) in *. set (e1 := y 8%nat) in *. set (e2 := y 9%nat) in *. set (e3 := y 10%nat) in *.
 set (m1 := y 0%nat*y 0%nat+y 1%nat*y 1%nat) in *. set (m2 := y 2%nat*y 2%nat+y 3%nat*y 3%nat) in *. set (m3 := (y 0%nat+y 2%nat)*(y 0%nat+y 2%nat)+(y 1%nat+y 3%nat)*(y 1%nat+y 3%nat)) in *.
 assert (EW: Wy y = m1+m2+m3) by reflexivity. assert (K: forall m e, 0<e -> m*(e*e) = 1 -> 0<m) by (intros m e He Hm; apply Rmult_lt_reg_r with (e*e); [nra|lra]). pose proof (K _ _ p1 c1) as k1. pose proof (K _ _ p2 c2) as k2. pose proof (K _ _ p3 c3) as k3.
 assert (t1: m1<=2*(m2+m3)) by (unfold m1,m2,m3; pose proof (Rle_0_sqr (y 0%nat+2*y 2%nat)); pose proof (Rle_0_sqr (y 1%nat+2*y 3%nat)); unfold Rsqr in *; nra).
 assert (t2: m2<=2*(m1+m3)) by (unfold m1,m2,m3; pose proof (Rle_0_sqr (y 2%nat+2*y 0%nat)); pose proof (Rle_0_sqr (y 3%nat+2*y 1%nat)); unfold Rsqr in *; nra).
 assert (t3: m3<=2*(m1+m2)) by (unfold m1,m2,m3; pose proof (Rle_0_sqr (y 0%nat-y 2%nat)); pose proof (Rle_0_sqr (y 1%nat-y 3%nat)); unfold Rsqr in *; nra).
 assert (R2: 0<r*r) by nra. set (g := fun m => m/(r*r)). assert (G: forall m e, m*(e*e) = 1 -> g m*((r*e)*(r*e)) = 1). { intros m e H. unfold g. replace (m/(r*r)*(r*e*(r*e))) with (m*(e*e)) by (field; lra). exact H. }
 assert (G2: forall m, 0<m -> 3*m<=2*Wy y -> 0<g m<=2). { intros m M L. unfold g. split. now apply Rdiv_lt_0_compat. apply Rmult_le_reg_r with (r*r); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 assert (GS: g m1+g m2+g m3 = 3). { unfold g. replace (m1/(r*r)+m2/(r*r)+m3/(r*r)) with ((m1+m2+m3)/(r*r)) by (field; lra). rewrite <- EW,<- r2. field. lra. }
 assert (q1: 0<r*e1) by now apply Rmult_lt_0_compat. assert (q2: 0<r*e2) by now apply Rmult_lt_0_compat. assert (q3: 0<r*e3) by now apply Rmult_lt_0_compat.
 pose proof (une _ _ q1 (G _ _ c1) (G2 _ k1 ltac:(lra))) as u1. pose proof (une _ _ q2 (G _ _ c2) (G2 _ k2 ltac:(lra))) as u2. pose proof (une _ _ q3 (G _ _ c3) (G2 _ k3 ltac:(lra))) as u3.
 pose proof (puiss3 _ _ _ q1 q2 q3) as P3. pose proof (somme3 _ _ _ _ _ _ q1 q2 q3 (G _ _ c1) (G _ _ c2) (G _ _ c3) GS) as S1.
 assert (EV: Vy = r*e1+r*e2+r*e3) by (unfold Vy,Uy; fold e1 e2 e3 r; ring). assert (ES: Sy = r*e1*(r*e1)*(r*e1)+r*e2*(r*e2)*(r*e2)+r*e3*(r*e3)*(r*e3)) by (unfold Sy,S3y; fold e1 e2 e3 r; ring).
 rewrite EV,ES. split; [exact S1|split; [lra|exact P3]]. Qed.
(* v^2 = W1^2/(36 r) *)
Definition v2y := W1y y*W1y y/(36*ry).
Lemma v2_le : v2y+2*(h*ry)<=2*Vy.
Proof. pose proof ry_p as r0. pose proof ry2 as r2. pose proof (cauchy y) as Q. rewrite E in Q. unfold v2y,Vy. apply Rmult_le_reg_r with (36*ry). lra. replace ((W1y y*W1y y/(36*ry)+2*(h*ry))*(36*ry)) with (W1y y*W1y y+72*h*(ry*ry)) by (field; lra). rewrite <- r2 in Q. nra. Qed.
End P.
