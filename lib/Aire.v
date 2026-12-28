(* Trois masses egales, moment cinetique nul : l'equation de l'aire du triangle, la taille et l'energie.
   Variables y : 0,1 : Q1 = q3-q2 ; 2,3 : Q2 = q1-q3 ; 4,5 : v2 ; 6,7 : v3 ; 8,9,10 : inverses des distances (voir Lien4). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Champ Flot Bloc4 Lien2. Import ListNotations. Open Scope R_scope.
Section P.
Variable y : nat->R.
Notation a := (y 0%nat). Notation b := (y 1%nat). Notation c := (y 2%nat). Notation d := (y 3%nat).
Definition vp := y 6%nat-y 4%nat. Definition vq := y 7%nat-y 5%nat. Definition vr := -(y 4%nat+2*y 6%nat). Definition vs := -(y 5%nat+2*y 7%nat).
(* somme des carres des trois cotes, sa derivee ; aire, sa derivee ; somme des carres des vitesses relatives ; moment ; potentiel ; somme des cubes inverses *)
Definition Wy := a*a+b*b+(c*c+d*d)+((a+c)*(a+c)+(b+d)*(b+d)).
Definition W1y := 2*(a*vp+b*vq+(c*vr+d*vs)+((a+c)*(vp+vr)+(b+d)*(vq+vs))).
Definition Dy := a*d-b*c. Definition D1y := vp*d-vq*c+(a*vs-b*vr).
Definition T6y := vp*vp+vq*vq+(vr*vr+vs*vs)+((vp+vr)*(vp+vr)+(vq+vs)*(vq+vs)).
Definition J3y := a*vq-b*vp+(c*vs-d*vr)+((a+c)*(vq+vs)-(b+d)*(vp+vr)).
Definition Uy := y 8%nat+y 9%nat+y 10%nat. Definition S3y := y 8%nat^3+y 9%nat^3+y 10%nat^3.
(* les y 8, 9, 10 sont bien les inverses des cotes *)
Definition cotes := 0<y 8%nat /\ 0<y 9%nat /\ 0<y 10%nat /\ (a*a+b*b)*(y 8%nat*y 8%nat) = 1 /\ (c*c+d*d)*(y 9%nat*y 9%nat) = 1 /\ ((a+c)*(a+c)+(b+d)*(b+d))*(y 10%nat*y 10%nat) = 1.
Lemma id_aire : J3y = 0 -> 2*Wy*(vp*vs-vq*vr) = W1y*D1y-2*T6y*Dy.
Proof. intro J. assert (E: 2*Wy*(vp*vs-vq*vr)-W1y*D1y+2*T6y*Dy = J3y*(2*(c*vp+d*vq-(a*vr+b*vs)))) by (unfold Wy,W1y,D1y,T6y,Dy,J3y; ring). rewrite J in E. lra. Qed.
Lemma W_ge : 0<=Wy. Proof. unfold Wy. pose proof (Rle_0_sqr a). pose proof (Rle_0_sqr b). pose proof (Rle_0_sqr c). pose proof (Rle_0_sqr d). pose proof (Rle_0_sqr (a+c)). pose proof (Rle_0_sqr (b+d)). unfold Rsqr in *. lra. Qed.
Lemma T_ge : 0<=T6y. Proof. unfold T6y. pose proof (Rle_0_sqr vp). pose proof (Rle_0_sqr vq). pose proof (Rle_0_sqr vr). pose proof (Rle_0_sqr vs). pose proof (Rle_0_sqr (vp+vr)). pose proof (Rle_0_sqr (vq+vs)). unfold Rsqr in *. lra. Qed.
(* inegalite de Cauchy : W1^2 <= 4 W T6 *)
Lemma cauchy6 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : (a1*b1+a2*b2+(a3*b3+a4*b4)+(a5*b5+a6*b6))^2<=(a1*a1+a2*a2+(a3*a3+a4*a4)+(a5*a5+a6*a6))*(b1*b1+b2*b2+(b3*b3+b4*b4)+(b5*b5+b6*b6)).
Proof. assert (E: (a1*a1+a2*a2+(a3*a3+a4*a4)+(a5*a5+a6*a6))*(b1*b1+b2*b2+(b3*b3+b4*b4)+(b5*b5+b6*b6))-(a1*b1+a2*b2+(a3*b3+a4*b4)+(a5*b5+a6*b6))^2 =
  (a1*b2-a2*b1)^2+(a1*b3-a3*b1)^2+(a1*b4-a4*b1)^2+(a1*b5-a5*b1)^2+(a1*b6-a6*b1)^2+(a2*b3-a3*b2)^2+(a2*b4-a4*b2)^2+(a2*b5-a5*b2)^2+(a2*b6-a6*b2)^2+(a3*b4-a4*b3)^2+(a3*b5-a5*b3)^2+(a3*b6-a6*b3)^2+(a4*b5-a5*b4)^2+(a4*b6-a6*b4)^2+(a5*b6-a6*b5)^2) by ring.
 assert (P: forall x, 0<=x^2) by (intro; apply pow2_ge_0). match type of E with _ = ?s => assert (0<=s) by (repeat apply Rplus_le_le_0_compat; apply P) end. lra. Qed.
Lemma cauchy : W1y^2<=4*(Wy*T6y).
Proof. unfold W1y,Wy,T6y. pose proof (cauchy6 a b c d (a+c) (b+d) vp vq vr vs (vp+vr) (vq+vs)) as Q. set (s := a*vp+b*vq+(c*vr+d*vs)+((a+c)*(vp+vr)+(b+d)*(vq+vs))) in *. replace ((2*s)^2) with (4*s^2) by ring. apply Rmult_le_compat_l; [lra|exact Q]. Qed.
(* somme des Q_i.Q_i''/ ... = -3 U *)
End P.
(* le long d'une solution *)
Section D.
Variables (y:R->nat->R)(t:R). Hypothesis Dy_ : forall i, (i<11)%nat -> is_derive (fun t => y t i) t (Gn 1 (y t) i).
Ltac comp11 := pose proof (Dy_ 0%nat ltac:(lia)) as D0; pose proof (Dy_ 1%nat ltac:(lia)) as D1; pose proof (Dy_ 2%nat ltac:(lia)) as D2; pose proof (Dy_ 3%nat ltac:(lia)) as D3; pose proof (Dy_ 4%nat ltac:(lia)) as D4; pose proof (Dy_ 5%nat ltac:(lia)) as D5; pose proof (Dy_ 6%nat ltac:(lia)) as D6; pose proof (Dy_ 7%nat ltac:(lia)) as D7; pose proof (Dy_ 8%nat ltac:(lia)) as D8; pose proof (Dy_ 9%nat ltac:(lia)) as D9; pose proof (Dy_ 10%nat ltac:(lia)) as D10; cbn [Gn Nat.add] in *.
Ltac gen11 := repeat match goal with H : is_derive _ _ _ |- _ => clear H end; generalize (y t 0%nat) (y t 1%nat) (y t 2%nat) (y t 3%nat) (y t 4%nat) (y t 5%nat) (y t 6%nat) (y t 7%nat) (y t 8%nat) (y t 9%nat) (y t 10%nat); intros.
Ltac dy := unfold Wy,W1y,Dy,D1y,T6y,J3y,Uy,S3y,vp,vq,vr,vs.
Lemma dWy : is_derive (fun t => Wy (y t)) t (W1y (y t)).
Proof. comp11. unfold Wy. eapply dval. der. unfold W1y,vp,vq,vr,vs. gen11. ring. Qed.
Lemma dDy : is_derive (fun t => Dy (y t)) t (D1y (y t)).
Proof. comp11. unfold Dy. eapply dval. der. unfold D1y,vp,vq,vr,vs. gen11. ring. Qed.
Lemma dJ3 : is_derive (fun t => J3y (y t)) t 0.
Proof. comp11. unfold J3y,vp,vq,vr,vs. eapply dval. der. gen11. ring. Qed.
Lemma dD1y : is_derive (fun t => D1y (y t)) t (2*(vp (y t)*vs (y t)-vq (y t)*vr (y t))-2*S3y (y t)*Dy (y t)).
Proof. comp11. unfold D1y,vp,vq,vr,vs. eapply dval. der. unfold S3y,Dy. gen11. ring. Qed.
Hypothesis C : cotes (y t).
Lemma dW1y : is_derive (fun t => W1y (y t)) t (2*T6y (y t)-6*Uy (y t)).
Proof. comp11. destruct C as [p1 [p2 [p3 [c1 [c2 c3]]]]]. unfold W1y,vp,vq,vr,vs. eapply dval. der. unfold T6y,Uy,vp,vq,vr,vs. revert p1 p2 p3 c1 c2 c3. gen11.
 match goal with c1 : _*(?e1*?e1) = 1, c2 : _*(?e2*?e2) = 1, c3 : _*(?e3*?e3) = 1 |- _ => pose proof (f_equal (fun z => z*e1) c1) as k1; pose proof (f_equal (fun z => z*e2) c2) as k2; pose proof (f_equal (fun z => z*e3) c3) as k3 end. cbv beta in k1,k2,k3. nra. Qed.
Lemma dE : is_derive (fun t => T6y (y t)/6-Uy (y t)) t 0.
Proof. comp11. unfold T6y,Uy,vp,vq,vr,vs. eapply dval. der. gen11. field. Qed.
End D.
