(* Un douzieme de huit, vu dans les variables normalisees. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Bloc4 Lien2 Lien4 Trois Nouv Aire Mono Libre ProgH Huit3 Huit5. Require Statement9. Import ListNotations. Open Scope R_scope.
Definition fr (m:Statement9.motion) : mouvement := Mv (Statement9.x m) (Statement9.y m) (Statement9.vx m) (Statement9.vy m).
(* ---- consequences algebriques du sommet symetrique ---- *)
Section Al.
Variable y : vec.
Notation a := (y 0%nat). Notation b := (y 1%nat). Notation c := (y 2%nat). Notation d := (y 3%nat).
Hypothesis C : cotes y.
Lemma inv_eg p q e f : 0<e -> 0<f -> p*(e*e) = 1 -> q*(f*f) = 1 -> p = q -> e = f.
Proof. intros e0 f0 H K ->. assert (0<q). { assert (0<e*e) by (now apply Rmult_lt_0_compat). apply (Rmult_lt_reg_r (e*e)); lra. } assert (E: e*e = f*f) by (apply (Rmult_eq_reg_l q); lra). assert ((e-f)*(e+f) = 0) by lra. apply Rmult_integral in H1. lra. Qed.
(* deux vecteurs du plan orthogonaux a un troisieme, non nul, sont paralleles *)
Lemma paral a1 a2 e1 e2 v1 v2 : a1*e2-a2*e1<>0 -> a1*e1+a2*e2 = 0 -> a1*v1+a2*v2 = 0 -> v1*e2-v2*e1 = 0.
Proof. intros N H K. assert (E: (a1*a1+a2*a2)*(v1*e2-v2*e1) = (a1*v1+a2*v2)*(a1*e2-a2*e1)-(a1*e1+a2*e2)*(a1*v2-a2*v1)) by ring. rewrite H,K in E. assert (P: 0<a1*a1+a2*a2). { destruct (Req_dec a1 0) as [->|n1]. destruct (Req_dec a2 0) as [->|n2]. lra. pose proof (Rsqr_pos_lt _ n2). unfold Rsqr in *. lra. pose proof (Rsqr_pos_lt _ n1). pose proof (Rle_0_sqr a2). unfold Rsqr in *. lra. } apply (Rmult_eq_reg_l (a1*a1+a2*a2)); lra. Qed.
Lemma ap1 : Dy y<>0 -> y 10%nat = y 9%nat -> a*vp y+b*vq y = 0 -> (a+2*c)*(y 4%nat+y 6%nat)+(b+2*d)*(y 5%nat+y 7%nat) = 0 -> W1y y = 0 /\ D1y y = 0.
Proof. destruct C as [p1 [p2 [p3 [k1 [k2 k3]]]]]. intros N E O G. unfold Dy in N. rewrite E in k3. assert (S: c*c+d*d = (a+c)*(a+c)+(b+d)*(b+d)). { apply (Rmult_eq_reg_r (y 9%nat*y 9%nat)); [lra|]. apply Rgt_not_eq,Rmult_lt_0_compat; exact p2. }
 assert (I: (a+2*c)*a+(b+2*d)*b = 0) by lra. pose proof (paral (a+2*c) (b+2*d) a b (y 4%nat+y 6%nat) (y 5%nat+y 7%nat) ltac:(lra) I G) as P1. pose proof (paral a b (a+2*c) (b+2*d) (vp y) (vq y) ltac:(lra) ltac:(lra) O) as P2.
 split. replace (W1y y) with (3*(a*vp y+b*vq y)-3*((a+2*c)*(y 4%nat+y 6%nat)+(b+2*d)*(y 5%nat+y 7%nat))) by (unfold W1y,vp,vq,vr,vs; ring). rewrite O,G. ring.
 replace (D1y y) with (1/2*(vp y*(b+2*d)-vq y*(a+2*c))+3/2*((y 4%nat+y 6%nat)*b-(y 5%nat+y 7%nat)*a)) by (unfold D1y,vp,vq,vr,vs; field). rewrite P1,P2. ring. Qed.
Lemma ap2 : Dy y<>0 -> y 10%nat = y 8%nat -> c*vr y+d*vs y = 0 -> (2*a+c)*y 4%nat+(2*b+d)*y 5%nat = 0 -> W1y y = 0 /\ D1y y = 0.
Proof. destruct C as [p1 [p2 [p3 [k1 [k2 k3]]]]]. intros N E O G. unfold Dy in N. rewrite E in k3. assert (S: a*a+b*b = (a+c)*(a+c)+(b+d)*(b+d)). { apply (Rmult_eq_reg_r (y 8%nat*y 8%nat)); [lra|]. apply Rgt_not_eq,Rmult_lt_0_compat; exact p1. }
 assert (I: (2*a+c)*c+(2*b+d)*d = 0) by lra. pose proof (paral (2*a+c) (2*b+d) c d (y 4%nat) (y 5%nat) ltac:(lra) I G) as P1. pose proof (paral c d (2*a+c) (2*b+d) (vr y) (vs y) ltac:(lra) ltac:(lra) O) as P2.
 split. replace (W1y y) with (3*(c*vr y+d*vs y)-3*((2*a+c)*y 4%nat+(2*b+d)*y 5%nat)) by (unfold W1y,vp,vq,vr,vs; ring). rewrite O,G. ring.
 replace (D1y y) with (-(1/2)*(vr y*(2*b+d)-vs y*(2*a+c))-3/2*(y 4%nat*d-y 5%nat*c)) by (unfold D1y,vp,vq,vr,vs; field). rewrite P1,P2. ring. Qed.
Lemma ap3 : Dy y<>0 -> y 9%nat = y 8%nat -> (a+c)*(vp y+vr y)+(b+d)*(vq y+vs y) = 0 -> (a-c)*y 6%nat+(b-d)*y 7%nat = 0 -> W1y y = 0 /\ D1y y = 0.
Proof. destruct C as [p1 [p2 [p3 [k1 [k2 k3]]]]]. intros N E O G. unfold Dy in N. rewrite E in k2. assert (S: a*a+b*b = c*c+d*d). { apply (Rmult_eq_reg_r (y 8%nat*y 8%nat)); [lra|]. apply Rgt_not_eq,Rmult_lt_0_compat; exact p1. }
 assert (I: (a-c)*(a+c)+(b-d)*(b+d) = 0) by lra. pose proof (paral (a-c) (b-d) (a+c) (b+d) (y 6%nat) (y 7%nat) ltac:(lra) I G) as P1. pose proof (paral (a+c) (b+d) (a-c) (b-d) (vp y+vr y) (vq y+vs y) ltac:(lra) ltac:(lra) O) as P2.
 split. replace (W1y y) with (3*((a+c)*(vp y+vr y)+(b+d)*(vq y+vs y))+3*((a-c)*y 6%nat+(b-d)*y 7%nat)) by (unfold W1y,vp,vq,vr,vs; ring). rewrite O,G. ring.
 replace (D1y y) with (-(1/2)*((vp y+vr y)*(b-d)-(vq y+vs y)*(a-c))+3/2*(y 6%nat*(b+d)-y 7%nat*(a+c))) by (unfold D1y,vp,vq,vr,vs; field). rewrite P1,P2. ring. Qed.
End Al.
(* ---- les memes quantites dans les variables normalisees ---- *)
Section Zq.
Variables (y:R->vec)(r sr c0 s0 q:R).
Hypotheses (srp:0<sr)(sr2:sr*sr = r)(CS:c0*c0+s0*s0 = 1)(q0:q<>0).
Notation z := (zz y r sr c0 s0 q). Notation v t := (y (rr r sr*t)).
Definition delR (x:vec) := x 1%nat*x 2%nat-x 0%nat*x 3%nat.
Let r0 : 0<r. Proof. rewrite <- sr2. now apply Rmult_lt_0_compat. Qed.
Let H1 : s0*s0 = 1-c0*c0. Proof. lra. Qed.
Lemma z_del t : delR (z t) = -(Dy (v t)/(r*r*q)). Proof. unfold delR,Dy. cbn [zz]. field_simplify_eq; [|split; lra]. ring [H1]. Qed.
Lemma z_dp t : dpR (z t) = -(sr/(r*q)*D1y (v t)). Proof. unfold dpR,a1R,b1R,c1R,d1R,D1y,vp,vq,vr,vs. cbn [zz]. field_simplify_eq; [|split; lra]. ring [H1]. Qed.
Lemma z_op1 t : op1R (z t) = sr/r*(v t 0%nat*vp (v t)+v t 1%nat*vq (v t)). Proof. unfold op1R,a1R,b1R,vp,vq. cbn [zz]. field_simplify_eq; [|split; lra]. ring [H1]. Qed.
Lemma z_op2 t : op2R (z t) = sr/r*(v t 2%nat*vr (v t)+v t 3%nat*vs (v t)). Proof. unfold op2R,c1R,d1R,vr,vs. cbn [zz]. field_simplify_eq; [|split; lra]. ring [H1]. Qed.
Lemma z_op3 t : op3R (z t) = sr/r*((v t 0%nat+v t 2%nat)*(vp (v t)+vr (v t))+(v t 1%nat+v t 3%nat)*(vq (v t)+vs (v t))). Proof. unfold op3R,a1R,b1R,c1R,d1R,vp,vq,vr,vs. cbn [zz]. field_simplify_eq; [|split; lra]. ring [H1]. Qed.
Lemma z_w1 t : w1R (z t) = sr/r*(W1y (v t)/2). Proof. unfold w1R. rewrite z_op1,z_op2,z_op3. unfold W1y. field. lra. Qed.
End Zq.
