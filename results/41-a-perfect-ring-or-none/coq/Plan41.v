(* Resultat XLI. Du plan au cercle : angles, distances, et les deux composantes de l'attraction. *)
From Coq Require Import Reals Lra Lia Psatz ZArith Arith. From Coquelicot Require Import Coquelicot. Require Import Expo41 Ecarts41 Images41 Fractions41 Coeur41 Densite41 Miroir41 Tri41. Open Scope R_scope.
Definition ang r u v := if Rle_dec 0 v then acos (u/r) else 2*PI-acos (u/r).
Lemma ang_ok r u v : 0<r -> u^2+v^2 = r^2 -> 0<=ang r u v<2*PI /\ u = r*cos (ang r u v) /\ v = r*sin (ang r u v).
Proof. intros H E. pose proof PI_RGT_0. assert (B: -1<=u/r<=1). { assert (u^2<=r^2) by (pose proof (pow2_ge_0 v); lra). split; apply Rmult_le_reg_r with r; auto; replace (u/r*r) with u by (field; lra); nra. }
 pose proof (acos_bound (u/r)) as A. pose proof (cos_acos _ B) as C. pose proof (sin_acos _ B) as S0.
 assert (Q: sqrt (1-(u/r)²) = Rabs v/r). { replace (1-(u/r)²) with ((v/r)²). rewrite sqrt_Rsqr_abs. unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/r)). auto. left. now apply Rinv_0_lt_compat. unfold Rsqr. replace (v/r*(v/r)) with (v^2/r^2) by (field; lra). replace (v^2) with (r^2-u^2) by lra. field. lra. }
 rewrite Q in S0. unfold ang. destruct (Rle_dec 0 v) as [L|L].
 - rewrite Rabs_pos_eq in S0 by auto. split. lra. rewrite C, S0. split; field; lra.
 - rewrite Rabs_left in S0 by lra. assert (N: acos (u/r)<>0). { intro z. rewrite z, sin_0 in S0. assert (-v/r>0) by (apply Rdiv_lt_0_compat; lra). lra. }
   split. lra. replace (2*PI-acos (u/r)) with (-acos (u/r)+2*INR 1*PI) by (simpl; ring). rewrite cos_period, sin_period, cos_neg, sin_neg, C, S0. split; field; lra. Qed.
(* ecart d'angle de a a b, en tournant dans le sens direct *)
Definition dp a b := if Rlt_dec a b then b-a else b-a+2*PI.
Lemma dp_b a b : 0<=a<2*PI -> 0<=b<2*PI -> a<>b -> 0<dp a b<2*PI. Proof. intros A B N. unfold dp. destruct (Rlt_dec a b); lra. Qed.
Lemma dp_cs a b : cos b = cos (a+dp a b) /\ sin b = sin (a+dp a b).
Proof. unfold dp. destruct (Rlt_dec a b). replace (a+(b-a)) with b by ring. auto. replace (a+(b-a+2*PI)) with (b+2*INR 1*PI) by (simpl; ring). now rewrite cos_period, sin_period. Qed.
Lemma composantes r a b : 0<r -> 0<=a<2*PI -> 0<=b<2*PI -> a<>b -> let dx := r*cos b-r*cos a in let dy := r*sin b-r*sin a in let d := sqrt (dx^2+dy^2) in
 dx/d^3*cos a+dy/d^3*sin a = -ff (dp a b)/(2*r^2) /\ dy/d^3*cos a-dx/d^3*sin a = -fd (dp a b)/r^2.
Proof. intros H A B N dx dy d. pose proof (dp_b a b A B N) as D. destruct (dp_cs a b) as [c1 s1]. set (D0:=dp a b) in *. rewrite cos_plus in c1. rewrite sin_plus in s1. pose proof (sin_gt_0 (D0/2) ltac:(lra) ltac:(lra)) as sp. pose proof (sin2_cos2 a) as qa. pose proof (sin2_cos2 (D0/2)) as qd. unfold Rsqr in qa, qd.
 assert (cD: cos D0 = 1-2*sin (D0/2)*sin (D0/2)) by (replace D0 with (2*(D0/2)) at 1 by field; apply cos_2a_sin). assert (sD: sin D0 = 2*sin (D0/2)*cos (D0/2)) by (replace D0 with (2*(D0/2)) at 1 by field; apply sin_2a). unfold ff, fd. set (S0:=sin (D0/2)) in *. set (C0:=cos (D0/2)) in *. set (ca:=cos a) in *. set (sa:=sin a) in *.
 assert (Ed: d = 2*r*S0). { unfold d. replace (dx^2+dy^2) with ((2*r*S0)²). apply sqrt_Rsqr. apply Rmult_le_pos; lra. unfold Rsqr, dx, dy. rewrite c1, s1, cD, sD. transitivity (4*r^2*S0^2*(sa*sa+ca*ca)*(S0*S0+C0*C0)). rewrite qa, qd. ring. ring_simplify. ring_simplify in qa. nra. }
 rewrite Ed. assert (e1: dx*ca+dy*sa = -2*r*S0*S0). { unfold dx, dy. rewrite c1, s1, cD, sD. transitivity (r*(sa*sa+ca*ca)*(1-2*S0*S0)-r*(sa*sa+ca*ca)). ring. rewrite qa. ring. }
 assert (e2: dy*ca-dx*sa = 2*r*S0*C0). { unfold dx, dy. rewrite c1, s1, cD, sD. transitivity (r*(sa*sa+ca*ca)*(2*S0*C0)). ring. rewrite qa. ring. }
 split. replace (dx/(2*r*S0)^3*ca+dy/(2*r*S0)^3*sa) with ((dx*ca+dy*sa)/(2*r*S0)^3) by (field; lra). rewrite e1. field. lra.
 replace (dy/(2*r*S0)^3*ca-dx/(2*r*S0)^3*sa) with ((dy*ca-dx*sa)/(2*r*S0)^3) by (field; lra). rewrite e2. field. lra. Qed.
