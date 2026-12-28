(* L'aire de toute la carte : sous l'arc (x+1)^2+y^2 = 4, de x = 0 a x = 1. *)
From Coq Require Import Reals Lra Psatz. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Definition arc (x:R) := sqrt (4-(x+1)^2).
Lemma c_arc x : continuous arc x.
Proof. unfold arc. apply (continuous_comp (fun x => 4-(x+1)^2) sqrt). apply (ex_derive_continuous (fun x => 4-(x+1)^2)). auto_derive. auto. apply continuous_sqrt. Qed.
Theorem aire : RInt arc 0 1 = 2*PI/3-sqrt 3/2.
Proof. pose proof PI_RGT_0 as P. set (g := fun t => 2*sin t-1). set (dg := fun t => 2*cos t).
 assert (g0: g (PI/6) = 0) by (unfold g; rewrite sin_PI6; field). assert (g1: g (PI/2) = 1) by (unfold g; rewrite sin_PI2; ring).
 assert (H: is_RInt (fun t => scal (dg t) (arc (g t))) (PI/6) (PI/2) (RInt arc (g (PI/6)) (g (PI/2)))).
 { apply (is_RInt_comp arc g dg). intros; apply c_arc. intros t _. split. unfold g,dg. auto_derive; auto. ring. apply (ex_derive_continuous dg). unfold dg. auto_derive. auto. }
 rewrite g0,g1 in H. apply (is_RInt_unique (V:=R_CompleteNormedModule)) in H. rewrite <- H. apply (is_RInt_unique (V:=R_CompleteNormedModule)).
 replace (2*PI/3-sqrt 3/2) with (minus (2*(PI/2)+sin (2*(PI/2))) (2*(PI/6)+sin (2*(PI/6)))).
 2:{ replace (2*(PI/2)) with PI by field. replace (2*(PI/6)) with (PI/3) by field. rewrite sin_PI,sin_PI3. unfold minus,plus,opp; simpl. field. }
 apply (is_RInt_ext (fun t => 4*(cos t*cos t))).
 { intros t Ht. rewrite Rmin_left,Rmax_right in Ht by lra. change (4*(cos t*cos t) = dg t*arc (g t) :> R). unfold dg,arc,g. assert (c0: 0<=cos t) by (apply cos_ge_0; lra). pose proof (sin2_cos2 t) as Q. unfold Rsqr in Q. replace (4-(2*sin t-1+1)^2) with ((2*cos t)*(2*cos t)) by nra. rewrite sqrt_square by lra. ring. }
 apply (is_RInt_derive (fun t => 2*t+sin (2*t)) (fun t => 4*(cos t*cos t))).
 { intros t _. auto_derive. auto. rewrite cos_2a_cos. ring. }
 { intros t _. apply (ex_derive_continuous (fun t => 4*(cos t*cos t))). auto_derive. auto. } Qed.
Lemma pi_maj : PI<=31416/10000.
Proof. destruct (PI_2_3_7_ineq 2) as [_ H]. cbn [Nat.mul Nat.add] in H. unfold sum_f_R0,tg_alt,PI_2_3_7_tg,Ratan_seq in H. simpl in H. lra. Qed.
Lemma rac3 : 17320/10000<=sqrt 3.
Proof. rewrite <- (sqrt_square (17320/10000)) by lra. apply sqrt_le_1; lra. Qed.
Lemma aire_maj : 2*PI/3-sqrt 3/2<=12285/10000.
Proof. pose proof pi_maj. pose proof rac3. lra. Qed.
