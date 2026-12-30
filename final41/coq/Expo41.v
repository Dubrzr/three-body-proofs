(* Resultat XLI. Les deux fonctions x/(e^x-1) et x/(1-e^-x), et l'inegalite entre deux ecarts voisins. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Definition phi x := x/(exp x-1).
Definition psi x := x/(1-exp (-x)).
Lemma ex1 x : 1+x<=exp x. Proof. apply exp_ineq1_le. Qed.
Lemma ex1s x : x<>0 -> 1+x<exp x. Proof. apply exp_ineq1. Qed.
Lemma exm x : 0<x -> 0<1-exp (-x). Proof. intro H. pose proof (exp_increasing (-x) 0 ltac:(lra)). rewrite exp_0 in H0. lra. Qed.
Lemma exM x : 0<x -> 0<exp x-1. Proof. intro H. pose proof (ex1 x). lra. Qed.
Lemma ee x : exp x*exp (-x) = 1. Proof. rewrite <-exp_plus. replace (x+-x) with 0 by ring. apply exp_0. Qed.
Lemma ex_moins x : exp x*(1-x)<=1. Proof. pose proof (ex1 (-x)). pose proof (exp_pos x). pose proof (ee x). nra. Qed.
Lemma ex_moins_s x : x<>0 -> exp x*(1-x)<1. Proof. intro N. pose proof (ex1s (-x) ltac:(lra)). pose proof (exp_pos x). pose proof (ee x). nra. Qed.
Lemma psi_phi x : 0<x -> psi x = x+phi x.
Proof. intro H. unfold psi, phi. pose proof (exM x H). pose proof (exm x H). rewrite exp_Ropp in *. pose proof (exp_pos x). field. split; lra. Qed.
Lemma phi_psi x : 0<x -> exp (-x)*psi x = phi x.
Proof. intro H. unfold psi, phi. pose proof (exM x H). pose proof (exm x H). rewrite exp_Ropp in *. pose proof (exp_pos x). field. split; lra. Qed.
Lemma psi_e x : 0<x -> exp x*phi x = psi x.
Proof. intro H. rewrite <-phi_psi by auto. rewrite <-Rmult_assoc, ee. ring. Qed.
Lemma phi_pos x : 0<x -> 0<phi x. Proof. intro H. unfold phi. apply Rdiv_lt_0_compat; auto. now apply exM. Qed.
Lemma phi_dec x y : 0<x -> x<y -> phi y<phi x.
Proof. intros H L. unfold phi. pose proof (exM x H). pose proof (exM y ltac:(lra)).
 apply Rmult_lt_reg_r with ((exp x-1)*(exp y-1)). nra. replace (y/(exp y-1)*((exp x-1)*(exp y-1))) with (y*(exp x-1)) by (field; lra). replace (x/(exp x-1)*((exp x-1)*(exp y-1))) with (x*(exp y-1)) by (field; lra).
 pose proof (ex1 (y-x)) as h. assert (E: exp y = exp x*exp (y-x)) by (rewrite <-exp_plus; f_equal; ring). pose proof (exp_pos x). pose proof (ex_moins_s x ltac:(lra)).
 assert (exp y>=exp x*(1+(y-x))) by (rewrite E; nra). nra. Qed.
Lemma phi_decl x y : 0<x -> x<=y -> phi y<=phi x.
Proof. intros H [L|E]. pose proof (phi_dec x y H L). lra. subst. lra. Qed.
Lemma psi_inc x y : 0<x -> x<y -> psi x<psi y.
Proof. intros H L. unfold psi. pose proof (exm x H). pose proof (exm y ltac:(lra)).
 apply Rmult_lt_reg_r with ((1-exp (-x))*(1-exp (-y))). nra. replace (x/(1-exp (-x))*((1-exp (-x))*(1-exp (-y)))) with (x*(1-exp (-y))) by (field; lra). replace (y/(1-exp (-y))*((1-exp (-x))*(1-exp (-y)))) with (y*(1-exp (-x))) by (field; lra).
 pose proof (ex1 (-(y-x))) as h. assert (E: exp (-y) = exp (-x)*exp (-(y-x))) by (rewrite <-exp_plus; f_equal; ring). pose proof (exp_pos (-x)). pose proof (ex1s x ltac:(lra)). pose proof (ee x).
 assert (exp (-y)>=exp (-x)*(1-(y-x))) by (rewrite E; nra). assert (exp (-x)*(1+x)<1) by nra. nra. Qed.
Lemma psi_incl x y : 0<x -> x<=y -> psi x<=psi y.
Proof. intros H [L|E]. pose proof (psi_inc x y H L). lra. subst. lra. Qed.
(* l'inegalite entre deux ecarts voisins x et y, et un poids au moins egal a chacun *)
Lemma paire x y M : 0<x -> 0<y -> x<=M -> y<=M -> psi x<=M+phi y.
Proof. intros X Y A B. destruct (Rle_dec y x) as [L|L]. rewrite psi_phi by auto. pose proof (phi_decl y x Y L). lra. pose proof (psi_inc x y X ltac:(lra)). rewrite (psi_phi y) in H by auto. lra. Qed.
Lemma paire_s x y M : 0<x -> 0<y -> x<=M -> y<=M -> x<>y -> psi x<M+phi y.
Proof. intros X Y A B N. destruct (Rle_dec y x) as [L|L]. rewrite psi_phi by auto. pose proof (phi_dec y x Y ltac:(lra)). lra. pose proof (psi_inc x y X ltac:(lra)). rewrite (psi_phi y) in H by auto. lra. Qed.
(* convexite de phi : au-dessus de sa tangente *)
Lemma pade x : 0<=x -> (exp x-1)*(2-x)<=2*x.
Proof. intro H. set (g:=fun t=>2*t-(exp t-1)*(2-t)). enough (0<=g x) by (unfold g in H0; lra). destruct H as [H|<-]; [|unfold g; rewrite exp_0; lra].
 assert (D: forall t, is_derive g t (1-exp t*(1-t))) by (intro t; unfold g; auto_derive; [auto|ring]).
 destruct (MVT_gen g 0 x (fun t=>1-exp t*(1-t))) as [c [_ Ec]]. intros t _. apply D. intros t _. apply derivable_continuous_pt. exists (1-exp t*(1-t)). now apply is_derive_Reals.
 assert (g0: g 0 = 0) by (unfold g; rewrite exp_0; ring). rewrite g0 in Ec. pose proof (ex_moins c) as h. assert (E: g x = (1-exp c*(1-c))*x) by lra. rewrite E. apply Rmult_le_pos; lra. Qed.
Definition dphi x := -((exp x*(x-1)+1)/(exp x-1)^2).
Lemma tangente x y : 0<x -> x<=y -> phi x+dphi x*(y-x)<=phi y.
Proof. intros H L. unfold phi, dphi. pose proof (exM x H) as Ax. assert (exists h, 0<=h /\ y=x+h) as [h [H0 ->]] by (exists (y-x); lra). replace (x+h-x) with h by ring. rewrite exp_plus.
 pose proof (pade x ltac:(lra)) as p1. pose proof (pade h H0) as p2. pose proof (ex1 h) as p3. pose proof (ex_moins x) as p4.
 remember (exp x-1) as A eqn:EA. remember (exp h-1) as z eqn:Ez. replace (exp x) with (A+1) in * by lra. replace (exp h) with (z+1) in * by lra. clear EA Ez L.
 assert (z0: 0<=z) by lra. assert (Az: 0<=A*z) by (apply Rmult_le_pos; lra). assert (B: 0<(A+1)*(z+1)-1) by (replace ((A+1)*(z+1)-1) with (A*z+A+z) by ring; lra).
 set (C:=(A+1)*x-A). assert (C1: A*x<=2*C) by (unfold C; lra). replace ((A+1)*(x-1)+1) with C by (unfold C; ring).
 assert (K: A*x*(z-h)<=z*h*C). { assert (P: 0<=z*h) by (apply Rmult_le_pos; lra). assert (Q: 0<=z-h) by lra. apply Rle_trans with (2*C*(z-h)). apply Rmult_le_compat_r; lra. assert (C0: 0<=C) by (assert (0<=A*x) by (apply Rmult_le_pos; lra); lra). replace (2*C*(z-h)) with (C*(2*(z-h))) by ring. replace (z*h*C) with (C*(z*h)) by ring. apply Rmult_le_compat_l; lra. }
 apply Rmult_le_reg_r with (A^2*((A+1)*(z+1)-1)). apply Rmult_lt_0_compat. apply pow_lt; lra. auto.
 replace ((x/A+-(C/A^2)*h)*(A^2*((A+1)*(z+1)-1))) with ((x*A-C*h)*((A+1)*(z+1)-1)) by (field; lra). replace ((x+h)/((A+1)*(z+1)-1)*(A^2*((A+1)*(z+1)-1))) with ((x+h)*A^2) by (field; lra).
 assert (E: (x+h)*A^2-(x*A-C*h)*((A+1)*(z+1)-1) = (A+1)*(z*h*C-A*x*(z-h))) by (unfold C; ring).
 assert (0<=(A+1)*(z*h*C-A*x*(z-h))) by (apply Rmult_le_pos; lra). lra. Qed.
