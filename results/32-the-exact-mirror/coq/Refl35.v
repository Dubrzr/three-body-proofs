(* La reflexion dans une droite passant par le centre ; elle transporte les mouvements. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot FlotH Topo1 Vis Prog26 Outil26 Flot26 Base30 Chaine30 Conc30 Exis30 Lisse30 Euler30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Pastriple30 Choix30 Lcb30 Paire30 Vol30 Relev35 Cout35 Monde35 Aire35 Equi35 Forme35 Depart35. Open Scope R_scope.
Definition rf (a:R) (x:vec) : vec := rot (-a) (cj (rot a x)).
Lemma cos_o a : cos (-a) = cos a /\ sin (-a) = -sin a. Proof. split. apply cos_neg. apply sin_neg. Qed.
Lemma rf_s e a x : s1 e (rf a x) = cos (2*a)*s1 e x-sin (2*a)*s2 e x /\ s2 e (rf a x) = -(sin (2*a)*s1 e x)-cos (2*a)*s2 e x.
Proof. unfold rf. destruct (rot_s e (-a) (cj (rot a x))) as [-> ->]. destruct (cj_s e (rot a x)) as [-> ->]. destruct (rot_s e a x) as [-> ->]. destruct (cos_o a) as [-> ->]. rewrite cos_2a,sin_2a. split; ring. Qed.
Lemma rf_4 a x : rf a x 0%nat = cos (2*a)*x 0%nat-sin (2*a)*x 1%nat /\ rf a x 1%nat = -(sin (2*a)*x 0%nat)-cos (2*a)*x 1%nat /\ rf a x 2%nat = cos (2*a)*x 2%nat-sin (2*a)*x 3%nat /\ rf a x 3%nat = -(sin (2*a)*x 2%nat)-cos (2*a)*x 3%nat.
Proof. pose proof (rf_s 0 a x) as [a1 a2]. pose proof (rf_s 1 a x) as [b1 b2]. cbn [s1 s2] in *. auto. Qed.
Lemma rf_n e a x : ns e (rf a x) = ns e x. Proof. unfold rf. now rewrite rot_n,cj_n,rot_n. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation attl := (attl m1 m2 m3). Notation Rr := (Rr m1 m2 m3). Notation Uu := (Uu m1 m2 m3). Notation ac := (acc m1 m2 m3 0). Notation nw := (nw m1 m2 m3).
Lemma Kq_rf a x : Kq (rf a x) = Kq x.
Proof. unfold Base30.Kq,tr. rewrite <- !ns2,!rf_n. reflexivity. Qed.
Lemma W_rf dl a x : W dl (rf a x) = W dl x. Proof. unfold Base30.W,tr. now rewrite !rf_n. Qed.
Lemma ac_rf a x : ext4 (ac (rf a x)) (rf a (ac x)).
Proof. destruct (rf_4 a x) as [a0 [a1 [a2 a3]]]. destruct (rf_4 a (ac x)) as [b0 [b1 [b2 b3]]]. intros i Hi. revert i Hi. apply q4; rewrite ?b0,?b1,?b2,?b3; cbn [acc]; rewrite !rf_n,?a0,?a1,?a2,?a3; ring. Qed.
Lemma rf_ext4 a x y : ext4 x y -> ext4 (rf a x) (rf a y).
Proof. intro E. destruct (rf_4 a x) as [a0 [a1 [a2 a3]]]. destruct (rf_4 a y) as [b0 [b1 [b2 b3]]]. intros i Hi. revert i Hi. apply q4; rewrite ?a0,?a1,?a2,?a3,?b0,?b1,?b2,?b3; rewrite !E by lia; reflexivity. Qed.
Lemma lin2 (f g:R->R) c s t l m : is_derive f t l -> is_derive g t m -> is_derive (fun t => c*f t-s*g t) t (c*l-s*m) /\ is_derive (fun t => -(s*f t)-c*g t) t (-(s*l)-c*m).
Proof. intros D D'. split. apply dmo; now apply is_derive_scal. apply dmo. apply (is_derive_opp (V:=R_NormedModule)). now apply is_derive_scal. now apply is_derive_scal. Qed.
Lemma rf_der a (f:R->vec) l t : (forall i, (i<4)%nat -> is_derive (fun t => f t i) t (l i)) -> forall i, (i<4)%nat -> is_derive (fun t => rf a (f t) i) t (rf a l i).
Proof. intros D i Hi. destruct (rf_4 a l) as [b0 [b1 [b2 b3]]]. pose proof (lin2 (fun t => f t 0%nat) (fun t => f t 1%nat) (cos (2*a)) (sin (2*a)) t _ _ (D 0%nat ltac:(lia)) (D 1%nat ltac:(lia))) as [p q]. pose proof (lin2 (fun t => f t 2%nat) (fun t => f t 3%nat) (cos (2*a)) (sin (2*a)) t _ _ (D 2%nat ltac:(lia)) (D 3%nat ltac:(lia))) as [p' q'].
 revert i Hi. apply q4; rewrite ?b0,?b1,?b2,?b3; (eapply is_derive_ext; [intro u; symmetry; destruct (rf_4 a (f u)) as [c0 [c1 [c2 c3]]]; first [exact c0|exact c1|exact c2|exact c3]|]); assumption. Qed.
Lemma nw_rf a x v A B : nw x v A B -> nw (fun t => rf a (x t)) (fun t => rf a (v t)) A B.
Proof. intros H t Ht. destruct (H t Ht) as [D [D' P]]. split. now apply rf_der. split. 2:{ intros e He. rewrite rf_n. auto. } intros i Hi. rewrite (ac_rf a (x t) i Hi). now apply (rf_der a v). Qed.
(* unicite *)
Lemma nw_u x v y w A B t0 : nw x v A B -> nw y w A B -> A<t0<B -> ext4 (x t0) (y t0) -> ext4 (v t0) (w t0) -> forall t, A<t<B -> ext4 (x t) (y t) /\ ext4 (v t) (w t).
Proof. intros H H' Ht E E' t Ht'. pose proof (sv14_u _ _ A B t0 (nw_sv m1 m2 m3 x v A B H) (nw_sv m1 m2 m3 y w A B H') Ht) as U. specialize (U (e14_ext m1 m2 m3 _ _ _ _ (fun i Hi => conj (E i Hi) (E' i Hi))) t Ht'). split; intros i Hi.
 - pose proof (U i ltac:(lia)) as u. revert i Hi u. apply (q4 (fun i => et14 m1 m2 m3 (x t) (v t) i = et14 m1 m2 m3 (y t) (w t) i -> x t i = y t i)); auto.
 - pose proof (U (4+i)%nat ltac:(lia)) as u. revert i Hi u. apply (q4 (fun i => et14 m1 m2 m3 (x t) (v t) (4+i)%nat = et14 m1 m2 m3 (y t) (w t) (4+i)%nat -> v t i = w t i)); auto. Qed.
(* une droite qui contient les trois etoiles *)
Lemma droite x : 0<ns 0 x -> Ar x = 0 -> exists a, ext4 (rf a x) x.
Proof. intros n0 E. pose proof (ns2 0 x) as q. cbn [s1 s2] in q. set (n := ns 0 x) in *. destruct (angle_b (x 0%nat/n) (-x 1%nat/n)) as [t [_ [c s]]]. { replace ((x 0%nat/n)^2+(-x 1%nat/n)^2) with ((x 0%nat^2+x 1%nat^2)/(n*n)) by (field; lra). rewrite q. field. rewrite <- q. apply Rgt_not_eq. now apply Rmult_lt_0_compat. }
 exists t. assert (C: cos (2*t) = (x 0%nat^2-x 1%nat^2)/(n*n)) by (rewrite cos_2a,c,s; field; lra). assert (Sn: sin (2*t) = -(2*x 0%nat*x 1%nat)/(n*n)) by (rewrite sin_2a,c,s; field; lra). destruct (rf_4 t x) as [a0 [a1 [a2 a3]]]. rewrite C,Sn in a0,a1,a2,a3. assert (nn: n*n<>0) by (apply Rgt_not_eq; now apply Rmult_lt_0_compat). assert (nz: n<>0) by lra. unfold Ar in E.
 intros i Hi. revert i Hi. apply q4; rewrite ?a0,?a1,?a2,?a3; apply (Rmult_eq_reg_r (n*n)); auto.
 - replace (((x 0%nat^2-x 1%nat^2)/(n*n)*x 0%nat- -(2*x 0%nat*x 1%nat)/(n*n)*x 1%nat)*(n*n)) with ((x 0%nat^2-x 1%nat^2)*x 0%nat+2*x 0%nat*x 1%nat*x 1%nat) by (field; auto). rewrite q. ring.
 - replace ((-(-(2*x 0%nat*x 1%nat)/(n*n)*x 0%nat)-(x 0%nat^2-x 1%nat^2)/(n*n)*x 1%nat)*(n*n)) with (2*x 0%nat*x 1%nat*x 0%nat-(x 0%nat^2-x 1%nat^2)*x 1%nat) by (field; auto). rewrite q. ring.
 - replace (((x 0%nat^2-x 1%nat^2)/(n*n)*x 2%nat- -(2*x 0%nat*x 1%nat)/(n*n)*x 3%nat)*(n*n)) with ((x 0%nat^2-x 1%nat^2)*x 2%nat+2*x 0%nat*x 1%nat*x 3%nat) by (field; auto). rewrite q. apply Rminus_diag_uniq. replace ((x 0%nat^2-x 1%nat^2)*x 2%nat+2*x 0%nat*x 1%nat*x 3%nat-x 2%nat*(x 0%nat^2+x 1%nat^2)) with (2*x 1%nat*(x 0%nat*x 3%nat-x 1%nat*x 2%nat)) by ring. rewrite E. ring.
 - replace ((-(-(2*x 0%nat*x 1%nat)/(n*n)*x 2%nat)-(x 0%nat^2-x 1%nat^2)/(n*n)*x 3%nat)*(n*n)) with (2*x 0%nat*x 1%nat*x 2%nat-(x 0%nat^2-x 1%nat^2)*x 3%nat) by (field; auto). rewrite q. apply Rminus_diag_uniq. replace (2*x 0%nat*x 1%nat*x 2%nat-(x 0%nat^2-x 1%nat^2)*x 3%nat-x 3%nat*(x 0%nat^2+x 1%nat^2)) with (-(2*x 0%nat*(x 0%nat*x 3%nat-x 1%nat*x 2%nat))) by ring. rewrite E. ring. Qed.
Lemma Ar_rf a x : Ar (rf a x) = -Ar x.
Proof. destruct (rf_4 a x) as [a0 [a1 [a2 a3]]]. unfold Ar. rewrite a0,a1,a2,a3. pose proof (cs1 (2*a)) as c. replace ((cos (2*a)*x 0%nat-sin (2*a)*x 1%nat)*(-(sin (2*a)*x 2%nat)-cos (2*a)*x 3%nat)-(-(sin (2*a)*x 0%nat)-cos (2*a)*x 1%nat)*(cos (2*a)*x 2%nat-sin (2*a)*x 3%nat)) with (-((cos (2*a)*cos (2*a)+sin (2*a)*sin (2*a))*(x 0%nat*x 3%nat-x 1%nat*x 2%nat))) by ring. rewrite c. ring. Qed.
End C.
