(* Apres un choc triple : si les trois etoiles ne sont jamais alignees, l'aire relative decroit, et le triangle est, a des instants aussi proches du choc que l'on veut, presque equilateral. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Euler30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Pastriple30 Choix30 Vol30 Monde35 Aire35. Open Scope R_scope.
Definition Ar (x:vec) := x 0%nat*x 3%nat-x 1%nat*x 2%nat.
Definition Nn (x:vec) := (s1 0 x^2+s2 0 x^2)+(s1 1 x^2+s2 1 x^2)+(s1 2 x^2+s2 2 x^2).
Definition dAr (x v:vec) := v 0%nat*x 3%nat+x 0%nat*v 3%nat-(v 1%nat*x 2%nat+x 1%nat*v 2%nat).
Definition dNn (x v:vec) := 2*((s1 0 x*s1 0 v+s2 0 x*s2 0 v)+(s1 1 x*s1 1 v+s2 1 x*s2 1 v)+(s1 2 x*s1 2 v+s2 2 x*s2 2 v)).
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation ac := (acc m1 m2 m3 0). Notation Rr := (Rr m1 m2 m3). Notation Uu := (Uu m1 m2 m3).
Definition rh (x:vec) e := phi 0 (ns e x).
Definition Pot (x:vec) := let n e := s1 e x^2+s2 e x^2 in m1*((n 0%nat-n 2%nat)*(rh x 2-rh x 0))+m2*((n 0%nat-n 1%nat)*(rh x 1-rh x 0))+m3*((n 1%nat-n 2%nat)*(rh x 2-rh x 1)).
Lemma pot1 a b : 0<a -> 0<b -> 0<=(a^2-b^2)*(phi 0 b-phi 0 a).
Proof. intros a0 b0. rewrite !phi_0 by auto. assert (Q: forall u w, 0<u -> u<=w -> (/w)^3<=(/u)^3). { intros u w Hu Hw. apply pow_incr. split. apply Rlt_le,Rinv_0_lt_compat; lra. apply Rinv_le_contravar; lra. } destruct (Rle_dec a b) as [L|L].
 - pose proof (Q a b a0 L) as q. assert (0<=(b-a)*(b+a)) by (apply Rmult_le_pos; lra). replace ((a^2-b^2)*((/b)^3-(/a)^3)) with ((b-a)*(b+a)*((/a)^3-(/b)^3)) by ring. apply Rmult_le_pos; lra.
 - pose proof (Q b a b0 ltac:(lra)) as q. assert (0<=(a-b)*(a+b)) by (apply Rmult_le_pos; lra). replace ((a^2-b^2)*((/b)^3-(/a)^3)) with ((a-b)*(a+b)*((/b)^3-(/a)^3)) by ring. apply Rmult_le_pos; lra. Qed.
Lemma Pot0 x : (forall e, (e<3)%nat -> 0<ns e x) -> 0<=Pot x.
Proof. intro P. unfold Pot,rh. pose proof (P 0%nat ltac:(lia)) as p0. pose proof (P 1%nat ltac:(lia)) as p1. pose proof (P 2%nat ltac:(lia)) as p2. rewrite <- !ns2. pose proof (pot1 _ _ p0 p2) as a. pose proof (pot1 _ _ p0 p1) as b. pose proof (pot1 _ _ p1 p2) as c. replace (ns 0 x*ns 0 x) with (ns 0 x^2) by ring. replace (ns 1 x*ns 1 x) with (ns 1 x^2) by ring. replace (ns 2 x*ns 2 x) with (ns 2 x^2) by ring.
 assert (0<=m1*((ns 0 x^2-ns 2 x^2)*(phi 0 (ns 2 x)-phi 0 (ns 0 x)))) by (apply Rmult_le_pos; lra). assert (0<=m2*((ns 0 x^2-ns 1 x^2)*(phi 0 (ns 1 x)-phi 0 (ns 0 x)))) by (apply Rmult_le_pos; lra). assert (0<=m3*((ns 1 x^2-ns 2 x^2)*(phi 0 (ns 2 x)-phi 0 (ns 1 x)))) by (apply Rmult_le_pos; lra). lra. Qed.
Definition ka := Ms/mu 0+Ms/mu 1+Ms/mu 2.
Lemma ka0 : 0<ka /\ forall e, (e<3)%nat -> 0<Ms/mu e<=ka.
Proof. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. assert (Q: forall e, 0<Ms/mu e) by (intro e; apply Rdiv_lt_0_compat; [auto|now apply mu0]). pose proof (Q 0%nat). pose proof (Q 1%nat). pose proof (Q 2%nat). unfold ka. split. lra. apply t3; lra. Qed.
Lemma ns_R x e : (e<3)%nat -> ns e x^2<=ka*Rr x.
Proof. intro He. pose proof (Kq_n m1 m2 m3 M1 M2 M3 e x He) as k. destruct ka0 as [k0 Hk]. destruct (Hk e He) as [a b]. pose proof (Kq0 m1 m2 m3 M1 M2 M3 x) as q. unfold Taille30.Rr. eapply Rle_trans; [exact k|]. replace (2*Ms/mu e*Kq x) with (Ms/mu e*(2*Kq x)) by (unfold Rdiv; ring). apply Rmult_le_compat_r; lra. Qed.
Lemma Nn_R x : 0<=Nn x<=3*ka*Rr x /\ Rr x*(Ms/(mu 0+mu 1+mu 2))<=Nn x.
Proof. pose proof (ns_R x 0 ltac:(lia)) as a. pose proof (ns_R x 1 ltac:(lia)) as b. pose proof (ns_R x 2 ltac:(lia)) as c. unfold Nn. rewrite <- !ns2. pose proof (pow2_ge_0 (ns 0 x)). pose proof (pow2_ge_0 (ns 1 x)). pose proof (pow2_ge_0 (ns 2 x)). split. split; simpl in *; lra.
 pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. pose proof (mu0 m1 m2 m3 M1 M2 M3 0) as p0. pose proof (mu0 m1 m2 m3 M1 M2 M3 1) as p1. pose proof (mu0 m1 m2 m3 M1 M2 M3 2) as p2. set (sm := mu 0+mu 1+mu 2). assert (s0: 0<sm) by (unfold sm; lra). unfold Taille30.Rr,Base30.Kq,tr. rewrite <- !ns2. apply (Rmult_le_reg_r sm); auto. replace (2*((mu 0*(ns 0 x*ns 0 x)+mu 1*(ns 1 x*ns 1 x)+mu 2*(ns 2 x*ns 2 x))/(2*Ms))*(Ms/sm)*sm) with (mu 0*ns 0 x^2+mu 1*ns 1 x^2+mu 2*ns 2 x^2) by (field; lra).
 replace ((ns 0 x*ns 0 x+ns 1 x*ns 1 x+ns 2 x*ns 2 x)*sm) with ((ns 0 x^2+ns 1 x^2+ns 2 x^2)*sm) by ring. unfold sm. nra. Qed.
Lemma F_b x v : (Nn x*dAr x v-Ar x*dNn x v)^2<=144*ka^4*Rr x^3*(2*Kq v).
Proof. destruct ka0 as [k0 _]. pose proof (Kq0 m1 m2 m3 M1 M2 M3 x) as qx. pose proof (Kq0 m1 m2 m3 M1 M2 M3 v) as qv. assert (r0: 0<=Rr x) by (unfold Taille30.Rr; lra). assert (a0: 0<=ka*Rr x) by (apply Rmult_le_pos; lra). assert (b0: 0<=ka*(2*Kq v)) by (apply Rmult_le_pos; lra).
 set (A := sqrt (ka*Rr x)). set (B := sqrt (ka*(2*Kq v))). assert (A0: 0<=A) by apply sqrt_pos. assert (B0: 0<=B) by apply sqrt_pos. assert (A2: A*A = ka*Rr x) by now apply sqrt_sqrt. assert (B2: B*B = ka*(2*Kq v)) by now apply sqrt_sqrt.
 assert (nx: forall e, (e<3)%nat -> 0<=ns e x<=A). { intros e He. split. apply ns0. apply Rsqr_incr_0; auto using ns0. unfold Rsqr. rewrite A2. pose proof (ns_R x e He) as n. simpl in n. lra. }
 assert (nv: forall e, (e<3)%nat -> 0<=ns e v<=B). { intros e He. split. apply ns0. apply Rsqr_incr_0; auto using ns0. unfold Rsqr. rewrite B2. pose proof (ns_R v e He) as n. unfold Taille30.Rr in n. simpl in n. lra. }
 assert (P: forall e f, (e<3)%nat -> (f<3)%nat -> ns e x*ns f v<=A*B) by (intros e f He Hf; destruct (nx e He); destruct (nv f Hf); now apply Rmult_le_compat).
 assert (P2: ns 0 x*ns 1 x<=A*A) by (destruct (nx 0%nat ltac:(lia)); destruct (nx 1%nat ltac:(lia)); now apply Rmult_le_compat).
 assert (d1: Rabs (dAr x v)<=2*(A*B)). { unfold dAr. pose proof (nr_cs (x 2%nat) (x 3%nat) (-v 1%nat) (v 0%nat)) as c1. pose proof (nr_cs (x 0%nat) (x 1%nat) (v 3%nat) (-v 2%nat)) as c2. assert (E1: nr (-v 1%nat) (v 0%nat) = ns 0 v) by (unfold ns,nr; cbn [s1 s2]; f_equal; ring). assert (E2: nr (v 3%nat) (-v 2%nat) = ns 1 v) by (unfold ns,nr; cbn [s1 s2]; f_equal; ring). rewrite E1 in c1. rewrite E2 in c2. change (nr (x 2%nat) (x 3%nat)) with (ns 1 x) in c1. change (nr (x 0%nat) (x 1%nat)) with (ns 0 x) in c2. pose proof (P 1%nat 0%nat ltac:(lia) ltac:(lia)). pose proof (P 0%nat 1%nat ltac:(lia) ltac:(lia)).
  replace (v 0%nat*x 3%nat+x 0%nat*v 3%nat-(v 1%nat*x 2%nat+x 1%nat*v 2%nat)) with ((x 2%nat*-v 1%nat+x 3%nat*v 0%nat)+(x 0%nat*v 3%nat+x 1%nat*-v 2%nat)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
 assert (d2: Rabs (dNn x v)<=6*(A*B)). { unfold dNn. assert (Q: forall e, (e<3)%nat -> Rabs (s1 e x*s1 e v+s2 e x*s2 e v)<=A*B) by (intros e He; eapply Rle_trans; [apply nr_cs|now apply P]). pose proof (Q 0%nat ltac:(lia)) as q0. pose proof (Q 1%nat ltac:(lia)) as q1. pose proof (Q 2%nat ltac:(lia)) as q2. rewrite Rabs_mult,(Rabs_right 2) by lra. pose proof (Rabs_triang ((s1 0 x*s1 0 v+s2 0 x*s2 0 v)+(s1 1 x*s1 1 v+s2 1 x*s2 1 v)) (s1 2 x*s1 2 v+s2 2 x*s2 2 v)) as t1. pose proof (Rabs_triang (s1 0 x*s1 0 v+s2 0 x*s2 0 v) (s1 1 x*s1 1 v+s2 1 x*s2 1 v)) as t2. lra. }
 assert (d3: Rabs (Nn x)<=3*(A*A)). { destruct (Nn_R x) as [[n0 n1] _]. rewrite Rabs_right by lra. rewrite A2. lra. }
 assert (d4: Rabs (Ar x)<=A*A). { unfold Ar. pose proof (nr_cs (x 0%nat) (x 1%nat) (x 3%nat) (-x 2%nat)) as c. assert (E: nr (x 3%nat) (-x 2%nat) = ns 1 x) by (unfold ns,nr; cbn [s1 s2]; f_equal; ring). rewrite E in c. change (nr (x 0%nat) (x 1%nat)) with (ns 0 x) in c. replace (x 0%nat*x 3%nat-x 1%nat*x 2%nat) with (x 0%nat*x 3%nat+x 1%nat*-x 2%nat) by ring. lra. }
 assert (T: Rabs (Nn x*dAr x v-Ar x*dNn x v)<=12*(A*A*(A*B))). { unfold Rminus. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp,!Rabs_mult. assert (Rabs (Nn x)*Rabs (dAr x v)<=3*(A*A)*(2*(A*B))) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs (Ar x)*Rabs (dNn x v)<=A*A*(6*(A*B))) by (apply Rmult_le_compat; auto using Rabs_pos). lra. }
 assert (T0: 0<=12*(A*A*(A*B))) by (repeat apply Rmult_le_pos; lra). replace (144*ka^4*Rr x^3*(2*Kq v)) with ((12*(A*A*(A*B)))^2). rewrite <- (pow2_abs (Nn x*dAr x v-Ar x*dNn x v)). apply pow_incr. split; auto using Rabs_pos.
 replace ((12*(A*A*(A*B)))^2) with (144*((A*A)*(A*A)*(A*A)*(B*B))) by ring. rewrite A2,B2. ring. Qed.
(* seule la partie de la vitesse qui change la forme compte *)
Lemma F_dec x v l : Nn x*dAr x v-Ar x*dNn x v = Nn x*dAr x (fun i => v i-l*x i)-Ar x*dNn x (fun i => v i-l*x i).
Proof. unfold Nn,dAr,Ar,dNn. cbn [s1 s2]. ring. Qed.
Lemma K_dec x v : 0<Rr x -> 2*Kq (fun i => v i-Dq x v/Rr x*x i) = 2*Kq v-Dq x v^2/Rr x.
Proof. intro r. rewrite (Kq_lin m1 m2 m3 M1 M2 M3 v x (-(Dq x v/Rr x)) (fun i => v i-Dq x v/Rr x*x i)) by (intros; ring). rewrite (Dq_sy m1 m2 m3 M1 M2 M3 v x). replace (Kq x) with (Rr x/2) by (unfold Taille30.Rr; field). field. lra. Qed.
End C.
