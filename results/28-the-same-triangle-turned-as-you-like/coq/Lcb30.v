(* Passage des variables ordinaires aux variables de Levi-Civita, et retour. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot FlotH Topo1 Vis Prog26 Outil26 Flot26 Base30 Chaine30 Euler30 Flot30 Conv30 Etat30 Taille30 Limite30 Triple30 Voisin30 Vol30 Clock30 ProgLc Lc30. Import ListNotations. Open Scope R_scope.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Ms := (Ms m1 m2 m3). Notation ac := (acc m1 m2 m3).
Definition be1 := m1/(m1+m2). Definition be2 := m2/(m1+m2).
Lemma be12 : be1+be2 = 1. Proof. unfold be1,be2. field. lra. Qed.
Definition Lam (P1 P2:R) (x v:vec) : vec := fun i => match i with 0%nat => P1 | 1%nat => P2 | 2%nat => (v 0%nat*P1+v 1%nat*P2)/2 | 3%nat => (v 1%nat*P1-v 0%nat*P2)/2
 | 4%nat => (((v 0%nat*P1+v 1%nat*P2)*(v 0%nat*P1+v 1%nat*P2)+(v 1%nat*P1-v 0%nat*P2)*(v 1%nat*P1-v 0%nat*P2))/2-(m1+m2))/(P1*P1+P2*P2)
 | 5%nat => x 2%nat-be1*x 0%nat | 6%nat => x 3%nat-be1*x 1%nat | 7%nat => v 2%nat-be1*v 0%nat | 8%nat => v 3%nat-be1*v 1%nat
 | 9%nat => /ns 1 x | 10%nat => /ns 2 x | 11%nat => be1 | 12%nat => be2 | 13%nat => m1+m2 | 14%nat => m3 | _ => Ms end.
Definition dF1 dl (x:vec) := -(m3*(2*dl*(/ns 2 x)^4*(x 0%nat-x 2%nat)+2*dl*(/ns 1 x)^4*x 2%nat)). Definition dF2 dl (x:vec) := -(m3*(2*dl*(/ns 2 x)^4*(x 1%nat-x 3%nat)+2*dl*(/ns 1 x)^4*x 3%nat)).
Definition dH1 dl (x:vec) := Ms*(be1*(2*dl*(/ns 2 x)^4*(x 0%nat-x 2%nat))-be2*(2*dl*(/ns 1 x)^4*x 2%nat)). Definition dH2 dl (x:vec) := Ms*(be1*(2*dl*(/ns 2 x)^4*(x 1%nat-x 3%nat))-be2*(2*dl*(/ns 1 x)^4*x 3%nat)).
Definition rL dl (P1 P2:R) (x v:vec) : vec := fun i => let r := P1*P1+P2*P2 in let L := Lam P1 P2 x v in match i with
 | 2%nat => r*(P1*dF1 dl x+P2*dF2 dl x)-2*(m1+m2)*dl*P1/r^2 | 3%nat => r*(P1*dF2 dl x-P2*dF1 dl x)-2*(m1+m2)*dl*P2/r^2
 | 4%nat => 4*(q1_ L*dF1 dl x+q2_ L*dF2 dl x)-8*(m1+m2)*dl*(P1*L 2%nat+P2*L 3%nat)/r^3 | 7%nat => 2*(r*dH1 dl x) | 8%nat => 2*(r*dH2 dl x) | _ => 0 end.
Lemma n_carre P1 P2 x : P1^2-P2^2 = x 0%nat -> 2*P1*P2 = x 1%nat -> ns 0 x = P1*P1+P2*P2.
Proof. intros H K. apply Rsqr_inj. apply ns0. nra. unfold Rsqr. rewrite ns2. cbn [s1 s2]. rewrite <- H,<- K. ring. Qed.
Lemma lam_bc P1 P2 x v : P1^2-P2^2 = x 0%nat -> 2*P1*P2 = x 1%nat -> let L := Lam P1 P2 x v in bb1 L = x 2%nat /\ bb2 L = x 3%nat /\ cc1 L = x 0%nat-x 2%nat /\ cc2 L = x 1%nat-x 3%nat /\ a1_ L = x 0%nat /\ a2_ L = x 1%nat.
Proof. intros H K L. assert (A: a1_ L = x 0%nat) by (unfold a1_,L; cbn [Lam]; rewrite <- H; ring). assert (B: a2_ L = x 1%nat) by (unfold a2_,L; cbn [Lam]; rewrite <- K; ring). unfold bb1,bb2,cc1,cc2. rewrite A,B. unfold L. cbn [Lam]. pose proof be12 as b. replace be2 with (1-be1) by lra. repeat split; ring. Qed.
Theorem lam_d dl (P1 P2:R->R) (x v:R->vec) t : (forall i, (i<4)%nat -> is_derive (fun t => x t i) t (v t i)) -> (forall i, (i<4)%nat -> is_derive (fun t => v t i) t (ac dl (x t) i)) -> (forall e, (e<3)%nat -> 0<ns e (x t)) -> P1 t^2-P2 t^2 = x t 0%nat -> 2*P1 t*P2 t = x t 1%nat ->
 is_derive P1 t ((v t 0%nat*P1 t+v t 1%nat*P2 t)/(2*ns 0 (x t))) -> is_derive P2 t ((v t 1%nat*P1 t-v t 0%nat*P2 t)/(2*ns 0 (x t))) ->
 forall i, (i<16)%nat -> is_derive (fun t => Lam (P1 t) (P2 t) (x t) (v t) i) t ((dL (Lam (P1 t) (P2 t) (x t) (v t)) i+rL dl (P1 t) (P2 t) (x t) (v t) i)/(2*ns 0 (x t))).
Proof. intros Dx Dv Ps H1 H2 D1 D2. pose proof (n_carre _ _ _ H1 H2) as N0. pose proof (Ps 0%nat ltac:(lia)) as r0. pose proof (Ps 1%nat ltac:(lia)) as r1. pose proof (Ps 2%nat ltac:(lia)) as r2. destruct (lam_bc (P1 t) (P2 t) (x t) (v t) H1 H2) as [e1 [e2 [e3 [e4 [e5 e6]]]]]. set (L := Lam (P1 t) (P2 t) (x t) (v t)) in *.
 pose proof (Dx 0%nat ltac:(lia)) as x0. pose proof (Dx 1%nat ltac:(lia)) as x1. pose proof (Dx 2%nat ltac:(lia)) as x2. pose proof (Dx 3%nat ltac:(lia)) as x3. pose proof (Dv 0%nat ltac:(lia)) as v0. pose proof (Dv 1%nat ltac:(lia)) as v1. pose proof (Dv 2%nat ltac:(lia)) as v2. pose proof (Dv 3%nat ltac:(lia)) as v3.
 assert (Dn: forall e, (e<3)%nat -> is_derive (fun t => /ns e (x t)) t (-(/ns e (x t))^3*(s1 e (x t)*s1 e (v t)+s2 e (x t)*s2 e (v t)))). { intros e He. destruct (dns x (v t) e t Dx) as [A B]. pose proof (dnr _ _ t _ _ A B (Ps e He)) as D. pose proof (Ps e He) as n0. evar_last. apply (inv_d (fun t => ns e (x t))). exact D. exact n0. eqR. cbv beta. change (nr (s1 e (x t)) (s2 e (x t))) with (ns e (x t)). field. lra. }
 set (r := ns 0 (x t)) in *. set (nb := ns 1 (x t)) in *. set (nc := ns 2 (x t)) in *. assert (n2L: n2 L = r) by (unfold n2,L; cbn [Lam]; lra). assert (rp: r = P1 t*P1 t+P2 t*P2 t) by lra.
 assert (k9: L 9%nat = /nb) by reflexivity. assert (k10: L 10%nat = /nc) by reflexivity.
 (* les forces *)
 assert (A0: ac dl (x t) 0%nat = -(m1+m2)*((/r)^3+2*dl*(/r)^4)*x t 0%nat+(FF1 L+dF1 dl (x t))). { unfold FF1,dF1,kb3,ka3. rewrite e1,e3,k9,k10. unfold L. cbn [Lam Base30.acc]. fold r nb nc. unfold phi. field. repeat split; lra. }
 assert (A1: ac dl (x t) 1%nat = -(m1+m2)*((/r)^3+2*dl*(/r)^4)*x t 1%nat+(FF2 L+dF2 dl (x t))). { unfold FF2,dF2,kb3,ka3. rewrite e2,e4,k9,k10. unfold L. cbn [Lam Base30.acc]. fold r nb nc. unfold phi. field. repeat split; lra. }
 assert (A2: ac dl (x t) 2%nat-be1*ac dl (x t) 0%nat = HH1 L+dH1 dl (x t)). { unfold HH1,dH1,kb3,ka3. rewrite e1,e3,k9,k10. unfold L. cbn [Lam Base30.acc]. fold r nb nc. unfold phi,be1,be2,Base30.Ms. field. repeat split; lra. }
 assert (A3: ac dl (x t) 3%nat-be1*ac dl (x t) 1%nat = HH2 L+dH2 dl (x t)). { unfold HH2,dH2,kb3,ka3. rewrite e2,e4,k9,k10. unfold L. cbn [Lam Base30.acc]. fold r nb nc. unfold phi,be1,be2,Base30.Ms. field. repeat split; lra. }
 set (F1 := FF1 L) in *. set (F2 := FF2 L) in *. set (G1 := dF1 dl (x t)) in *. set (G2 := dF2 dl (x t)) in *. set (p1 := P1 t) in *. set (p2 := P2 t) in *. set (a := v t 0%nat) in *. set (b := v t 1%nat) in *.
 assert (Dw1: is_derive (fun t => (v t 0%nat*P1 t+v t 1%nat*P2 t)/2) t ((ac dl (x t) 0%nat*p1+a*((a*p1+b*p2)/(2*r))+(ac dl (x t) 1%nat*p2+b*((b*p1-a*p2)/(2*r))))/2)). { apply (is_derive_ext (fun t => /2*(v t 0%nat*P1 t+v t 1%nat*P2 t))). intro; eqR; field. evar_last. apply dsc. apply dso; apply dpr; eassumption. eqR. cbv beta. fold p1 p2 a b. field. lra. }
 assert (Dw2: is_derive (fun t => (v t 1%nat*P1 t-v t 0%nat*P2 t)/2) t ((ac dl (x t) 1%nat*p1+b*((a*p1+b*p2)/(2*r))-(ac dl (x t) 0%nat*p2+a*((b*p1-a*p2)/(2*r))))/2)). { apply (is_derive_ext (fun t => /2*(v t 1%nat*P1 t-v t 0%nat*P2 t))). intro; eqR; field. evar_last. apply dsc. apply dmo; apply dpr; eassumption. eqR. cbv beta. fold p1 p2 a b. field. lra. }
 apply c16.
 - evar_last. exact D1. cbn [dL rL]. unfold L. cbn [Lam]. fold p1 p2 a b. field. lra.
 - evar_last. exact D2. cbn [dL rL]. unfold L. cbn [Lam]. fold p1 p2 a b. field. lra.
 - evar_last. exact Dw1. cbn [dL rL]. rewrite n2L. fold F1 F2 G1 G2. rewrite A0,A1,<- H1,<- H2. unfold L. cbn [Lam]. fold p1 p2 a b. rewrite rp. field. rewrite <- rp. lra.
 - evar_last. exact Dw2. cbn [dL rL]. rewrite n2L. fold F1 F2 G1 G2. rewrite A0,A1,<- H1,<- H2. unfold L. cbn [Lam]. fold p1 p2 a b. rewrite rp. field. rewrite <- rp. lra.
 - set (w1 := fun t => (v t 0%nat*P1 t+v t 1%nat*P2 t)/2) in *. set (w2 := fun t => (v t 1%nat*P1 t-v t 0%nat*P2 t)/2) in *. apply (is_derive_ext (fun t => (2*(w1 t*w1 t+w2 t*w2 t)-(m1+m2))*/(P1 t*P1 t+P2 t*P2 t))). { intro s. unfold w1,w2. cbn [Lam]. eqR. set (u := v s 0%nat*P1 s+v s 1%nat*P2 s). set (w := v s 1%nat*P1 s-v s 0%nat*P2 s). unfold Rdiv. f_equal. field. }
   evar_last. apply dpr. apply dmo. apply dsc. apply dso; apply dpr; eassumption. apply dcst. apply (inv_d (fun t => P1 t*P1 t+P2 t*P2 t)). apply dso; apply dpr; eassumption. cbv beta. fold p1 p2. lra. eqR. cbv beta. fold p1 p2. cbn [dL rL]. fold F1 F2 G1 G2. unfold q1_,q2_. rewrite A0,A1,<- H1,<- H2. unfold w1,w2,L. cbn [Lam]. fold p1 p2 a b. rewrite rp. field. rewrite <- rp. lra.
 - evar_last. apply dmo. exact x2. apply dsc. exact x0. cbn [dL rL]. rewrite n2L. unfold L. cbn [Lam]. fold p1 p2 a b. field. lra.
 - evar_last. apply dmo. exact x3. apply dsc. exact x1. cbn [dL rL]. rewrite n2L. unfold L. cbn [Lam]. fold p1 p2 a b. field. lra.
 - evar_last. apply dmo. exact v2. apply dsc. exact v0. rewrite A2. cbn [dL rL]. rewrite n2L. fold p1 p2. rewrite <- rp. field. lra.
 - evar_last. apply dmo. exact v3. apply dsc. exact v1. rewrite A3. cbn [dL rL]. rewrite n2L. fold p1 p2. rewrite <- rp. field. lra.
 - evar_last. exact (Dn 1%nat ltac:(lia)). cbn [dL rL s1 s2]. unfold ka3. rewrite e1,e2,k9,n2L. unfold q1_,q2_,L. cbn [Lam]. fold nb p1 p2 a b. rewrite rp. field. repeat split; rewrite <- ?rp; lra.
 - evar_last. exact (Dn 2%nat ltac:(lia)). cbn [dL rL s1 s2]. unfold kb3. rewrite e3,e4,k10,n2L. unfold q1_,q2_,L. cbn [Lam]. fold nc p1 p2 a b. pose proof be12 as bb. replace be2 with (1-be1) by lra. rewrite rp. field. repeat split; rewrite <- ?rp; lra.
 - evar_last. apply (dcst be1). cbn [dL rL]. field. lra.
 - evar_last. apply (dcst be2). cbn [dL rL]. field. lra.
 - evar_last. apply (dcst (m1+m2)). cbn [dL rL]. field. lra.
 - evar_last. apply (dcst m3). cbn [dL rL]. field. lra.
 - evar_last. apply (dcst Ms). cbn [dL rL]. field. lra. Qed.
End C.
