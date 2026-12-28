(* Borne inferieure du cout depuis le choc triple : celle du triangle equilateral, qui est la moins chere de toutes les formes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot FlotH Topo1 Vis Prog26 Outil26 Flot26 Base30 Chaine30 Conc30 Exis30 Lisse30 Euler30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Pastriple30 Choix30 Lcb30 Paire30 Vol30 Relev35 Cout35 Monde35 Aire35 Equi35 Forme35 Quasi35 Depart35 Refl35 Coin35. Open Scope R_scope.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation attl := (attl m1 m2 m3). Notation Rr := (Rr m1 m2 m3). Notation Uu := (Uu m1 m2 m3). Notation Mo := (Mo m1 m2 m3).
Definition Sm := mu 0+mu 1+mu 2. Definition la0 := sqrt (Ms/Sm). Definition cL := 2*sqrt (2*Sm/la0).
Lemma Sm0 : 0<Sm. Proof. unfold Sm. pose proof (mu0 m1 m2 m3 M1 M2 M3 0). pose proof (mu0 m1 m2 m3 M1 M2 M3 1). pose proof (mu0 m1 m2 m3 M1 M2 M3 2). lra. Qed.
Lemma la00 : 0<la0 /\ la0*la0 = Ms/Sm. Proof. pose proof Sm0. pose proof (Ms0 m1 m2 m3 M1 M2 M3). assert (0<Ms/Sm) by now apply Rdiv_lt_0_compat. split. now apply sqrt_lt_R0. apply sqrt_sqrt. lra. Qed.
Lemma cL0 : 0<cL /\ cL*cL = 8*Sm/la0. Proof. pose proof Sm0. destruct la00 as [l0 _]. assert (q: 0<2*Sm/la0) by (apply Rdiv_lt_0_compat; lra). assert (0<sqrt (2*Sm/la0)) by now apply sqrt_lt_R0. unfold cL. split. lra. replace (2*sqrt (2*Sm/la0)*(2*sqrt (2*Sm/la0))) with (4*(sqrt (2*Sm/la0)*sqrt (2*Sm/la0))) by ring. rewrite sqrt_sqrt by lra. field. lra. Qed.
Lemma tangente r s : 0<r -> 0<s -> (3-r*r/(s*s))/(2*s)<=/r.
Proof. intros r0 s0. assert (p: 0<s*s*s*r) by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat|]|]; auto). apply (Rmult_le_reg_r (2*(s*s*s*r))). lra. replace ((3-r*r/(s*s))/(2*s)*(2*(s*s*s*r))) with (3*s*s*r-r*r*r) by (field; lra). replace (/r*(2*(s*s*s*r))) with (2*s*s*s) by (field; lra). assert (0<=(r-s)*(r-s)*(r+2*s)) by (apply Rmult_le_pos; [apply Rle_0_sqr|lra]). lra. Qed.
Theorem U_min x : (forall e, (e<3)%nat -> 0<ns e x) -> 0<Rr x -> Sm/(la0*sqrt (Rr x))<=Uu x.
Proof. intros P r0. pose proof Sm0 as s0. destruct la00 as [l0 l2]. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. set (rr := sqrt (Rr x)). assert (q0: 0<rr) by now apply sqrt_lt_R0. assert (q2: rr*rr = Rr x) by (apply sqrt_sqrt; lra). set (s := la0*rr). assert (sp0: 0<s) by now apply Rmult_lt_0_compat.
 assert (Q: forall e, (e<3)%nat -> mu e*((3-ns e x*ns e x/(s*s))/(2*s))<=mu e*/ns e x) by (intros e He; apply Rmult_le_compat_l; [apply Rlt_le; now apply mu0|apply tangente; auto]). pose proof (Q 0%nat ltac:(lia)) as a. pose proof (Q 1%nat ltac:(lia)) as b. pose proof (Q 2%nat ltac:(lia)) as c.
 assert (E: mu 0*(ns 0 x*ns 0 x)+mu 1*(ns 1 x*ns 1 x)+mu 2*(ns 2 x*ns 2 x) = Ms*Rr x) by (unfold Taille30.Rr,Base30.Kq,tr; rewrite <- !ns2; field; lra). assert (s2: s*s = Ms*Rr x/Sm). { unfold s. replace (la0*rr*(la0*rr)) with (la0*la0*(rr*rr)) by ring. rewrite l2,q2. field. lra. }
 assert (F: Sm/s = mu 0*((3-ns 0 x*ns 0 x/(s*s))/(2*s))+mu 1*((3-ns 1 x*ns 1 x/(s*s))/(2*s))+mu 2*((3-ns 2 x*ns 2 x/(s*s))/(2*s))). { replace (mu 0*((3-ns 0 x*ns 0 x/(s*s))/(2*s))+mu 1*((3-ns 1 x*ns 1 x/(s*s))/(2*s))+mu 2*((3-ns 2 x*ns 2 x/(s*s))/(2*s))) with ((3*Sm-(mu 0*(ns 0 x*ns 0 x)+mu 1*(ns 1 x*ns 1 x)+mu 2*(ns 2 x*ns 2 x))/(s*s))/(2*s)) by (unfold Sm; field; lra). rewrite E,s2. field. repeat split; lra. }
 rewrite F. unfold Donnee30.Uu,tr. lra. Qed.
Section M.
Variables (h T0 Te:R) (x v:R->vec) (S:R->R). Hypothesis H : Mo h T0 Te x v S.
Hypothesis R0 : forall eps, 0<eps -> exists d, 0<d<=T0 /\ forall t, 0<t<=d -> Rr (x t)<=eps.
Definition qr t := sqrt (sqrt (Rr (x t))).
Theorem S_bas s t : 0<s<=t -> t<=T0 -> cL*(qr t-qr s)<=S t-S s.
Proof. intros Hs Ht. pose proof (N_ m1 m2 m3 h T0 Te x v S H) as N. pose proof (En_ m1 m2 m3 h T0 Te x v S H) as En. pose proof (DS_ m1 m2 m3 h T0 Te x v S H) as DS. pose proof (mo_h _ _ _ _ _ _ _ _ _ H) as h0. destruct cL0 as [c0 c2]. pose proof Sm0 as s0. destruct la00 as [l0 _].
 assert (0*(t-s)<=(S t-cL*qr t)-(S s-cL*qr s)); [|lra]. apply (accb (fun t => S t-cL*qr t) (fun t => 2*Kq (v t)-cL*(2*Dq (x t) (v t)/(2*sqrt (Rr (x t)))/(2*sqrt (sqrt (Rr (x t))))))). lra.
 - intros u Hu. pose proof (Rp m1 m2 m3 M1 M2 M3 T0 x v N u ltac:(lra)) as r. unfold Rt in r. apply dmo. apply DS. lra. apply is_derive_scal. unfold qr. apply (dsq (fun t => sqrt (Rr (x t)))). apply (dsq (fun t => Rr (x t))). exact (dRt m1 m2 m3 M1 M2 M3 T0 x v N u ltac:(lra)). auto. now apply sqrt_lt_R0.
 - intros u Hu. cbv beta. pose proof (Rp m1 m2 m3 M1 M2 M3 T0 x v N u ltac:(lra)) as r. unfold Rt in r. set (rr := sqrt (Rr (x u))). assert (q0: 0<rr) by now apply sqrt_lt_R0. assert (q2: rr*rr = Rr (x u)) by (apply sqrt_sqrt; lra). set (q := sqrt rr). assert (p0: 0<q) by now apply sqrt_lt_R0. assert (p2: q*q = rr) by (apply sqrt_sqrt; lra).
   pose proof (U_min (x u) (proj2 (proj2 (N u ltac:(lra)))) r) as um. fold rr in um. pose proof (En u ltac:(lra)) as e. pose proof (cs_K m1 m2 m3 M1 M2 M3 (x u) (v u)) as cs. set (Q := Dq (x u) (v u)) in *. set (K := Kq (v u)) in *.
   assert (k1: Q^2/(2*Rr (x u))<=K). { apply (Rmult_le_reg_r (2*Rr (x u))). lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. lra. } rewrite <- q2 in k1.
   assert (am: cL*(2*Q/(2*rr)/(2*q))<=Q^2/(2*(rr*rr))+Sm/(la0*rr)). { assert (z: 0<=(Q/rr-cL/(2*q))^2) by apply pow2_ge_0. assert (E1: (Q/rr-cL/(2*q))^2 = Q^2/(rr*rr)+cL*cL/(4*(q*q))-cL*(Q/(rr*q))) by (field; lra). rewrite E1,c2,p2 in z. replace (cL*(2*Q/(2*rr)/(2*q))) with (cL*(Q/(rr*q))/2) by (field; lra). replace (Q^2/(2*(rr*rr))) with (Q^2/(rr*rr)/2) by (field; lra). replace (Sm/(la0*rr)) with (8*Sm/la0/(4*rr)/2) by (field; lra). lra. }
   lra. Qed.
End M.
End C.
