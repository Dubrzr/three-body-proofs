(* Resultat VI : energie et moment conserves ; un alignement d'energie -1 et de moment nul est, a une rotation pres, l'etat S6 de ses quatre coordonnees. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import SuiteM FlotM ArcM BoutsM SymM Code6M Depart6M Vol6M Appli6M Norm6M.
Import ListNotations. Open Scope R_scope.
Definition mom (mu:ms) (y:etat) := p13 mu*(y A3 CX*y A3 CV-y A3 CY*y A3 CU)+p12 mu*(y A2 CX*y A2 CV-y A2 CY*y A2 CU)+p23 mu*(y A1 CX*y A1 CV-y A1 CY*y A1 CU).
Definition ene (mu:ms) (y:etat) := ph mu*(p13 mu*(y A3 CU*y A3 CU+y A3 CV*y A3 CV)+(p12 mu*(y A2 CU*y A2 CU+y A2 CV*y A2 CV)+p23 mu*(y A1 CU*y A1 CU+y A1 CV*y A1 CV)))-(p13 mu*y A3 CG+p12 mu*y A2 CG+p23 mu*y A1 CG).
Section Mu.
Variable mu : ms. Hypothesis M0 : pos_ms mu.
Lemma cst0 (g:R->R) A B : (forall t, A<t<B -> is_derive g t 0) -> forall a b, A<a<B -> A<b<B -> g a = g b.
Proof. intros H a b Ha Hb. destruct (MVT_gen g a b (fun _ => 0)) as [c [_ E]].
 - intros x Hx. apply H. unfold Rmin,Rmax in Hx. destruct (Rle_dec a b); lra. - intros x Hx. apply continuity_pt_filterlim. apply (ex_derive_continuous g). exists 0. apply H. unfold Rmin,Rmax in Hx. destruct (Rle_dec a b); lra. - lra. Qed.
Lemma cons f A B : sol mu f A B -> forall a b, A<a<B -> A<b<B -> mom mu (f a) = mom mu (f b) /\ ene mu (f a) = ene mu (f b).
Proof. intros H a b Ha Hb. assert (T0: m1 mu+m2 mu+m3 mu<>0) by (destruct M0 as [z1 [z2 z3]]; lra).
 assert (P2: forall (u v:R->R) t du dv l, is_derive u t du -> is_derive v t dv -> l = du*v t+u t*dv -> is_derive (fun t => u t*v t) t l). { intros u v t du dv l Hu Hv ->. evar_last. apply (is_derive_mult u v t du dv Hu Hv). intros; apply Rmult_comm. unfold plus,mult; simpl. ring. }
 assert (PL: forall (u v:R->R) t du dv l, is_derive u t du -> is_derive v t dv -> l = du+dv -> is_derive (fun t => u t+v t) t l). { intros u v t du dv l Hu Hv ->. apply (is_derive_plus u v t du dv Hu Hv). }
 assert (MI: forall (u v:R->R) t du dv l, is_derive u t du -> is_derive v t dv -> l = du-dv -> is_derive (fun t => u t-v t) t l). { intros u v t du dv l Hu Hv ->. apply (is_derive_minus u v t du dv Hu Hv). }
 assert (SC: forall (k:R) (u:R->R) t du, is_derive u t du -> is_derive (fun t => k*u t) t (k*du)). { intros k u t du Hu. apply (is_derive_scal u t k du Hu). }
 split.
 - apply (cst0 (fun t => mom mu (f t)) A B); auto. intros t Ht. destruct (H t Ht) as [[_ [h1 [h2 [h3 h4]]]] D]. unfold mom.
   assert (Q: forall p, is_derive (fun t => f t p CX*f t p CV-f t p CY*f t p CU) t (f t p CX*champ mu (f t) p CV-f t p CY*champ mu (f t) p CU)). { intro p. eapply MI; [eapply P2; [apply D|apply D|reflexivity]|eapply P2; [apply D|apply D|reflexivity]|]. cbn [champ]. ring. }
   eapply PL; [eapply PL; [apply (SC (p13 mu)),(Q A3)|apply (SC (p12 mu)),(Q A2)|reflexivity]|apply (SC (p23 mu)),(Q A1)|]. unfold champ,sg,cr,p12,p13,p23. rewrite ?h1,?h2. field.
 - apply (cst0 (fun t => ene mu (f t)) A B); auto. intros t Ht. destruct (H t Ht) as [[_ [h1 [h2 [h3 h4]]]] D]. unfold ene.
   assert (Q: forall p, is_derive (fun t => f t p CU*f t p CU+f t p CV*f t p CV) t (2*(f t p CU*champ mu (f t) p CU+f t p CV*champ mu (f t) p CV))). { intro p. eapply PL; [eapply P2; [apply D|apply D|reflexivity]|eapply P2; [apply D|apply D|reflexivity]|]. ring. }
   eapply MI; [apply (SC (ph mu) (fun t => p13 mu*(f t A3 CU*f t A3 CU+f t A3 CV*f t A3 CV)+(p12 mu*(f t A2 CU*f t A2 CU+f t A2 CV*f t A2 CV)+p23 mu*(f t A1 CU*f t A1 CU+f t A1 CV*f t A1 CV))))
     |eapply PL; [eapply PL; [apply (SC (p13 mu)),(D A3 CG)|apply (SC (p12 mu)),(D A2 CG)|reflexivity]|apply (SC (p23 mu)),(D A1 CG)|reflexivity]|].
   { eapply PL; [apply (SC (p13 mu)),(Q A3)|eapply PL; [apply (SC (p12 mu)),(Q A2)|apply (SC (p23 mu)),(Q A1)|reflexivity]|reflexivity]. }
   unfold champ,sg,cr,p12,p13,p23,ph,tot. rewrite ?h1,?h2,?h3,?h4. field. exact T0. Qed.
Lemma mom_S6 w : mom mu (S6 mu w) = 0. Proof. unfold mom; cbn [S6]. unfold pq,ps_. ring. Qed.
(* l'energie de la partie tournante *)
Lemma tourn r1 r2 : ph mu*(p13 mu*((p12 mu*r1+pq mu*r2)*(p12 mu*r1+pq mu*r2))+(p12 mu*((ps_ mu*r1+p12 mu*r2-(p12 mu*r1+pq mu*r2))*(ps_ mu*r1+p12 mu*r2-(p12 mu*r1+pq mu*r2)))+p23 mu*((ps_ mu*r1+p12 mu*r2)*(ps_ mu*r1+p12 mu*r2)))) = dD mu r1 r2/pe mu.
Proof. destruct M0 as [a [b c]]. unfold dD,pe,ph,tot,pq,ps_,p12,p13,p23. field. repeat split; lra. Qed.
Lemma ene_S6 w : 0<w K1 -> 0<w K2 -> 0<gam mu w -> ene mu (S6 mu w) = -1.
Proof. intros H1 H2 G. pose proof (Rinv_0_lt_compat _ H1) as r1. pose proof (Rinv_0_lt_compat _ H2) as r2. pose proof (dD0 mu _ _ M0 r1 r2) as D0. destruct (pp0 mu M0) as [_ [_ [_ [_ [_ [_ e0]]]]]]. assert (E: cc mu w*cc mu w = gam mu w) by (apply sqrt_sqrt; lra).
 assert (K: cc mu w*cc mu w*(dD mu (/w K1) (/w K2)/pe mu) = nu6 mu w) by (rewrite E; unfold gam; field; lra). rewrite <- tourn in K. unfold ene; cbn [S6]. unfold nu6 in K. set (c := cc mu w) in *. set (a := ra w) in *. set (b := rb w) in *. set (u := /w K1) in *. set (v := /w K2) in *. set (g := g12 w) in *. set (X := p12 mu*u+pq mu*v) in *. set (Z := ps_ mu*u+p12 mu*v) in *.
 match goal with |- ph mu*?t-?s = -1 => replace (ph mu*t) with (ph mu*(p13 mu*(a*a)+(p23 mu*(b*b)+p12 mu*((a+b)*(a+b))))+c*c*(ph mu*(p13 mu*(X*X)+(p12 mu*((Z-X)*(Z-X))+p23 mu*(Z*Z))))) by ring end. rewrite K. ring. Qed.
Definition w0 (y:etat) : v4 := fun i => match i with K1 => y A3 CG | K2 => y A1 CG | K3 => rv y A3 | K4 => rv y A1 end.
Theorem normal y : bon y -> typ 3 y -> mom mu y = 0 -> ene mu y = -1 -> daire y<0 -> 0<gam mu (w0 y) /\ exists c s, c^2+s^2 = 1 /\ y = rot c s (S6 mu (w0 y)).
Proof. destruct (pp0 mu M0) as [q12 [q13 [q23 [qq [qs [qh qe]]]]]]. intros [HG [h1 [h2 [h3 h4]]]] [A0 T3] Mo0 E0 D0. destruct (HG A3) as [g3p g3]. destruct (HG A1) as [g1p g1]. destruct (HG A2) as [g2p g2].
 assert (e2: forall c, c<>CG -> y A2 c = y A1 c-y A3 c) by (intros [| | | |] Hc; try congruence; lra). pose proof (e2 CX ltac:(congruence)) as x2. pose proof (e2 CY ltac:(congruence)) as y2. pose proof (e2 CU ltac:(congruence)) as u2. pose proof (e2 CV ltac:(congruence)) as v2. clear e2 h1 h2 h3 h4.
 set (X3 := y A3 CX) in *. set (Y3 := y A3 CY) in *. set (U3 := y A3 CU) in *. set (V3 := y A3 CV) in *. set (X1 := y A1 CX) in *. set (Y1 := y A1 CY) in *. set (U1 := y A1 CU) in *. set (V1 := y A1 CV) in *.
 set (G3 := y A3 CG) in *. set (G1 := y A1 CG) in *. set (G2 := y A2 CG) in *. set (r1 := /G3). set (r2 := /G1). assert (r1p: 0<r1) by now apply Rinv_0_lt_compat. assert (r2p: 0<r2) by now apply Rinv_0_lt_compat.
 set (c := X1*G1). set (s := Y1*G1). assert (CS: c^2+s^2 = 1) by (rewrite <- g1; unfold c,s; ring). assert (eX1: X1 = r2*c) by (unfold c,r2; field; lra). assert (eY1: Y1 = r2*s) by (unfold s,r2; field; lra).
 assert (Pl: X3*s-Y3*c = 0). { unfold aire in A0. fold X3 Y3 in A0. rewrite x2,y2 in A0. unfold c,s. replace (X3*(Y1*G1)-Y3*(X1*G1)) with (G1*(X3*(Y1-Y3)-Y3*(X1-X3))) by ring. rewrite A0. ring. }
 set (la := X3*c+Y3*s). assert (eX3: X3 = la*c). { transitivity (X3*(c^2+s^2)). rewrite CS. ring. transitivity (la*c+s*(X3*s-Y3*c)). unfold la. ring. rewrite Pl. ring. }
 assert (eY3: Y3 = la*s). { transitivity (Y3*(c^2+s^2)). rewrite CS. ring. transitivity (la*s-c*(X3*s-Y3*c)). unfold la. ring. rewrite Pl. ring. }
 assert (la0: la<0). { unfold ps in T3. fold X3 Y3 X1 Y1 in T3. rewrite eX1,eY1,eX3,eY3 in T3. replace (la*c*(r2*c)+la*s*(r2*s)) with (la*r2*(c^2+s^2)) in T3 by ring. rewrite CS in T3. nra. }
 assert (la1: la = -r1). { assert (Q: la*la = r1*r1). { transitivity (la*la*(c^2+s^2)). rewrite CS. ring. transitivity (X3^2+Y3^2). rewrite eX3,eY3. ring. unfold r1. transitivity (G3^2*(X3^2+Y3^2)*(/G3*/G3)). field. lra. rewrite g3. ring. } nra. }
 set (a3 := U3*c+V3*s). set (b3 := V3*c-U3*s). set (a1 := U1*c+V1*s). set (b1 := V1*c-U1*s).
 assert (eU3: U3 = a3*c-b3*s) by (transitivity (U3*(c^2+s^2)); [rewrite CS; ring|unfold a3,b3; ring]). assert (eV3: V3 = a3*s+b3*c) by (transitivity (V3*(c^2+s^2)); [rewrite CS; ring|unfold a3,b3; ring]).
 assert (eU1: U1 = a1*c-b1*s) by (transitivity (U1*(c^2+s^2)); [rewrite CS; ring|unfold a1,b1; ring]). assert (eV1: V1 = a1*s+b1*c) by (transitivity (V1*(c^2+s^2)); [rewrite CS; ring|unfold a1,b1; ring]).
 set (w := w0 y). assert (w1: w K1 = G3) by reflexivity. assert (w2: w K2 = G1) by reflexivity.
 assert (Ra: ra w = -a3). { unfold ra. change (w K3) with (X3*U3+Y3*V3). rewrite w1,eX3,eY3,la1. replace (-r1*c*U3+-r1*s*V3) with (-r1*a3) by (unfold a3; ring). unfold r1. field. lra. }
 assert (Rb: rb w = a1). { unfold rb. change (w K4) with (X1*U1+Y1*V1). rewrite w2,eX1,eY1. replace (r2*c*U1+r2*s*V1) with (r2*a1) by (unfold a1; ring). unfold r2. field. lra. }
 set (X := p12 mu*r1+pq mu*r2). set (Z := ps_ mu*r1+p12 mu*r2). assert (X0: 0<X) by (unfold X; pose proof (Rmult_lt_0_compat _ _ q12 r1p); pose proof (Rmult_lt_0_compat _ _ qq r2p); lra). assert (Zp: 0<Z) by (unfold Z; pose proof (Rmult_lt_0_compat _ _ qs r1p); pose proof (Rmult_lt_0_compat _ _ q12 r2p); lra).
 assert (Mo: b1*X = b3*Z). { unfold mom in Mo0. fold X3 Y3 U3 V3 X1 Y1 U1 V1 in Mo0. rewrite x2,y2,u2,v2,eX3,eY3,eX1,eY1,eU3,eV3,eU1,eV1,la1 in Mo0.
   match type of Mo0 with ?t = 0 => replace t with ((c^2+s^2)*(b1*X-b3*Z)) in Mo0 by (unfold X,Z,pq,ps_; ring) end. rewrite CS in Mo0. lra. }
 set (k := b1*/Z). assert (n1: Z<>0) by lra. assert (eb1: b1 = k*Z) by (unfold k; field; lra). assert (eb3: b3 = k*X). { apply Rmult_eq_reg_r with Z; auto. rewrite <- Mo,eb1. ring. }
 assert (eG2: G2 = g12 w). { unfold g12. rewrite w1,w2. fold r1 r2. assert (Q: (G2*(r1+r2))^2 = 1). { rewrite x2,y2,eX1,eY1,eX3,eY3,la1 in g2. rewrite <- g2. transitivity (G2^2*((r1+r2)^2*(c^2+s^2))). rewrite CS. ring. ring. }
   assert (0<G2*(r1+r2)) by (apply Rmult_lt_0_compat; lra). assert (Q1: G2*(r1+r2) = 1) by nra. apply Rmult_eq_reg_r with (r1+r2); [|lra]. rewrite Q1. field. lra. }
 assert (K2': k*k*(dD mu r1 r2/pe mu) = nu6 mu w). { unfold ene in E0. fold U3 V3 U1 V1 G3 G1 G2 in E0. rewrite u2,v2,eU3,eV3,eU1,eV1,eb1,eb3 in E0. unfold nu6. rewrite Ra,Rb,w1,w2,<- eG2. rewrite <- tourn. fold X Z.
   match type of E0 with ph mu*?t-?u = -1 => replace (ph mu*t) with ((c^2+s^2)*(ph mu*(p13 mu*(-a3*-a3)+(p23 mu*(a1*a1)+p12 mu*((-a3+a1)*(-a3+a1))))+k*k*(ph mu*(p13 mu*(X*X)+(p12 mu*((Z-X)*(Z-X))+p23 mu*(Z*Z)))))) in E0 by ring end. rewrite CS in E0. lra. }
 pose proof (dD0 mu _ _ M0 r1p r2p) as d0. assert (Gm: gam mu w = k*k). { unfold gam. rewrite w1,w2. fold r1 r2. rewrite <- K2'. field. lra. }
 assert (k0: 0<k). { unfold daire in D0. fold X3 Y3 U3 V3 in D0. rewrite x2,y2,u2,v2,eX3,eY3,eX1,eY1,eU3,eV3,eU1,eV1,la1,eb1,eb3 in D0. match type of D0 with ?t<0 => replace t with (-(c^2+s^2)*(k*(r2*X+r1*Z))) in D0 by ring end. rewrite CS in D0.
   assert (0<r2*X+r1*Z) by (pose proof (Rmult_lt_0_compat _ _ r2p X0); pose proof (Rmult_lt_0_compat _ _ r1p Zp); lra). nra. }
 split. rewrite Gm. now apply Rmult_lt_0_compat. exists c,s. split; auto. assert (Cc: cc mu w = k) by (unfold cc; rewrite Gm; apply sqrt_square; lra).
 et; unfold rot; cbn [S6]; rewrite ?Cc,?Ra,?Rb,?w1,?w2; fold r1 r2; fold X Z; fold X3 Y3 U3 V3 X1 Y1 U1 V1 G3 G1 G2; rewrite ?x2,?y2,?u2,?v2; auto; try (rewrite eX3,la1; ring); try (rewrite eY3,la1; ring); try (rewrite eU3,eb3; ring); try (rewrite eV3,eb3; ring); try (rewrite eX1; ring); try (rewrite eY1; ring); try (rewrite eU1,eb1; ring); try (rewrite eV1,eb1; ring).
 - rewrite eX3,eX1,la1. ring. - rewrite eY3,eY1,la1. ring. - rewrite eU3,eU1,eb1,eb3. ring. - rewrite eV3,eV1,eb1,eb3. ring. Qed.
End Mu.
