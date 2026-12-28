(* Question 7 : un mouvement de Newton lache de l'arret, vu dans les variables Yn : energie, moment, et alignements simples. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Champ Flot Bloc4 Lien2 Lien4 Trois Aire Mono Ricc Croit. Import ListNotations. Open Scope R_scope.
Section N.
Variables (m:mouvement)(A B:R). Hypotheses (N:newton m A B)(A0:A<0)(B0:0<B)(Ar:arret m 0).
Notation y := (Yn m).
Lemma cotesN t : A<t<B -> cotes (y t).
Proof. intro Ht. pose proof (ecp m A B N t 2 3 Ht) as p1. pose proof (ecp m A B N t 1 3 Ht) as p2. pose proof (ecp m A B N t 1 2 Ht) as p3. pose proof (ec2 m 2 3 t) as e1. pose proof (ec2 m 1 3 t) as e2. pose proof (ec2 m 1 2 t) as e3.
 assert (c1: corps 1) by (left; auto). assert (c2: corps 2) by (right; left; auto). assert (c3: corps 3) by (right; right; auto). specialize (p1 c2 c3 ltac:(lia)). specialize (p2 c1 c3 ltac:(lia)). specialize (p3 c1 c2 ltac:(lia)).
 assert (K: forall s r, 0<r -> r*r = s -> s*(/r*/r) = 1) by (intros s r Hr <-; field; lra). unfold cotes. cbn [Yn]. split; [now apply Rinv_0_lt_compat|split; [now apply Rinv_0_lt_compat|split; [now apply Rinv_0_lt_compat|]]]. split; [|split]; apply K; auto; [rewrite e1|rewrite e2|rewrite e3]; ring. Qed.
Definition hN := Uy (y 0).
Lemma hN_p : 0<hN. Proof. destruct (cotesN 0 ltac:(lra)) as [p1 [p2 [p3 _]]]. unfold hN,Uy. lra. Qed.
Lemma dYN t : A<t<B -> forall i, (i<11)%nat -> is_derive (fun t => y t i) t (Gn 1 (y t) i). Proof. intros Ht i Hi. now apply (dYn m A B N A0 B0 Ar). Qed.
Lemma vit0 : vp (y 0) = 0 /\ vq (y 0) = 0 /\ vr (y 0) = 0 /\ vs (y 0) = 0.
Proof. destruct (Ar 2%nat ltac:(right; left; auto)) as [u2 v2]. destruct (Ar 3%nat ltac:(right; right; auto)) as [u3 v3]. unfold vp,vq,vr,vs. cbn [Yn]. rewrite u2,v2,u3,v3. repeat split; ring. Qed.
Lemma JN t : A<t<B -> J3y (y t) = 0.
Proof. intro Ht. rewrite (cste (fun t => J3y (y t)) A B) with (y := 0); auto; try lra. destruct vit0 as [e1 [e2 [e3 e4]]]. unfold J3y. rewrite e1,e2,e3,e4. ring. intros u Hu. apply dJ3. now apply dYN. Qed.
Lemma EN t : A<t<B -> T6y (y t) = 6*(Uy (y t)-hN).
Proof. intro Ht. assert (E: T6y (y t)/6-Uy (y t) = T6y (y 0)/6-Uy (y 0)). { apply (cste (fun t => T6y (y t)/6-Uy (y t)) A B); auto; try lra. intros u Hu. apply dE. now apply dYN. } destruct vit0 as [e1 [e2 [e3 e4]]]. assert (Z: T6y (y 0) = 0) by (unfold T6y; rewrite e1,e2,e3,e4; ring). unfold hN. lra. Qed.
Theorem newton_Mv7 a b : A<a -> b<B -> Mv7 y hN a b.
Proof. intros Ha Hb t Ht. split. apply dYN. lra. split. apply cotesN. lra. split. apply JN. lra. apply EN. lra. Qed.
Lemma aligne_D t : aligne m t <-> Dy (y t) = 0. Proof. unfold aligne,Dy. cbn [Yn]. split; intro H; lra. Qed.
Lemma W_ecart t : Wy (y t) = ecart m 2 3 t*ecart m 2 3 t+ecart m 1 3 t*ecart m 1 3 t+ecart m 1 2 t*ecart m 1 2 t.
Proof. rewrite !ec2. unfold Wy. cbn [Yn]. ring. Qed.
End N.
(* l'aire et sa derivee ne s'annulent pas en meme temps, sauf mouvement toujours aligne *)
Lemma simple y h a b t s : 0<=h -> Mv7 y h a b -> a<=t<=b -> a<=s<=b -> Dy (y t) = 0 -> D1y (y t) = 0 -> Dy (y s) = 0.
Proof. intros h0 M Ht Hs D0 D1. assert (ab: a<=b) by lra.
 pose (c1 := fun t => W1y (y t)/Wy (y t)). pose (c0 := fun t => -(2*T6y (y t)/Wy (y t)+2*S3y (y t))).
 assert (Dv: forall u i, a<=u<=b -> (i<11)%nat -> continuous (fun t => y t i) u) by (intros u i Hu Hi; eapply cont_der; apply (M_D y h a b u M Hu i Hi)).
 assert (Wp: forall u, a<=u<=b -> 0<Wy (y u)) by (intros u Hu; apply Wpos; apply (M_c y h a b u M Hu)).
 assert (C1: forall u, a<=u<=b -> continuous c1 u). { intros u Hu. unfold c1. apply (continuous_mult (fun t => W1y (y t)) (fun t => /Wy (y t))). eapply cont_der. apply dW1y. apply (M_D y h a b u M Hu). apply (M_c y h a b u M Hu). eapply cont_der. apply (dinv (fun t => Wy (y t))). apply dWy. apply (M_D y h a b u M Hu). pose proof (Wp u Hu). lra. }
 assert (CT: forall u, a<=u<=b -> continuous (fun t => T6y (y t)) u /\ continuous (fun t => S3y (y t)) u).
 { intros u Hu. pose proof (M_D y h a b u M Hu) as Dd. pose proof (Dd 0%nat ltac:(lia)) as D0'. pose proof (Dd 1%nat ltac:(lia)) as D1'. pose proof (Dd 2%nat ltac:(lia)) as D2'. pose proof (Dd 3%nat ltac:(lia)) as D3'. pose proof (Dd 4%nat ltac:(lia)) as D4'. pose proof (Dd 5%nat ltac:(lia)) as D5'. pose proof (Dd 6%nat ltac:(lia)) as D6'. pose proof (Dd 7%nat ltac:(lia)) as D7'. pose proof (Dd 8%nat ltac:(lia)) as D8'. pose proof (Dd 9%nat ltac:(lia)) as D9'. pose proof (Dd 10%nat ltac:(lia)) as D10'. clear Dd.
   split; eapply cont_der; unfold T6y,S3y,vp,vq,vr,vs; cbn [pow]; der. }
 assert (C0: forall u, a<=u<=b -> continuous c0 u). { intros u Hu. unfold c0. apply (continuous_opp (V:=R_NormedModule)). apply (continuous_plus (V:=R_NormedModule)). apply (continuous_mult (K:=R_AbsRing)). apply (continuous_mult (K:=R_AbsRing)). apply continuous_const. now apply (CT u Hu). eapply cont_der. apply (dinv (fun t => Wy (y t))). apply dWy. apply (M_D y h a b u M Hu). pose proof (Wp u Hu). lra. apply (continuous_mult (K:=R_AbsRing)). apply continuous_const. now apply (CT u Hu). }
 destruct (majf c1 a b ab C1) as [m1 [m1p B1]]. destruct (majf c0 a b ab C0) as [m0 [m0p B0]].
 pose (z := fun t (i:nat) => match i with O => Dy (y t) | _ => D1y (y t) end). pose (dz := fun t (i:nat) => match i with O => z t 1%nat | _ => c1 t*z t 1%nat+c0 t*z t 0%nat end).
 assert (Dz: forall u i, a<=u<=b -> (i<2)%nat -> is_derive (fun t => z t i) u (dz u i)).
 { intros u i Hu Hi. destruct i as [|i]. apply dDy. apply (M_D y h a b u M Hu). unfold z,dz. cbn. eapply dval. apply dD1y. apply (M_D y h a b u M Hu). pose proof (id_aire (y u) (M_J y h a b u M Hu)) as Ia. pose proof (Wp u Hu) as W0. unfold c1,c0. set (k := vp (y u)*vs (y u)-vq (y u)*vr (y u)) in *. assert (Ek: k = (W1y (y u)*D1y (y u)-2*T6y (y u)*Dy (y u))/(2*Wy (y u))) by (apply Rmult_eq_reg_l with (2*Wy (y u)); [rewrite Ia; field; lra|lra]). rewrite Ek. field. lra. }
 pose proof (gron_vec 2 z (fun _ _ => 0) dz (fun _ _ => 0) (1+m1+m0) a b t ltac:(lra) ltac:(lra) Dz) as G.
 assert (R: z s 0%nat = 0). { apply G; auto. intros; apply dcst. intros u E Hu E0 HE i Hi. rewrite Rminus_0_r. pose proof (HE 0%nat ltac:(lia)) as H0. pose proof (HE 1%nat ltac:(lia)) as H1. rewrite Rminus_0_r in H0,H1. destruct i as [|i]; cbn [dz].
   - assert (0<=(m1+m0)*E) by (apply Rmult_le_pos; lra). lra.
   - eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult. pose proof (B1 u Hu). pose proof (B0 u Hu). assert (Rabs (c1 u)*Rabs (z u 1%nat)<=m1*E) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs (c0 u)*Rabs (z u 0%nat)<=m0*E) by (apply Rmult_le_compat; auto using Rabs_pos). lra.
   - intros i Hi. destruct i as [|i]; cbn; auto. }
 exact R. Qed.
