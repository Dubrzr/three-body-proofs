(* Recoller le passe et l'avenir : le mouvement des trois astres, avec toutes ses visites, dans les definitions generales (N corps en dimension d) de Bodies.v et Meeting.v. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot Topo1 Vis Prog26 Outil26 Kep Demi Flot26 Fam26 Exact Echelle Leg27 Vol27 Fut27 Pas27 Joint27 Joint27b Approche28 Visite28 Bodies Crossing Meeting HalfTurn. Import ListNotations. Open Scope R_scope.
(* une visite, dans les deux sens : b = true, l'astre 2 est pres de l'astre 3 ; b = false, il est pres de l'astre 1 *)
Definition VV (b:bool) (m1 m2 m3 eps eta:R) (y:vec) := if b then V3 m1 m2 m3 eps eta y else V3 m3 m2 m1 eps eta (ech 1 y).
Lemma ech_ech y : forall i, (i<14)%nat -> ech 1 (ech 1 y) i = y i. Proof. apply c14; cbn [ech]; ring. Qed.
Lemma VV_sw b m1 m2 m3 eps eta y : VV b m3 m2 m1 eps eta (ech 1 y) -> VV (negb b) m1 m2 m3 eps eta y.
Proof. destruct b; cbn [VV negb]. auto. apply V3_ext. apply ech_ech. Qed.
Lemma Vis_list n : forall m1 m2 m3 eps eta t0 f, Vis n m1 m2 m3 eps eta t0 f -> exists tau:nat->R, t0<tau 0%nat /\ (forall k, (k<n)%nat -> tau k<tau (S k)) /\ forall k, (k<=n)%nat -> VV (Nat.even k) m1 m2 m3 eps eta (f (tau k)).
Proof. induction n as [|n IH]; intros m1 m2 m3 eps eta t0 f [t [T0 [V W]]].
 - exists (fun _ => t). split; auto. split. intros; lia. intros k Hk. assert (k=0%nat) by lia. subst. exact V.
 - destruct (IH _ _ _ _ _ _ _ W) as [tau [A [B C]]]. exists (fun k => match k with O => t | S k => tau k end). split; auto. split.
   + intros [|k] Hk. exact A. apply B. lia. + intros [|k] Hk. exact V. specialize (C k ltac:(lia)). apply VV_sw in C. rewrite Nat.even_succ,<- Nat.negb_even. exact C. Qed.
Lemma V3_rev m1 m2 m3 eps eta y : V3 m1 m2 m3 eps eta y -> VV false m3 m2 m1 eps eta (ech (-1) y).
Proof. intros [H1 H2]. cbn [VV]. unfold V3. cbn [ech]. split. exact H1.
 replace (kpo m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat) (1*(-1*y 4%nat)) (1*(-1*y 5%nat)) (1*(-1*y 6%nat)) (1*(-1*y 7%nat))^2) with (kpo m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat) (y 4%nat) (y 5%nat) (y 6%nat) (y 7%nat)^2) by (unfold kpo,Rdiv; ring).
 replace (Hq m1 m2 m3 eps (ech 1 (ech (-1) y))) with (Hq m1 m2 m3 eps y); auto. unfold Hq. cbn [ech]. unfold kin,Rdiv. ring. Qed.
(* les distances *)
Lemma dist2d a b : dist 2 a b = nr (a 0%nat-b 0%nat) (a 1%nat-b 1%nat). Proof. unfold dist,nr. cbn [sum]. f_equal. ring. Qed.
Lemma nr_le a b c d eta : 0<=eta -> a^2+b^2<=eta^2*(c^2+d^2) -> nr a b<=eta*nr c d.
Proof. intros He H. apply nr_haut. apply Rmult_le_pos; auto. apply nr0. rewrite Rpow_mult_distr. replace (nr c d^2) with (nr c d*nr c d) by ring. now rewrite nr2. Qed.
Section Jo.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation MM := (m1+m2+m3).
Definition mas : nat->R := fun i => match i with 0%nat => m1 | 1%nat => m2 | _ => m3 end.
(* des positions relatives aux positions, le centre de masse restant a l'origine *)
Definition ens3 (x1 x2 y1 y2:R->R) (i:nat) (t:R) : point := fun j => let a := match j with 0%nat => x1 t | _ => x2 t end in let b := match j with 0%nat => y1 t | _ => y2 t end in
 match i with 0%nat => a-(m1*a+m3*b)/MM | 1%nat => -((m1*a+m3*b)/MM) | _ => b-(m1*a+m3*b)/MM end.
Theorem absolu3 E a1 a2 b1 b2 w1 w2 u1 u2 : Glob m1 m2 m3 1 E a1 a2 b1 b2 w1 w2 u1 u2 -> let q := Motion (ens3 a1 a2 b1 b2) (ens3 w1 w2 u1 u2) in
 newton 3 2 mas q /\ no_collision 3 2 q /\ centred 3 2 mas q /\ (forall t, kinetic 3 2 mas q t-potential 3 2 mas q t = E/2) /\
 (forall t, swelling 3 2 mas q t = kpo m1 m2 m3 (a1 t) (a2 t) (b1 t) (b2 t) (w1 t) (w2 t) (u1 t) (u2 t) /\ size 3 2 mas q t = kin m1 m2 m3 (a1 t) (a2 t) (b1 t) (b2 t)) /\
 (forall t, dist 2 (pos q 1%nat t) (pos q 0%nat t) = nr (a1 t) (a2 t) /\ dist 2 (pos q 1%nat t) (pos q 2%nat t) = nr (b1 t) (b2 t) /\ dist 2 (pos q 0%nat t) (pos q 2%nat t) = nr (a1 t-b1 t) (a2 t-b2 t)).
Proof. intros G q. assert (HM: 0<MM) by lra.
 assert (D: forall t, dist 2 (pos q 1%nat t) (pos q 0%nat t) = nr (a1 t) (a2 t) /\ dist 2 (pos q 1%nat t) (pos q 2%nat t) = nr (b1 t) (b2 t) /\ dist 2 (pos q 0%nat t) (pos q 2%nat t) = nr (a1 t-b1 t) (a2 t-b2 t)).
 { intro t. rewrite !dist2d. cbn. split; [|split]. rewrite <- nr_opp. f_equal; ring. rewrite <- nr_opp. f_equal; ring. f_equal; ring. }
 assert (Ds: forall a b, dist 2 a b = dist 2 b a) by (intros; apply dsym).
 assert (D01: forall t, dist 2 (pos q 0%nat t) (pos q 1%nat t) = nr (a1 t) (a2 t)) by (intro t; rewrite Ds; apply D). assert (D21: forall t, dist 2 (pos q 2%nat t) (pos q 1%nat t) = nr (b1 t) (b2 t)) by (intro t; rewrite Ds; apply D). assert (D20: forall t, dist 2 (pos q 2%nat t) (pos q 0%nat t) = nr (a1 t-b1 t) (a2 t-b2 t)) by (intro t; rewrite Ds; apply D).
 split; [|split; [|split; [|split; [|split]]]]; auto.
 - intros t i j Hi Hj. destruct (G t) as [[N1 [N2 N3]] [[D1 [D2 [D3 D4]]] [[F1 [F2 [F3 F4]]] _]]].
   assert (Li: forall (x y f:R->R) x' y' l k1 k2, is_derive x t x' -> is_derive y t y' -> (forall t, f t = k1*x t+k2*y t) -> l = k1*x'+k2*y' -> is_derive f t l). { intros x y f x' y' l k1 k2 Dx Dy Ef ->. apply (is_derive_ext (fun t => k1*x t+k2*y t)). intro s. now rewrite Ef. apply (is_derive_plus (fun t => k1*x t) (fun t => k2*y t)); now apply is_derive_scal. }
   destruct (D t) as [d1 [d2 d3]]. pose proof (D01 t) as d4. pose proof (D21 t) as d5. pose proof (D20 t) as d6.
   destruct i as [|[|[|i]]]; [| | |lia]; (destruct j as [|[|j]]; [| |lia]); (split; [|cbn [sum Nat.eqb]; rewrite ?d1,?d2,?d3,?d4,?d5,?d6; cbn [pos vel q ens3 mas]; set (n1 := nr (a1 t) (a2 t)) in *; set (n2 := nr (b1 t) (b2 t)) in *; set (n3 := nr (a1 t-b1 t) (a2 t-b2 t)) in *]); cbn [pos vel q ens3].
   + apply (Li a1 b1 _ _ _ _ ((m2+m3)/MM) (-m3/MM) D1 D3); intros; field; lra. + apply (Li w1 u1 _ _ _ _ ((m2+m3)/MM) (-m3/MM) F1 F3); intros; field; repeat split; lra.
   + apply (Li a2 b2 _ _ _ _ ((m2+m3)/MM) (-m3/MM) D2 D4); intros; field; lra. + apply (Li w2 u2 _ _ _ _ ((m2+m3)/MM) (-m3/MM) F2 F4); intros; field; repeat split; lra.
   + apply (Li a1 b1 _ _ _ _ (-m1/MM) (-m3/MM) D1 D3); intros; field; lra. + apply (Li w1 u1 _ _ _ _ (-m1/MM) (-m3/MM) F1 F3); intros; field; repeat split; lra.
   + apply (Li a2 b2 _ _ _ _ (-m1/MM) (-m3/MM) D2 D4); intros; field; lra. + apply (Li w2 u2 _ _ _ _ (-m1/MM) (-m3/MM) F2 F4); intros; field; repeat split; lra.
   + apply (Li a1 b1 _ _ _ _ (-m1/MM) ((m1+m2)/MM) D1 D3); intros; field; lra. + apply (Li w1 u1 _ _ _ _ (-m1/MM) ((m1+m2)/MM) F1 F3); intros; field; repeat split; lra.
   + apply (Li a2 b2 _ _ _ _ (-m1/MM) ((m1+m2)/MM) D2 D4); intros; field; lra. + apply (Li w2 u2 _ _ _ _ (-m1/MM) ((m1+m2)/MM) F2 F4); intros; field; repeat split; lra.
 - intros t i k Hi Hk Hik. destruct (G t) as [[N1 [N2 N3]] _]. destruct (D t) as [d1 [d2 d3]]. pose proof (D01 t) as d4. pose proof (D21 t) as d5. pose proof (D20 t) as d6.
   destruct i as [|[|[|i]]]; [| | |lia]; (destruct k as [|[|[|k]]]; [| | |lia]); try congruence; rewrite ?d1,?d2,?d3,?d4,?d5,?d6; auto.
 - intros t j Hj. destruct j as [|[|j]]; [| |lia]; cbn; field; lra.
 - intro t. destruct (G t) as [[N1 [N2 N3]] [_ [_ En]]]. destruct (D t) as [d1 [d2 d3]]. pose proof (D01 t) as d4. pose proof (D21 t) as d5. unfold kinetic,potential. cbn [sum]. rewrite d2,d3,d4. rewrite <- En. cbn [pos vel q ens3 mas]. unfold kin. field. repeat split; lra.
 - intro t. unfold swelling,size. cbn [sum pos vel q ens3 mas]. unfold kpo,kin. split; field; lra. Qed.
Theorem joint28 n eta eps x TA TB h : 0<h -> 0<eps -> 0<eta -> sep3 x -> dist3 TB -> kT m1 m2 m3 TB = 1 -> ArriveV 0 eta m3 m2 m1 eps (rev x) TA -> ArriveV n eta m1 m2 m3 eps x TB ->
 exists q, newton 3 2 mas q /\ no_collision 3 2 q /\ centred 3 2 mas q /\ (forall t, kinetic 3 2 mas q t-potential 3 2 mas q t = h) /\ crosses 2 mas q h eta (S n).
Proof. intros Hh He Het Sx dB kB [h1 [g [[Hh1 [Sg [Eg _]]] [tp [tp0 [Vp _]]]]]] [h2 [f [[Hh2 [Sf [Ef [rB [cB [sB [[rB0 csB] Lf]]]]]]] Vf]]].
 pose proof (arr_ener m1 m2 m3 eps M1 M2 M3 x TB f h2 rB cB sB Hh2 Sx Sf Ef rB0 csB dB Lf) as EB. rewrite kB,Rmult_1_r in EB.
 assert (Hx: forall y z, eqd 14 y z -> Hq m1 m2 m3 eps y = Hq m1 m2 m3 eps z) by (intros y z E; unfold Hq; now rewrite !E by lia). rewrite (Hx _ _ Ef) in EB. set (E := Hq m1 m2 m3 eps (x14 eps m1 m2 m3 x)) in *. assert (E0: 0<E) by (rewrite EB; now apply pow_lt).
 (* le recollement *)
 set (g' := fun t => ech (-1) (g (-t))). assert (Sg': forall B, svq g' (-B) h1). { intro B0. pose proof (svq_rev g (-h1) B0 (Sg B0)) as Q. rewrite Ropp_involutive in Q. exact Q. }
 assert (Eg': forall i, (i<14)%nat -> g' 0 i = x14 eps m1 m2 m3 x i). { intros i Hi. unfold g'. rewrite Ropp_0. assert (Q: ech (-1) (g 0) i = ech (-1) (x14 eps m3 m2 m1 (rev x)) i). { revert i Hi. apply c14; cbn [ech]; rewrite ?Eg by lia; reflexivity. } rewrite Q. clear Q. revert i Hi. apply c14; cbn [ech x14 rev]; try ring; auto. f_equal. rewrite <- nr_opp. f_equal; ring. }
 set (k := fun t => if Rle_dec t 0 then g' t else f t).
 assert (Sk: forall B, svq k (-B) B). { intro B0. set (B' := Rabs B0+1). assert (B1: B0<=B') by (unfold B'; pose proof (Rle_abs B0); lra). assert (B2: 0<B') by (unfold B'; pose proof (Rabs_pos B0); lra). assert (B3: -B'<= -B0) by lra. apply (sv_inc 14 p_pl oq_ k (-B') B'); try lra. set (e := Rmin h1 h2). assert (e0: 0<e) by now apply Rmin_glb_lt. pose proof (Rmin_l h1 h2) as e1. pose proof (Rmin_r h1 h2) as e2. fold e in e1,e2.
   destruct (sv_colle 14 p_pl oq_ Oq_ Oqo Pq_ g' f 0 (-B') B' e e0 ltac:(lra)) as [k' [Sk' [K1 K2]]]. eapply sv_inc; [| |exact (Sg' B')]; lra. eapply sv_inc; [| |exact (Sf B')]; lra. intros i Hi. rewrite Eg' by auto. symmetry. now apply Ef. apply (sv_ext 14 p_pl oq_ Oq_ Oqo Pq_ k'); auto. intros t _ i _. unfold k. destruct (Rle_dec t 0). now rewrite K1. rewrite K2; auto. lra. }
 assert (E00: eqd 14 (k 0) (x14 eps m1 m2 m3 x)). { intros i Hi. unfold k. destruct (Rle_dec 0 0); [|lra]. now apply Eg'. } destruct (dep_ m1 m2 m3 eps x k E00 Sx) as [Ck [Gk _]]. pose proof (glob_sv m1 m2 m3 M1 M2 M3 eps k Sk Ck Gk) as Gl. rewrite (Hx _ _ E00) in Gl. fold E in Gl.
 assert (Ek: forall t, Hq m1 m2 m3 eps (k t) = E). { intro t. set (B := Rabs t+1). assert (HB: -B<0<B) by (unfold B; pose proof (Rabs_pos t); lra). assert (Ht: -B<t<B) by (unfold B; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra). rewrite (Hq_sv m1 m2 m3 eps M1 M2 M3 k _ _ (Sk B) HB Gk t Ht). now apply Hx. }
 (* toutes les visites *)
 destruct (Vis_list _ _ _ _ _ _ _ _ Vf) as [tau [T0 [T1 T2]]]. set (ti := fun j:nat => match j with O => -tp | S j => tau j end).
 assert (Ti1: forall j, (j<S n)%nat -> ti j<ti (S j)). { intros [|j] Hj; cbn [ti]. lra. apply T1. lia. }
 assert (Tp: forall j, (j<=n)%nat -> 0<tau j). { induction j as [|j IH]; intro Hj. exact T0. specialize (IH ltac:(lia)). specialize (T1 j ltac:(lia)). lra. }
 assert (Tv: forall j, (j<=S n)%nat -> VV (negb (Nat.even j)) m1 m2 m3 eps eta (k (ti j))).
 { intros [|j] Hj; cbn [ti].
   - change (negb (Nat.even 0)) with false. unfold k. destruct (Rle_dec (-tp) 0); [|lra]. unfold g'. rewrite Ropp_involutive. now apply V3_rev.
   - rewrite Nat.even_succ,<- Nat.negb_even,Bool.negb_involutive. unfold k. pose proof (Tp j ltac:(lia)). destruct (Rle_dec (tau j) 0); [lra|]. apply T2. lia. }
 (* changer d'echelle : attraction 1, energie h *)
 set (e := sqrt E). set (e' := sqrt (2*h)). assert (e0: 0<e) by now apply sqrt_lt_R0. assert (e0': 0<e') by (apply sqrt_lt_R0; lra). assert (ee: e*e = E) by (apply sqrt_sqrt; lra). assert (ee': e'*e' = 2*h) by (apply sqrt_sqrt; lra).
 set (Sc := e'/e). assert (S0: 0<Sc) by now apply Rdiv_lt_0_compat. set (L := 1/(eps*Sc^2)). assert (S2: 0<Sc^2) by now apply pow_lt. assert (eS: 0<eps*Sc^2) by now apply Rmult_lt_0_compat. assert (L0: 0<L) by (apply Rdiv_lt_0_compat; lra). set (T := L/Sc). assert (T00: 0<T) by now apply Rdiv_lt_0_compat.
 assert (LT: L/T = Sc) by (unfold T; field; split; lra). assert (H1_: 1^2+0^2 = 1) by ring. pose proof (glob_ech L T 1 0 L0 T00 H1_ m1 m2 m3 eps E _ _ _ _ _ _ _ _ M1 M2 M3 Gl) as G.
 replace (eps*(L^3/T^2)) with 1 in G by (unfold T; replace (eps*(L^3/(L/Sc)^2)) with (L*(eps*Sc^2)) by (field; split; lra); unfold L; field; split; lra). replace (E*(L/T)^2) with (2*h) in G by (rewrite LT; unfold Sc; rewrite <- ee,<- ee'; field; lra).
 destruct (absolu3 _ _ _ _ _ _ _ _ _ G) as [N1 [N2 [N3 [N4 [N5 N6]]]]]. match type of N1 with newton _ _ _ ?q0 => set (q := q0) in * end. exists q. split; auto. split; auto. split; auto. split. { intro t. rewrite N4. field. }
 exists (fun j => T*ti j),(fun j => if Nat.even j then 0%nat else 2%nat). split; [|split].
 - intros j Hj. apply Rmult_lt_compat_l; auto.
 - intros j Hj. specialize (Tv j Hj). set (y := k (ti j)) in *. assert (Et: T*ti j/T = ti j) by (field; lra). destruct (N5 (T*ti j)) as [n1 n2]. destruct (N6 (T*ti j)) as [n3 [n4 n5]]. unfold Echelle.ra,Echelle.rb,Echelle.va,Echelle.vb in n1,n2,n3,n4,n5. rewrite Et in n1,n2,n3,n4,n5. fold y in n1,n2,n3,n4,n5.
   assert (K1: kpo m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat) (y 4%nat) (y 5%nat) (y 6%nat) (y 7%nat)^2<kin m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat)*E).
   { rewrite <- (Ek (ti j)). fold y. destruct (negb (Nat.even j)); cbn [VV] in Tv; destruct Tv as [_ V2]. exact V2. unfold Hq in *. cbn [ech] in V2.
     match type of V2 with ?A < ?B => match goal with |- ?C < ?D => replace C with A; [replace D with B; [exact V2|]|] end end. unfold kin. field. lra. f_equal. unfold kpo. field. lra. }
   split; [|split].
   + unfold meeting. rewrite n1,n2. match goal with |- ?A^2<2*h*?B => replace A with (L^2/T*kpo m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat) (y 4%nat) (y 5%nat) (y 6%nat) (y 7%nat)) by (unfold kpo; field; lra); replace B with (L^2*kin m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat)) by (unfold kin; field; lra) end.
     assert (Eh: 2*h = E*(L/T)^2) by (rewrite LT; unfold Sc; rewrite <- ee,<- ee'; field; lra). rewrite Eh. replace (E*(L/T)^2*(L^2*kin m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat))) with ((L^2/T)^2*(kin m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat)*E)) by (field; lra). rewrite Rpow_mult_distr. apply Rmult_lt_compat_l; auto. apply pow_lt. apply Rdiv_lt_0_compat; auto. now apply pow_lt.
   + destruct (Nat.even j); auto.
   + unfold next_to. destruct (Nat.even j); cbn [negb VV] in Tv; destruct Tv as [V1 _]; rewrite n5; [rewrite n3|rewrite n4].
     * cbn [ech] in V1. apply nr_le. lra. replace ((L*(1*y 0%nat-0*y 1%nat))^2+(L*(0*y 0%nat+1*y 1%nat))^2) with (L^2*(y 0%nat^2+y 1%nat^2)) by ring. match goal with |- _<=eta^2*?X => replace (eta^2*X) with (L^2*(eta^2*((y 2%nat-y 0%nat)^2+(y 3%nat-y 1%nat)^2))) by ring end. apply Rmult_le_compat_l; auto. apply pow2_ge_0.
     * apply nr_le. lra. replace ((L*(1*y 2%nat-0*y 3%nat))^2+(L*(0*y 2%nat+1*y 3%nat))^2) with (L^2*(y 2%nat^2+y 3%nat^2)) by ring. match goal with |- _<=eta^2*?X => replace (eta^2*X) with (L^2*(eta^2*((y 0%nat-y 2%nat)^2+(y 1%nat-y 3%nat)^2))) by ring end. apply Rmult_le_compat_l; auto. apply pow2_ge_0.
 - intros j Hj. rewrite Nat.even_succ,<- Nat.negb_even. destruct (Nat.even j); cbn; lia. Qed.
End Jo.
