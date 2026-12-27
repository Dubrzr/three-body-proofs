From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Topo31 Lisse31 Relie31 Coupe31 RotS31 Seg31 Tour31 Cert31 Iso31 Hopf31 Equi31 Signe31 Chem31 Forme31 Lagc31 Descente31. Open Scope R_scope.
Definition W2 (x:vec) := t3 (fun e => /ns e x^2).
Lemma pf_ab x P Q i : (i<4)%nat -> pf x P Q i = pf x 1 0 i*P+pf x 0 1 i*Q. Proof. intro Hi. unfold pf. do 4 (destruct i as [|i]; [field|]). lia. Qed.
Lemma deux_pas (g:R->vec) dl h c1 c2 : atteintS 1 1 1 dl h (g 0) (g 0.97) (0.97*c1) -> atteintS 1 1 1 dl h (g 0.97) (g 1) (0.03*c2) -> atteintS 1 1 1 dl h (g 0) (g 1) (0.97*c1+0.03*c2).
Proof. intros A B. eapply aS_tr; eauto. Qed.
Theorem descente x dl h : relS x -> K1 x = 1/2 -> mf x -> 0<=dl -> 0<=h -> exists E, relS E /\ 0<rh E /\ rh E^2 = 1/200 /\ Nw E = -rh E /\ io E = -rh E /\ atteintS 1 1 1 dl h x E (4*sqrt (Us x/2)-2*xi E E+400*dl*(3+W2 x)+h).
Proof. intros RX K12 MF d0 h0. pose proof (mf_crs x RX MF) as CR. destruct (NU_e x) as [EA EN]. rewrite K12 in EA,EN. set (A := NU x) in *. assert (EN': NV x = 1-A) by lra. pose proof ss3 as w2. assert (w0: 0<sqrt 3) by (apply sqrt_lt_R0; lra).
 assert (HA: 1/2<=A<=1). { split. assert (0<=(-crs x)*(sqrt 3/3)) by (apply Rmult_le_pos; lra). lra. assert (0<=NV x) by (unfold NV; pose proof (pow2_ge_0 (v1_ x)); pose proof (pow2_ge_0 (v2_ x)); lra). lra. }
 set (U0 := sqrt A). assert (U00: 0<U0) by (apply sqrt_lt_R0; lra). assert (UU: U0*U0 = A) by (apply sqrt_sqrt; lra). set (C := sqrt ((1+U0)/2)). assert (CC: C*C = (1+U0)/2) by (apply sqrt_sqrt; lra). set (S2 := (1-U0)/2). assert (HS: S2 = (1-U0)/2) by reflexivity.
 pose proof (U1 A U0 HA U00 UU) as Hu. assert (C0: 0<=C) by apply sqrt_pos. assert (HC: 0.9238<=C<=1). { split; apply Rnot_lt_le; intro N. assert (C*C<0.9238*0.9238) by (apply Rmult_le_0_lt_compat; lra). lra. assert (1*1<C*C) by (apply Rmult_le_0_lt_compat; lra). lra. }
 clearbody U0 C S2. set (P := Pt U0 C S2) in *. set (Q := Qt C). set (P' := Pd U0 C S2). set (Q' := Qd C). set (m := mt C S2). set (k := ka U0 C S2). set (L := Lc C).
 set (p := fun t => pf x (P t) (Q t)). set (p' := fun t => pf x (P' t) (Q' t)).
 assert (DP: forall t, is_derive P t (P' t) /\ is_derive Q t (Q' t)) by (intro t; exact (Dp U0 C S2 U00 HC t)).
 assert (Dpp: forall t i, (i<4)%nat -> is_derive (fun t => p t i) t (p' t i)). { intros t i Hi. destruct (DP t) as [a b]. apply (is_derive_ext (fun t => pf x 1 0 i*P t+pf x 0 1 i*Q t)). intro u. symmetry. now apply pf_ab. unfold p'. rewrite (pf_ab x (P' t) (Q' t) i Hi). apply (is_derive_plus (fun t => pf x 1 0 i*P t) (fun t => pf x 0 1 i*Q t)); now apply is_derive_scal. }
 assert (se: forall e, (e<3)%nat -> 0<ns e x) by (intros e He; now destruct (proj1 RX e He) as [_ [_ H]]).
 assert (Nn_: forall e t, (e<3)%nat -> 0<=t<=1 -> ns e (p t)^2 = m t^2*(1-k t+k t*ns e x^2)). { intros e t He Ht. unfold p. rewrite pf_n by auto. rewrite K12,EN'. fold A. replace (P t^2*A+Q t^2*(1-A)) with (m t^2) by (symmetry; exact (f1 A U0 C S2 U00 UU HC CC HS t)). unfold k,ka. fold P Q m. pose proof (m1 A U0 C S2 HA U00 UU HC CC HS t Ht) as M. fold m in M. field. lra. }
 assert (Mm: forall t, 0<=t<=1 -> 1/400<=m t<=1) by (intros t Ht; exact (m1 A U0 C S2 HA U00 UU HC CC HS t Ht)). assert (K1_: forall t, 0<=t<=1 -> 0<=k t<=1) by (intros t Ht; exact (ka1 A U0 C S2 HA U00 UU HC CC HS t Ht)).
 assert (np: forall e t, (e<3)%nat -> 0<=t<=1 -> 0<ns e (p t)). { intros e t He Ht. assert (n0: 0<=ns e (p t)) by apply sqrt_pos. destruct n0 as [n0|n0]; auto. exfalso. pose proof (Nn_ e t He Ht) as E. rewrite <- n0 in E. pose proof (Mm t Ht) as M. pose proof (K1_ t Ht) as Kt. pose proof (se e He) as s0. assert (s2: 0<ns e x^2) by now apply pow_lt. assert (0<m t^2) by (apply pow_lt; lra). assert (0<1-k t+k t*ns e x^2). { destruct (Rle_dec (k t) (1/2)). assert (0<=k t*ns e x^2) by (apply Rmult_le_pos; lra). lra. assert (0<k t*ns e x^2) by (apply Rmult_lt_0_compat; lra). lra. } assert (0<m t^2*(1-k t+k t*ns e x^2)) by now apply Rmult_lt_0_compat. lra. }
 assert (P0: P 0 = 1 /\ Q 0 = 1). { destruct (CS A U0 C S2 UU CC HS) as [e _]. unfold P,Q,Pt,Qt,Xt. split. replace (((1-0)*C+0/20)*((1-0)*C+0/20)-(1-0)*(1-0)*S2) with (C*C-S2) by field. rewrite e. field. lra. field. lra. }
 assert (E4: ext4 x (p 0)). { destruct P0 as [q1 q2]. unfold p. intros i Hi. rewrite q1,q2. symmetry. now apply pf_11. }
 assert (Cp: forall i, (i<4)%nat -> forall t, continuous (fun t => p t i) t) by (intros i Hi t; apply (ex_derive_continuous (fun t => p t i)); eexists; now apply Dpp).
 destruct (chemin_rel p x 0 1 ltac:(lra) Cp (fun e He t Ht => np e t He Ht) RX E4) as [g [G4 [G1 [G2 [G3 G0]]]]].
 assert (Nn': forall e t, (e<3)%nat -> ns e (g t) = ns e (p t)). { intros e t He. assert (E: ext4 (g t) (p t)) by (intros i Hi; now apply G4). now destruct (s_ext e _ _ E) as [_ [_ H]]. }
 assert (ME: mf (g 0) /\ forall t, 0<t<=1 -> crs (g t)<0).
 { split. { destruct G0 as [_ [a [b [c d]]]]. unfold mf,Nw,rh,io in *. rewrite a,b,c,d. exact MF. }
   intros t Ht. assert (Ec: crs (g t) = crs (p t)) by (unfold crs; rewrite !G4 by lia; reflexivity). rewrite Ec. unfold p. rewrite pf_crs,EN'. fold A. destruct (PQ A U0 C S2 HA U00 UU HC CC HS t ltac:(lra)) as [q0 [_ q1]]. fold P Q in q0,q1. specialize (q1 ltac:(lra)).
   assert (Z: 0<P t^2*A-Q t^2*(1-A)). { assert (Q t*Q t<P t*P t) by (apply Rmult_le_0_lt_compat; lra). assert (P t^2*(1/2)<=P t^2*A) by (apply Rmult_le_compat_l; [apply pow2_ge_0|lra]). assert (Q t^2*(1-A)<=Q t^2*(1/2)) by (apply Rmult_le_compat_l; [apply pow2_ge_0|lra]). lra. }
   assert (0<sqrt 3/2*(P t^2*A-Q t^2*(1-A))) by (apply Rmult_lt_0_compat; lra). lra. }
 destruct (motif_bout g 1 ltac:(lra) G1 G2 (proj1 ME) (proj2 ME)) as [s1_ [s2_ s3_]].
 assert (h1: 0<=1<=1) by lra. set (E := g 1) in *. assert (RE: relS E) by (now apply G1).
 assert (NE: forall e, (e<3)%nat -> ns e E = 1/400). { intros e He. unfold E. rewrite Nn' by auto. pose proof (Nn_ e 1 He h1) as H. assert (Z: k 1 = 0 /\ m 1 = 1/400). { unfold k,ka,m,mt,Qt,Xt. split. unfold Rdiv. ring. field. } destruct Z as [z1 z2]. rewrite z1,z2 in H. pose proof (np e 1 He h1) as n0. apply Rsqr_inj; try lra. unfold Rsqr. lra. }
 destruct (ns_nio E RE) as [n0 [n1 n2]]. rewrite (NE 0%nat) in n0 by lia. rewrite (NE 1%nat) in n1 by lia. rewrite (NE 2%nat) in n2 by lia.
 assert (r2: rh E^2 = 1/200) by lra. assert (n2': Nw E^2 = rh E^2) by lra. assert (i2: io E^2 = rh E^2) by lra.
 assert (eN: Nw E = -rh E). { assert (Z: (Nw E+rh E)*(Nw E-rh E) = 0) by lra. apply Rmult_integral in Z. destruct Z; lra. } assert (eI: io E = -rh E). { assert (Z: (io E+rh E)*(io E-rh E) = 0) by lra. apply Rmult_integral in Z. destruct Z; lra. }
 exists E. split; auto. split; auto. split; auto. split; auto. split; auto.
 (* le potentiel de x *)
 set (U := Us x). set (g_ := (U-3)/3). set (Z2 := W2 x).
 assert (Sq: ns 0 x^2+ns 1 x^2+ns 2 x^2 = 3) by (rewrite K1_ns in K12; lra).
 assert (Her: (ns 0 x^2-1)^2+(ns 1 x^2-1)^2+(ns 2 x^2-1)^2 = 6*(A*(1-A))). { assert (A*(1-A) = 1/4-crs x^2/3). { rewrite EA. replace (crs x^2/3) with ((crs x*(sqrt 3/3))^2). field. replace ((crs x*(sqrt 3/3))^2) with (crs x^2*(sqrt 3^2)/9) by field. rewrite w2. field. }
   rewrite H. assert (Hh: 4*crs x^2 = (ns 0 x^2+ns 1 x^2+ns 2 x^2)^2-2*((ns 0 x^2)^2+(ns 1 x^2)^2+(ns 2 x^2)^2)). { rewrite !nsq. unfold crs. cbn [s1 s2]. ring. } rewrite Sq in Hh. lra. }
 assert (AA: 0<=A*(1-A)<=1/4). { split. apply Rmult_le_pos; lra. pose proof (pow2_ge_0 (A-1/2)). lra. }
 assert (S2_: forall e, (e<3)%nat -> ns e x*ns e x<=2). { assert (T: forall a b c, a+b+c = 3 -> (a-1)^2+(b-1)^2+(c-1)^2<=3/2 -> a<=2). { intros a b c H1 H2. apply Rnot_lt_le. intro N. assert (1*1<(a-1)*(a-1)) by (apply Rmult_le_0_lt_compat; lra). pose proof (pow2_ge_0 (b-c)). assert (c = 3-a-b) by lra. subst c. lra. } intros [|[|[|e]]] He; [apply (T _ (ns 1 x^2) (ns 2 x^2))|apply (T _ (ns 0 x^2) (ns 2 x^2))|apply (T _ (ns 0 x^2) (ns 1 x^2))|lia]; lra. }
 assert (HU: 3+0.318*(6*(A*(1-A)))<=U). { rewrite <- Her. unfold U,Us,t3. replace (ns 0 x^2) with (ns 0 x*ns 0 x) by ring. replace (ns 1 x^2) with (ns 1 x*ns 1 x) by ring. replace (ns 2 x^2) with (ns 2 x*ns 2 x) by ring. apply somme3; try (apply se; lia); try (apply S2_; lia). lra. }
 assert (g0: 0<=g_) by (unfold g_; lra). assert (U3: 3<=U) by lra.
 assert (Fin: L*(1+0.9883*g_)<=(sqrt (1+g_)-1/20)^2). { apply (finale C g_ HC g0). destruct (CS A U0 C S2 UU CC HS) as [e1 [e2 e3]]. replace (2*(C*C)-1) with U0 by lra. rewrite UU. replace (16*(C*C*(1-C*C)*A)) with (4*(4*(C*C)*S2)*A) by (replace S2 with (1-C*C) by lra; ring). rewrite e3. unfold g_. lra. }
 assert (L0: 0<L<=1). { unfold L,Lc. lra. }
 (* la majoration le long du chemin *)
 set (Zz := 400*dl*(3+Z2)+h). assert (Z20: 0<=Z2). { unfold Z2,W2,t3. assert (Ip: forall e, (e<3)%nat -> 0</ns e x^2) by (intros e He; apply Rinv_0_lt_compat; apply pow_lt; now apply se). pose proof (Ip 0%nat ltac:(lia)). pose proof (Ip 1%nat ltac:(lia)). pose proof (Ip 2%nat ltac:(lia)). lra. }
 set (B := 3+0.9883*(U-3)). assert (B0: 3<=B) by (unfold B; lra). set (q := sqrt (2*L*B)). assert (q0: 0<q) by (apply sqrt_lt_R0; apply Rmult_lt_0_compat; lra). assert (q2: q*q = 2*L*B) by (apply sqrt_sqrt; apply Rmult_le_pos; lra). set (l := q/B). assert (l0: 0<l) by (apply Rdiv_lt_0_compat; lra).
 assert (l1_: l<=1). { apply (Rmult_le_reg_r B). lra. unfold l. replace (q/B*B) with q by (field; lra). rewrite Rmult_1_l. apply Rnot_lt_le. intro N. assert (B*B<q*q) by (apply Rmult_le_0_lt_compat; lra). assert (3*B<=B*B) by (apply Rmult_le_compat_r; lra). assert (L*B<=1*B) by (apply Rmult_le_compat_r; lra). lra. }
 assert (Maj: forall u kb, 0<=u<=1 -> k u<=kb -> K1 (p' u)/(l*m u)+l*m u*(W 1 1 1 dl (g u)+h)<=2*L/l+l*(3+kb*(U-3))+Zz).
 { intros u kb Hu' Hk. pose proof (Mm u Hu') as M. pose proof (K1_ u Hu') as Ku. unfold p'. rewrite pf_K,EN'. fold A. replace (P' u^2*A+Q' u^2*(1-A)) with (4*m u*L) by (symmetry; exact (f2 A U0 C S2 U00 UU HC CC HS u)).
   replace (4*m u*L/2/(l*m u)) with (2*L/l) by (field; lra). rewrite W1_e.
   assert (T1: forall e, (e<3)%nat -> m u*/ns e (g u)<=1-k u+k u*/ns e x). { intros e He. pose proof (np e u He Hu') as n_. rewrite Nn' by auto. replace (m u*/ns e (p u)) with (/(ns e (p u)/m u)) by (field; lra). apply mel1; auto. now apply Rdiv_lt_0_compat; [|lra]. replace ((ns e (p u)/m u)^2) with (ns e (p u)^2/m u^2) by (field; lra). rewrite (Nn_ e u He Hu'). field. lra. }
   assert (T2: forall e, (e<3)%nat -> m u*/ns e (g u)^2<=400*(1+/ns e x^2)). { intros e He. pose proof (np e u He Hu') as n_. rewrite Nn' by auto. replace (m u*/ns e (p u)^2) with (/m u*/(ns e (p u)/m u)^2) by (field; lra). assert (i1: 0</m u<=400). { split. apply Rinv_0_lt_compat; lra. apply (Rmult_le_reg_r (m u)). lra. rewrite Rinv_l by lra. lra. }
     assert (Y: /(ns e (p u)/m u)^2<=1+/ns e x^2). { apply (mel2 (k u)); auto. now apply Rdiv_lt_0_compat; [|lra]. replace ((ns e (p u)/m u)^2) with (ns e (p u)^2/m u^2) by (field; lra). rewrite (Nn_ e u He Hu'). field. lra. } apply Rmult_le_compat; auto. lra. left. apply Rinv_0_lt_compat. apply pow_lt. now apply Rdiv_lt_0_compat; [|lra]. lra. }
   pose proof (T1 0%nat ltac:(lia)) as a0. pose proof (T1 1%nat ltac:(lia)) as a1. pose proof (T1 2%nat ltac:(lia)) as a2. pose proof (T2 0%nat ltac:(lia)) as b0. pose proof (T2 1%nat ltac:(lia)) as b1. pose proof (T2 2%nat ltac:(lia)) as b2. apply (Rmult_le_compat_l dl) in b0,b1,b2; auto.
   assert (Tot: m u*(t3 (fun e => /ns e (g u)+dl*/ns e (g u)^2)+h)<=3+k u*(U-3)+dl*(400*(3+Z2))+h). { assert (m u*h<=1*h) by (apply Rmult_le_compat_r; lra). unfold t3,U,Us,Z2,W2,t3 in *. lra. }
   assert (k u*(U-3)<=kb*(U-3)) by (apply Rmult_le_compat_r; lra). assert (Q1': 0<=dl*(400*(3+Z2))+h) by (assert (0<=dl*(400*(3+Z2))) by (apply Rmult_le_pos; lra); lra).
   replace (l*m u*(t3 (fun e => /ns e (g u)+dl*/ns e (g u)^2)+h)) with (l*(m u*(t3 (fun e => /ns e (g u)+dl*/ns e (g u)^2)+h))) by ring. apply Rle_trans with (2*L/l+l*(3+kb*(U-3)+(dl*(400*(3+Z2))+h))). apply Rplus_le_compat_l. apply Rmult_le_compat_l; lra.
   assert (l*(dl*(400*(3+Z2))+h)<=1*(dl*(400*(3+Z2))+h)) by (apply Rmult_le_compat_r; auto). unfold Zz. lra. }
 assert (o1: 0<1) by lra. assert (Cpp: forall u i, (i<4)%nat -> continuous (fun u => p' u i) u). { intros u i Hi. apply (continuous_ext (fun t => pf x 1 0 i*P' t+pf x 0 1 i*Q' t)). intro v. symmetry. now apply pf_ab. apply (ex_derive_continuous (fun t => pf x 1 0 i*P' t+pf x 0 1 i*Q' t)). unfold P',Q',Pd,Qd,Xt. auto_derive. auto. }
 assert (Cl: forall u, continuous (fun u => l*m u) u). { intro u. apply (ex_derive_continuous (fun u => l*m u)). unfold m,mt,Xt. auto_derive. auto. }
 assert (Pas: forall a b kb, 0<=a -> a<b -> b<=1 -> (forall u, a<=u<=b -> k u<=kb) -> atteintS 1 1 1 dl h (g a) (g b) ((b-a)*(2*L/l+l*(3+kb*(U-3))+Zz))).
 { intros a b kb Ha Hab Hb Hk. set (kk := 2*L/l+l*(3+kb*(U-3))+Zz). replace ((b-a)*kk) with (b*kk-a*kk) by ring. apply (aS_ab 1 1 1 o1 o1 o1 dl h a b g p' (fun u => l*m u) (fun u => u*kk) (fun _ => kk)); auto.
   - intros u Hu' i Hi. apply (is_derive_ext (fun t => p t i)). intro t. symmetry. now apply G4. now apply Dpp.
   - intros u Hu'. exact (proj1 (G1 u ltac:(lra))).
   - intros u Hu'. exact (proj2 (G1 u ltac:(lra))).
   - intros u Hu'. apply G2. lra.
   - intros u Hu'. pose proof (Mm u ltac:(lra)). apply Rmult_lt_0_compat; lra.
   - intros u Hu'. auto_derive; auto. ring.
   - intros u Hu'. apply Maj. lra. now apply Hk. }
 assert (Big: atteintS 1 1 1 dl h (g 0) (g 1) (0.97*(2*L/l+l*(3+1*(U-3))+Zz)+0.03*(2*L/l+l*(3+0.61*(U-3))+Zz))).
 { apply deux_pas. replace 0.97 with (0.97-0) at 2 by lra. apply Pas; try lra. intros u Hu'. apply K1_. lra. replace 0.03 with (1-0.97) by lra. apply Pas; try lra. intros u Hu'. exact (ka2 A U0 C S2 HA U00 UU HC CC HS u Hu'). }
 apply (aS_ext 1 1 1 dl h (g 0) (g 1)); [exact G0|apply exS_r|]. eapply aS_le; [|exact Big].
 assert (Ql: 2*L/l = q /\ l*B = q). { unfold l. split. replace (2*L/(q/B)) with (2*L*B/q) by (field; lra). rewrite <- q2. field. lra. field. lra. } destruct Ql as [ql1 ql2].
 replace (0.97*(2*L/l+l*(3+1*(U-3))+Zz)+0.03*(2*L/l+l*(3+0.61*(U-3))+Zz)) with (2*L/l+l*B+Zz) by (unfold B; lra). rewrite ql1,ql2.
 set (c := sqrt (3/2)). assert (c0: 0<c) by (apply sqrt_lt_R0; lra). assert (c2: c*c = 3/2) by (apply sqrt_sqrt; lra). set (y := sqrt (1+g_)) in *. assert (y1: 1<=y). { rewrite <- sqrt_1. apply sqrt_le_1; lra. }
 assert (HU2: sqrt (U/2) = c*y). { unfold c,y. rewrite <- sqrt_mult by lra. f_equal. unfold g_. field. }
 assert (HX: xi E E = c/10). { destruct (xi_n E RE) as [X0 _]. assert (X2: xi E E^2 = 3/200) by (rewrite <- nio; lra). apply Rsqr_inj; try lra. unfold Rsqr. replace (c/10*(c/10)) with (c*c/100) by field. rewrite c2. lra. }
 rewrite HU2,HX. assert (qf: q<=2*c*(y-1/20)). { apply Rnot_lt_le. intro N. assert (N0: 0<=2*c*(y-1/20)) by (apply Rmult_le_pos; lra). assert ((2*c*(y-1/20))*(2*c*(y-1/20))<q*q) by (apply Rmult_le_0_lt_compat; lra). replace ((2*c*(y-1/20))*(2*c*(y-1/20))) with (4*(c*c)*(y-1/20)^2) in H by ring. rewrite c2,q2 in H. replace (2*L*B) with (6*(L*(1+0.9883*g_))) in H by (unfold B,g_; lra). lra. }
 unfold Zz. lra. Qed.
