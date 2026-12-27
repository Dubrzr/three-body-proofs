(* The theorem: any shape in, any shape out. The statement is in AnyShape.v. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Conti Mouv Asy Fin25 Asym25 Depart25 Carre25 Route Tous AnyShape Newton25 Infini25. Open Scope R_scope.
(* en variables reduites : toutes les vitesses d'arrivee et de depart *)
Theorem toutes m eps W gam bet : 0<m<=1 -> 0<eps<=1/256 -> 0<=W -> W^2/2 = eps*(2+m) -> -W<=gam<=W -> -W<=bet<=W -> exists x, Mouv.Inv (en_ m eps) 1 x /\ x 6%nat = m /\ om_ x = gam /\ om x = bet.
Proof. intros Hm He W0 EW Hg Hb. assert (H8: 0<eps<=1/128) by lra. apply (tout m eps Hm H8 (B_ m) (p_ m) (g__ m) (w__ m) P__) with (W := W); auto.
 - eapply cB; eassumption. - exact cP. - eapply cg; eassumption. - eapply cV'; eassumption. - eapply cw; eassumption. - eapply cK_; eassumption. - eapply ck; eassumption. - eapply cL; eassumption.
 - intros s Hs. exact (tous m eps s W Hm He Hs W0 EW true). - intros s Hs. exact (tous m eps s W Hm He Hs W0 EW false). Qed.
Theorem any_shape_in_any_shape_out : any_shape_statement.
Proof. intros M mu h J HM Hmu Hh HJ Hs V phi C V' C' V0 V0' E1 E2. set (m := mu/M). assert (iM: 0</M) by now apply Rinv_0_lt_compat. assert (Em: mu = m*M) by (unfold m; field; lra).
 assert (Hm: 0<m<=1). { split. apply Rmult_lt_0_compat; lra. apply Rmult_le_reg_r with M; auto. rewrite <- Em. lra. } rewrite Em in *. clearbody m. clear mu Em Hmu.
 assert (J2: 0<J^2) by (pose proof (pow2_gt_0 J HJ); lra). assert (M3: 0<M^3) by now apply pow_lt. set (a := J^2/M^3). assert (Ha: 0<a) by (apply Rmult_lt_0_compat; [auto|now apply Rinv_0_lt_compat]).
 set (eps := 2*h*J^2/(M^4*(m*M))). assert (D0: 0<M^4*(m*M)) by (apply Rmult_lt_0_compat; [now apply pow_lt|apply Rmult_lt_0_compat; lra]). assert (He: 0<eps<=1/256).
 { split. apply Rmult_lt_0_compat. apply Rmult_lt_0_compat; lra. now apply Rinv_0_lt_compat. apply Rmult_le_reg_r with (M^4*(m*M)); auto. unfold eps. replace (2*h*J^2/(M^4*(m*M))*(M^4*(m*M))) with (2*(h*J^2)) by (field; split; lra). lra. }
 pose proof (cad0 M a HM Ha) as c0. pose proof (cad2 M a HM Ha) as c2. set (c := cad M a) in *. set (c1 := c*a). assert (c10: 0<c1) by now apply Rmult_lt_0_compat. assert (c12: c1*c1 = M/(4*a)). { unfold c1. replace (c*a*(c*a)) with (c*c*(a*a)) by ring. rewrite c2. field. lra. }
 assert (Eh: h = M*(c1*c1)*(2*m*eps)). { rewrite c12. unfold eps,a. field. repeat split; lra. }
 assert (Gen: forall V C, 0<V -> kinetic M (m*M) V C = h -> 2*m*eps-m/(2+m)*(C/c1)^2 = (V/c1)^2). { intros v k v0 E. unfold kinetic in E. rewrite Eh in E. assert (E': M*v^2+M*m/(2+m)*k^2 = M*(c1*c1)*(2*m*eps)) by (rewrite <- E; field; split; nra). apply Rmult_eq_reg_l with (M*(c1*c1)); [|apply Rgt_not_eq,Rmult_lt_0_compat; [auto|now apply Rmult_lt_0_compat]]. replace (M*(c1*c1)*(2*m*eps-m/(2+m)*(k/c1)^2)) with (M*(c1*c1)*(2*m*eps)-M*m/(2+m)*k^2) by (field; split; lra). rewrite <- E'. field. lra. }
 pose proof (Gen V C V0 E1) as G1. pose proof (Gen V' C' V0' E2) as G2. clear Gen. set (W := sqrt (2*eps*(2+m))). assert (W2: W*W = 2*eps*(2+m)) by (apply sqrt_sqrt; apply Rmult_le_pos; lra). assert (W0: 0<=W) by apply sqrt_pos.
 assert (Bo: forall v g, 2*m*eps-m/(2+m)*g^2 = v^2 -> -W<=g<=W). { intros v g E. assert (Q: g*g<=W*W). { rewrite W2. pose proof (pow2_ge_0 v). apply Rmult_le_reg_l with (m/(2+m)). apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]. replace (m/(2+m)*(2*eps*(2+m))) with (2*m*eps) by (field; lra). replace (g*g) with (g^2) by ring. lra. } split; nra. }
 destruct (toutes m eps W (C/c1) (C'/c1) Hm He W0 ltac:(lra) (Bo _ _ G1) (Bo _ _ G2)) as [x [Jx [M6 [O1 O2]]]]. pose proof (En m eps Hm ltac:(lra)) as Hen. set (e := en_ m eps) in *. pose proof (rev_I e 1 x Jx) as Jr.
 assert (Ee: 2*eta e = 2*m*eps) by (unfold eta,e,en_; field). assert (R1: S2 e (rev x) = (V/c1)^2). { unfold S2. rewrite (proj1 (om_rev e 1 Hen mm1 x Jx)). unfold kap. cbn [rev]. rewrite M6,O1,Ee,<- G1. ring. } assert (R2: S2 e x = (V'/c1)^2). { unfold S2,kap. rewrite M6,O2,Ee,<- G2. ring. }
 assert (Sq: forall v, 0<v -> 0<(v/c1)^2 /\ c1*sqrt ((v/c1)^2) = v). { intros v v0. assert (0<v/c1) by (apply Rmult_lt_0_compat; [auto|now apply Rinv_0_lt_compat]). split. now apply pow_lt. replace ((v/c1)^2) with (Rsqr (v/c1)) by (unfold Rsqr; ring). rewrite sqrt_Rsqr by lra. field. lra. }
 destruct (Sq V V0) as [P1 P2]. destruct (Sq V' V0') as [P3 P4]. destruct (angle_lim e 1 Hen mm1 (rev x) Jr ltac:(rewrite R1; exact P1)) as [f F].
 set (sg := if Rlt_dec 0 J then 1 else -1). assert (Sg: sg = 1 \/ sg = -1) by (unfold sg; destruct (Rlt_dec 0 J); auto). assert (Sg2: sg*sg = 1) by (destruct Sg as [-> | ->]; ring). set (f0 := sg*phi+f-PI).
 destruct (futur M a m e 1 sg f0 x HM Ha Hen mm1 Sg Jx M6 ltac:(rewrite R2; exact P3)) as [phi' D2]. pose proof (passe25 M a m e 1 sg f0 x HM Ha Hen mm1 Sg Jx M6 f ltac:(rewrite R1; exact P1) F) as D1. fold c c1 in D1,D2. unfold Sv in D1,D2. rewrite R1,P2,O1 in D1. rewrite R2,P4,O2 in D2.
 replace (c1*(C/c1)) with C in D1 by (field; lra). replace (c1*(C'/c1)) with C' in D2 by (field; lra). replace (sg*(-f+f0+PI)) with phi in D1 by (unfold f0; replace (sg*(-f+(sg*phi+f-PI)+PI)) with (sg*sg*phi) by ring; rewrite Sg2; ring).
 exists (mo M a m sg f0 x),phi'. split. exact (mo_newton M a m e 1 sg f0 x HM Ha Hen mm1 Sg2 Jx M6). split. eapply (mo_nc M a m e 1); first [exact mm1|eassumption]. split. now apply mo_iso. split. { intro t. rewrite (mo_energy M a m e 1 sg f0 x HM Ha Hen mm1 Sg2 Jx M6 t). rewrite Eh,c12. unfold e,en_. field. lra. }
 split; [|split; [exact D1|exact D2]]. intro t. rewrite (spin_ M a m e 1 sg f0 x Hen mm1 Jx M6 t). fold c. assert (K0: 0<2*M*a^2*c) by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [lra|now apply pow_lt]|exact c0]). assert (K2: (2*M*a^2*c)^2 = J^2). { replace ((2*M*a^2*c)^2) with (4*M^2*a^4*(c*c)) by ring. rewrite c2. unfold a. field. lra. }
 unfold sg. destruct (Rlt_dec 0 J); nra. Qed.
(* cas particulier : trois masses egales, d'un triangle equilateral a une ligne droite *)
Theorem from_equilateral_to_line : equilateral_to_line_statement.
Proof. intros M h J HM Hh HJ Hs. set (V := sqrt (h/(2*M))). set (V' := sqrt (h/M)). assert (i1: 0<h/(2*M)) by (apply Rmult_lt_0_compat; [auto|apply Rinv_0_lt_compat; lra]). assert (i2: 0<h/M) by (apply Rmult_lt_0_compat; [auto|now apply Rinv_0_lt_compat]).
 assert (V0: 0<V) by now apply sqrt_lt_R0. assert (V0': 0<V') by now apply sqrt_lt_R0. assert (V2: V*V = h/(2*M)) by (apply sqrt_sqrt; lra). assert (V2': V'*V' = h/M) by (apply sqrt_sqrt; lra). assert (S3: sqrt 3*sqrt 3 = 3) by (apply sqrt_sqrt; lra).
 destruct (any_shape_in_any_shape_out M M h J HM ltac:(lra) Hh HJ ltac:(replace (M^4*M) with (M^5) by ring; exact Hs) V 0 (sqrt 3*V) V' 0 V0 V0') as [q [phi' [H1 [H2 [_ [H4 [H5 [H6 H7]]]]]]]].
 - unfold kinetic. replace (M*V^2+M*M/(2*M+M)*(sqrt 3*V)^2) with (M*(V*V)+M/3*((sqrt 3*sqrt 3)*(V*V))) by (field; lra). rewrite S3,V2. field. lra.
 - unfold kinetic. replace (M*V'^2+M*M/(2*M+M)*0^2) with (M*(V'*V')) by (field; lra). rewrite V2'. field. lra.
 - exists q,(triangle M M V 0 (sqrt 3*V)),(triangle M M V' phi' 0). do 5 (split; [assumption|]). assert (Q: forall v, v = (2*V)*(2*V) -> sqrt v = 2*V) by (intros v ->; apply sqrt_square; lra). split; [|split; [exact H7|]].
   + unfold equilateral,dist; cbn [triangle]. rewrite cos_0,sin_0. assert (S3': (sqrt 3*V)^2 = 3*(V*V)) by (replace ((sqrt 3*V)^2) with ((sqrt 3*sqrt 3)*(V*V)) by ring; now rewrite S3).
     assert (K: M/(2*M+M) = 1/3) by (field; lra). assert (K': 2*M/(2*M+M) = 2/3) by (field; lra). rewrite K,K'. rewrite !Q; [split; [lra|split; reflexivity]|..]; first [ring|transitivity (V*V+(sqrt 3*V)^2); [field|rewrite S3'; ring]].
   + split. unfold dist; cbn [triangle]. apply sqrt_lt_R0. pose proof (sin2_cos2 phi') as C. unfold Rsqr in C. replace ((V'*cos phi'- -(V'*cos phi'))^2+(V'*sin phi'- -(V'*sin phi'))^2+(-(M/(2*M+M))*0- -(M/(2*M+M))*0)^2) with (4*(V'*V')*(sin phi'*sin phi'+cos phi'*cos phi')) by ring. rewrite C,V2'. lra.
     intros j Hj. do 3 (destruct j as [|j]; [cbn [triangle]; field; lra|]). lia. Qed.
