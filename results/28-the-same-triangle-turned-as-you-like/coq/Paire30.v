(* Une paire serree (etoiles 1 et 2) et la 3e etoile, loin : energie de la paire, derivees, et le relevement continu d'un chemin qui reste dans un demi-plan. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Euler30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Choix30 Lcb30. Open Scope R_scope.
(* relevement *)
Lemma releve (w1 w2:R->R) a b P1 P2 : a<=b -> (forall u, a<=u<=b -> continuous w1 u /\ continuous w2 u) -> (forall u, a<=u<=b -> 0<w1 u*w1 a+w2 u*w2 a) -> P1^2-P2^2 = w1 a -> 2*P1*P2 = w2 a ->
 exists Q1 Q2, (forall u, a<=u<=b -> continuous Q1 u /\ continuous Q2 u /\ Q1 u^2-Q2 u^2 = w1 u /\ 2*Q1 u*Q2 u = w2 u /\ 0<Q1 u*P1+Q2 u*P2) /\ Q1 a = P1 /\ Q2 a = P2.
Proof. intros ab Cw Pw E1 E2. set (N0 := P1^2+P2^2). assert (N02: N0*N0 = w1 a^2+w2 a^2) by (unfold N0; rewrite <- E1,<- E2; ring). assert (N00: 0<N0). { pose proof (Pw a ltac:(lra)). assert (0<=N0) by (unfold N0; nra). assert (N0<>0) by (intro z; rewrite z in N02; nra). lra. }
 set (N := fun u => nr (w1 u) (w2 u)). set (c := fun u => w1 u*w1 a+w2 u*w2 a). set (s := fun u => w1 a*w2 u-w2 a*w1 u). set (D := fun u => N u*N0+c u). set (k := fun u => /(N0*sqrt (2*D u))).
 assert (Dp: forall u, a<=u<=b -> 0<D u). { intros u Hu. unfold D. pose proof (Pw u Hu). fold (c u) in H. assert (0<=N u*N0) by (apply Rmult_le_pos; [apply nr0|lra]). lra. }
 assert (sD: forall u, a<=u<=b -> 0<sqrt (2*D u) /\ sqrt (2*D u)*sqrt (2*D u) = 2*D u). { intros u Hu. pose proof (Dp u Hu). split. apply sqrt_lt_R0. lra. apply sqrt_sqrt. lra. }
 assert (K: forall u, a<=u<=b -> 0<k u /\ k u*k u*(2*D u*(N0*N0)) = 1). { intros u Hu. destruct (sD u Hu) as [s0 s2]. unfold k. set (r := sqrt (2*D u)) in *. split. apply Rinv_0_lt_compat. now apply Rmult_lt_0_compat. rewrite <- s2. field. split; lra. }
 assert (Sq: forall u, D u*D u-s u*s u = 2*c u*D u). { intro u. assert (I: s u*s u+c u*c u = (N u*N u)*(N0*N0)) by (unfold N; rewrite nr2,N02; unfold s,c; ring). unfold D. assert (s u*s u = N u*N u*(N0*N0)-c u*c u) by lra. rewrite H. ring. }
 exists (fun u => (P1*D u-P2*s u)*k u),(fun u => (P1*s u+P2*D u)*k u). split.
 - intros u Hu. destruct (Cw u Hu) as [c1 c2]. destruct (K u Hu) as [k0 k2]. destruct (sD u Hu) as [sd0 _].
   assert (Cc: continuous c u) by (unfold c; apply ctp; apply ctm; auto; apply continuous_const). assert (Cs: continuous s u) by (unfold s; apply ctn; apply ctm; auto; apply continuous_const).
   assert (CN: continuous N u). { unfold N,nr. apply (ctq (fun u => w1 u^2+w2 u^2)). apply (continuous_ext (fun u => w1 u*w1 u+w2 u*w2 u)). intro; eqR; ring. apply ctp; now apply ctm. } assert (CD: continuous D u) by (unfold D; apply ctp; auto; apply ctm; auto; apply continuous_const).
   assert (Ck: continuous k u). { unfold k. apply cti. apply Rmult_integral_contrapositive. split; lra. apply ctm. apply continuous_const. apply ctq. apply ctm; auto. apply continuous_const. }
   split. apply ctm; auto. apply ctn; apply ctm; auto; apply continuous_const. split. apply ctm; auto. apply ctp; apply ctm; auto; apply continuous_const. pose proof (Sq u) as sq. split; [|split].
   + assert (I: ((P1*D u-P2*s u)*k u)^2-((P1*s u+P2*D u)*k u)^2 = k u*k u*((P1^2-P2^2)*(D u*D u-s u*s u)-2*P1*P2*(2*D u*s u))) by ring. rewrite I,sq,E1,E2. replace (w1 a*(2*c u*D u)-w2 a*(2*D u*s u)) with (2*D u*((w1 a^2+w2 a^2)*w1 u)) by (unfold c,s; ring). rewrite <- N02. replace (k u*k u*(2*D u*(N0*N0*w1 u))) with ((k u*k u*(2*D u*(N0*N0)))*w1 u) by ring. rewrite k2. ring.
   + assert (I: 2*((P1*D u-P2*s u)*k u)*((P1*s u+P2*D u)*k u) = k u*k u*((2*P1*P2)*(D u*D u-s u*s u)+(P1^2-P2^2)*(2*D u*s u))) by ring. rewrite I,sq,E1,E2. replace (w2 a*(2*c u*D u)+w1 a*(2*D u*s u)) with (2*D u*((w1 a^2+w2 a^2)*w2 u)) by (unfold c,s; ring). rewrite <- N02. replace (k u*k u*(2*D u*(N0*N0*w2 u))) with ((k u*k u*(2*D u*(N0*N0)))*w2 u) by ring. rewrite k2. ring.
   + replace ((P1*D u-P2*s u)*k u*P1+(P1*s u+P2*D u)*k u*P2) with (N0*D u*k u) by (unfold N0; ring). pose proof (Dp u Hu). repeat apply Rmult_lt_0_compat; auto.
 - assert (Na: N a = N0). { unfold N. apply Rsqr_inj. apply nr0. lra. unfold Rsqr. now rewrite nr2,N02. } assert (sa: s a = 0) by (unfold s; ring). assert (ca: c a = N0*N0) by (rewrite N02; unfold c; ring). assert (Da: D a = 2*(N0*N0)) by (unfold D; rewrite Na,ca; ring).
   assert (ka: k a = /(2*(N0*N0))). { unfold k. rewrite Da. replace (2*(2*(N0*N0))) with ((2*N0)*(2*N0)) by ring. rewrite sqrt_square by lra. field. lra. } cbv beta. rewrite sa,Da,ka. split; eqR; field; lra. Qed.
Lemma rac_egal a b c d : a^2-b^2 = c^2-d^2 -> 2*a*b = 2*c*d -> 0<a*c+b*d -> a = c /\ b = d.
Proof. intros H K P. assert (I: ((a-c)^2+(b-d)^2)*((a+c)^2+(b+d)^2) = ((a^2-b^2)-(c^2-d^2))^2+(2*a*b-2*c*d)^2) by ring. assert (I0: ((a-c)^2+(b-d)^2)*((a+c)^2+(b+d)^2) = 0) by (rewrite I,H,K; ring). assert (Q: 0<(a+c)^2+(b+d)^2). { replace ((a+c)^2+(b+d)^2) with (a^2+b^2+c^2+d^2+2*(a*c+b*d)) by ring. pose proof (pow2_ge_0 a). pose proof (pow2_ge_0 b). pose proof (pow2_ge_0 c). pose proof (pow2_ge_0 d). lra. }
 assert (Z: (a-c)^2+(b-d)^2 = 0) by (apply (Rmult_eq_reg_r ((a+c)^2+(b+d)^2)); lra). assert (V: forall x y, x^2+y^2 = 0 -> x = 0 /\ y = 0). { intros x y E. pose proof (pow2_ge_0 x). pose proof (pow2_ge_0 y). split; apply Rsqr_0_uniq; unfold Rsqr; lra. } destruct (V _ _ Z). split; lra. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation be1 := (be1 m1 m2). Notation Mi := (Mi m1 m2 m3).
Definition mr := m1*m2/(m1+m2). Definition Mr := (m1+m2)*m3/Ms.
Lemma mr0 : 0<mr. Proof. apply Rdiv_lt_0_compat. now apply Rmult_lt_0_compat. lra. Qed.
Lemma Mr0 : 0<Mr. Proof. apply Rdiv_lt_0_compat. apply Rmult_lt_0_compat; lra. now apply Ms0. Qed.
Definition ZZ1 (x:vec) := x 2%nat-be1*x 0%nat. Definition ZZ2 (x:vec) := x 3%nat-be1*x 1%nat.
Lemma jacobi x : Kq x = mr/2*(x 0%nat^2+x 1%nat^2)+Mr/2*(ZZ1 x^2+ZZ2 x^2).
Proof. unfold Base30.Kq,tr,mr,Mr,ZZ1,ZZ2,Lcb30.be1. cbn [s1 s2 Base30.mu]. unfold Base30.Ms. field. lra. Qed.
Definition W12 dl (x:vec) := mu 1*(/ns 1 x+dl*/ns 1 x^2)+mu 2*(/ns 2 x+dl*/ns 2 x^2).
Lemma W_12 dl x : W dl x = m1*m2*(/ns 0 x+dl*/ns 0 x^2)+W12 dl x. Proof. unfold Base30.W,tr,W12. cbn [Base30.mu]. ring. Qed.
Definition Re (h dl:R) (x:vec) := W12 dl x+h-Mr/2*(ZZ1 (vt x)^2+ZZ2 (vt x)^2).
Lemma W12_b dl x c : 0<=dl<=1 -> 0<c -> c<=ns 1 x -> c<=ns 2 x -> 0<=W12 dl x<=(mu 1+mu 2)*(/c+/c^2).
Proof. intros Hd c0 H1 H2. pose proof (mu0 m1 m2 m3 M1 M2 M3) as mp. assert (Q: forall n, c<=n -> 0<=/n+dl*/n^2<=/c+/c^2). { intros n Hn. assert (i1: 0</n<=/c) by (split; [apply Rinv_0_lt_compat; lra|apply Rinv_le_contravar; lra]). assert (i2: 0</n^2<=/c^2) by (split; [apply Rinv_0_lt_compat; apply pow_lt; lra|apply Rinv_le_contravar; [apply pow_lt; lra|apply pow_incr; lra]]). assert (dl*/n^2<=1*/c^2) by (apply Rmult_le_compat; lra). assert (0<=dl*/n^2) by (apply Rmult_le_pos; lra). lra. }
 pose proof (Q _ H1) as q1. pose proof (Q _ H2) as q2. pose proof (mp 1%nat) as p1. pose proof (mp 2%nat) as p2. unfold W12. rewrite Rmult_plus_distr_r. assert (0<=mu 1*(/ns 1 x+dl*/ns 1 x^2)<=mu 1*(/c+/c^2)) by (split; [apply Rmult_le_pos; lra|apply Rmult_le_compat_l; lra]). assert (0<=mu 2*(/ns 2 x+dl*/ns 2 x^2)<=mu 2*(/c+/c^2)) by (split; [apply Rmult_le_pos; lra|apply Rmult_le_compat_l; lra]). lra. Qed.
Section M.
Variables (h dl:R) (f:R->vec) (A B:R). Hypotheses (Hd : 0<dl<=1) (Hm : mv m1 m2 m3 dl f A B) (En : forall t, A<t<B -> Kq (vt (f t)) = W dl (f t)+h).
Notation rr t := (ns 0 (f t)).
Lemma en_paire t : A<t<B -> mr/2*(vt (f t) 0%nat^2+vt (f t) 1%nat^2) = m1*m2*(/rr t+dl*/rr t^2)+Re h dl (f t).
Proof. intro Ht. pose proof (En t Ht) as e. rewrite W_12,jacobi in e. unfold Re. lra. Qed.
Definition Fx (x:vec) := -m3*(phi dl (ns 2 x)*(x 0%nat-x 2%nat))-m3*(phi dl (ns 1 x)*x 2%nat). Definition Fy (x:vec) := -m3*(phi dl (ns 2 x)*(x 1%nat-x 3%nat))-m3*(phi dl (ns 1 x)*x 3%nat).
Lemma d_v0 t : A<t<B -> is_derive (fun t => vt (f t) 0%nat) t (-(m1+m2)*(phi dl (rr t)*f t 0%nat)+Fx (f t)) /\ is_derive (fun t => vt (f t) 1%nat) t (-(m1+m2)*(phi dl (rr t)*f t 1%nat)+Fy (f t)).
Proof. intro Ht. pose proof (fun i Hi => mv_v m1 m2 m3 dl f A B Hm t i Ht Hi) as D. split; evar_last; [exact (D 0%nat ltac:(lia))| |exact (D 1%nat ltac:(lia))|]; cbn [Base30.acc]; unfold Fx,Fy; ring. Qed.
Definition qq t := f t 0%nat*vt (f t) 0%nat+f t 1%nat*vt (f t) 1%nat. Definition cc t := f t 0%nat*vt (f t) 1%nat-f t 1%nat*vt (f t) 0%nat.
Lemma rr2 t : f t 0%nat^2+f t 1%nat^2 = rr t*rr t. Proof. rewrite ns2. reflexivity. Qed.
Lemma dqq t : A<t<B -> is_derive qq t ((m1+m2)/rr t+2/mr*Re h dl (f t)+(f t 0%nat*Fx (f t)+f t 1%nat*Fy (f t))).
Proof. intro Ht. destruct (d_v0 t Ht) as [d0 d1]. pose proof (mv_x m1 m2 m3 dl f A B Hm t 0%nat Ht ltac:(lia)) as x0. pose proof (mv_x m1 m2 m3 dl f A B Hm t 1%nat Ht ltac:(lia)) as x1. pose proof (en_paire t Ht) as e. pose proof mr0 as m0. pose proof (mv_n m1 m2 m3 dl f A B t 0 Hm Ht ltac:(lia)) as r0. pose proof (rr2 t) as r2.
 unfold qq. evar_last. apply dso; apply dpr; eassumption. eqR. cbv beta. set (r := ns 0 (f t)) in *. set (v0 := vt (f t) 0%nat) in *. set (v1 := vt (f t) 1%nat) in *. set (a0 := f t 0%nat) in *. set (a1 := f t 1%nat) in *. set (X := Fx (f t)). set (Y := Fy (f t)). set (Rz := Re h dl (f t)) in *.
 assert (E1: v0^2+v1^2 = 2/mr*(m1*m2*(/r+dl*/r^2)+Rz)) by (apply (Rmult_eq_reg_l (mr/2)); [rewrite e; field; lra|lra]). assert (E2: a0*(-(m1+m2)*(phi dl r*a0))+a1*(-(m1+m2)*(phi dl r*a1)) = -(m1+m2)*(phi dl r*(r*r))) by (rewrite <- r2; ring).
 replace (v0*v0+a0*(-(m1+m2)*(phi dl r*a0)+X)+(v1*v1+a1*(-(m1+m2)*(phi dl r*a1)+Y))) with ((v0^2+v1^2)+(a0*(-(m1+m2)*(phi dl r*a0))+a1*(-(m1+m2)*(phi dl r*a1)))+(a0*X+a1*Y)) by ring. rewrite E1,E2. unfold phi,mr. field. repeat split; lra. Qed.
Lemma dcc t : A<t<B -> is_derive cc t (f t 0%nat*Fy (f t)-f t 1%nat*Fx (f t)).
Proof. intro Ht. destruct (d_v0 t Ht) as [d0 d1]. pose proof (mv_x m1 m2 m3 dl f A B Hm t 0%nat Ht ltac:(lia)) as x0. pose proof (mv_x m1 m2 m3 dl f A B Hm t 1%nat Ht ltac:(lia)) as x1. unfold cc. evar_last. apply dmo; apply dpr; eassumption. eqR. cbv beta. ring. Qed.
Lemma drr t : A<t<B -> is_derive (fun t => rr t) t (qq t/rr t).
Proof. intro Ht. destruct (mv_s m1 m2 m3 dl f A B Hm t 0 Ht) as [D1 D2]. pose proof (mv_n m1 m2 m3 dl f A B t 0 Hm Ht ltac:(lia)) as r0. pose proof (dnr _ _ t _ _ D1 D2 r0) as D. exact D. Qed.
Lemma qc t : qq t^2+cc t^2 = rr t*rr t*(vt (f t) 0%nat^2+vt (f t) 1%nat^2). Proof. rewrite <- rr2. unfold qq,cc. ring. Qed.
Lemma qc2 t : A<t<B -> qq t^2+cc t^2 = 2*(m1+m2)*rr t+2*(m1+m2)*dl+2/mr*(rr t*rr t)*Re h dl (f t).
Proof. intro Ht. pose proof (en_paire t Ht) as e. pose proof mr0 as m0. pose proof (mv_n m1 m2 m3 dl f A B t 0 Hm Ht ltac:(lia)) as r0. rewrite qc. set (r := ns 0 (f t)) in *. assert (E1: vt (f t) 0%nat^2+vt (f t) 1%nat^2 = 2/mr*(m1*m2*(/r+dl*/r^2)+Re h dl (f t))) by (apply (Rmult_eq_reg_l (mr/2)); [rewrite e; field; lra|lra]). rewrite E1. unfold mr. field. repeat split; lra. Qed.
Lemma F_b c t : 0<c -> A<t<B -> c<=ns 1 (f t) -> c<=ns 2 (f t) -> Rabs (Fx (f t))<=2*m3*(/c^2+2*/c^3) /\ Rabs (Fy (f t))<=2*m3*(/c^2+2*/c^3).
Proof. intros c0 Ht h1 h2. assert (Q: forall n a, c<=n -> Rabs a<=n -> Rabs (phi dl n*a)<=/c^2+2*/c^3). { intros n' a Hn' Ha. assert (i1: 0</n'<=/c) by (split; [apply Rinv_0_lt_compat; lra|apply Rinv_le_contravar; lra]). assert (i2: 0</n'^2<=/c^2) by (split; [apply Rinv_0_lt_compat; apply pow_lt; lra|apply Rinv_le_contravar; [apply pow_lt; lra|apply pow_incr; lra]]). assert (i3: 0</n'^3<=/c^3) by (split; [apply Rinv_0_lt_compat; apply pow_lt; lra|apply Rinv_le_contravar; [apply pow_lt; lra|apply pow_incr; lra]]). assert (i4: 0</n'^4) by (apply Rinv_0_lt_compat; apply pow_lt; lra).
   assert (p0: 0<=phi dl n') by (unfold phi; assert (0<=2*dl*/n'^4) by (apply Rmult_le_pos; lra); lra). rewrite Rabs_mult,(Rabs_right (phi dl n')) by lra. apply Rle_trans with (phi dl n'*n'). apply Rmult_le_compat_l; auto. replace (phi dl n'*n') with (/n'^2+2*(dl*/n'^3)) by (unfold phi; field; lra). assert (dl*/n'^3<=1*/c^3) by (apply Rmult_le_compat; lra). lra. }
 assert (G: forall a b, Rabs a<=/c^2+2*/c^3 -> Rabs b<=/c^2+2*/c^3 -> Rabs (-m3*a-m3*b)<=2*m3*(/c^2+2*/c^3)). { intros a b Ha Hb. replace (-m3*a-m3*b) with (-(m3*(a+b))) by ring. rewrite Rabs_Ropp,Rabs_mult,(Rabs_right m3) by lra. replace (2*m3*(/c^2+2*/c^3)) with (m3*((/c^2+2*/c^3)+(/c^2+2*/c^3))) by ring. apply Rmult_le_compat_l. lra. eapply Rle_trans; [apply Rabs_triang|]. lra. }
 unfold Fx,Fy. split; apply G; apply Q; auto; [apply (nr_x (s1 2 (f t)) (s2 2 (f t)))|apply (nr_x (s1 1 (f t)) (s2 1 (f t)))|apply (nr_y (s1 2 (f t)) (s2 2 (f t)))|apply (nr_y (s1 1 (f t)) (s2 1 (f t)))]. Qed.
End M.
End C.
