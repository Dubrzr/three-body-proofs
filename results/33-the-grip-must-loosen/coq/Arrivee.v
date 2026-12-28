(* L'arrivee : au premier passage, la paire se resserre, L^2 >= 11 + 5 r et L w >= 16 + 4 m, quelles que soient les masses et l'energie. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Premier Serrage. Open Scope R_scope.
Section Arr.
Variables (m:R)(r p z w u k:R->R)(T:R). Hypotheses (m0:0<m)(H:sys m r p z w u k)(zT:z T = 0)(zn:forall t, t<T -> z t<0)
 (Lu:nul (fun t => u t-1))(Lp:nul p)(Lz:forall K, exists S, forall t, t<=S -> z t<=-K).
Notation Dr := (dr _ _ _ _ _ _ _ H). Notation Dp := (dp _ _ _ _ _ _ _ H). Notation Dz := (dz _ _ _ _ _ _ _ H). Notation Dw := (dw _ _ _ _ _ _ _ H). Notation Du := (du _ _ _ _ _ _ _ H). Notation Dk := (dk _ _ _ _ _ _ _ H). Notation St := (st _ _ _ _ _ _ _ H).
Notation "'!' f" := (f m r p z w u k T m0 Dr Dp Dz Dw Du Dk St zT zn Lu Lp Lz) (at level 0, f at level 0, only parsing).
Notation X := (X z u). Notation q := (q r k). Notation L := (L r p z w).
Definition Lpos : forall t, t<=T -> 0<L t := !Premier.L0.
Definition Lup : forall s t, s<=t<=T -> L s<=L t := !Premier.Lc.
Definition D : forall t, t<=T -> 0<=u t-1<=2*Fa m r k t /\ -Fa m r k t<=p t<=Fa m r k t := !Premier.D_.
Lemma u1 t : t<=T -> 1<=u t. Proof. intro Ht. destruct (D t Ht) as [[A _] _]. lra. Qed.
Lemma zneg t : t<=T -> z t<=0. Proof. exact (Premier.z0 z T zT zn t). Qed.
Lemma Xneg t : t<=T -> X t<=0.
Proof. intro Ht. pose proof (zneg t Ht). pose proof (u0 _ _ _ _ _ _ _ H t). unfold Serrage.X. assert (0<=-z t*u t) by (apply Rmult_le_pos; lra). lra. Qed.
Definition wpos : forall t, t<=T -> 0<w t := Premier.w0 m r z w u k T m0 Dz Dw St zT zn Lz.
(* a la fin de l'approche, u - 1 reste sous F *)
Lemma pente : exists Tb, Tb<T /\ (forall t, t<=Tb -> z t<=-(1/2)*r t) /\ forall t, Tb<=t<=T -> u t-1<Fa m r k t.
Proof. destruct (!lieu 2 ltac:(lra)) as [Ta [TaT [Ea [Pa Qa]]]]. destruct (!lieu (1/2) ltac:(lra)) as [Tb [TbT [Eb [Pb Qb]]]].
 assert (ab: Ta<=Tb). { apply Rnot_lt_le. intro N. pose proof (Pa Tb ltac:(lra)). destruct (St Tb) as [_ [r0 _]]. lra. }
 exists Tb. split; auto. split; [exact Pb|].
 set (Q := r Ta*k Ta). assert (q0: 0<Q /\ Q*Q = 1/5). { destruct (St Ta) as [_ [r0 [k0 E]]]. split. now apply Rmult_lt_0_compat. unfold Q. rewrite Ea in E. replace (r Ta*k Ta*(r Ta*k Ta)) with (1/5*(k Ta^2*(r Ta^2+(-(2)*r Ta)^2))) by field. rewrite E. ring. }
 assert (q1: 447/1000<=Q) by nra.
 assert (La2: 267/100<=La r p z w Ta). { pose proof (!bas Ta ltac:(lra) (fun s Hs => Rle_trans _ _ _ (Pa s Hs) (Req_le _ _ ltac:(ring)))) as B. fold Q in B. pose proof (!Premier.L0 Ta ltac:(lra)). nra. }
 intros t Ht. set (c1 := 4*m/(267/100)). assert (c0: 0<c1) by (unfold c1; apply Rmult_lt_0_compat; lra).
 assert (S1: -(u Ta-1-c1*(z Ta*k Ta))<=-(u t-1-c1*(z t*k t))).
 { apply (croit (fun t => -(u t-1-c1*(z t*k t))) (fun t => p t*u t^2+c1*(k t^3*(r t*La r p z w t))) Ta t ltac:(lra)).
   - intros x _. pose proof (Du x) as D1. pose proof (dzk r p z w u k Dz Dk St x) as D2. evar_last. apply (is_derive_opp (fun t => u t-1-c1*(z t*k t))). apply (is_derive_minus (fun t => u t-1) (fun t => c1*(z t*k t))). apply (is_derive_minus u (fun _ => 1)). exact D1. apply is_derive_const. apply (is_derive_scal (fun t => z t*k t) x c1 _ D2). unfold opp,minus,plus,opp,zero; simpl. ring.
   - intros x Hx. cbv beta. destruct (D x ltac:(lra)) as [_ [P _]]. pose proof (Lup Ta x ltac:(lra)) as Lx. unfold Serrage.L in Lx. destruct (St x) as [_ [r0 [k0 _]]]. assert (K3: 0<k x^3) by now apply pow_lt. pose proof (Fu m r z u k St x) as FU. assert (rk: 0<r x*k x^3) by now apply Rmult_lt_0_compat.
     assert (A1: -(4*m*r x*k x^3)<=p x*u x^2). { rewrite <- FU. replace (-(Fa m r k x*u x^2)) with (-Fa m r k x*u x^2) by ring. apply Rmult_le_compat_r; auto. apply pow2_ge_0. }
     assert (A2: 4*m*r x*k x^3<=c1*(k x^3*(r x*La r p z w x))). { replace (4*m*r x*k x^3) with (c1*(267/100*(r x*k x^3))) by (unfold c1; field). apply Rmult_le_compat_l. lra. replace (k x^3*(r x*La r p z w x)) with (La r p z w x*(r x*k x^3)) by ring. apply Rmult_le_compat_r; lra. } lra. }
 destruct (D Ta ltac:(lra)) as [[_ Va] _]. assert (Fq: Fa m r k Ta = 4*m*Q/5). { unfold Fa. fold Q. replace (4*m*Q^3) with (4*m*Q*(Q*Q)) by ring. rewrite (proj2 q0). field. } rewrite Fq in Va.
 assert (zk: z Ta*k Ta = -2*Q) by (unfold Q; rewrite Ea; ring). rewrite zk in S1. destruct (St t) as [_ [r0 [k0 E]]]. pose proof (zneg t ltac:(lra)) as zt. assert (zk2: 0<=c1*(-z t*k t)) by (apply Rmult_le_pos; [lra|apply Rmult_le_pos; lra]).
 assert (V1: u t-1<=8*m*Q/5+2*c1*Q). { replace (c1*(-2*Q)) with (-(2*c1*Q)) in S1 by ring. replace (c1*(-z t*k t)) with (-(c1*(z t*k t))) in zk2 by ring. lra. }
 assert (R2: 2*Q<=r t*k t). { pose proof (Qb t Ht) as Zt. assert (z t^2<=r t^2/4). { replace (z t^2) with ((-z t)*(-z t)) by ring. replace (r t^2/4) with ((1/2*r t)*(1/2*r t)) by field. apply Rmult_le_compat; lra. } assert (1<=5/4*((r t*k t)*(r t*k t))). { rewrite <- E. replace (5/4*(r t*k t*(r t*k t))) with (k t^2*(r t^2+r t^2/4)) by field. apply Rmult_le_compat_l. apply pow2_ge_0. lra. } assert (0<r t*k t) by now apply Rmult_lt_0_compat. apply Rnot_lt_le. intro N. assert ((r t*k t)*(r t*k t)<(2*Q)*(2*Q)) by (apply Rmult_le_0_lt_compat; lra). replace (2*Q*(2*Q)) with (4*(Q*Q)) in * by ring. lra. }
 assert (F1: 32*m*Q/5<=Fa m r k t). { unfold Fa. replace (32*m*Q/5) with (4*m*(2*Q)^3). apply Rmult_le_compat_l. lra. apply pow_incr. lra. replace (4*m*(2*Q)^3) with (32*m*Q*(Q*Q)) by ring. rewrite (proj2 q0). field. }
 assert (mq: 0<m*Q) by now apply Rmult_lt_0_compat. replace (8*m*Q/5+2*c1*Q) with ((8/5+8/(267/100))*(m*Q)) in V1 by (unfold c1; field). replace (32*m*Q/5) with (32/5*(m*Q)) in F1 by field. assert ((8/5+8/(267/100))*(m*Q)<32/5*(m*Q)) by (apply Rmult_lt_compat_r; lra). lra. Qed.
(* la paire se resserre pendant toute l'approche *)
Theorem pneg t : t<=T -> p t<=0.
Proof. intro Ht. destruct pente as [Tb [TbT [Pb V]]]. assert (pb: forall t, t<=Tb -> p t<=0) by (apply (!serre Tb); [lra|exact Pb]). destruct (Rle_dec t Tb) as [G|G]. now apply pb. assert (-p Tb<=-p t); [|pose proof (pb Tb ltac:(lra)); lra].
 apply (croit (fun t => -p t) (fun t => u t^2*(Fa m r k t-(u t-1))) Tb t ltac:(lra)).
 - intros x _. evar_last. apply (is_derive_opp p). apply (dp' m r p z u k Dp St). unfold opp; simpl. ring.
 - intros x Hx. cbv beta. pose proof (V x ltac:(lra)). apply Rmult_le_pos. apply pow2_ge_0. lra. Qed.
Lemma u_up s t : s<=t<=T -> u s<=u t.
Proof. intros [Hs Ht]. apply (croit u (fun t => -p t*u t^2) s t Hs). intros x _. apply Du. intros x Hx. cbv beta. pose proof (pneg x ltac:(lra)). apply Rmult_le_pos. lra. apply pow2_ge_0. Qed.
(* une grandeur croissante, positive a epsilon pres dans le passe, est positive *)
Lemma limpos (g:R->R) : (forall s, s<=T -> g s<=g T) -> (forall e, 0<e -> exists S, forall t, t<=S -> -e<=g t) -> 0<=g T.
Proof. intros G E. apply Rnot_lt_le. intro N. destruct (E (-g T/2) ltac:(lra)) as [S0 HS]. pose proof (Rmin_l S0 T). pose proof (Rmin_r S0 T). pose proof (HS (Rmin S0 T) ltac:(lra)). pose proof (G (Rmin S0 T) ltac:(lra)). lra. Qed.
Lemma nq : nul q. Proof. exact (nrk r z u k St Lu Lz). Qed.
Lemma qT : q T = 1.
Proof. pose proof (qx _ _ _ _ _ _ _ H T) as E. pose proof (q0 _ _ _ _ _ _ _ H T) as Q0. unfold Serrage.X in E. rewrite zT in E. nra. Qed.
(* L w >= 16 + 4 m *)
Theorem i1 : 16+4*m<=L T*w T.
Proof. assert (P: 0<=Q m r p z w k T).
 { apply (limpos (Q m r p z w k)).
   - intros s Hs. apply (croit _ _ s T Hs (fun x _ => dQ m r p z w u k H x)). intros x Hx. cbv beta. pose proof (Xneg x ltac:(lra)) as x0. pose proof (pneg x ltac:(lra)) as px. pose proof (u1 x ltac:(lra)) as ux. pose proof (wpos x ltac:(lra)) as wx. pose proof (q0 _ _ _ _ _ _ _ H x) as qx0.
     assert (0<=-X x*u x*(u x-1)*w x) by (repeat apply Rmult_le_pos; lra). assert (0<=q x^3*X x^2*u x*-p x). { apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; [apply pow_le; lra|apply pow2_ge_0]. } lra.
   - intros e E. destruct (nq (e/(16+4*m)) ltac:(apply Rdiv_lt_0_compat; lra)) as [S0 HS]. exists (Rmin S0 T). intros t Ht. pose proof (Rmin_l S0 T). pose proof (Rmin_r S0 T). specialize (HS t ltac:(lra)). pose proof (Rle_abs (q t)) as Ab. assert (LW: 0<L t*w t) by (apply Rmult_lt_0_compat; [apply Lpos; lra|apply wpos; lra]).
     assert ((16+4*m)*q t<=(16+4*m)*(e/(16+4*m))) by (apply Rmult_le_compat_l; lra). replace ((16+4*m)*(e/(16+4*m))) with e in * by (field; lra). unfold Q. fold (L t). fold (q t). lra. }
 unfold Q in P. fold (L T) in P. fold (q T) in P. rewrite qT in P. lra. Qed.
(* L^2 >= 16 q tant que q <= 1/2 *)
Lemma bas3 t : t<=T -> (forall s, s<=t -> q s<=1/2) -> 16*q t<=L t^2.
Proof. intros Ht Hq. set (G := fun t => L t^2-16*q t). assert (Gc: forall s, s<=t -> G s<=G t).
 { intros s Hs. apply (croit G (fun t => -(2*X t*L t*u t*((u t-1)*(1-8*q t^3)))) s t Hs).
   - intros x _. pose proof (dL _ _ _ _ _ _ _ H x) as D1. pose proof (dq _ _ _ _ _ _ _ H x) as D2. unfold G. dv. ring.
   - intros x Hx. cbv beta. pose proof (Xneg x ltac:(lra)). pose proof (Lpos x ltac:(lra)). pose proof (u1 x ltac:(lra)). pose proof (Hq x ltac:(lra)). pose proof (q0 _ _ _ _ _ _ _ H x). assert (q x^3<=(1/2)^3) by (apply pow_incr; lra). replace (-(2*X x*L x*u x*((u x-1)*(1-8*q x^3)))) with (2*(-X x)*L x*u x*((u x-1)*(1-8*q x^3))) by ring. repeat apply Rmult_le_pos; lra. }
 apply Rnot_lt_le. intro N. set (e := 16*q t-L t^2). assert (e0: 0<e) by (unfold e; lra). destruct (nq (e/32) ltac:(lra)) as [S0 HS]. pose proof (Rmin_l S0 t) as l1. pose proof (Rmin_r S0 t) as l2. set (s := Rmin S0 t) in *. specialize (Gc s l2). specialize (HS s l1). pose proof (Rle_abs (q s)). pose proof (pow2_ge_0 (L s)). unfold G in Gc. unfold e in *. lra. Qed.
Lemma q_half t c : 0<c -> z t<=-c*r t -> q t^2*(1+c^2)<=1.
Proof. intros c0 Hz. apply Rle_trans with (q t^2*(1+X t^2)); [|right; exact (qx _ _ _ _ _ _ _ H t)]. apply Rmult_le_compat_l. apply pow2_ge_0. apply Rplus_le_compat_l. rewrite (zX _ _ _ _ _ _ _ H t) in Hz. pose proof (r0 _ _ _ _ _ _ _ H t) as R0. assert (X t<=-c) by (apply Rmult_le_reg_r with (r t); auto). replace (X t^2) with ((-X t)*(-X t)) by ring. replace (c^2) with (c*c) by ring. apply Rmult_le_compat; lra. Qed.
(* L^2 >= 11 + 5 r au passage *)
Theorem i2 : 11+5*r T<=L T^2.
Proof. assert (s3: 0<sqrt 3) by (apply sqrt_lt_R0; lra). assert (e3: sqrt 3^2 = 3) by (replace (sqrt 3^2) with (sqrt 3*sqrt 3) by ring; apply sqrt_sqrt; lra).
 destruct (!lieu (sqrt 3) s3) as [t3 [tT [E [Pa Pb]]]]. pose proof (r0 _ _ _ _ _ _ _ H t3) as rt. pose proof (q0 _ _ _ _ _ _ _ H t3) as qt.
 assert (X3: X t3 = -sqrt 3). { pose proof (zX _ _ _ _ _ _ _ H t3) as Z. rewrite E in Z. apply Rmult_eq_reg_r with (r t3); lra. }
 assert (q3: q t3 = 1/2). { pose proof (qx _ _ _ _ _ _ _ H t3) as K. rewrite X3 in K. replace ((-sqrt 3)^2) with (sqrt 3^2) in K by ring. rewrite e3 in K. nra. }
 assert (B: 16*q t3<=L t3^2). { apply bas3. lra. intros s Hs. pose proof (q_half s (sqrt 3) s3 (Pa s Hs)) as K. rewrite e3 in K. pose proof (q0 _ _ _ _ _ _ _ H s). nra. } rewrite q3 in B.
 pose proof (ru _ _ _ _ _ _ _ H T) as RU. pose proof (r0 _ _ _ _ _ _ _ H T) as rT. set (j := r T) in *.
 assert (Vc: V r p z w u k j t3<=V r p z w u k j T).
 { apply (croit _ _ t3 T ltac:(lra) (fun x _ => dV _ _ _ _ _ _ _ H j x)). intros x Hx. cbv beta. pose proof (Xneg x ltac:(lra)). pose proof (Lpos x ltac:(lra)). pose proof (u1 x ltac:(lra)). pose proof (u_up x T ltac:(lra)) as ux. assert (j*u x<=1) by (rewrite <- RU; apply Rmult_le_compat_l; lra).
   assert (qx2: 1/2<=q x). { pose proof (Pb x ltac:(lra)) as Z. rewrite (zX _ _ _ _ _ _ _ H x) in Z. pose proof (r0 _ _ _ _ _ _ _ H x) as rx. assert (Xx: -sqrt 3<=X x) by (apply Rmult_le_reg_r with (r x); auto). pose proof (qx _ _ _ _ _ _ _ H x) as K. pose proof (q0 _ _ _ _ _ _ _ H x). assert (X x^2<=3). { rewrite <- e3. replace (X x^2) with ((-X x)*(-X x)) by ring. replace (sqrt 3^2) with (sqrt 3*sqrt 3) by ring. apply Rmult_le_compat; lra. } apply Rnot_lt_le. intro N. assert (q x*q x<1/2*(1/2)) by (apply Rmult_le_0_lt_compat; lra). assert (q x^2*(1+X x^2)<=q x^2*4) by (apply Rmult_le_compat_l; [apply pow2_ge_0|lra]). replace (q x^2) with (q x*q x) in * by ring. lra. }
   assert ((1/2)^3<=q x^3) by (apply pow_incr; lra). replace (2*X x*L x*u x*((1-j*u x)*(1-8*q x^3))) with (2*(-X x)*L x*u x*((1-j*u x)*(8*q x^3-1))) by ring. repeat apply Rmult_le_pos; lra. }
 unfold V in Vc. fold (L t3) (L T) (X t3) (X T) (q t3) (q T) in Vc. rewrite qT,q3,X3 in Vc. replace ((-sqrt 3)^2) with (sqrt 3^2) in Vc by ring. rewrite e3 in Vc. assert (XT: X T = 0) by (unfold Serrage.X; rewrite zT; ring). rewrite XT in Vc. lra. Qed.
End Arr.
