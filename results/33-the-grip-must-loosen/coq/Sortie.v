(* La sortie : apres le premier passage, tant que I' <= 0 (la paire se resserre plus vite que le visiteur ne s'eloigne), le visiteur ne peut pas s'arreter. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Premier Serrage Arrivee Ineg. Open Scope R_scope.
Section Sor.
Variables (m:R)(r p z w u k:R->R)(T s:R). Hypotheses (m0:0<m)(H:sys m r p z w u k)(zT:z T = 0)(zn:forall t, t<T -> z t<0)
 (Lu:nul (fun t => u t-1))(Lp:nul p)(Lz:forall K, exists S, forall t, t<=S -> z t<=-K)(Ts:T<=s)(wp:forall t, T<=t<=s -> 0<=w t)(ws:w s = 0).
Notation c := (m/(2+m)).
Hypothesis Jn : forall t, T<=t<=s -> r t*p t+c*(z t*w t)<=0.
Notation X := (X z u). Notation q := (q r k). Notation L := (L r p z w). Notation SS := (S r p z w u).
Lemma c0 : 0<c. Proof. apply Rdiv_lt_0_compat; lra. Qed.
Lemma uT : 1<=u T. Proof. apply (u1 m r p z w u k T m0 H zT zn Lu Lp Lz). lra. Qed.
Lemma zp t : T<=t<=s -> 0<=z t.
Proof. intros [A B]. rewrite <- zT. apply (croit z w T t A). intros x _. apply (dz _ _ _ _ _ _ _ H). intros x Hx. apply wp. lra. Qed.
Lemma Xp t : T<=t<=s -> 0<=X t. Proof. intro Ht. unfold Serrage.X. apply Rmult_le_pos. now apply zp. apply Rlt_le,(u0 _ _ _ _ _ _ _ H). Qed.
Lemma pn t : T<=t<=s -> p t<=0.
Proof. intro Ht. pose proof (Jn t Ht) as J. pose proof (zp t Ht) as Z. pose proof (wp t Ht) as W. pose proof c0 as C. pose proof (r0 _ _ _ _ _ _ _ H t) as R0. assert (0<=c*(z t*w t)) by (apply Rmult_le_pos; [lra|now apply Rmult_le_pos]). apply Rnot_lt_le. intro N. assert (0<r t*p t) by now apply Rmult_lt_0_compat. lra. Qed.
Lemma uu t t' : T<=t<=t' -> t'<=s -> u t<=u t'.
Proof. intros [A B] C. apply (croit u (fun t => -p t*u t^2) t t' B). intros x _. apply (du _ _ _ _ _ _ _ H). intros x Hx. cbv beta. pose proof (pn x ltac:(lra)). apply Rmult_le_pos. lra. apply pow2_ge_0. Qed.
Lemma ug t : T<=t<=s -> u T<=u t. Proof. intros [A B]. apply uu; lra. Qed.
Lemma Lp0 t : T<=t<=s -> 0<=L t.
Proof. intro Ht. pose proof (pn t Ht). pose proof (zp t Ht). pose proof (wp t Ht). pose proof (r0 _ _ _ _ _ _ _ H t). unfold Serrage.L,La. assert (0<=r t*w t) by (apply Rmult_le_pos; lra). assert (0<=z t*-p t) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma Ld t : T<=t<=s -> L t<=L T.
Proof. intros [A B]. apply Ropp_le_cancel. apply (croit (fun t => -L t) (fun t => X t*u t*(u t-1+8*q t^3)) T t A).
 - intros x _. evar_last. apply (is_derive_opp L). apply (dL _ _ _ _ _ _ _ H). unfold opp; simpl. ring.
 - intros x Hx. cbv beta. pose proof (Xp x ltac:(lra)). pose proof (ug x ltac:(lra)). pose proof uT. assert (0<=q x^3) by (apply pow_le,Rlt_le,(q0 _ _ _ _ _ _ _ H)). apply Rmult_le_pos; [apply Rmult_le_pos|]; lra. Qed.
Lemma XT : X T = 0. Proof. unfold Serrage.X. rewrite zT. ring. Qed.
(* r^2 + c z^2 ne grandit pas *)
Lemma ecart t : T<=t<=s -> u T^2*(1+c*X t^2)<=u t^2.
Proof. intros [A B]. pose proof (ru _ _ _ _ _ _ _ H T) as E0. pose proof (ru _ _ _ _ _ _ _ H t) as E1. pose proof (r0 _ _ _ _ _ _ _ H t) as R0.
 assert (I: -(r T^2+c*z T^2)<=-(r t^2+c*z t^2)).
 { apply (croit (fun t => -(r t^2+c*z t^2)) (fun t => -(2*(r t*p t+c*(z t*w t)))) T t A).
   - intros x _. pose proof (dr _ _ _ _ _ _ _ H x) as D1. pose proof (dz _ _ _ _ _ _ _ H x) as D2. dv. ring.
   - intros x Hx. cbv beta. pose proof (Jn x ltac:(lra)). lra. }
 rewrite zT in I. rewrite (zX _ _ _ _ _ _ _ H t) in I. assert (I2: r t^2*(1+c*X t^2)<=r T^2) by lra. assert (P: 0<=(u T*u t)^2) by apply pow2_ge_0. pose proof (Rmult_le_compat_l _ _ _ P I2) as K.
 replace ((u T*u t)^2*(r t^2*(1+c*X t^2))) with (u T^2*(1+c*X t^2)*((r t*u t)*(r t*u t))) in K by ring. replace ((u T*u t)^2*r T^2) with (u t^2*((r T*u T)*(r T*u T))) in K by ring. rewrite E0,E1 in K. lra. Qed.
(* l'angle de la paire depuis le passage *)
Definition th t := RInt (fun v => u v^2) T t.
Lemma dth t : is_derive th t (u t^2).
Proof. assert (Cu: forall x, continuous (fun v => u v^2) x). { intro x. apply (ex_derive_continuous (fun v => u v^2)). pose proof (du _ _ _ _ _ _ _ H x) as D1. auto_derive. eexists; exact D1. }
 apply (is_derive_RInt (fun v => u v^2) th T t); auto. exists (mkposreal 1 Rlt_0_1). intros y _. apply (RInt_correct (V:=R_CompleteNormedModule)). apply (ex_RInt_continuous (V:=R_CompleteNormedModule)). intros. apply Cu. Qed.
Lemma th0 : th T = 0. Proof. unfold th. rewrite RInt_point. reflexivity. Qed.
Lemma thc t t' : t<=t' -> th t<=th t'. Proof. intro A. apply (croit th (fun t => u t^2) t t' A). intros x _. apply dth. intros. apply pow2_ge_0. Qed.
(* la paire fait moins d'un demi-tour *)
Lemma demi_tour : th s<=PI.
Proof. apply Rnot_lt_le. intro N. destruct (ivt th T s PI Ts) as [t1 [Ht1 E1]]. intros x _. apply (ex_derive_continuous th). eexists. apply dth. left. rewrite th0. pose proof PI_RGT_0. lra.
 set (W := fun t => -(u t-1-Fa m r k t)*sin (th t)+p t*cos (th t)).
 assert (Wc: -W T<=-W t1).
 { apply (croit (fun t => -W t) (fun t => 12*m*(q t^5*X t*L t*u t^2)*sin (th t)) T t1 (proj1 Ht1)).
   - intros x _. pose proof (du _ _ _ _ _ _ _ H x) as D1. pose proof (dp' m r p z u k (dp _ _ _ _ _ _ _ H) (st _ _ _ _ _ _ _ H) x) as D2. pose proof (dth x) as D3.
     assert (D4: is_derive (Fa m r k) x (-(12*m*(q x^5*X x*L x*u x^2)))). { evar_last. exact (derF q (fun _ => m) x _ (dq _ _ _ _ _ _ _ H x) (is_derive_const _ _)). cbv beta. ring. }
     unfold W. dv. ring.
   - intros x Hx. cbv beta. pose proof (Xp x ltac:(lra)). pose proof (Lp0 x ltac:(lra)). assert (0<=sin (th x)). { apply sin_ge_0. rewrite <- th0. apply thc. lra. rewrite <- E1. apply thc. lra. } assert (0<=q x^5) by (apply pow_le,Rlt_le,(q0 _ _ _ _ _ _ _ H)). pose proof (pow2_ge_0 (u x)). apply Rmult_le_pos; auto. apply Rmult_le_pos. lra. apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]; auto. }
 unfold W in Wc. rewrite th0,E1,sin_0,cos_0,sin_PI,cos_PI in Wc. pose proof (premier_passage m r p z w u k T m0 (dr _ _ _ _ _ _ _ H) (dp _ _ _ _ _ _ _ H) (dz _ _ _ _ _ _ _ H) (dw _ _ _ _ _ _ _ H) (du _ _ _ _ _ _ _ H) (dk _ _ _ _ _ _ _ H) (st _ _ _ _ _ _ _ H) zT zn Lu Lp Lz) as P. pose proof (pn t1 ltac:(lra)). lra. Qed.
(* il faut du temps pour que x grandisse *)
Lemma lent t : T<=t<=s -> X t<=L T*th t.
Proof. intros [A B]. assert (K: L T*th T-X T<=L T*th t-X t).
 { apply (croit (fun t => L T*th t-X t) (fun t => u t^2*(L T-L t)) T t A).
   - intros x _. evar_last. apply (is_derive_minus (fun t => L T*th t) X). apply (is_derive_scal th x (L T)). apply dth. apply (dX _ _ _ _ _ _ _ H). unfold minus,plus,opp; simpl. ring.
   - intros x Hx. cbv beta. pose proof (Ld x ltac:(lra)). apply Rmult_le_pos. apply pow2_ge_0. lra. }
 rewrite th0,XT in K. lra. Qed.
(* le debut de la sortie, tant que x <= sqrt 3, c'est-a-dire q >= 1/2 *)
Lemma e3_ : sqrt 3^2 = 3. Proof. replace (sqrt 3^2) with (sqrt 3*sqrt 3) by ring. apply sqrt_sqrt. lra. Qed.
Lemma s30 : 0<sqrt 3. Proof. apply sqrt_lt_R0. lra. Qed.
Lemma Xm t t' : T<=t<=t' -> t'<=s -> X t<=X t'.
Proof. intros [A B] C. apply (croit X _ t t' B (fun x _ => dX _ _ _ _ _ _ _ H x)). intros x Hx. cbv beta. apply Rmult_le_pos. apply pow2_ge_0. apply Lp0. lra. Qed.
Lemma q_pres t : T<=t<=s -> X t<=sqrt 3 -> 1/2<=q t<=1.
Proof. intros Ht Hx. split; [|apply (q1 _ _ _ _ _ _ _ H)]. pose proof (qx _ _ _ _ _ _ _ H t) as K. pose proof (q0 _ _ _ _ _ _ _ H t). pose proof (Xp t Ht). assert (X t^2<=3). { rewrite <- e3_. apply pow_incr. lra. }
 apply Rnot_lt_le. intro N. assert (q t*q t<1/2*(1/2)) by (apply Rmult_le_0_lt_compat; lra). assert (q t^2*(1+X t^2)<=q t^2*4) by (apply Rmult_le_compat_l; [apply pow2_ge_0|lra]). replace (q t^2) with (q t*q t) in * by ring. lra. Qed.
Lemma q_loin t : T<=t<=s -> sqrt 3<=X t -> 0<q t<=1/2.
Proof. intros Ht Hx. pose proof (qx _ _ _ _ _ _ _ H t) as K. pose proof (q0 _ _ _ _ _ _ _ H t). split; auto. pose proof s30. assert (3<=X t^2). { rewrite <- e3_. apply pow_incr. lra. }
 apply Rnot_lt_le. intro N. assert (1/2*(1/2)<q t*q t) by (apply Rmult_le_0_lt_compat; lra). assert (q t^2*4<=q t^2*(1+X t^2)) by (apply Rmult_le_compat_l; [apply pow2_ge_0|lra]). replace (q t^2) with (q t*q t) in * by ring. lra. Qed.
Notation j := (r T). Notation A := (L T^2).
Lemma jT : j*u T = 1 /\ 0<j<=1.
Proof. pose proof (ru _ _ _ _ _ _ _ H T) as E. pose proof (r0 _ _ _ _ _ _ _ H T) as R0. pose proof uT. split; auto. split; auto. apply Rnot_lt_le. intro N. assert (j*1<=j*u T) by (apply Rmult_le_compat_l; lra). lra. Qed.
Lemma qT_ : q T = 1. Proof. exact (qT m r p z w u k T H zT). Qed.
Lemma l0_ : 0<L T. Proof. apply (Lpos m r p z w u k T m0 H zT zn Lu Lp Lz). lra. Qed.
Lemma V_pres t : T<=t<=s -> X t<=sqrt 3 -> A<=V r p z w u k j t.
Proof. intros [Ha B] Hx. destruct jT as [J1 J2]. apply Rle_trans with (V r p z w u k j T). { unfold V. fold (L T) (X T) (q T). rewrite XT,qT_. lra. }
 apply (croit _ _ T t Ha (fun x _ => dV _ _ _ _ _ _ _ H j x)). intros x Hx'. cbv beta. pose proof (Xp x ltac:(lra)). pose proof (Lp0 x ltac:(lra)). pose proof (ug x ltac:(lra)). pose proof (Xm x t ltac:(lra) ltac:(lra)). pose proof (q_pres x ltac:(lra) ltac:(lra)) as Q. pose proof uT. assert ((1/2)^3<=q x^3) by (apply pow_incr; lra). assert (1<=j*u x) by (rewrite <- J1; apply Rmult_le_compat_l; lra).
 replace (2*X x*L x*u x*((1-j*u x)*(1-8*q x^3))) with (2*(X x*L x*u x)*((j*u x-1)*(8*q x^3-1))) by ring. assert (0<=X x*L x*u x) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). apply Rmult_le_pos. lra. apply Rmult_le_pos; lra. Qed.
Lemma XQ t : X t^2 = /q t^2-1.
Proof. pose proof (qx _ _ _ _ _ _ _ H t) as K. pose proof (q0 _ _ _ _ _ _ _ H t) as Q0. apply Rmult_eq_reg_l with (q t^2). 2: { apply pow_nonzero. lra. } replace (q t^2*(/q t^2-1)) with (1-q t^2) by (field; lra). lra. Qed.
Lemma L_pres t : T<=t<=s -> X t<=sqrt 3 -> A<=L t^2+16*(1-q t).
Proof. intros Ht Hx. pose proof (V_pres t Ht Hx) as K. pose proof (n3 (q t) (q_pres t Ht Hx)) as N. rewrite <- XQ in N. destruct jT as [_ J]. unfold V in K. fold (L t) (X t) (q t) in K. assert (0<=(1-j)*(16*(1-q t)-X t^2)) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma QS t : q t^2*SS t = 1+L t^2*q t^2.
Proof. pose proof (qx _ _ _ _ _ _ _ H t) as K. unfold S. fold (X t) (L t). replace (q t^2*(1+X t^2+L t^2)) with (q t^2*(1+X t^2)+L t^2*q t^2) by ring. rewrite K. ring. Qed.
Notation lam := (21/20*j/L T^3).
Lemma perte1 t : T<=t<=s -> X t<=sqrt 3 -> Psi m r p z w u k T<=Psi m r p z w u k t+2*lam.
Proof. intros [Ha B] Hx. pose proof l0_ as l0. destruct jT as [J1 J2]. assert (l3: 0<L T^3) by now apply pow_lt. assert (lam0: 0<lam). { apply Rdiv_lt_0_compat; auto. lra. }
 set (G := fun t => Psi m r p z w u k t+lam*(5-4*q t^2-/q t)). apply Rle_trans with (G T). { unfold G. rewrite qT_. right. field. lra. } apply Rle_trans with (G t). 2: { unfold G. pose proof (n2 (q t) (q0 _ _ _ _ _ _ _ H t)) as N. assert (lam*(5-4*q t^2-/q t)<=lam*2) by (apply Rmult_le_compat_l; lra). lra. }
 apply (croit G (fun t => X t*u t*q t*(8*q t^3-1)*((SS t-2*L t^2)/SS t^2+lam*(L t*u t))) T t Ha).
 - intros x _. pose proof (dPsi _ _ _ _ _ _ _ H m0 x) as D1. pose proof (dq _ _ _ _ _ _ _ H x) as D2. pose proof (q0 _ _ _ _ _ _ _ H x) as Q0. pose proof (S1 r p z w u x) as s1. unfold G. dv. lra. field. repeat split; lra.
 - intros x Hx'. cbv beta. pose proof (Xp x ltac:(lra)) as x0. pose proof (Lp0 x ltac:(lra)) as lx. pose proof (ug x ltac:(lra)) as ux. pose proof uT as u1. pose proof (Xm x t ltac:(lra) ltac:(lra)) as xt. pose proof (q_pres x ltac:(lra) ltac:(lra)) as Q. pose proof (L_pres x ltac:(lra) ltac:(lra)) as LA. pose proof (S1 r p z w u x) as s1. pose proof (QS x) as EQ.
   assert ((1/2)^3<=q x^3) by (apply pow_incr; lra). apply Rmult_le_pos. apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]; lra.
   pose proof (n1 (L x) (q x) (L T) lx Q (Rlt_le _ _ l0) LA) as K. assert (sp: 0<SS x^2) by (apply pow_lt; lra). assert (qp: 0<q x^4) by (apply pow_lt; lra).
   assert (K2: L T^3*(2*L x^2-SS x)<=21/20*(L x*SS x^2)). { apply Rmult_le_reg_r with (q x^4); auto. replace (L T^3*(2*L x^2-SS x)*q x^4) with (L T^3*(2*(L x^2*q x^2)-q x^2*SS x)*q x^2) by ring. replace (21/20*(L x*SS x^2)*q x^4) with (21/20*(L x*(q x^2*SS x)^2)) by ring. rewrite EQ. replace (2*(L x^2*q x^2)-(1+L x^2*q x^2)) with (L x^2*q x^2-1) by ring. replace (1+L x^2*q x^2) with (L x^2*q x^2+1) by ring. exact K. }
   assert (K3: 21/20*L x/L T^3<=lam*(L x*u x)). { replace (lam*(L x*u x)) with (21/20*L x/L T^3*(j*u x)) by (field; lra). rewrite <- (Rmult_1_r (21/20*L x/L T^3)) at 1. apply Rmult_le_compat_l. apply Rmult_le_pos; [lra|now apply Rlt_le,Rinv_0_lt_compat]. rewrite <- J1. apply Rmult_le_compat_l; lra. }
   assert (K4: -(21/20*L x/L T^3)<=(SS x-2*L x^2)/SS x^2). { apply Rmult_le_reg_r with (L T^3*SS x^2). now apply Rmult_lt_0_compat. replace (-(21/20*L x/L T^3)*(L T^3*SS x^2)) with (-(21/20*(L x*SS x^2))) by (field; lra). replace ((SS x-2*L x^2)/SS x^2*(L T^3*SS x^2)) with (-(L T^3*(2*L x^2-SS x))) by (field; lra). lra. } lra. Qed.
(* la suite de la sortie, quand x >= sqrt 3 *)
Notation B := (Rmax 12 (L T^2-4)). Notation y := (1+c*(B/2-1)). Notation u1' := (u T*sqrt y).
Lemma i2_ : 11+5*j<=A. Proof. exact (i2 m r p z w u k T m0 H zT zn Lu Lp Lz). Qed.
Lemma B12 : 12<=B. Proof. apply Rmax_l. Qed.
Lemma y1_ : 1<=y. Proof. pose proof B12. pose proof c0. assert (0<=c*(B/2-1)) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma sy : 1<=sqrt y /\ sqrt y*sqrt y = y. Proof. pose proof y1_. split. apply Rle_trans with (sqrt 1). rewrite sqrt_1. lra. apply sqrt_le_1_alt. lra. apply sqrt_sqrt. lra. Qed.
Lemma S_loin t1 t : T<=t1 -> X t1 = sqrt 3 -> t1<=t<=s -> B<=SS t.
Proof. intros Ht1 E1 [Ha Hb]. apply Rle_trans with (SS t1).
 - pose proof (V_pres t1 ltac:(lra) ltac:(lra)) as K. assert (Q: q t1 = 1/2). { pose proof (q_pres t1 ltac:(lra) ltac:(lra)). pose proof (q_loin t1 ltac:(lra) ltac:(lra)). lra. } unfold V in K. fold (L t1) (X t1) (q t1) in K. rewrite Q,E1,e3_ in K. unfold S. fold (X t1) (L t1). rewrite E1,e3_. pose proof i2_ as I2. destruct jT as [_ J]. apply Rmax_lub; lra.
 - apply (croit SS _ t1 t Ha (fun x _ => dS _ _ _ _ _ _ _ H x)). intros x Hx. cbv beta. pose proof (Xp x ltac:(lra)). pose proof (Lp0 x ltac:(lra)). pose proof (ug x ltac:(lra)). pose proof uT. pose proof (Xm t1 x ltac:(lra) ltac:(lra)). destruct (q_loin x ltac:(lra) ltac:(lra)) as [Q0 Q1]. assert (q x^3<=(1/2)^3) by (apply pow_incr; lra).
   apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]; lra. Qed.
Lemma perte2 t1 : T<=t1<=s -> X t1 = sqrt 3 -> Psi m r p z w u k t1+th t1/(u1'*B)<=Psi m r p z w u k s+th s/(u1'*B).
Proof. intros [Ha Hb] E1. pose proof B12 as b0. destruct sy as [Y1 Y2]. pose proof uT as uT1. assert (u10: 0<u1') by (apply Rmult_lt_0_compat; lra). assert (ub: 0<u1'*B) by (apply Rmult_lt_0_compat; lra).
 apply (croit (fun t => Psi m r p z w u k t+th t/(u1'*B)) (fun t => X t*u t*q t*(8*q t^3-1)*(SS t-2*L t^2)/SS t^2+u t^2/(u1'*B)) t1 s Hb).
 - intros x _. evar_last. apply (is_derive_plus (Psi m r p z w u k) (fun t => th t/(u1'*B))). apply (dPsi _ _ _ _ _ _ _ H m0). unfold Rdiv. apply (is_derive_scal_l th x (u x^2) (/(u1'*B))). apply dth. unfold plus,scal; simpl; unfold mult; simpl. reflexivity.
 - intros x Hx. cbv beta. pose proof (Xp x ltac:(lra)) as x0. pose proof (Lp0 x ltac:(lra)) as lx. pose proof (ug x ltac:(lra)) as ux. pose proof (Xm t1 x ltac:(lra) ltac:(lra)). destruct (q_loin x ltac:(lra) ltac:(lra)) as [Q0 Q1]. assert (Q3: q x^3<=(1/2)^3) by (apply pow_incr; lra). assert (Q4: 0<=q x^3) by (apply pow_le; lra). pose proof (S_loin t1 x Ha E1 ltac:(lra)) as Sx. assert (S0: 0<SS x^2) by (apply pow_lt; lra).
   assert (e0: 0<=X x*u x*q x*(1-8*q x^3)) by (apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]; lra).
   replace (X x*u x*q x*(8*q x^3-1)*(SS x-2*L x^2)/SS x^2) with (-(X x*u x*q x*(1-8*q x^3))*((SS x-2*L x^2)/SS x^2)) by (field; lra).
   destruct (Rle_dec (SS x-2*L x^2) 0) as [G|G].
   + assert (0<=u x^2/(u1'*B)) by (apply Rmult_le_pos; [apply pow2_ge_0|now apply Rlt_le,Rinv_0_lt_compat]). assert (0<=(X x*u x*q x*(1-8*q x^3))*((2*L x^2-SS x)*/SS x^2)). { apply Rmult_le_pos; auto. apply Rmult_le_pos. lra. now apply Rlt_le,Rinv_0_lt_compat. } unfold Rdiv at 1. lra.
   + apply Rnot_le_lt in G. (* x^2 >= S/2 - 1 : la paire s'est resserree *)
     assert (Xh: B/2-1<=X x^2). { unfold S in Sx,G. fold (X x) (L x) in Sx,G. lra. }
     assert (U1: u1'<=u x). { apply sqr_le. lra. apply Rle_trans with (u T^2*(1+c*X x^2)); [|apply ecart; lra]. replace (u1'^2) with (u T^2*(sqrt y*sqrt y)) by ring. rewrite Y2. apply Rmult_le_compat_l. apply pow2_ge_0. pose proof c0 as C. assert (c*(B/2-1)<=c*X x^2) by (apply Rmult_le_compat_l; lra). lra. }
     assert (XQ1: X x*q x<=1). { apply sqr_le. lra. pose proof (qx _ _ _ _ _ _ _ H x) as K. pose proof (pow2_ge_0 (q x)). replace ((X x*q x)^2) with (q x^2*(1+X x^2)-q x^2) by ring. fold (X x) (q x) in K. rewrite K. lra. }
     assert (P1: X x*u x*q x*(1-8*q x^3)<=u x). { replace (X x*u x*q x*(1-8*q x^3)) with (u x*((X x*q x)*(1-8*q x^3))) by ring. rewrite <- (Rmult_1_r (u x)) at 2. apply Rmult_le_compat_l. lra. rewrite <- (Rmult_1_r 1). apply Rmult_le_compat; try lra. apply Rmult_le_pos; lra. }
     assert (P2: (SS x-2*L x^2)/SS x^2<=/B). { apply Rle_trans with (SS x/SS x^2). apply Rmult_le_compat_r. now apply Rlt_le,Rinv_0_lt_compat. pose proof (pow2_ge_0 (L x)). lra. replace (SS x/SS x^2) with (/SS x) by (field; lra). apply Rinv_le_contravar; lra. }
     assert (P3: 0<=(SS x-2*L x^2)/SS x^2) by (apply Rmult_le_pos; [lra|now apply Rlt_le,Rinv_0_lt_compat]).
     assert (P4: X x*u x*q x*(1-8*q x^3)*((SS x-2*L x^2)/SS x^2)<=u x*/B) by (apply Rmult_le_compat; auto).
     assert (P5: u x*/B<=u x^2/(u1'*B)). { apply Rmult_le_reg_r with (u1'*B); auto. replace (u x*/B*(u1'*B)) with (u x*u1') by (field; lra). replace (u x^2/(u1'*B)*(u1'*B)) with (u x*u x) by (field; lra). apply Rmult_le_compat_l; lra. } lra. Qed.
Theorem pas_d_arret : False.
Proof. pose proof l0_ as l0. destruct jT as [J1 J2]. pose proof uT as uT1. pose proof B12 as b0. destruct sy as [Y1 Y2]. pose proof i2_ as I2. pose proof (i1 m r p z w u k T m0 H zT zn Lu Lp Lz) as I1. pose proof s30 as s3.
 pose proof (wL _ _ _ _ _ _ _ H T) as W. fold (X T) (L T) in W. rewrite XT in W. assert (WT: w T = u T*L T) by lra.
 assert (K1: 16+4*m<=u T*L T^2). { fold (L T) in I1. rewrite WT in I1. lra. }
 assert (K2: 11*u T+5<=u T*L T^2). { assert (u T*(11+5*j)<=u T*A) by (apply Rmult_le_compat_l; lra). lra. }
 pose proof (comparaison m (L T) (u T) m0 l0 uT1 K1 K2) as C. assert (l3: 0<L T^3) by now apply pow_lt.
 assert (PT: Psi m r p z w u k T = u T*L T/(8+4*m)-L T/(1+L T^2)). { unfold Psi,S. fold (X T) (L T) (q T). rewrite XT,qT_,WT. f_equal. replace (1+0^2+L T^2) with (1+L T^2) by ring. now rewrite Rmult_1_r. }
 assert (Ps: Psi m r p z w u k s<=0). { unfold Psi. rewrite ws. pose proof (S1 r p z w u s). pose proof (Lp0 s ltac:(lra)). pose proof (q0 _ _ _ _ _ _ _ H s). assert (0<=L s*q s*/SS s) by (apply Rmult_le_pos; [apply Rmult_le_pos; lra|apply Rlt_le,Rinv_0_lt_compat; lra]). unfold Rdiv in *. lra. }
 assert (El: 2*lam = 21/10/(u T*L T^3)). { replace j with (/u T). field. split; lra. apply Rmult_eq_reg_r with (u T); [|lra]. rewrite Rinv_l by lra. lra. }
 assert (ub: 0<u1'*B) by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra|lra]). rewrite <- PT in C. rewrite <- El in C.
 destruct (Rle_dec (X s) (sqrt 3)) as [G|G].
 - pose proof (perte1 s ltac:(lra) G) as Q. assert (0<=(PI-sqrt 3/L T)/(u1'*B)); [|lra]. apply Rmult_le_pos; [|now apply Rlt_le,Rinv_0_lt_compat]. assert (3<L T) by (apply sqr_lt; lra). assert (sqrt 3<=3) by (apply sqr_le; [lra|rewrite e3_; lra]). assert (sqrt 3/L T<=1). { apply Rmult_le_reg_r with (L T); auto. replace (sqrt 3/L T*L T) with (sqrt 3) by (field; lra). lra. } pose proof PI2_3_2. lra.
 - apply Rnot_le_lt in G. destruct (ivt X T s (sqrt 3) Ts) as [t1 [Ht1 E1]]. intros x _. apply (ex_derive_continuous X). eexists. apply (dX _ _ _ _ _ _ _ H). left. rewrite XT. lra.
   pose proof (perte1 t1 Ht1 ltac:(lra)) as Q1. pose proof (perte2 t1 Ht1 E1) as Q2. pose proof demi_tour as Q3. pose proof (lent t1 Ht1) as Q4. rewrite E1 in Q4.
   assert (Q5: sqrt 3/L T<=th t1). { apply Rmult_le_reg_r with (L T); auto. replace (sqrt 3/L T*L T) with (sqrt 3) by (field; lra). lra. }
   assert (Q6: (th s-th t1)/(u1'*B)<=(PI-sqrt 3/L T)/(u1'*B)) by (apply Rmult_le_compat_r; [now apply Rlt_le,Rinv_0_lt_compat|lra]). unfold Rdiv at 1 in Q6. unfold Rdiv at 1 2 in Q2. lra. Qed.
End Sor.
