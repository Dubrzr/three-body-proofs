(* Trois corps : 1, 2, 3, de masses m1, m2, m3. a va de 2 a 1, b va de 2 a 3 ; w = a', u = b'. L'attraction est multipliee par eps, petit.
   Au depart : b = -P et b' = P (a un petit decalage pres), a = W et a' = W. Sans attraction, 3 et 2 se toucheraient au temps 1, et 1 et 2 se seraient touches au temps -1.
   Ici la position de depart de a est quelconque (voisine de W), et l'on peut s'arreter a un temps fini : c'est ce qu'il faut pour enchainer plusieurs rencontres.
   On montre que 3 et 2 devient l'un l'autre d'un angle qu'on sait calculer, que 1 n'en est presque pas derange, et que les trois corps s'eloignent ensuite pour toujours. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep. Open Scope R_scope.
Section P.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Definition Mb := m2+m3. Definition M := m1+m2+m3. Definition nu := m3/Mb.
Lemma mas : 0<Mb /\ 0<M /\ 0<nu<1 /\ nu*Mb = m3.
Proof. unfold nu,Mb,M. assert (0<m2+m3) by lra. repeat split; try lra. apply Rdiv_lt_0_compat; lra. apply Rmult_lt_reg_r with (m2+m3); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. field. lra. Qed.
Variables D V p0 B : R. Hypotheses (HD : 0<D) (HV : 1<=V) (Hp0 : 0<p0) (HB : 0<=B).
Variables eps dl : R. Hypotheses (He : 0<eps) (Hd : 0<dl<=1/2) (Hed : eps<=dl^4).
Definition G := 2*M/D^2.
Hypotheses (HeB : dl*B<=1) (HeG : dl*G<=1).
Lemma G0 : 0<=G. Proof. pose proof mas. unfold G. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. now apply pow_lt. Qed.
Lemma ed : eps<=dl /\ eps<=1 /\ eps<=dl^2 /\ eps*B<=1 /\ eps*G<=1.
Proof. pose proof (dl4 dl Hd) as [d1 [d2 [d3 [d4 d5]]]]. pose proof G0 as g0. repeat split; try lra. apply Rle_trans with (dl*B); auto. apply Rmult_le_compat_r; lra. apply Rle_trans with (dl*G); auto. apply Rmult_le_compat_r; lra. Qed.
Variables P1 P2 W1 W2 x01 x02 be T0 : R.
Hypotheses (HP1 : Rabs P1<=V) (HP2 : Rabs P2<=V) (HW1 : Rabs W1<=V) (HW2 : Rabs W2<=V) (Hx1 : Rabs x01<=V) (Hx2 : Rabs x02<=V) (Hbe : Rabs be<=B) (Hp : p0<=p P1 P2).
Variables a1 a2 b1 b2 w1 w2 u1 u2 : R->R.
Definition ra t := nr (a1 t) (a2 t). Definition rb t := nr (b1 t) (b2 t). Definition rs t := nr (a1 t-b1 t) (a2 t-b2 t).
Hypothesis Pos : forall t, 0<=t<T0 -> 0<ra t /\ 0<rb t /\ 0<rs t.
Hypotheses (Da1 : forall t, 0<=t<T0 -> is_derive a1 t (w1 t)) (Da2 : forall t, 0<=t<T0 -> is_derive a2 t (w2 t))
 (Db1 : forall t, 0<=t<T0 -> is_derive b1 t (u1 t)) (Db2 : forall t, 0<=t<T0 -> is_derive b2 t (u2 t)).
Hypotheses (Dw1 : forall t, 0<=t<T0 -> is_derive w1 t (eps*(-(m1+m2)*(a1 t/ra t^3)-m3*((a1 t-b1 t)/rs t^3)-m3*(b1 t/rb t^3))))
 (Dw2 : forall t, 0<=t<T0 -> is_derive w2 t (eps*(-(m1+m2)*(a2 t/ra t^3)-m3*((a2 t-b2 t)/rs t^3)-m3*(b2 t/rb t^3)))).
Definition g1_ t := m1*((a1 t-b1 t)/rs t^3)-m1*(a1 t/ra t^3). Definition g2_ t := m1*((a2 t-b2 t)/rs t^3)-m1*(a2 t/ra t^3).
Hypotheses (Du1 : forall t, 0<=t<T0 -> is_derive u1 t (eps*(-Mb*(b1 t/rb t^3)+g1_ t))) (Du2 : forall t, 0<=t<T0 -> is_derive u2 t (eps*(-Mb*(b2 t/rb t^3)+g2_ t))).
Hypotheses (Ia1 : a1 0 = x01) (Ia2 : a2 0 = x02) (Iw1 : w1 0 = W1) (Iw2 : w2 0 = W2)
 (Ib1 : b1 0 = -P1-eps*be*P2) (Ib2 : b2 0 = -P2+eps*be*P1) (Iu1 : u1 0 = P1) (Iu2 : u2 0 = P2).
Definition c1 t := a1 t-nu*b1 t. Definition c2 t := a2 t-nu*b2 t. Definition z1 t := w1 t-nu*u1 t. Definition z2 t := w2 t-nu*u2 t.
Definition q := m1*Mb^2/(M*m2*m3). Definition kA := m1*Mb/m3. Definition kS := m1*Mb/m2.
Lemma dz t : 0<=t<T0 -> is_derive z1 t (eps*(-(m1+m2-nu*m1)*(a1 t/ra t^3)-(m3+nu*m1)*((a1 t-b1 t)/rs t^3))) /\ is_derive z2 t (eps*(-(m1+m2-nu*m1)*(a2 t/ra t^3)-(m3+nu*m1)*((a2 t-b2 t)/rs t^3))).
Proof. intro Ht. pose proof mas as [_ [_ [_ n]]]. split.
 - replace (eps*(-(m1+m2-nu*m1)*(a1 t/ra t^3)-(m3+nu*m1)*((a1 t-b1 t)/rs t^3))) with (eps*(-(m1+m2)*(a1 t/ra t^3)-m3*((a1 t-b1 t)/rs t^3)-m3*(b1 t/rb t^3))-nu*(eps*(-Mb*(b1 t/rb t^3)+g1_ t))) by (unfold g1_; rewrite <- n; ring).
   apply (is_derive_minus w1 (fun t => nu*u1 t)); auto. apply (is_derive_scal u1 t nu); auto.
 - replace (eps*(-(m1+m2-nu*m1)*(a2 t/ra t^3)-(m3+nu*m1)*((a2 t-b2 t)/rs t^3))) with (eps*(-(m1+m2)*(a2 t/ra t^3)-m3*((a2 t-b2 t)/rs t^3)-m3*(b2 t/rb t^3))-nu*(eps*(-Mb*(b2 t/rb t^3)+g2_ t))) by (unfold g2_; rewrite <- n; ring).
   apply (is_derive_minus w2 (fun t => nu*u2 t)); auto. apply (is_derive_scal u2 t nu); auto. Qed.
Lemma dc t : 0<=t<T0 -> is_derive c1 t (z1 t) /\ is_derive c2 t (z2 t).
Proof. intro Ht. split. apply (is_derive_minus a1 (fun t => nu*b1 t)); auto. apply (is_derive_scal b1 t nu); auto. apply (is_derive_minus a2 (fun t => nu*b2 t)); auto. apply (is_derive_scal b2 t nu); auto. Qed.
(* l'energie totale (divisee par la masse reduite de la paire 2-3) ne change pas *)
Definition Et t := (u1 t^2+u2 t^2)/2-eps*Mb/rb t+q*(z1 t^2+z2 t^2)/2-(eps*kA/ra t+eps*kS/rs t).
Lemma dEt t : 0<=t<T0 -> is_derive Et t 0.
Proof. intro Ht. destruct (Pos t Ht) as [Ra [Rb Rs]]. destruct (dz t Ht) as [Z1_ Z2_]. set (A1_ := a1 t/ra t^3) in *. set (A2_ := a2 t/ra t^3) in *. set (S1_ := (a1 t-b1 t)/rs t^3) in *. set (S2_ := (a2 t-b2 t)/rs t^3) in *. set (B1_ := b1 t/rb t^3). set (B2_ := b2 t/rb t^3).
 pose proof (Du1 t Ht) as U1. pose proof (Du2 t Ht) as U2. fold B1_ in U1. fold B2_ in U2. unfold g1_ in U1. unfold g2_ in U2. fold A1_ S1_ in U1. fold A2_ S2_ in U2.
 pose proof (dinr b1 b2 (eps*Mb) t _ _ (Db1 t Ht) (Db2 t Ht) Rb) as E1. pose proof (dinr a1 a2 (eps*kA) t _ _ (Da1 t Ht) (Da2 t Ht) Ra) as E2.
 assert (Ds1: is_derive (fun t => a1 t-b1 t) t (w1 t-u1 t)) by (apply (is_derive_minus a1 b1); auto). assert (Ds2: is_derive (fun t => a2 t-b2 t) t (w2 t-u2 t)) by (apply (is_derive_minus a2 b2); auto).
 pose proof (dinr _ _ (eps*kS) t _ _ Ds1 Ds2 Rs) as E3. fold (rb t) in E1. fold (ra t) in E2. fold (rs t) in E3.
 pose proof (dcar u1 t _ U1) as F1. pose proof (dcar u2 t _ U2) as F2. pose proof (dcar z1 t _ Z1_) as F3. pose proof (dcar z2 t _ Z2_) as F4.
 assert (J1: is_derive (fun t => (u1 t^2+u2 t^2)*/2) t ((2*u1 t*(eps*(-Mb*B1_+(m1*S1_-m1*A1_)))+2*u2 t*(eps*(-Mb*B2_+(m1*S2_-m1*A2_))))*/2)).
 { apply (is_derive_ext (fun t => /2*(u1 t^2+u2 t^2))). intro s. eqR. ring. rewrite Rmult_comm. apply (is_derive_scal (fun t => u1 t^2+u2 t^2)). now apply (is_derive_plus (fun t => u1 t^2) (fun t => u2 t^2)). }
 assert (J2: is_derive (fun t => q*/2*(z1 t^2+z2 t^2)) t (q*/2*(2*z1 t*(eps*(-(m1+m2-nu*m1)*A1_-(m3+nu*m1)*S1_))+2*z2 t*(eps*(-(m1+m2-nu*m1)*A2_-(m3+nu*m1)*S2_))))).
 { apply (is_derive_scal (fun t => z1 t^2+z2 t^2)). now apply (is_derive_plus (fun t => z1 t^2) (fun t => z2 t^2)). }
 apply (is_derive_ext (fun t => (u1 t^2+u2 t^2)*/2-eps*Mb/rb t+q*/2*(z1 t^2+z2 t^2)-(eps*kA/ra t+eps*kS/rs t))). { intro s. eqR. unfold Et,Rdiv. ring. }
 replace 0 with ((2*u1 t*(eps*(-Mb*B1_+(m1*S1_-m1*A1_)))+2*u2 t*(eps*(-Mb*B2_+(m1*S2_-m1*A2_))))*/2--(eps*Mb*(b1 t*u1 t+b2 t*u2 t)/rb t^3)+q*/2*(2*z1 t*(eps*(-(m1+m2-nu*m1)*A1_-(m3+nu*m1)*S1_))+2*z2 t*(eps*(-(m1+m2-nu*m1)*A2_-(m3+nu*m1)*S2_)))-(-(eps*kA*(a1 t*w1 t+a2 t*w2 t)/ra t^3)+-(eps*kS*((a1 t-b1 t)*(w1 t-u1 t)+(a2 t-b2 t)*(w2 t-u2 t))/rs t^3))).
 2: { replace (eps*Mb*(b1 t*u1 t+b2 t*u2 t)/rb t^3) with (eps*Mb*(B1_*u1 t+B2_*u2 t)) by (unfold B1_,B2_; field; lra). replace (eps*kA*(a1 t*w1 t+a2 t*w2 t)/ra t^3) with (eps*kA*(A1_*w1 t+A2_*w2 t)) by (unfold A1_,A2_; field; lra).
   replace (eps*kS*((a1 t-b1 t)*(w1 t-u1 t)+(a2 t-b2 t)*(w2 t-u2 t))/rs t^3) with (eps*kS*(S1_*(w1 t-u1 t)+S2_*(w2 t-u2 t))) by (unfold S1_,S2_; field; lra). unfold z1,z2,q,kA,kS,nu,M,Mb. field. repeat split; lra. }
 apply (is_derive_minus (fun t => (u1 t^2+u2 t^2)*/2-eps*Mb/rb t+q*/2*(z1 t^2+z2 t^2)) (fun t => eps*kA/ra t+eps*kS/rs t)). 2: now apply (is_derive_plus (fun t => eps*kA/ra t) (fun t => eps*kS/rs t)).
 apply (is_derive_plus (fun t => (u1 t^2+u2 t^2)*/2-eps*Mb/rb t) (fun t => q*/2*(z1 t^2+z2 t^2))); auto. now apply (is_derive_minus (fun t => (u1 t^2+u2 t^2)*/2) (fun t => eps*Mb/rb t)). Qed.
Lemma Et0 t : 0<=t<T0 -> Et t = Et 0.
Proof. intro Ht. assert (A: Rabs (Et t-Et 0)<=0*(t-0)). { apply (acca Et (fun _ => 0)). lra. intros s Hs. apply dEt. lra. intros. rewrite Rabs_R0. lra. } apply ab_ in A. lra. Qed.
Definition E2 := Mb/p0+q*G*(4*V+1)+(kA+kS)/D.
Lemma qk : 0<q /\ 0<kA /\ 0<kS /\ 0<=E2.
Proof. pose proof mas as [mb [mm _]]. pose proof G0. assert (0<q) by (unfold q; apply Rdiv_lt_0_compat; [apply Rmult_lt_0_compat; nra|repeat apply Rmult_lt_0_compat; auto]). assert (0<kA) by (unfold kA; apply Rdiv_lt_0_compat; [nra|auto]). assert (0<kS) by (unfold kS; apply Rdiv_lt_0_compat; [nra|auto]). repeat split; auto.
 unfold E2. assert (0<Mb/p0) by now apply Rdiv_lt_0_compat. assert (0<=q*G*(4*V+1)) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). assert (0<(kA+kS)/D) by (apply Rdiv_lt_0_compat; lra). lra. Qed.
(* tant que 1 reste loin des deux autres, jusqu'au temps T *)
Section H.
Variable T : R. Hypothesis HT : 0<=T<T0.
Hypothesis Loin : forall t, 0<=t<=T -> D*(1+t)<=ra t /\ D*(1+t)<=rs t.
Lemma noy t : 0<=t<=T -> Rabs (a1 t/ra t^3)<=/(D*(1+t))^2 /\ Rabs (a2 t/ra t^3)<=/(D*(1+t))^2 /\ Rabs ((a1 t-b1 t)/rs t^3)<=/(D*(1+t))^2 /\ Rabs ((a2 t-b2 t)/rs t^3)<=/(D*(1+t))^2.
Proof. intro Ht. destruct (Loin t Ht) as [L1 L2]. assert (0<D*(1+t)) by (apply Rmult_lt_0_compat; lra). destruct (kern _ _ _ H L1). destruct (kern _ _ _ H L2). repeat split; auto. Qed.
Lemma Gd t : 0<=t -> G/(1+t)^2 = 2*M*/(D*(1+t))^2. Proof. intro Ht. unfold G. field. lra. Qed.
Lemma gb t : 0<=t<=T -> Rabs (g1_ t)<=G/(1+t)^2 /\ Rabs (g2_ t)<=G/(1+t)^2.
Proof. intro Ht. destruct (noy t Ht) as [N1 [N2 [N3 N4]]]. pose proof mas as [_ [mm _]]. rewrite (Gd t) by lra. assert (m1<=M) by (unfold M; lra). assert (I0: 0</(D*(1+t))^2) by (apply Rinv_0_lt_compat; apply pow_lt; apply Rmult_lt_0_compat; lra).
 assert (Z: forall x y, Rabs x<=/(D*(1+t))^2 -> Rabs y<=/(D*(1+t))^2 -> Rabs (m1*x-m1*y)<=2*M*/(D*(1+t))^2). { intros x y Hx Hy. replace (2*M*/(D*(1+t))^2) with (M*/(D*(1+t))^2+M*/(D*(1+t))^2) by ring. replace (m1*x-m1*y) with (m1*x+-m1*y) by ring. apply ab2; apply abm; auto. rewrite Rabs_right; lra. rewrite Rabs_Ropp,Rabs_right; lra. } split; apply Z; auto. Qed.
Lemma zb t : 0<=t<=T -> Rabs (eps*(-(m1+m2-nu*m1)*(a1 t/ra t^3)-(m3+nu*m1)*((a1 t-b1 t)/rs t^3)))<=eps*G/(1+t)^2 /\ Rabs (eps*(-(m1+m2-nu*m1)*(a2 t/ra t^3)-(m3+nu*m1)*((a2 t-b2 t)/rs t^3)))<=eps*G/(1+t)^2.
Proof. intro Ht. destruct (noy t Ht) as [N1 [N2 [N3 N4]]]. pose proof mas as [_ [mm [n _]]]. replace (eps*G/(1+t)^2) with (eps*(G/(1+t)^2)) by (unfold Rdiv; ring). rewrite (Gd t) by lra. assert (I0: 0</(D*(1+t))^2) by (apply Rinv_0_lt_compat; apply pow_lt; apply Rmult_lt_0_compat; lra). assert (0<nu*m1<m1) by nra.
 assert (Z: forall x y, Rabs x<=/(D*(1+t))^2 -> Rabs y<=/(D*(1+t))^2 -> Rabs (eps*(-(m1+m2-nu*m1)*x-(m3+nu*m1)*y))<=eps*(2*M*/(D*(1+t))^2)).
 { intros x y Hx Hy. rewrite Rabs_mult,(Rabs_right eps) by lra. apply Rmult_le_compat_l. lra. apply Rle_trans with ((m1+m2-nu*m1)*/(D*(1+t))^2+(m3+nu*m1)*/(D*(1+t))^2). replace (-(m1+m2-nu*m1)*x-(m3+nu*m1)*y) with (-(m1+m2-nu*m1)*x+-(m3+nu*m1)*y) by ring. apply ab2; apply abm; auto; rewrite Rabs_Ropp,Rabs_right; lra. unfold M. nra. } split; apply Z; auto. Qed.
Lemma z_s s t : 0<=s<=t -> t<=T -> Rabs (z1 t-z1 s)<=eps*G/(1+s) /\ Rabs (z2 t-z2 s)<=eps*G/(1+s).
Proof. intros Hs Ht. pose proof G0 as g0. assert (Dg: forall a, s<=a<=t -> is_derive (fun a => -(eps*G/(1+a))) a (eps*G/(1+a)^2)). { intros a Ha. auto_derive. lra. field. lra. }
 assert (Fi: -(eps*G/(1+t)) - -(eps*G/(1+s))<=eps*G/(1+s)). { assert (0<=eps*G/(1+t)). { apply Rmult_le_pos. apply Rmult_le_pos; lra. apply Rlt_le,Rinv_0_lt_compat; lra. } lra. } split; (eapply Rle_trans; [|exact Fi]).
 - apply (accg z1 (fun t => eps*(-(m1+m2-nu*m1)*(a1 t/ra t^3)-(m3+nu*m1)*((a1 t-b1 t)/rs t^3))) (fun a => -(eps*G/(1+a))) (fun a => eps*G/(1+a)^2)); auto. lra. intros a Ha; apply dz; lra. intros a Ha; apply zb; lra.
 - apply (accg z2 (fun t => eps*(-(m1+m2-nu*m1)*(a2 t/ra t^3)-(m3+nu*m1)*((a2 t-b2 t)/rs t^3))) (fun a => -(eps*G/(1+a))) (fun a => eps*G/(1+a)^2)); auto. lra. intros a Ha; apply dz; lra. intros a Ha; apply zb; lra. Qed.
Lemma z_0 t : 0<=t<=T -> Rabs (z1 t-z1 0)<=eps*G /\ Rabs (z2 t-z2 0)<=eps*G.
Proof. intro Ht. destruct (z_s 0 t ltac:(lra) ltac:(lra)) as [A1 A2]. replace (eps*G/(1+0)) with (eps*G) in * by field. auto. Qed.
Lemma z0v : z1 0 = W1-nu*P1 /\ z2 0 = W2-nu*P2 /\ Rabs (z1 0)<=2*V /\ Rabs (z2 0)<=2*V.
Proof. pose proof mas as [_ [_ [n _]]]. unfold z1,z2. rewrite Iw1,Iw2,Iu1,Iu2. repeat split; auto; (replace (2*V) with (V+1*V) by ring); unfold Rminus; apply ab2; auto; rewrite <- Ropp_mult_distr_l_reverse; apply abm; auto; rewrite Rabs_Ropp,Rabs_right; lra. Qed.
Lemma c_0 t : 0<=t<=T -> Rabs (c1 t-c1 0-z1 0*t)<=eps*G*t /\ Rabs (c2 t-c2 0-z2 0*t)<=eps*G*t.
Proof. intro Ht. split.
 - replace (c1 t-c1 0-z1 0*t) with ((c1 t-z1 0*t)-(c1 0-z1 0*0)) by ring. replace (eps*G*t) with (eps*G*(t-0)) by ring. apply (acca (fun t => c1 t-z1 0*t) (fun t => z1 t-z1 0)). lra. intros a Ha. apply (is_derive_minus c1 (fun t => z1 0*t)). apply dc; lra. auto_derive; auto; ring. intros a Ha. apply z_0. lra.
 - replace (c2 t-c2 0-z2 0*t) with ((c2 t-z2 0*t)-(c2 0-z2 0*0)) by ring. replace (eps*G*t) with (eps*G*(t-0)) by ring. apply (acca (fun t => c2 t-z2 0*t) (fun t => z2 t-z2 0)). lra. intros a Ha. apply (is_derive_minus c2 (fun t => z2 0*t)). apply dc; lra. auto_derive; auto; ring. intros a Ha. apply z_0. lra. Qed.
Lemma pV : p P1 P2*p P1 P2 = P1^2+P2^2 /\ 0<p P1 P2 /\ p P1 P2<=2*V.
Proof. unfold p in *. rewrite nr2. repeat split. lra. eapply Rle_trans. apply nr_s. lra. Qed.
Lemma rb0 : p P1 P2<=rb 0.
Proof. unfold rb. rewrite Ib1,Ib2. pose proof pV as [p3 [p4 _]]. apply nr_bas. lra. replace (p P1 P2^2) with (p P1 P2*p P1 P2) by ring. rewrite p3. replace ((-P1-eps*be*P2)^2+(-P2+eps*be*P1)^2) with (P1^2+P2^2+(eps*be)^2*(P1^2+P2^2)) by ring. pose proof (pow2_ge_0 (eps*be)). pose proof (pow2_ge_0 P1). pose proof (pow2_ge_0 P2). nra. Qed.
Lemma enb t : 0<=t<=T -> Rabs ((u1 t^2+u2 t^2)/2-eps*Mb/rb t-p P1 P2^2/2)<=eps*E2.
Proof. intro Ht. pose proof (Et0 t ltac:(lra)) as E. unfold Et in E. rewrite Iu1,Iu2 in E. pose proof pV as [p3 [p4 _]]. pose proof rb0 as R0. destruct (z_0 t Ht) as [A1 A2]. destruct z0v as [_ [_ [A3 A4]]]. pose proof ed as [_ [e1 [_ [_ eg]]]]. pose proof G0 as g0. pose proof qk as [q0 [kA0 [kS0 _]]]. pose proof mas as [mb _].
 assert (S: forall x y, Rabs (x-y)<=eps*G -> Rabs y<=2*V -> Rabs (x^2-y^2)<=eps*(G*(4*V+1))). { intros x y Hx Hy. replace (x^2-y^2) with ((x-y)*((x-y)+2*y)) by ring. replace (eps*(G*(4*V+1))) with (eps*G*(1+4*V)) by ring. apply abm; auto. apply ab2. lra. rewrite Rabs_mult,(Rabs_right 2) by lra. lra. }
 pose proof (S _ _ A1 A3) as S1. pose proof (S _ _ A2 A4) as S2. assert (I: forall k s, 0<k -> 0<=s<=T -> 0<=eps*k/ra s<=eps*(k/D) /\ 0<=eps*k/rs s<=eps*(k/D)).
 { intros k s Hk Hs. destruct (Loin s Hs) as [L1 L2]. assert (J: forall r, D*(1+s)<=r -> 0<=eps*k/r<=eps*(k/D)). { intros r Hr. assert (Dr: D<=r) by nra. replace (eps*(k/D)) with (eps*k*/D) by (field; lra). unfold Rdiv. split. apply Rmult_le_pos. apply Rmult_le_pos; lra. apply Rlt_le,Rinv_0_lt_compat; lra. apply Rmult_le_compat_l. apply Rmult_le_pos; lra. apply Rinv_le_contravar; lra. } split; apply J; auto. }
 destruct (I kA t kA0 Ht) as [I1 _]. destruct (I kS t kS0 Ht) as [_ I2]. destruct (I kA 0 kA0 ltac:(lra)) as [I3 _]. destruct (I kS 0 kS0 ltac:(lra)) as [_ I4].
 assert (I5: 0<=eps*Mb/rb 0<=eps*(Mb/p0)). { replace (eps*(Mb/p0)) with (eps*Mb*/p0) by (field; lra). unfold Rdiv. split. apply Rmult_le_pos. apply Rmult_le_pos; lra. apply Rlt_le,Rinv_0_lt_compat; lra. apply Rmult_le_compat_l. apply Rmult_le_pos; lra. apply Rinv_le_contravar; lra. }
 assert (Q: Rabs (q*(z1 t^2+z2 t^2)/2-q*(z1 0^2+z2 0^2)/2)<=eps*(q*G*(4*V+1))). { replace (q*(z1 t^2+z2 t^2)/2-q*(z1 0^2+z2 0^2)/2) with (q*((z1 t^2-z1 0^2)+(z2 t^2-z2 0^2))*/2) by field. rewrite Rabs_mult,(Rabs_right (/2)),Rabs_mult,(Rabs_right q) by lra. replace (eps*(q*G*(4*V+1))) with (q*(eps*(G*(4*V+1))+eps*(G*(4*V+1)))*/2) by field. apply Rmult_le_compat_r. lra. apply Rmult_le_compat_l. lra. now apply ab2. }
 apply ab_ in Q. apply ab_. unfold E2. replace (eps*(Mb/p0+q*G*(4*V+1)+(kA+kS)/D)) with (eps*(Mb/p0)+eps*(q*G*(4*V+1))+eps*(kA/D)+eps*(kS/D)) by (field; lra). replace (p P1 P2^2/2) with ((P1^2+P2^2)/2) by (rewrite <- p3; field). lra. Qed.
Hypothesis C1 : dl*E3 Mb G E2 V<=p0^2/4.
Definition l0 := L b1 b2 u1 u2 (1-dl)/eps.
Lemma bl_1 t : 0<=t<=T ->
 (t<=1-dl -> Rabs (u1 t-P1)<=dl*E4 Mb G p0 /\ Rabs (u2 t-P2)<=dl*E4 Mb G p0 /\ Rabs (b1 t+P1*(1-t))<=dl*E5 Mb G V p0 B /\ Rabs (b2 t+P2*(1-t))<=dl*E5 Mb G V p0 B /\ p0*dl/2<=rb t) /\
 (1-dl<=t<=1+dl -> rb t<=dl*K5 Mb G E2 V p0 B /\ Rabs (L b1 b2 u1 u2 t/eps-l0)<=dl*(4*K5 Mb G E2 V p0 B*G)) /\ (1+dl<=t -> p0*(t-1)/2<=rb t) /\ rb t<=V2 Mb E2 V*(1+t) /\ (forall lm, 0<lm -> lm<=Rabs (L b1 b2 u1 u2 t/eps) -> cc Mb E2 V lm*eps<=rb t).
Proof. intro Ht. pose proof mas as [mb _]. pose proof G0 as g0. pose proof qk as [_ [_ [_ e2]]]. pose proof ed as [_ [_ [_ [eB _]]]].
 apply (bilan1 Mb G E2 V p0 B mb g0 e2 HV Hp0 HB eps dl He Hd Hed eB P1 P2 be T HP1 HP2 Hbe Hp b1 b2 u1 u2 g1_ g2_); auto; try (intros; first [apply Pos|apply Db1|apply Db2|apply Du1|apply Du2]; lra). intros; now apply gb. intros; now apply gb. exact enb. Qed.
Notation e4 := (E4 Mb G p0). Notation e5 := (E5 Mb G V p0 B). Notation k5 := (K5 Mb G E2 V p0 B).
Lemma cst0 : 0<=e4 /\ 0<=e5 /\ G<=e4 /\ e5<=k5 /\ 1<=k5.
Proof. pose proof mas as [mb _]. pose proof G0 as g0. pose proof qk as [_ [_ [_ e2]]]. pose proof (E40 Mb G V p0 B mb g0 HV Hp0 HB) as [a [b c]]. pose proof (K50 Mb G E2 V p0 B mb g0 e2 HV Hp0 HB dl Hd). pose proof (V1_1 Mb E2 V mb e2 HV dl Hd) as [v1 _]. repeat split; auto. unfold K5. lra. Qed.
Definition KA := G+2*(B*V).
Lemma KA0 : 0<=KA. Proof. pose proof G0. unfold KA. assert (0<=B*V) by (apply Rmult_le_pos; lra). lra. Qed.
(* a, a partir de b *)
Lemma a_b t : 0<=t<=T -> Rabs (a1 t-(x01+nu*P1+(W1-nu*P1)*t)-nu*b1 t)<=dl*KA*(1+t) /\ Rabs (a2 t-(x02+nu*P2+(W2-nu*P2)*t)-nu*b2 t)<=dl*KA*(1+t).
Proof. intro Ht. destruct (c_0 t Ht) as [A1 A2]. destruct z0v as [Z1_ [Z2_ _]]. pose proof ed as [e1 _]. pose proof G0 as g0. pose proof mas as [_ [_ [n _]]]. assert (BV: 0<=B*V) by (apply Rmult_le_pos; lra).
 assert (Eg: eps*G*t<=dl*G*(1+t)). { apply Rmult_le_compat; try lra. apply Rmult_le_pos; lra. apply Rmult_le_compat_r; lra. } assert (Eb: eps*(B*V)<=dl*(B*V)*(1+t)). { apply Rle_trans with (dl*(B*V)). apply Rmult_le_compat_r; lra. rewrite <- (Rmult_1_r (dl*(B*V))) at 1. apply Rmult_le_compat_l. apply Rmult_le_pos; lra. lra. }
 assert (Sb: forall b' Q, Rabs b'<=B -> Rabs Q<=V -> Rabs (eps*b'*Q)<=eps*(B*V)). { intros b' Q Hb HQ. rewrite Rmult_assoc,Rabs_mult,(Rabs_right eps) by lra. apply Rmult_le_compat_l. lra. now apply abm. }
 assert (Sn: forall X, Rabs X<=eps*(B*V) -> Rabs (nu*X)<=eps*(B*V)). { intros X HX. rewrite Rabs_mult,(Rabs_right nu) by lra. apply Rle_trans with (1*Rabs X). apply Rmult_le_compat_r. apply Rabs_pos. lra. lra. }
 replace (dl*KA*(1+t)) with (dl*G*(1+t)+(dl*(B*V)*(1+t)+dl*(B*V)*(1+t))) by (unfold KA; ring). split.
 - assert (Kb: 0<=dl*(B*V)*(1+t)) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). replace (a1 t-(x01+nu*P1+(W1-nu*P1)*t)-nu*b1 t) with ((c1 t-c1 0-z1 0*t)+nu*(eps*be*P2)) by (rewrite Z1_; unfold c1; rewrite Ia1,Ib1; ring). apply ab2; [lra|]. apply Rle_trans with (eps*(B*V)); [|lra]. apply Sn. apply Sb; auto.
 - assert (Kb: 0<=dl*(B*V)*(1+t)) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). replace (a2 t-(x02+nu*P2+(W2-nu*P2)*t)-nu*b2 t) with ((c2 t-c2 0-z2 0*t)+-(nu*(eps*be*P1))) by (rewrite Z2_; unfold c2; rewrite Ia2,Ib2; ring). apply ab2; [lra|]. rewrite Rabs_Ropp. apply Rle_trans with (eps*(B*V)); [|lra]. apply Sn. apply Sb; auto. Qed.
(* le mouvement de reference, sans attraction : il sert a mesurer l'effet, au premier ordre, du corps 1 sur le moment cinetique de la paire 2-3 *)
Section Rf.
Variables Q1 Q2 Y1 Y2 rho : R. Hypotheses (HQ1 : Rabs Q1<=V) (HQ2 : Rabs Q2<=V) (HY1 : Rabs Y1<=V) (HY2 : Rabs Y2<=V) (Hr : 0<=rho<=1).
Hypotheses (R1_ : Rabs (P1-Q1)<=rho) (R2_ : Rabs (P2-Q2)<=rho) (R3_ : Rabs (W1-Y1)<=rho) (R4_ : Rabs (W2-Y2)<=rho) (R5_ : Rabs (x01-Y1)<=rho) (R6_ : Rabs (x02-Y2)<=rho).
Hypothesis Ref : forall t, 0<=t<=1 -> D<=nr (Y1*(1+t)) (Y2*(1+t)) /\ D<=nr (Y1*(1+t)--(Q1*(1-t))) (Y2*(1+t)--(Q2*(1-t))).
Definition hr t := m1*((-(Q1*(1-t))*(Y2*(1+t))--(Q2*(1-t))*(Y1*(1+t)))*(/nr (Y1*(1+t)--(Q1*(1-t))) (Y2*(1+t)--(Q2*(1-t)))^3-/nr (Y1*(1+t)) (Y2*(1+t))^3)).
Variable Phi : R->R. Hypothesis DPhi : forall t, 0<=t<=1 -> is_derive Phi t (hr t).
Definition lhat := -be*(P1^2+P2^2)+(Phi 1-Phi 0).
Definition V3 := 2*V+2*KA+e5+2.
Definition Lh := 4*V3/D^3+36*V3^2/D^4.
Definition Hm := m1*(2*V3^2/D^3).
Definition sg := dl*(2*KA+e5)+2*rho.
Lemma dLe t : 0<=t<=T -> is_derive (fun t => L b1 b2 u1 u2 t/eps) t (b1 t*g2_ t-b2 t*g1_ t).
Proof. intro Ht. assert (DL: is_derive (L b1 b2 u1 u2) t (eps*(b1 t*g2_ t-b2 t*g1_ t))). { apply (dL Mb eps T b1 b2 u1 u2 g1_ g2_); auto; intros s Hs; first [apply Pos|apply Db1|apply Db2|apply Du1|apply Du2]; lra. }
 apply (is_derive_ext (fun t => /eps*L b1 b2 u1 u2 t)). intro s. eqR. field. lra. replace (b1 t*g2_ t-b2 t*g1_ t) with (/eps*(eps*(b1 t*g2_ t-b2 t*g1_ t))) by (field; lra). now apply (is_derive_scal (L b1 b2 u1 u2) t (/eps)). Qed.
Lemma pres_ref t : 0<=t<=T -> t<=1-dl -> Rabs (a1 t-Y1*(1+t))<=sg /\ Rabs (a2 t-Y2*(1+t))<=sg /\ Rabs (b1 t--(Q1*(1-t)))<=sg /\ Rabs (b2 t--(Q2*(1-t)))<=sg.
Proof. intros Ht H1. destruct (bl_1 t Ht) as [A _]. destruct (A H1) as [_ [_ [B1 [B2 _]]]]. destruct (a_b t Ht) as [A1 A2]. pose proof KA0 as k0. pose proof cst0 as [_ [e50 _]]. pose proof mas as [_ [_ [n _]]].
 assert (Kt: dl*KA*(1+t)<=dl*(2*KA)). { replace (dl*(2*KA)) with (dl*KA*2) by ring. apply Rmult_le_compat_l. apply Rmult_le_pos; lra. lra. } assert (E0: 0<=dl*e5) by (apply Rmult_le_pos; lra). assert (K0: 0<=dl*KA) by (apply Rmult_le_pos; lra).
 assert (Sr: forall X Y, Rabs (X-Y)<=rho -> Rabs ((X-Y)*(1+t))<=2*rho /\ Rabs ((X-Y)*(1-t))<=rho). { intros X Y H. split. replace (2*rho) with (rho*2) by ring. apply abm; auto. rewrite Rabs_right; lra. rewrite <- (Rmult_1_r rho). apply abm; auto. rewrite Rabs_right; lra. }
 assert (Sr': forall x y X, Rabs (x-X)<=rho -> Rabs (y-X)<=rho -> Rabs ((x-X)+(y-X)*t)<=2*rho). { intros x y X Ha Hb. replace (2*rho) with (rho+rho*1) by ring. apply ab2; auto. apply abm; auto. rewrite Rabs_right; lra. }
 assert (Sn: forall X, Rabs X<=dl*e5 -> Rabs (nu*X)<=dl*e5). { intros X HX. rewrite Rabs_mult,(Rabs_right nu) by lra. apply Rle_trans with (1*Rabs X). apply Rmult_le_compat_r. apply Rabs_pos. lra. lra. }
 assert (Sg: sg = dl*(2*KA)+dl*e5+2*rho) by (unfold sg; ring). rewrite Sg. repeat split.
 - replace (a1 t-Y1*(1+t)) with ((a1 t-(x01+nu*P1+(W1-nu*P1)*t)-nu*b1 t)+nu*(b1 t+P1*(1-t))+((x01-Y1)+(W1-Y1)*t)) by ring. apply ab2. apply ab2. lra. now apply Sn. now apply Sr'.
 - replace (a2 t-Y2*(1+t)) with ((a2 t-(x02+nu*P2+(W2-nu*P2)*t)-nu*b2 t)+nu*(b2 t+P2*(1-t))+((x02-Y2)+(W2-Y2)*t)) by ring. apply ab2. apply ab2. lra. now apply Sn. now apply Sr'.
 - replace (b1 t--(Q1*(1-t))) with ((b1 t+P1*(1-t))+-((P1-Q1)*(1-t))) by ring. apply Rle_trans with (dl*e5+rho). apply ab2; auto. rewrite Rabs_Ropp. now apply Sr. lra.
 - replace (b2 t--(Q2*(1-t))) with ((b2 t+P2*(1-t))+-((P2-Q2)*(1-t))) by ring. apply Rle_trans with (dl*e5+rho). apply ab2; auto. rewrite Rabs_Ropp. now apply Sr. lra. Qed.
Lemma V3b : 2*V+sg<=V3 /\ 0<=sg /\ 0<=V3.
Proof. pose proof KA0. pose proof cst0 as [_ [e50 _]]. assert (0<=dl*(2*KA+e5)<=1*(2*KA+e5)) by (split; [apply Rmult_le_pos|apply Rmult_le_compat_r]; lra). unfold sg,V3. lra. Qed.
Lemma bref X t : Rabs X<=V -> 0<=t<=1 -> Rabs (X*(1+t))<=2*V /\ Rabs (-(X*(1-t)))<=2*V.
Proof. intros H Ht. split. rewrite (Rmult_comm 2). apply abm; auto. rewrite Rabs_right; lra. rewrite Rabs_Ropp. apply Rle_trans with (V*1). apply abm; auto. rewrite Rabs_right; lra. lra. Qed.
Theorem moment : 1-dl<=T -> Rabs (l0-lhat)<=m1*Lh*sg+dl*Hm.
Proof. intro H1. pose proof V3b as [v3 [s0 v30]]. pose proof ed as [_ [_ [_ [_ _]]]]. assert (Lh0: 0<=Lh). { unfold Lh. assert (0</D^3) by (apply Rinv_0_lt_compat; now apply pow_lt). assert (0</D^4) by (apply Rinv_0_lt_compat; now apply pow_lt). pose proof (pow2_ge_0 V3). unfold Rdiv. assert (0<=4*V3*/D^3) by (apply Rmult_le_pos; lra). assert (0<=36*V3^2*/D^4) by (apply Rmult_le_pos; lra). lra. }
 assert (A: Rabs ((L b1 b2 u1 u2 (1-dl)/eps-Phi (1-dl))-(L b1 b2 u1 u2 0/eps-Phi 0))<=m1*Lh*sg*((1-dl)-0)).
 { apply (acca (fun t => L b1 b2 u1 u2 t/eps-Phi t) (fun t => (b1 t*g2_ t-b2 t*g1_ t)-hr t)). lra. intros t Ht. apply (is_derive_minus (fun t => L b1 b2 u1 u2 t/eps) Phi). apply dLe. lra. apply DPhi. lra.
   intros t Ht. destruct (pres_ref t ltac:(lra) ltac:(lra)) as [N1 [N2 [N3 N4]]]. destruct (Loin t ltac:(lra)) as [L1 L2]. destruct (Pos t ltac:(lra)) as [Ra [_ Rs]]. destruct (Ref t ltac:(lra)) as [F1 F2]. destruct (bref Y1 t HY1 ltac:(lra)) as [J1 _]. destruct (bref Y2 t HY2 ltac:(lra)) as [J2 _]. destruct (bref Q1 t HQ1 ltac:(lra)) as [_ J3]. destruct (bref Q2 t HQ2 ltac:(lra)) as [_ J4].
   replace (b1 t*g2_ t-b2 t*g1_ t) with (m1*((b1 t*a2 t-b2 t*a1 t)*(/nr (a1 t-b1 t) (a2 t-b2 t)^3-/nr (a1 t) (a2 t)^3))) by (unfold g1_,g2_; fold (ra t); fold (rs t); field; lra). unfold hr. rewrite <- Rmult_minus_distr_l,Rabs_mult,(Rabs_right m1) by lra. rewrite Rmult_assoc. apply Rmult_le_compat_l. lra. rewrite (Rmult_comm Lh).
   assert (Dt: D<=D*(1+t)) by nra. assert (Tr: forall x y, Rabs (x-y)<=sg -> Rabs y<=2*V -> Rabs x<=V3). { intros x y Hx Hy. replace x with (y+(x-y)) by ring. apply Rle_trans with (2*V+sg); auto. now apply ab2. }
   apply lipH; auto; try (eapply Tr; eassumption); try (eapply Rle_trans; [eassumption|lra]); try (eapply Rle_trans; [exact Dt|assumption]). }
 assert (B0: Rabs (Phi 1-Phi (1-dl))<=Hm*(1-(1-dl))).
 { apply (acca Phi hr). lra. intros t Ht. apply DPhi. lra. intros t Ht. destruct (Ref t ltac:(lra)) as [F1 F2]. destruct (bref Y1 t HY1 ltac:(lra)) as [J1 _]. destruct (bref Y2 t HY2 ltac:(lra)) as [J2 _]. destruct (bref Q1 t HQ1 ltac:(lra)) as [_ J3]. destruct (bref Q2 t HQ2 ltac:(lra)) as [_ J4]. unfold hr,Hm. rewrite Rabs_mult,(Rabs_right m1) by lra. apply Rmult_le_compat_l. lra.
   assert (I3: forall r, D<=r -> 0</r^3<=/D^3). { intros r Hr'. split. apply Rinv_0_lt_compat. apply pow_lt. lra. apply Rinv_le_contravar. now apply pow_lt. apply pow_incr. lra. } pose proof (I3 _ F1). pose proof (I3 _ F2). replace (2*V3^2/D^3) with ((V3*V3+V3*V3)*/D^3) by (field; lra). apply abm.
   - replace (-(Q1*(1-t))*(Y2*(1+t))--(Q2*(1-t))*(Y1*(1+t))) with (-(Q1*(1-t))*(Y2*(1+t))+(Q2*(1-t))*(Y1*(1+t))) by ring. apply ab2; apply abm; try lra. rewrite <- Rabs_Ropp. lra. - apply ab_. lra. }
 assert (Li: L b1 b2 u1 u2 0/eps = -be*(P1^2+P2^2)). { unfold L. rewrite Ib1,Ib2,Iu1,Iu2. field. lra. } rewrite Li in A. unfold l0,lhat. replace (L b1 b2 u1 u2 (1-dl)/eps-(-be*(P1^2+P2^2)+(Phi 1-Phi 0))) with (((L b1 b2 u1 u2 (1-dl)/eps-Phi (1-dl))-(-be*(P1^2+P2^2)-Phi 0))+-(Phi 1-Phi (1-dl))) by ring.
 apply ab2. eapply Rle_trans. exact A. rewrite <- (Rmult_1_r (m1*Lh*sg)) at 2. apply Rmult_le_compat_l. apply Rmult_le_pos; [apply Rmult_le_pos|]; lra. lra. rewrite Rabs_Ropp. eapply Rle_trans. exact B0. right. ring. Qed.
End Rf.
End H.
(* le mouvement limite : ligne brisee pour b, et a = x0 + nu P + (W - nu P) t + nu b *)
Definition bl1 l t := if Rle_dec t 1 then -(P1*(1-t)) else Z1 Mb P1 P2 l*(t-1). Definition bl2 l t := if Rle_dec t 1 then -(P2*(1-t)) else Z2 Mb P1 P2 l*(t-1).
Definition al1 l t := x01+nu*P1+(W1-nu*P1)*t+nu*bl1 l t. Definition al2 l t := x02+nu*P2+(W2-nu*P2)*t+nu*bl2 l t.
Section Tout.
Variables Q1 Q2 Y1 Y2 rho : R. Hypotheses (HQ1 : Rabs Q1<=V) (HQ2 : Rabs Q2<=V) (HY1 : Rabs Y1<=V) (HY2 : Rabs Y2<=V) (Hr : 0<=rho<=1).
Hypotheses (R1_ : Rabs (P1-Q1)<=rho) (R2_ : Rabs (P2-Q2)<=rho) (R3_ : Rabs (W1-Y1)<=rho) (R4_ : Rabs (W2-Y2)<=rho) (R5_ : Rabs (x01-Y1)<=rho) (R6_ : Rabs (x02-Y2)<=rho).
Hypothesis Ref : forall t, 0<=t<=1 -> D<=nr (Y1*(1+t)) (Y2*(1+t)) /\ D<=nr (Y1*(1+t)--(Q1*(1-t))) (Y2*(1+t)--(Q2*(1-t))).
Variable Phi : R->R. Hypothesis DPhi : forall t, 0<=t<=1 -> is_derive Phi t (hr Q1 Q2 Y1 Y2 t).
Variables lc rl lm : R. Hypotheses (Hrl : 0<rl) (Hlm : 0<lm) (Hlc : 2*lm<=Rabs lc-rl).
Hypothesis Geo : forall l, Rabs (l-lc)<=rl -> forall t, 0<=t<T0 -> 4*D*(1+t)<=nr (al1 l t) (al2 l t) /\ 4*D*(1+t)<=nr (al1 l t-bl1 l t) (al2 l t-bl2 l t).
Definition La := Rabs lc+rl. Definition Err := m1*Lh*sg rho+dl*Hm.
Hypotheses (C1 : dl*E3 Mb G E2 V<=p0^2/4) (C2 : 2*(dl*(K11 Mb G E2 V p0 B La+KA))<=D) (C3 : Err<=rl/2) (C4 : dl*(4*K5 Mb G E2 V p0 B*G)<=lm) (Hl : Rabs (lhat Phi-lc)<=rl/2).
Notation e4 := (E4 Mb G p0). Notation e5 := (E5 Mb G V p0 B). Notation k5 := (K5 Mb G E2 V p0 B).
Notation k11 := (K11 Mb G E2 V p0 B La). Notation k10 := (K10 Mb G E2 V p0 B La).
Lemma La0 : 0<=La. Proof. unfold La. pose proof (Rabs_pos lc). lra. Qed.
Lemma kk : 0<=k10 /\ 0<=k11 /\ e5<=k11 /\ k5+2*V<=k11 /\ k10<=k11.
Proof. pose proof mas as [mb _]. pose proof G0 as g0. pose proof qk as [_ [_ [_ e2]]]. destruct (K9p Mb G E2 V p0 B mb g0 e2 HV Hp0 HB dl Hd La La0) as [k9 [k10_ k11_]]. pose proof cst0 as [_ [_ [_ [e5k k51]]]]. repeat split; auto; unfold K11; lra. Qed.
Section Hz.
Variable T : R. Hypothesis HT : 0<=T<T0.
Hypothesis Loin : forall t, 0<=t<=T -> D*(1+t)<=ra t /\ D*(1+t)<=rs t.
Lemma l0c : 1-dl<=T -> Rabs (l0-lhat Phi)<=Err /\ Rabs (l0-lc)<=rl /\ Rabs l0<=La.
Proof. intro H. assert (A: Rabs (l0-lhat Phi)<=Err) by (apply (moment T HT Loin C1 Q1 Q2 Y1 Y2 rho); auto). assert (A1: Rabs (l0-lc)<=rl). { replace (l0-lc) with ((l0-lhat Phi)+(lhat Phi-lc)) by ring. replace rl with (rl/2+rl/2) by field. apply ab2; lra. } repeat split; auto. replace l0 with (lc+(l0-lc)) by ring. unfold La. apply ab2; lra. Qed.
Lemma sortie_v s t : 1+dl<=s<=t -> t<=T -> Rabs (u1 t-Z1 Mb P1 P2 l0)<=dl*k10 /\ Rabs (u2 t-Z2 Mb P1 P2 l0)<=dl*k10 /\ Rabs (b1 t-Z1 Mb P1 P2 l0*(t-1))<=dl*k11*(1+t) /\ Rabs (b2 t-Z2 Mb P1 P2 l0*(t-1))<=dl*k11*(1+t) /\ Rabs (u1 t-u1 s)<=eps*e4/(s-1) /\ Rabs (u2 t-u2 s)<=eps*e4/(s-1).
Proof. intros Hs Ht. pose proof mas as [mb _]. pose proof G0 as g0. pose proof qk as [_ [_ [_ e2]]]. pose proof ed as [_ [_ [_ [eB _]]]]. destruct (l0c ltac:(lra)) as [_ [_ l1]].
 assert (Rp: forall t, 0<=t<=T -> 0<r b1 b2 t) by (intros a Ha; apply Pos; lra). assert (T1: 1+dl<=T) by lra.
 assert (X1: forall t, 0<=t<=T -> is_derive b1 t (u1 t)) by (intros; apply Db1; lra). assert (X2: forall t, 0<=t<=T -> is_derive b2 t (u2 t)) by (intros; apply Db2; lra).
 assert (X3: forall t, 0<=t<=T -> is_derive u1 t (eps*(-Mb*(b1 t/r b1 b2 t^3)+g1_ t))) by (intros; apply Du1; lra). assert (X4: forall t, 0<=t<=T -> is_derive u2 t (eps*(-Mb*(b2 t/r b1 b2 t^3)+g2_ t))) by (intros; apply Du2; lra).
 assert (X5: forall t, 0<=t<=T -> Rabs (g1_ t)<=G/(1+t)^2) by (intros; now apply (gb T Loin)). assert (X6: forall t, 0<=t<=T -> Rabs (g2_ t)<=G/(1+t)^2) by (intros; now apply (gb T Loin)). pose proof (enb T HT Loin) as X7.
 destruct (fin_v Mb G E2 V p0 B mb g0 e2 HV Hp0 HB eps dl He Hd Hed eB P1 P2 be T HP1 HP2 Hbe Hp b1 b2 u1 u2 g1_ g2_ Rp X1 X2 X3 X4 X5 X6 X7 Ib1 Ib2 Iu1 Iu2 C1 La La0 T1 l1 t ltac:(lra)) as [A1_ A2_].
 destruct (fin_x Mb G E2 V p0 B mb g0 e2 HV Hp0 HB eps dl He Hd Hed eB P1 P2 be T HP1 HP2 Hbe Hp b1 b2 u1 u2 g1_ g2_ Rp X1 X2 X3 X4 X5 X6 X7 Ib1 Ib2 Iu1 Iu2 C1 La La0 T1 l1 t ltac:(lra)) as [A3 A4].
 destruct (loin Mb G E2 V p0 B mb g0 e2 HV Hp0 HB eps dl He Hd Hed eB P1 P2 be T HP1 HP2 Hbe Hp b1 b2 u1 u2 g1_ g2_ Rp X1 X2 X3 X4 X5 X6 X7 Ib1 Ib2 Iu1 Iu2 C1 s t Hs Ht) as [A5 A6]. repeat split; auto. Qed.
Lemma proche : exists l, Rabs (l-lc)<=rl /\ Rabs (b1 T-bl1 l T)<=dl*k11*(1+T) /\ Rabs (b2 T-bl2 l T)<=dl*k11*(1+T).
Proof. destruct (bl_1 T HT Loin C1 T ltac:(lra)) as [A1_ [A2_ _]]. pose proof kk as [k1 [k2 [k3 [k4 k6]]]]. pose proof cst0 as [_ [e50 [_ [_ k51]]]]. assert (K0: 0<=dl*k11) by (apply Rmult_le_pos; lra). assert (Kt: dl*k11<=dl*k11*(1+T)). { rewrite <- (Rmult_1_r (dl*k11)) at 1. apply Rmult_le_compat_l; lra. }
 destruct (Rle_or_lt T (1-dl)) as [H|H].
 - exists lc. split. rewrite Rminus_diag_eq,Rabs_R0 by auto. lra. destruct (A1_ H) as [_ [_ [B1_ [B2_ _]]]]. unfold bl1,bl2. destruct (Rle_dec T 1); [|lra]. assert (dl*e5<=dl*k11) by (apply Rmult_le_compat_l; lra). split; (replace (b1 T--(P1*(1-T))) with (b1 T+P1*(1-T)) by ring); (replace (b2 T--(P2*(1-T))) with (b2 T+P2*(1-T)) by ring); lra.
 - exists l0. destruct (l0c ltac:(lra)) as [_ [l1 l2]]. split; auto. destruct (Rle_or_lt T (1+dl)) as [H'|H'].
   + destruct (A2_ ltac:(lra)) as [B0 _]. pose proof mas as [mb _]. destruct (Zb Mb V p0 mb HV Hp0 dl Hd P1 P2 HP1 HP2 Hp l0) as [Z1_ Z2_]. assert (K: dl*(k5+2*V)<=dl*k11) by (apply Rmult_le_compat_l; lra). rewrite Rmult_plus_distr_l in K. pose proof (nr_x (b1 T) (b2 T)) as N1. pose proof (nr_y (b1 T) (b2 T)) as N2. fold (rb T) in N1,N2.
     assert (Ab: forall X, Rabs X<=2*V -> forall s, Rabs s<=dl -> Rabs (X*s)<=dl*(2*V)). { intros X HX s Hs. rewrite (Rmult_comm dl). now apply abm. }
     assert (L1: Rabs (bl1 l0 T)<=dl*(2*V) /\ Rabs (bl2 l0 T)<=dl*(2*V)). { unfold bl1,bl2. destruct (Rle_dec T 1); split; try rewrite Rabs_Ropp; apply Ab; auto; try lra; apply ab_; lra. }
     destruct L1 as [L1 L2]. split; unfold Rminus; (apply Rle_trans with (rb T+dl*(2*V)); [apply ab2; [assumption|rewrite Rabs_Ropp; assumption]|lra]).
   + destruct (sortie_v T T ltac:(lra) ltac:(lra)) as [_ [_ [B1_ [B2_ _]]]]. unfold bl1,bl2. destruct (Rle_dec T 1); [lra|]. auto. Qed.
Lemma amel : D*(1+T)<ra T /\ D*(1+T)<rs T.
Proof. destruct proche as [l [l1 [B1_ B2_]]]. destruct (Geo l l1 T ltac:(lra)) as [G1_ G2_]. destruct (a_b T HT Loin T ltac:(lra)) as [A1_ A2_]. pose proof kk as [_ [k2 _]]. pose proof KA0 as k0. pose proof mas as [_ [_ [n _]]]. assert (H1: 0<D*(1+T)) by (apply Rmult_lt_0_compat; lra).
 assert (K: 2*(dl*(k11+KA)*(1+T))<=D*(1+T)). { rewrite <- Rmult_assoc. apply Rmult_le_compat_r; lra. }
 assert (Da: forall x bb c, Rabs (x-c-nu*bb)<=dl*KA*(1+T) -> forall b', Rabs (bb-b')<=dl*k11*(1+T) -> Rabs (c+nu*b'-x)<=dl*(k11+KA)*(1+T) /\ Rabs (c+nu*b'-b'-(x-bb))<=dl*(k11+KA)*(1+T)).
 { intros x bb c H b' H'. replace (dl*(k11+KA)*(1+T)) with (dl*KA*(1+T)+1*(dl*k11*(1+T))) by ring. split.
   - replace (c+nu*b'-x) with (-(x-c-nu*bb)+-nu*(bb-b')) by ring. apply ab2. now rewrite Rabs_Ropp. apply abm; auto. rewrite Rabs_Ropp,Rabs_right; lra.
   - replace (c+nu*b'-b'-(x-bb)) with (-(x-c-nu*bb)+(1-nu)*(bb-b')) by ring. apply ab2. now rewrite Rabs_Ropp. apply abm; auto. rewrite Rabs_right; lra. }
 destruct (Da _ _ _ A1_ _ B1_) as [E1_ E2_]. destruct (Da _ _ _ A2_ _ B2_) as [E3_ E4_].
 pose proof (nr_ec (al1 l T) (al2 l T) (a1 T) (a2 T)) as N1. pose proof (nr_s (al1 l T-a1 T) (al2 l T-a2 T)) as N2. pose proof (nr_ec (al1 l T-bl1 l T) (al2 l T-bl2 l T) (a1 T-b1 T) (a2 T-b2 T)) as N3. pose proof (nr_s (al1 l T-bl1 l T-(a1 T-b1 T)) (al2 l T-bl2 l T-(a2 T-b2 T))) as N4.
 assert (F1: Rabs (al1 l T-a1 T)<=dl*(k11+KA)*(1+T)) by exact E1_. assert (F2: Rabs (al1 l T-bl1 l T-(a1 T-b1 T))<=dl*(k11+KA)*(1+T)) by exact E2_. assert (F3: Rabs (al2 l T-a2 T)<=dl*(k11+KA)*(1+T)) by exact E3_. assert (F4: Rabs (al2 l T-bl2 l T-(a2 T-b2 T))<=dl*(k11+KA)*(1+T)) by exact E4_.
 fold (ra T) in N1. fold (rs T) in N3. apply ab_ in N1. apply ab_ in N3. split; lra. Qed.
End Hz.
Lemma petitBV : eps*(B*V)<=D/4.
Proof. pose proof ed as [e1 _]. pose proof kk as [_ [k2 _]]. pose proof G0. assert (BV: 0<=B*V) by (apply Rmult_le_pos; lra). assert (0<=dl*k11) by (apply Rmult_le_pos; lra). assert (dl*(2*(B*V))<=dl*KA) by (apply Rmult_le_compat_l; [lra|unfold KA; lra]). rewrite Rmult_plus_distr_l in C2. assert (eps*(B*V)<=dl*(B*V)) by (apply Rmult_le_compat_r; lra). lra. Qed.
Lemma depart0 : 0<T0 -> D<ra 0 /\ D<rs 0.
Proof. intro T00. pose proof petitBV as K. destruct (Geo lc ltac:(rewrite Rminus_diag_eq,Rabs_R0 by auto; lra) 0 ltac:(lra)) as [G1_ G2_]. assert (Z1_: al1 lc 0 = x01 /\ al2 lc 0 = x02 /\ bl1 lc 0 = -P1 /\ bl2 lc 0 = -P2) by (unfold al1,al2,bl1,bl2; destruct (Rle_dec 0 1); [repeat split; ring|lra]). destruct Z1_ as [q1 [q2 [q3 q4]]]. rewrite q1,q2 in G1_. rewrite q1,q2,q3,q4 in G2_.
 assert (Sb: forall b' Q, Rabs b'<=B -> Rabs Q<=V -> Rabs (eps*b'*Q)<=D/4). { intros b' Q Hb HQ. apply Rle_trans with (eps*(B*V)); auto. rewrite Rmult_assoc,Rabs_mult,(Rabs_right eps) by lra. apply Rmult_le_compat_l. lra. now apply abm. }
 pose proof (Sb be P2 Hbe HP2) as S3. pose proof (Sb be P1 Hbe HP1) as S4.
 pose proof (nr_ec (x01--P1) (x02--P2) (a1 0-b1 0) (a2 0-b2 0)) as N3. pose proof (nr_s (x01--P1-(a1 0-b1 0)) (x02--P2-(a2 0-b2 0))) as N4. fold (rs 0) in N3. apply ab_ in N3.
 assert (F1: ra 0 = nr x01 x02) by (unfold ra; now rewrite Ia1,Ia2).
 assert (F3: Rabs (x01--P1-(a1 0-b1 0))<=D/4). { rewrite Ia1,Ib1. replace (x01--P1-(x01-(-P1-eps*be*P2))) with (-(eps*be*P2)) by ring. now rewrite Rabs_Ropp. } assert (F4: Rabs (x02--P2-(a2 0-b2 0))<=D/4). { rewrite Ia2,Ib2. replace (x02--P2-(x02-(-P2+eps*be*P1))) with (eps*be*P1) by ring. auto. }
 split; lra. Qed.
Theorem loin_tjs : forall t, 0<=t<T0 -> D*(1+t)<ra t /\ D*(1+t)<rs t.
Proof. intros t Ht. assert (A: 0<ra t-D*(1+t) /\ 0<rs t-D*(1+t)); [|lra]. apply (tantque (fun t => ra t-D*(1+t)) (fun t => rs t-D*(1+t)) T0); auto.
 - intros s Hs. destruct (Pos s Hs) as [Ra [_ Rs]]. assert (Af: continuous (fun s => D*(1+s)) s) by (apply (cont_d _ _ D); auto_derive; auto; ring). split; apply (continuous_minus (V:=R_NormedModule)); auto.
   eapply cont_d. apply (dnr a1 a2 s _ _ (Da1 s Hs) (Da2 s Hs) Ra). eapply cont_d. apply (dnr (fun t => a1 t-b1 t) (fun t => a2 t-b2 t) s (w1 s-u1 s) (w2 s-u2 s)); auto. apply (is_derive_minus a1 b1); auto. apply (is_derive_minus a2 b2); auto.
 - destruct (depart0 ltac:(lra)). lra. - destruct (depart0 ltac:(lra)). lra.
 - intros s Hs H. assert (L: forall r, 0<=r<=s -> D*(1+r)<=ra r /\ D*(1+r)<=rs r) by (intros r Hr'; specialize (H r Hr'); cbv beta in H; lra). destruct (amel s Hs L). lra. Qed.
Lemma lt t : 0<=t<T0 -> forall s, 0<=s<=t -> D*(1+s)<=ra s /\ D*(1+s)<=rs s. Proof. intros Ht s Hs. destruct (loin_tjs s ltac:(lra)). lra. Qed.
Definition cmin := Rmin (cc Mb E2 V lm*eps) (p0*dl/2).
Lemma cmin0 : 0<cmin. Proof. pose proof mas as [mb _]. pose proof qk as [_ [_ [_ e2]]]. pose proof (cc0 Mb E2 V mb e2 HV dl Hd lm Hlm) as [c0 _]. unfold cmin. apply Rmin_glb_lt. now apply Rmult_lt_0_compat. apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat|]; lra. Qed.
Lemma rb_min t : 0<=t<T0 -> cmin<=rb t.
Proof. intro Ht. destruct (bl_1 t Ht (lt t Ht) C1 t ltac:(lra)) as [A1_ [A2_ [A3 [_ A5]]]]. pose proof (Rmin_l (cc Mb E2 V lm*eps) (p0*dl/2)) as M1_. pose proof (Rmin_r (cc Mb E2 V lm*eps) (p0*dl/2)) as M2_. fold cmin in M1_,M2_. destruct (Rle_or_lt t (1-dl)) as [H|H]. destruct (A1_ H) as [_ [_ [_ [_ K]]]]. lra.
 destruct (Rle_or_lt t (1+dl)) as [H'|H']; [|specialize (A3 ltac:(lra)); assert (p0*dl<=p0*(t-1)) by (apply Rmult_le_compat_l; lra); lra]. destruct (A2_ ltac:(lra)) as [_ K]. destruct (l0c t Ht (lt t Ht) ltac:(lra)) as [_ [l1 _]]. eapply Rle_trans; [exact M1_|]. apply (A5 lm Hlm). pose proof (Rabs_triang_inv lc l0) as T1. rewrite (Rabs_minus_sym lc l0) in T1. pose proof (Rabs_triang_inv l0 (L b1 b2 u1 u2 t/eps)) as T2. rewrite (Rabs_minus_sym l0) in T2. lra. Qed.
Definition V5 := 2*V+V2 Mb E2 V+KA.
Lemma tailles t : 0<=t<T0 -> Rabs (b1 t)<=V5*(1+t) /\ Rabs (b2 t)<=V5*(1+t) /\ Rabs (a1 t)<=V5*(1+t) /\ Rabs (a2 t)<=V5*(1+t).
Proof. intro Ht. pose proof mas as [mb [_ [n _]]]. pose proof qk as [_ [_ [_ e2]]]. destruct (bl_1 t Ht (lt t Ht) C1 t ltac:(lra)) as [_ [_ [_ [A4 _]]]]. destruct (a_b t Ht (lt t Ht) t ltac:(lra)) as [B1_ B2_]. pose proof KA0 as k0. pose proof (V20 Mb E2 V mb e2 HV dl Hd) as v2. pose proof (nr_x (b1 t) (b2 t)) as N1. pose proof (nr_y (b1 t) (b2 t)) as N2. fold (rb t) in N1,N2.
 assert (K1: dl*KA*(1+t)<=KA*(1+t)). { apply Rmult_le_compat_r. lra. rewrite <- (Rmult_1_l KA) at 2. apply Rmult_le_compat_r; lra. } assert (K2: 0<=KA*(1+t)) by (apply Rmult_le_pos; lra). assert (K3: 0<=V*(1+t)) by (apply Rmult_le_pos; lra).
 assert (S: forall Q R_ X, Rabs Q<=V -> Rabs R_<=V -> Rabs X<=V -> Rabs (X+nu*Q+(R_-nu*Q)*t)<=2*V*(1+t)). { intros Q R_ X HQ HR HX. assert (nQ: Rabs (nu*Q)<=V). { rewrite Rabs_mult,(Rabs_right nu) by lra. pose proof (Rabs_pos Q). nra. } replace (2*V*(1+t)) with (V+V+(V+V)*t) by ring. apply ab2. now apply ab2. apply abm. unfold Rminus. apply ab2; auto. now rewrite Rabs_Ropp. rewrite Rabs_right; lra. }
 assert (A: forall x bb c, Rabs (x-c-nu*bb)<=dl*KA*(1+t) -> Rabs c<=2*V*(1+t) -> Rabs bb<=rb t -> Rabs x<=V5*(1+t)). { intros x bb c H1 H2 H3. replace x with (c+nu*bb+(x-c-nu*bb)) by ring. unfold V5. replace ((2*V+V2 Mb E2 V+KA)*(1+t)) with (2*V*(1+t)+V2 Mb E2 V*(1+t)+KA*(1+t)) by ring. apply ab2; [apply ab2; auto|lra]. rewrite Rabs_mult,(Rabs_right nu) by lra. pose proof (Rabs_pos bb). nra. }
 assert (Kb: rb t<=V5*(1+t)) by (unfold V5; lra). repeat split; try lra. eapply A; eauto. eapply A; eauto. Qed.
Definition V6 := 4*V^2+2*E2+2*Mb/cmin+2*V+3.
Lemma vitesses t : 0<=t<T0 -> Rabs (u1 t)<=V6 /\ Rabs (u2 t)<=V6 /\ Rabs (w1 t)<=V6 /\ Rabs (w2 t)<=V6.
Proof. intro Ht. pose proof mas as [mb [_ [n _]]]. pose proof qk as [_ [_ [_ e2]]]. pose proof ed as [_ [e1 [_ [_ eg]]]]. pose proof (enb t Ht (lt t Ht) t ltac:(lra)) as E. apply ab_ in E. pose proof pV as [_ [p4 p5]]. pose proof cmin0 as c0. pose proof (rb_min t Ht) as R0. destruct (z_0 t Ht (lt t Ht) t ltac:(lra)) as [Z1_ Z2_]. destruct z0v as [_ [_ [Z3_ Z4_]]].
 assert (I: 0<=eps*Mb/rb t<=Mb/cmin). { unfold Rdiv. assert (0</rb t<=/cmin) by (split; [apply Rinv_0_lt_compat; lra|apply Rinv_le_contravar; lra]). split. apply Rmult_le_pos; [apply Rmult_le_pos|]; lra. apply Rmult_le_compat; try lra. apply Rmult_le_pos; lra. rewrite <- (Rmult_1_l Mb) at 2. apply Rmult_le_compat_r; lra. }
 set (X := 4*V^2+2*E2+2*Mb/cmin) in *. assert (S: u1 t^2+u2 t^2<=X). { assert (p P1 P2^2<=4*V^2) by nra. assert (eps*E2<=E2) by (rewrite <- (Rmult_1_l E2) at 2; apply Rmult_le_compat_r; lra). unfold X. replace (2*Mb/cmin) with (2*(Mb/cmin)) by (field; lra). lra. }
 assert (U: Rabs (u1 t)<=X+1 /\ Rabs (u2 t)<=X+1). { assert (0<=X) by nra. split; apply car_le; nra. } destruct U as [U1 U2]. assert (Un: forall x, Rabs x<=X+1 -> Rabs (nu*x)<=X+1). { intros x Hx. rewrite Rabs_mult,(Rabs_right nu) by lra. pose proof (Rabs_pos x). nra. }
 unfold V6. fold X. repeat split; try lra.
 - replace (w1 t) with (z1 0+(z1 t-z1 0)+nu*u1 t) by (unfold z1; ring). replace (X+2*V+3) with (2*V+1+(X+1)+1) by ring. apply Rle_trans with (2*V+1+(X+1)); [|lra]. apply ab2; auto. apply ab2; lra.
 - replace (w2 t) with (z2 0+(z2 t-z2 0)+nu*u2 t) by (unfold z2; ring). replace (X+2*V+3) with (2*V+1+(X+1)+1) by ring. apply Rle_trans with (2*V+1+(X+1)); [|lra]. apply ab2; auto. apply ab2; lra. Qed.
(* la sortie, pour les deux vecteurs *)
Theorem sortie_tout : exists l, Rabs (l-lhat Phi)<=Err /\ Rabs (l-lc)<=rl /\ forall s t, 1+dl<=s<=t -> t<T0 ->
 Rabs (u1 t-Z1 Mb P1 P2 l)<=dl*(k10+G) /\ Rabs (u2 t-Z2 Mb P1 P2 l)<=dl*(k10+G) /\ Rabs (w1 t-(W1-nu*P1+nu*Z1 Mb P1 P2 l))<=dl*(k10+G) /\ Rabs (w2 t-(W2-nu*P2+nu*Z2 Mb P1 P2 l))<=dl*(k10+G) /\
 Rabs (u1 t-u1 s)<=eps*(e4+G)/(s-1) /\ Rabs (u2 t-u2 s)<=eps*(e4+G)/(s-1) /\ Rabs (w1 t-w1 s)<=eps*(e4+G)/(s-1) /\ Rabs (w2 t-w2 s)<=eps*(e4+G)/(s-1).
Proof. pose proof ed as [e1 _]. pose proof G0 as g0. pose proof mas as [_ [_ [n _]]]. pose proof kk as [k1 _]. pose proof cst0 as [e40 _]. destruct (Rle_or_lt T0 (1+dl)) as [H|H].
 - exists (lhat Phi). assert (0<=Err). { unfold Err,sg,Hm,Lh. pose proof KA0. pose proof (V3b rho Hr) as [_ [_ v3]]. pose proof cst0 as [_ [e50 _]]. assert (0</D^3) by (apply Rinv_0_lt_compat; now apply pow_lt). assert (0</D^4) by (apply Rinv_0_lt_compat; now apply pow_lt). pose proof (pow2_ge_0 V3).
     assert (0<=4*V3/D^3+36*V3^2/D^4) by (unfold Rdiv; assert (0<=4*V3*/D^3) by (apply Rmult_le_pos; lra); assert (0<=36*V3^2*/D^4) by (apply Rmult_le_pos; lra); lra). assert (0<=dl*(2*KA+e5)+2*rho) by (assert (0<=dl*(2*KA+e5)) by (apply Rmult_le_pos; lra); lra). assert (0<=2*V3^2/D^3) by (unfold Rdiv; apply Rmult_le_pos; lra).
     assert (0<=m1*(4*V3/D^3+36*V3^2/D^4)*(dl*(2*KA+e5)+2*rho)) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). assert (0<=dl*(m1*(2*V3^2/D^3))) by (apply Rmult_le_pos; [|apply Rmult_le_pos]; lra). lra. }
   split. rewrite Rminus_diag_eq,Rabs_R0 by auto. auto. split. lra. intros; lra.
 - assert (T1: 0<=1+dl<T0) by lra. destruct (l0c (1+dl) T1 (lt _ T1) ltac:(lra)) as [L1 [L2 _]]. exists l0. split; auto. split; auto. intros s t Hs Ht. assert (Ht': 0<=t<T0) by lra. destruct (sortie_v t Ht' (lt t Ht') s t Hs ltac:(lra)) as [A1_ [A2_ [_ [_ [A5 A6]]]]].
   destruct (z_0 t Ht' (lt t Ht') t ltac:(lra)) as [B1_ B2_]. destruct (z_s t Ht' (lt t Ht') s t ltac:(lra) ltac:(lra)) as [B3 B4]. destruct z0v as [Z1_ [Z2_ _]].
   assert (Eg: eps*G<=dl*G) by (apply Rmult_le_compat_r; lra). assert (Es: eps*G/(1+s)<=eps*G/(s-1)). { apply Rmult_le_compat_l. apply Rmult_le_pos; lra. apply Rinv_le_contravar; lra. } assert (P0: 0<=dl*G) by (apply Rmult_le_pos; lra). assert (P1_: 0<=eps*G/(s-1)). { apply Rmult_le_pos. apply Rmult_le_pos; lra. apply Rlt_le,Rinv_0_lt_compat; lra. }
   replace (eps*(e4+G)/(s-1)) with (eps*e4/(s-1)+eps*G/(s-1)) by (field; lra). rewrite Rmult_plus_distr_l. assert (Un: forall x c, Rabs x<=c -> Rabs (nu*x)<=c). { intros x c Hx. rewrite Rabs_mult,(Rabs_right nu) by lra. pose proof (Rabs_pos x). nra. }
   repeat split; try lra.
   + replace (w1 t-(W1-nu*P1+nu*Z1 Mb P1 P2 l0)) with (nu*(u1 t-Z1 Mb P1 P2 l0)+(z1 t-z1 0)) by (rewrite Z1_; unfold z1; ring). apply ab2. now apply Un. lra.
   + replace (w2 t-(W2-nu*P2+nu*Z2 Mb P1 P2 l0)) with (nu*(u2 t-Z2 Mb P1 P2 l0)+(z2 t-z2 0)) by (rewrite Z2_; unfold z2; ring). apply ab2. now apply Un. lra.
   + replace (w1 t-w1 s) with (nu*(u1 t-u1 s)+(z1 t-z1 s)) by (unfold z1; ring). apply ab2. now apply Un. lra.
   + replace (w2 t-w2 s) with (nu*(u2 t-u2 s)+(z2 t-z2 s)) by (unfold z2; ring). apply ab2. now apply Un. lra. Qed.
(* la position a la sortie *)
Theorem sortie_pos : exists l, Rabs (l-lhat Phi)<=Err /\ Rabs (l-lc)<=rl /\ forall s t, 1+dl<=s<=t -> t<T0 ->
 (Rabs (w1 t-(W1-nu*P1+nu*Z1 Mb P1 P2 l))<=dl*(k10+G) /\ Rabs (w2 t-(W2-nu*P2+nu*Z2 Mb P1 P2 l))<=dl*(k10+G) /\ Rabs (u1 t-Z1 Mb P1 P2 l)<=dl*(k10+G) /\ Rabs (u2 t-Z2 Mb P1 P2 l)<=dl*(k10+G)) /\
 (Rabs (w1 t-w1 s)<=eps*(e4+G)/(s-1) /\ Rabs (w2 t-w2 s)<=eps*(e4+G)/(s-1) /\ Rabs (u1 t-u1 s)<=eps*(e4+G)/(s-1) /\ Rabs (u2 t-u2 s)<=eps*(e4+G)/(s-1)) /\
 (Rabs (a1 t-(x01+W1+(W1-nu*P1+nu*Z1 Mb P1 P2 l)*(t-1)))<=dl*(k11+KA)*(1+t) /\ Rabs (a2 t-(x02+W2+(W2-nu*P2+nu*Z2 Mb P1 P2 l)*(t-1)))<=dl*(k11+KA)*(1+t) /\ Rabs (b1 t-Z1 Mb P1 P2 l*(t-1))<=dl*(k11+KA)*(1+t) /\ Rabs (b2 t-Z2 Mb P1 P2 l*(t-1))<=dl*(k11+KA)*(1+t)).
Proof. pose proof ed as [e1 _]. pose proof KA0 as ka. pose proof mas as [_ [_ [n _]]]. destruct (Rle_or_lt T0 (1+dl)) as [H|H].
 - destruct sortie_tout as [l [L1 [L2 _]]]. exists l. split; auto. split; auto. intros; lra.
 - assert (T1: 0<=1+dl<T0) by lra. destruct (l0c (1+dl) T1 (lt _ T1) ltac:(lra)) as [L1 [L2 _]]. exists l0. split; auto. split; auto. intros s t Hs Ht. assert (Ht': 0<=t<T0) by lra. destruct (sortie_v t Ht' (lt t Ht') s t Hs ltac:(lra)) as [A1_ [A2_ [A3 [A4 [A5 A6]]]]]. destruct (a_b t Ht' (lt t Ht') t ltac:(lra)) as [C1_ C2_].
   pose proof G0 as g0. pose proof kk as [k1 [k2 _]]. pose proof cst0 as [e40 _]. destruct (z_0 t Ht' (lt t Ht') t ltac:(lra)) as [B1_ B2_]. destruct (z_s t Ht' (lt t Ht') s t ltac:(lra) ltac:(lra)) as [B3 B4]. destruct z0v as [Z1_ [Z2_ _]].
   assert (Eg: eps*G<=dl*G) by (apply Rmult_le_compat_r; lra). assert (Es: eps*G/(1+s)<=eps*G/(s-1)). { apply Rmult_le_compat_l. apply Rmult_le_pos; lra. apply Rinv_le_contravar; lra. } assert (P0: 0<=dl*G) by (apply Rmult_le_pos; lra). assert (P1_: 0<=eps*G/(s-1)). { apply Rmult_le_pos. apply Rmult_le_pos; lra. apply Rlt_le,Rinv_0_lt_compat; lra. }
   replace (eps*(e4+G)/(s-1)) with (eps*e4/(s-1)+eps*G/(s-1)) by (field; lra). rewrite (Rmult_plus_distr_l dl k10 G),(Rmult_plus_distr_l dl k11 KA). assert (Un: forall x c, Rabs x<=c -> Rabs (nu*x)<=c). { intros x c Hx. rewrite Rabs_mult,(Rabs_right nu) by lra. pose proof (Rabs_pos x). nra. }
   assert (Kt: 0<=dl*KA*(1+t)) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). rewrite (Rmult_plus_distr_r (dl*k11)). split; [|split]; repeat split; try lra.
   + replace (w1 t-(W1-nu*P1+nu*Z1 Mb P1 P2 l0)) with (nu*(u1 t-Z1 Mb P1 P2 l0)+(z1 t-z1 0)) by (rewrite Z1_; unfold z1; ring). apply ab2. now apply Un. lra.
   + replace (w2 t-(W2-nu*P2+nu*Z2 Mb P1 P2 l0)) with (nu*(u2 t-Z2 Mb P1 P2 l0)+(z2 t-z2 0)) by (rewrite Z2_; unfold z2; ring). apply ab2. now apply Un. lra.
   + replace (w1 t-w1 s) with (nu*(u1 t-u1 s)+(z1 t-z1 s)) by (unfold z1; ring). apply ab2. now apply Un. lra.
   + replace (w2 t-w2 s) with (nu*(u2 t-u2 s)+(z2 t-z2 s)) by (unfold z2; ring). apply ab2. now apply Un. lra.
   + replace (a1 t-(x01+W1+(W1-nu*P1+nu*Z1 Mb P1 P2 l0)*(t-1))) with (nu*(b1 t-Z1 Mb P1 P2 l0*(t-1))+(a1 t-(x01+nu*P1+(W1-nu*P1)*t)-nu*b1 t)) by ring. apply ab2; auto.
   + replace (a2 t-(x02+W2+(W2-nu*P2+nu*Z2 Mb P1 P2 l0)*(t-1))) with (nu*(b2 t-Z2 Mb P1 P2 l0*(t-1))+(a2 t-(x02+nu*P2+(W2-nu*P2)*t)-nu*b2 t)) by ring. apply ab2; auto. Qed.
Theorem bilan27 : (forall t, 0<=t<T0 -> (D*(1+t)<=ra t /\ cmin<=rb t /\ D*(1+t)<=rs t /\ (1+dl<=t -> p0*(t-1)/2<=rb t)) /\ (Rabs (a1 t)<=V5*(1+t) /\ Rabs (a2 t)<=V5*(1+t) /\ Rabs (b1 t)<=V5*(1+t) /\ Rabs (b2 t)<=V5*(1+t)) /\ (Rabs (w1 t)<=V6 /\ Rabs (w2 t)<=V6 /\ Rabs (u1 t)<=V6 /\ Rabs (u2 t)<=V6)).
Proof. intros t Ht. destruct (loin_tjs t Ht) as [L1 L2]. destruct (tailles t Ht) as [S1 [S2 [S3 S4]]]. destruct (vitesses t Ht) as [S5 [S6 [S7 S8]]]. pose proof (rb_min t Ht). destruct (bl_1 t Ht (lt t Ht) C1 t ltac:(lra)) as [_ [_ [A3 _]]]. repeat split; auto; lra. Qed.
End Tout.
End P.
