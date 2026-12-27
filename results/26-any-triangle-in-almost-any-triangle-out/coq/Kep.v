(* Le passage de deux corps l'un pres de l'autre, quand une petite force exterieure les derange.
   Le vecteur (x,y) va de l'un a l'autre, (u,v) est sa derivee. L'attraction est eps*Mb/r^2, la perturbation eps*(gx,gy).
   Au depart : position -P (a un petit decalage pres), vitesse P. Au temps 1, sans attraction, les deux corps se toucheraient.
   On suit l'energie, le moment cinetique et le vecteur de Laplace ; rien n'est lineaire, rien n'est derive par rapport au depart. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26. Open Scope R_scope.
Lemma ab_ x c : Rabs x<=c <-> -c<=x<=c. Proof. split; intro H. now apply Rabs_le_between. now apply Rabs_le_between. Qed.
Lemma ab2 a b A B : Rabs a<=A -> Rabs b<=B -> Rabs (a+b)<=A+B. Proof. intros. eapply Rle_trans. apply Rabs_triang. lra. Qed.
Lemma abm a b A B : Rabs a<=A -> Rabs b<=B -> Rabs (a*b)<=A*B. Proof. intros. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. Qed.
Lemma alg1 Mb l p P1 P2 e1 e2 : 0<p -> 0<Mb -> e1-(((l*p)^2-Mb^2)*P1-2*l*p*Mb*P2)/(Mb^2+(l*p)^2)/p = (Mb*(-(l*p*e2-Mb*e1-(l*P2+Mb*(P1/p))))+l*p*(-(-(l*p*e1)-Mb*e2-(-(l*P1)+Mb*(P2/p)))))/(Mb^2+(l*p)^2).
Proof. intros. assert (0<Mb^2+(l*p)^2) by nra. field. repeat split; lra. Qed.
Lemma alg2 Mb l p P1 P2 e1 e2 : 0<p -> 0<Mb -> e2-(((l*p)^2-Mb^2)*P2+2*l*p*Mb*P1)/(Mb^2+(l*p)^2)/p = (Mb*(-(-(l*p*e1)-Mb*e2-(-(l*P1)+Mb*(P2/p))))+l*p*(l*p*e2-Mb*e1-(l*P2+Mb*(P1/p))))/(Mb^2+(l*p)^2).
Proof. intros. assert (0<Mb^2+(l*p)^2) by nra. field. repeat split; lra. Qed.
Section K.
Variables Mb G E2 V p0 B : R.
Hypotheses (HM : 0<Mb) (HG : 0<=G) (HE2 : 0<=E2) (HV : 1<=V) (Hp0 : 0<p0) (HB : 0<=B).
Variables eps dl : R.
Hypotheses (He : 0<eps) (Hd : 0<dl<=1/2) (Hed : eps<=dl^4) (HeB : eps*B<=1).
Variables P1 P2 be T : R.
Hypotheses (HP1 : Rabs P1<=V) (HP2 : Rabs P2<=V) (Hbe : Rabs be<=B).
Definition p := nr P1 P2. Hypothesis (Hp : p0<=p).
Variables x y u v gx gy : R->R.
Definition r t := nr (x t) (y t).
Hypothesis Rp : forall t, 0<=t<=T -> 0<r t.
Hypotheses (Dx : forall t, 0<=t<=T -> is_derive x t (u t)) (Dy : forall t, 0<=t<=T -> is_derive y t (v t)).
Hypotheses (Du : forall t, 0<=t<=T -> is_derive u t (eps*(-Mb*(x t/r t^3)+gx t))) (Dv : forall t, 0<=t<=T -> is_derive v t (eps*(-Mb*(y t/r t^3)+gy t))).
Hypotheses (Gx : forall t, 0<=t<=T -> Rabs (gx t)<=G/(1+t)^2) (Gy : forall t, 0<=t<=T -> Rabs (gy t)<=G/(1+t)^2).
Hypothesis En : forall t, 0<=t<=T -> Rabs ((u t^2+v t^2)/2-eps*Mb/r t-p^2/2)<=eps*E2.
Hypotheses (X0 : x 0 = -P1-eps*be*P2) (Y0 : y 0 = -P2+eps*be*P1) (U0 : u 0 = P1) (V0 : v 0 = P2).
Lemma dl4 : 0<dl^4<=dl^3 /\ dl^3<=dl^2 /\ dl^2<=dl /\ 0<dl^3 /\ 0<dl^2.
Proof. assert (0<dl^2) by (apply pow_lt; lra). assert (0<dl^3) by (apply pow_lt; lra). assert (0<dl^4) by (apply pow_lt; lra). repeat split; nra. Qed.
Lemma eps1 : eps<=1 /\ eps<=dl /\ eps<=dl^2 /\ eps<=dl^3. Proof. pose proof dl4. repeat split; lra. Qed.
Lemma p2 : p*p = P1^2+P2^2 /\ p*p<=2*V^2 /\ 0<p.
Proof. unfold p. rewrite nr2. apply ab_ in HP1. apply ab_ in HP2. split; auto. split. nra. fold p. lra. Qed.
Definition V1 := 2*V^2+2*E2+Mb+1.
Lemma V1_1 : 1<=V1 /\ V1<=V1*V1. Proof. unfold V1. pose proof (pow2_ge_0 V). split; nra. Qed.
Lemma r2 t : r t*r t = x t^2+y t^2. Proof. apply nr2. Qed.
Lemma cin t eta : 0<=t<=T -> eps<=eta -> r t*nr (u t) (v t)<=V1*sqrt (r t^2+eta^2).
Proof. intros Ht He'. pose proof (Rp t Ht) as R0. pose proof (En t Ht) as E. apply ab_ in E. pose proof (nr0 (u t) (v t)). pose proof V1_1 as [W1 W2]. pose proof p2 as [_ [p3 _]]. pose proof eps1 as [e1 _].
 assert (Q: 0<=r t^2+eta^2) by nra. pose proof (sqrt_pos (r t^2+eta^2)) as S0. pose proof (sqrt_sqrt _ Q) as S1. rewrite <- (Rabs_right (r t*nr (u t) (v t))) by (apply Rle_ge,Rmult_le_pos; lra). apply car_le. nra.
 replace (r t*nr (u t) (v t)*(r t*nr (u t) (v t))) with (r t^2*(nr (u t) (v t)*nr (u t) (v t))) by ring. rewrite nr2. replace (V1*sqrt (r t^2+eta^2)*(V1*sqrt (r t^2+eta^2))) with (V1*V1*(sqrt (r t^2+eta^2)*sqrt (r t^2+eta^2))) by ring. rewrite S1.
 assert (E3: r t^2*(u t^2+v t^2) <= (p^2+2*E2)*r t^2+Mb*(r t^2+eta^2)).
 { assert (F: u t^2+v t^2<=p^2+2*(eps*E2)+2*eps*Mb/r t) by (unfold Rdiv in *; lra). apply Rle_trans with (r t^2*(p^2+2*(eps*E2)+2*eps*Mb/r t)). apply Rmult_le_compat_l; [nra|auto]. replace (r t^2*(p^2+2*(eps*E2)+2*eps*Mb/r t)) with ((p^2+2*(eps*E2))*r t^2+Mb*(2*eps*r t)) by (field; lra).
   apply Rplus_le_compat. apply Rmult_le_compat_r. nra. nra. apply Rmult_le_compat_l. lra. assert (2*eps*r t<=2*eta*r t) by nra. pose proof (pow2_ge_0 (r t-eta)). nra. }
 eapply Rle_trans. exact E3. apply Rle_trans with (V1*(r t^2+eta^2)). 2: { apply Rmult_le_compat_r; lra. } unfold V1. assert ((p^2+2*E2)*r t^2<=(2*V^2+2*E2)*(r t^2+eta^2)). { apply Rmult_le_compat; nra. } pose proof (pow2_ge_0 eta). pose proof (pow2_ge_0 (r t)). nra. Qed.
Definition Q_ eta t := sqrt (r t^2+eta^2).
Lemma Q0 eta t : 0<=t<=T -> 0<Q_ eta t /\ Q_ eta t*Q_ eta t = r t^2+eta^2 /\ r t<=Q_ eta t.
Proof. intro Ht. pose proof (Rp t Ht) as R0. assert (Q: 0<r t^2+eta^2) by nra. unfold Q_. pose proof (sqrt_lt_R0 _ Q). pose proof (sqrt_sqrt _ (Rlt_le _ _ Q)). repeat split; auto. nra. Qed.
Lemma dW t : 0<=t<=T -> is_derive (fun t => x t^2+y t^2) t (2*(x t*u t+y t*v t)).
Proof. intro Ht. apply (is_derive_ext (fun t => x t*x t+y t*y t)). intro s. eqR. ring. pose proof (Dx t Ht) as D1. pose proof (Dy t Ht) as D2.
 replace (2*(x t*u t+y t*v t)) with ((u t*x t+x t*u t)+(v t*y t+y t*v t)) by ring. apply (is_derive_plus (fun t => x t*x t) (fun t => y t*y t)); apply (is_derive_mult (K:=R_AbsRing)); auto; intros; apply Rmult_comm. Qed.
Lemma dQ eta t : 0<=t<=T -> is_derive (Q_ eta) t ((x t*u t+y t*v t)/Q_ eta t).
Proof. intro Ht. destruct (Q0 eta t Ht) as [Q1 [Q2 _]]. apply (is_derive_ext (fun t => sqrt (x t^2+y t^2+eta^2))). intro s. eqR. unfold Q_. f_equal. pose proof (r2 s). nra.
 assert (D: is_derive (fun t => x t^2+y t^2+eta^2) t (2*(x t*u t+y t*v t))). { apply (dpc (fun t => x t^2+y t^2)). now apply dW. }
 assert (Z: x t^2+y t^2+eta^2 = r t^2+eta^2) by (pose proof (r2 t); nra). replace ((x t*u t+y t*v t)/Q_ eta t) with (2*(x t*u t+y t*v t)/(2*sqrt (x t^2+y t^2+eta^2))). apply (is_derive_sqrt (fun t => x t^2+y t^2+eta^2)); auto. rewrite Z. nra. unfold Q_. rewrite Z. unfold Q_ in Q1. field. lra. Qed.
Lemma Qm eta s t : eps<=eta -> 0<=s<=t -> t<=T -> Rabs (Q_ eta t-Q_ eta s)<=V1*(t-s).
Proof. intros He' Hs Ht. apply (acca (Q_ eta) (fun t => (x t*u t+y t*v t)/Q_ eta t)). lra. intros a Ha. apply dQ. lra. intros a Ha. destruct (Q0 eta a ltac:(lra)) as [Q1 _]. pose proof (cin a eta ltac:(lra) He') as C. fold (Q_ eta a) in C. pose proof (nr_cs (x a) (y a) (u a) (v a)) as D. fold (r a) in D.
 unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/Q_ eta a)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). apply Rmult_le_reg_r with (Q_ eta a); auto. rewrite Rmult_assoc,Rinv_l by lra. lra. Qed.
Definition V2 := 4*V+1+V1.
Lemma r0le : r 0<=4*V. Proof. unfold r. eapply Rle_trans. apply nr_s. rewrite X0,Y0. apply ab_ in HP1. apply ab_ in HP2. assert (A: Rabs (eps*be)<=1). { rewrite Rabs_mult,(Rabs_right eps) by lra. apply Rle_trans with (eps*B); auto. apply Rmult_le_compat_l; lra. }
 assert (A1: Rabs (eps*be*P2)<=1*V) by (apply abm; auto; now apply ab_). assert (A2: Rabs (eps*be*P1)<=1*V) by (apply abm; auto; now apply ab_). apply ab_ in A1. apply ab_ in A2. assert (Rabs (-P1-eps*be*P2)<=2*V) by (apply ab_; lra). assert (Rabs (-P2+eps*be*P1)<=2*V) by (apply ab_; lra). lra. Qed.
Lemma R1 t : 0<=t<=T -> r t<=V2*(1+t).
Proof. intro Ht. pose proof eps1 as [e1 _]. pose proof (Qm 1 0 t e1 ltac:(lra) ltac:(lra)) as A. apply ab_ in A. destruct (Q0 1 t Ht) as [_ [_ A1]]. destruct (Q0 1 0 ltac:(lra)) as [A2 [A3 _]]. pose proof r0le. pose proof (Rp 0 ltac:(lra)). assert (Q_ 1 0<=4*V+1). { apply Rnot_lt_le. intro N. nra. } pose proof V1_1. unfold V2. nra. Qed.
Definition E3 := 2*(E2+V2*G).
Lemma V20 : 1<=V2. Proof. pose proof V1_1. unfold V2. lra. Qed.
Lemma E30 : 0<=E3. Proof. pose proof V20. unfold E3. assert (0<=V2*G) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma dW1 t : 0<=t<=T -> is_derive (fun t => 2*(x t*u t+y t*v t)) t (2*(u t^2+v t^2)+2*eps*(-Mb/r t+(x t*gx t+y t*gy t))).
Proof. intro Ht. pose proof (Rp t Ht) as R0. pose proof (r2 t) as R2. pose proof (Dx t Ht) as D1. pose proof (Dy t Ht) as D2. pose proof (Du t Ht) as D3. pose proof (Dv t Ht) as D4.
 replace (2*(u t^2+v t^2)+2*eps*(-Mb/r t+(x t*gx t+y t*gy t))) with (2*((u t*u t+x t*(eps*(-Mb*(x t/r t^3)+gx t)))+(v t*v t+y t*(eps*(-Mb*(y t/r t^3)+gy t))))).
 2: { assert (Z: -Mb/r t = -Mb*(x t^2+y t^2)/r t^3) by (rewrite <- R2; field; lra). rewrite Z. field. lra. }
 apply (is_derive_scal (fun t => x t*u t+y t*v t)). apply (is_derive_plus (fun t => x t*u t) (fun t => y t*v t)); apply (is_derive_mult (K:=R_AbsRing)); auto; intros; apply Rmult_comm. Qed.
Lemma W2low t : 0<=t<=T -> 2*p^2-2*(eps*E3)<=2*(u t^2+v t^2)+2*eps*(-Mb/r t+(x t*gx t+y t*gy t)).
Proof. intro Ht. pose proof (Rp t Ht) as R0. pose proof (En t Ht) as E. apply ab_ in E. pose proof (R1 t Ht) as R. pose proof V20.
 assert (K: Rabs (x t*gx t+y t*gy t)<=2*(V2*G)). { assert (H1: 0<1+t) by lra. assert (Z: forall z g, Rabs z<=r t -> Rabs g<=G/(1+t)^2 -> Rabs (z*g)<=V2*G). { intros z g Hz Hg. apply Rle_trans with (V2*(1+t)*(G/(1+t)^2)). apply abm; lra. replace (V2*(1+t)*(G/(1+t)^2)) with (V2*G*/(1+t)) by (field; lra). rewrite <- (Rmult_1_r (V2*G)) at 2. apply Rmult_le_compat_l. apply Rmult_le_pos; lra. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. }
   replace (2*(V2*G)) with (V2*G+V2*G) by ring. apply ab2; apply Z; auto. apply nr_x. apply nr_y. } apply ab_ in K.
 assert (0<Mb/r t) by (apply Rdiv_lt_0_compat; lra). unfold E3. replace (2*eps*(-Mb/r t+(x t*gx t+y t*gy t))) with (-(2*(eps*Mb/r t))+2*eps*(x t*gx t+y t*gy t)) by (field; lra). assert (0<=eps*Mb/r t) by (unfold Rdiv in *; rewrite Rmult_assoc; apply Rmult_le_pos; lra).
 assert (eps*(x t*gx t+y t*gy t)>= -(eps*(2*(V2*G)))) by nra. nra. Qed.
Lemma W t : 0<=t<=T -> -2*p^2+(2*p^2-2*(eps*E3))*t<=2*(x t*u t+y t*v t) /\ p^2*(1-t)^2-eps*E3*t^2<=r t^2.
Proof. intro Ht. destruct (convexe (fun t => x t^2+y t^2) (fun t => 2*(x t*u t+y t*v t)) (fun t => 2*(u t^2+v t^2)+2*eps*(-Mb/r t+(x t*gx t+y t*gy t))) 0 t (2*p^2-2*(eps*E3))) as [A1 A2]. lra.
 intros s Hs. apply dW. lra. intros s Hs. apply dW1. lra. intros s Hs. apply W2low. lra. cbv beta in *. rewrite X0,Y0,U0,V0 in *. pose proof p2 as [p3 _]. pose proof (r2 t) as R2. replace ((-P1-eps*be*P2)*P1+(-P2+eps*be*P1)*P2) with (-(p*p)) in * by (rewrite p3; ring).
 assert (Z: p*p<=(-P1-eps*be*P2)^2+(-P2+eps*be*P1)^2). { rewrite p3. replace ((-P1-eps*be*P2)^2+(-P2+eps*be*P1)^2) with (P1^2+P2^2+(eps*be)^2*(P1^2+P2^2)) by ring. pose proof (pow2_ge_0 (eps*be)). pose proof (pow2_ge_0 P1). pose proof (pow2_ge_0 P2). nra. } split; nra. Qed.
(* premiere condition sur dl *)
Hypothesis C1 : dl*E3<=p0^2/4.
Lemma eE3 : eps*E3<=p0^2/4*dl^3. Proof. pose proof dl4. pose proof E30. apply Rle_trans with (dl^4*E3). apply Rmult_le_compat_r; lra. replace (dl^4*E3) with (dl^3*(dl*E3)) by ring. nra. Qed.
Lemma avant_r t : 0<=t<=T -> t<=1-dl -> p*(1-t)/2<=r t /\ p0*dl/2<=r t.
Proof. intros Ht H. destruct (W t Ht) as [_ A]. pose proof eE3. pose proof dl4. pose proof p2 as [_ [_ p3]]. pose proof (Rp t Ht). assert (B1: dl^2<=(1-t)^2) by nra. assert (B2: 0<=t^2<=1) by nra. pose proof E30. assert (B3: 0<=eps*E3) by (apply Rmult_le_pos; lra). assert (B4: eps*E3*t^2<=p0^2/4*(1-t)^2). { apply Rle_trans with (eps*E3). nra. apply Rle_trans with (p0^2/4*dl^3); auto. apply Rmult_le_compat_l. nra. lra. }
 assert (B5: p0^2<=p^2) by nra. assert (B6: (p*(1-t)/2)^2<=r t^2) by nra. assert (p*(1-t)/2<=r t). { apply Rnot_lt_le. intro N. nra. } split; auto. nra. Qed.
Lemma apres_r t : 0<=t<=T -> 1+dl<=t -> p*(t-1)/2<=r t.
Proof. intros Ht H. destruct (W t Ht) as [_ A]. pose proof eE3 as E. pose proof dl4. pose proof p2 as [_ [_ p3]]. pose proof (Rp t Ht). assert (B0: t<=(t-1)*(2/dl)). { apply Rmult_le_reg_r with dl. lra. replace ((t-1)*(2/dl)*dl) with (2*(t-1)) by (field; lra). nra. }
 assert (B1: dl^2*t^2<=4*(t-1)^2). { assert (dl*t<=2*(t-1)) by nra. assert (0<=dl*t) by nra. nra. } pose proof E30. assert (B3: 0<=eps*E3) by (apply Rmult_le_pos; lra). assert (B4: eps*E3*t^2<=p0^2/4*(dl*(dl^2*t^2))). { replace (p0^2/4*(dl*(dl^2*t^2))) with (p0^2/4*dl^3*t^2) by ring. apply Rmult_le_compat_r. nra. auto. }
 assert (B5: dl*(dl^2*t^2)<=1/2*(4*(t-1)^2)). { apply Rmult_le_compat; nra. } assert (B7: p0^2<=p^2) by nra. assert (B8: eps*E3*t^2<=p0^2/2*(t-1)^2) by nra. assert (B6: (p*(t-1)/2)^2<=r t^2) by nra. apply Rnot_lt_le. intro N. nra. Qed.
Definition E4 := 4*Mb/p0^2+G. Definition E5 := E4+B*V.
Lemma E40 : 0<=E4 /\ 0<=E5 /\ G<=E4. Proof. unfold E5,E4. assert (0<4*Mb/p0^2) by (apply Rdiv_lt_0_compat; [lra|nra]). assert (0<=B*V) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma g1 t : 0<=t -> G/(1+t)^2<=G.
Proof. intro H. unfold Rdiv. rewrite <- (Rmult_1_r G) at 2. apply Rmult_le_compat_l; auto. rewrite <- Rinv_1. apply Rinv_le_contravar. lra. nra. Qed.
(* la force, connaissant un minorant de la distance *)
Lemma force c t : 0<=t<=T -> 0<c -> c<=r t -> Rabs (eps*(-Mb*(x t/r t^3)+gx t))<=eps*(Mb/c^2+G/(1+t)^2) /\ Rabs (eps*(-Mb*(y t/r t^3)+gy t))<=eps*(Mb/c^2+G/(1+t)^2).
Proof. intros Ht Hc H. destruct (kern (x t) (y t) c Hc H) as [K1 K2]. fold (r t) in K1,K2. assert (Z: forall z g, Rabs z<=/c^2 -> Rabs g<=G/(1+t)^2 -> Rabs (eps*(-Mb*z+g))<=eps*(Mb/c^2+G/(1+t)^2)).
 { intros z g Hz Hg. rewrite Rabs_mult,(Rabs_right eps) by lra. apply Rmult_le_compat_l. lra. apply ab2; auto. rewrite Rabs_mult,Rabs_Ropp,(Rabs_right Mb) by lra. unfold Rdiv. apply Rmult_le_compat_l; lra. } split; apply Z; auto. Qed.
Lemma avant t : 0<=t<=T -> t<=1-dl -> Rabs (u t-P1)<=dl^2*E4 /\ Rabs (v t-P2)<=dl^2*E4 /\ Rabs (x t+P1*(1-t))<=dl^2*E5 /\ Rabs (y t+P2*(1-t))<=dl^2*E5.
Proof. intros Ht H. pose proof dl4 as [d1 [d2 [d3 [d4 d5]]]]. pose proof E40 as [e4 [e5 e6]].
 assert (F: forall s, 0<=s<=t -> Rabs (eps*(-Mb*(x s/r s^3)+gx s))<=dl^2*E4 /\ Rabs (eps*(-Mb*(y s/r s^3)+gy s))<=dl^2*E4).
 { intros s Hs. destruct (avant_r s ltac:(lra) ltac:(lra)) as [_ A]. assert (c0: 0<p0*dl/2) by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra|lra]). destruct (force (p0*dl/2) s ltac:(lra) c0 A) as [F1 F2]. pose proof (g1 s ltac:(lra)) as Gs.
   assert (Z: eps*(Mb/(p0*dl/2)^2+G/(1+s)^2)<=dl^2*E4). { assert (Z1: Mb/(p0*dl/2)^2 = 4*Mb/p0^2*/dl^2) by (field; lra). rewrite Z1. assert (0<4*Mb/p0^2) by (apply Rdiv_lt_0_compat; [lra|nra]). unfold E4. rewrite !Rmult_plus_distr_l. apply Rplus_le_compat.
     - apply Rle_trans with (dl^4*(4*Mb/p0^2*/dl^2)). apply Rmult_le_compat_r. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat; lra. lra. right. field. lra. - apply Rmult_le_compat; try lra. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. nra. } lra. }
 assert (U: forall s, 0<=s<=t -> Rabs (u s-P1)<=dl^2*E4 /\ Rabs (v s-P2)<=dl^2*E4). { intros s Hs. assert (Hk: 0<=dl^2*E4) by (apply Rmult_le_pos; lra). rewrite <- U0,<- V0. split.
   - apply Rle_trans with (dl^2*E4*(s-0)). apply (acca u (fun t => eps*(-Mb*(x t/r t^3)+gx t))). lra. intros; apply Du; lra. intros a Ha; apply F; lra. nra.
   - apply Rle_trans with (dl^2*E4*(s-0)). apply (acca v (fun t => eps*(-Mb*(y t/r t^3)+gy t))). lra. intros; apply Dv; lra. intros a Ha; apply F; lra. nra. }
 split. apply U; lra. split. apply U; lra. assert (Hk: 0<=dl^2*E4) by (apply Rmult_le_pos; lra).
 assert (Eb: eps*B*V<=dl^2*(B*V)). { rewrite Rmult_assoc. apply Rmult_le_compat_r. apply Rmult_le_pos; lra. lra. } assert (b1: Rabs (eps*be)<=eps*B) by (rewrite Rabs_mult,(Rabs_right eps) by lra; apply Rmult_le_compat_l; lra).
 assert (b2: Rabs (eps*be*P2)<=eps*B*V) by now apply abm. assert (b3: Rabs (eps*be*P1)<=eps*B*V) by now apply abm.
 assert (Ax: Rabs ((x t-P1*t)-(x 0-P1*0))<=dl^2*E4*(t-0)). { apply (acca (fun t => x t-P1*t) (fun t => u t-P1)). lra. intros s Hs. apply (is_derive_minus x (fun t => P1*t)). apply Dx; lra. auto_derive; auto; ring. intros s Hs. apply U; lra. }
 assert (Ay: Rabs ((y t-P2*t)-(y 0-P2*0))<=dl^2*E4*(t-0)). { apply (acca (fun t => y t-P2*t) (fun t => v t-P2)). lra. intros s Hs. apply (is_derive_minus y (fun t => P2*t)). apply Dy; lra. auto_derive; auto; ring. intros s Hs. apply U; lra. }
 assert (Hk': dl^2*E4*(t-0)<=dl^2*E4) by nra. rewrite X0 in Ax. rewrite Y0 in Ay. unfold E5. apply ab_ in Ax. apply ab_ in Ay. apply ab_ in b2. apply ab_ in b3. split; apply ab_; lra. Qed.
Definition K5 := 2*(V+E5)+1+2*V1.
Lemma K50 : 1<=K5. Proof. pose proof E40. pose proof V1_1. unfold K5. lra. Qed.
Lemma fen t : t<=T -> 1-dl<=t<=1+dl -> Q_ dl t<=dl*K5 /\ r t<=dl*K5.
Proof. intros Ht H. pose proof dl4 as [d1 [d2 [d3 [d4 d5]]]]. pose proof E40 as [e4 [e5 e6]]. destruct (avant (1-dl) ltac:(lra) ltac:(lra)) as [_ [_ [A1 A2]]]. replace (1-(1-dl)) with dl in * by ring. pose proof eps1 as [_ [e1 _]]. pose proof (Qm dl (1-dl) t e1 ltac:(lra) Ht) as M. apply ab_ in M.
 destruct (Q0 dl (1-dl) ltac:(lra)) as [B1 [B2 B3]]. destruct (Q0 dl t ltac:(lra)) as [_ [_ B4]]. pose proof (Rp (1-dl) ltac:(lra)) as R0. pose proof (nr_s (x (1-dl)) (y (1-dl))) as S. fold (r (1-dl)) in S.
 assert (Sx: Rabs (x (1-dl))<=dl*(V+E5)). { apply ab_. apply ab_ in A1. apply ab_ in HP1. assert (dl^2*E5<=dl*E5) by (apply Rmult_le_compat_r; lra). split; nra. } assert (Sy: Rabs (y (1-dl))<=dl*(V+E5)). { apply ab_. apply ab_ in A2. apply ab_ in HP2. assert (dl^2*E5<=dl*E5) by (apply Rmult_le_compat_r; lra). split; nra. }
 assert (Q_ dl (1-dl)<=r (1-dl)+dl). { apply Rnot_lt_le. intro N. nra. } pose proof V1_1. assert (V1*(t-(1-dl))<=V1*(2*dl)) by (apply Rmult_le_compat_l; lra). unfold K5. nra. Qed.
Definition L t := x t*v t-y t*u t.
Lemma dL t : 0<=t<=T -> is_derive L t (eps*(x t*gy t-y t*gx t)).
Proof. intro Ht. pose proof (Rp t Ht) as R0. pose proof (Dx t Ht) as D1. pose proof (Dy t Ht) as D2. pose proof (Du t Ht) as D3. pose proof (Dv t Ht) as D4.
 replace (eps*(x t*gy t-y t*gx t)) with ((u t*v t+x t*(eps*(-Mb*(y t/r t^3)+gy t)))-(v t*u t+y t*(eps*(-Mb*(x t/r t^3)+gx t)))) by (field; lra).
 apply (is_derive_minus (fun t => x t*v t) (fun t => y t*u t)); apply (is_derive_mult (K:=R_AbsRing)); auto; intros; apply Rmult_comm. Qed.
Lemma gfen t : t<=T -> 1-dl<=t<=1+dl -> Rabs (gx t)<=G /\ Rabs (gy t)<=G.
Proof. intros Ht H. pose proof (g1 t ltac:(lra)). pose proof (Gx t ltac:(lra)). pose proof (Gy t ltac:(lra)). lra. Qed.
Lemma Lfen t : t<=T -> 1-dl<=t<=1+dl -> Rabs (L t/eps-L (1-dl)/eps)<=dl^2*(4*K5*G).
Proof. intros Ht H. replace (L t/eps-L (1-dl)/eps) with (/eps*(L t-L (1-dl))) by (field; lra). rewrite Rabs_mult,(Rabs_right (/eps)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). pose proof K50.
 apply Rmult_le_reg_l with eps; auto. rewrite <- Rmult_assoc,Rinv_r,Rmult_1_l by lra. apply Rle_trans with (eps*(dl*K5*G+dl*K5*G)*(t-(1-dl))).
 - apply (acca L (fun t => eps*(x t*gy t-y t*gx t))). lra. intros s Hs. apply dL. lra. intros s Hs. destruct (gfen s ltac:(lra) ltac:(lra)) as [F1 F2]. destruct (fen s ltac:(lra) ltac:(lra)) as [_ F3]. rewrite Rabs_mult,(Rabs_right eps) by lra. apply Rmult_le_compat_l. lra. unfold Rminus. apply ab2. apply abm; auto. eapply Rle_trans. apply nr_x. exact F3. rewrite Rabs_Ropp. apply abm; auto. eapply Rle_trans. apply nr_y. exact F3.
 - rewrite Rmult_assoc. apply Rmult_le_compat_l. lra. assert (0<=dl*K5*G). { apply Rmult_le_pos; auto. apply Rmult_le_pos; lra. } apply Rle_trans with ((dl*K5*G+dl*K5*G)*(2*dl)). apply Rmult_le_compat_l; lra. right. ring. Qed.
Definition A1 t := L t/eps*v t-Mb*(x t/r t). Definition A2 t := -(L t/eps*u t)-Mb*(y t/r t).
Lemma dxr t : 0<=t<=T -> is_derive (fun t => x t/r t) t (-(y t*L t/r t^3)) /\ is_derive (fun t => y t/r t) t (x t*L t/r t^3).
Proof. intro Ht. pose proof (Rp t Ht) as R0. pose proof (Dx t Ht) as D1. pose proof (Dy t Ht) as D2. pose proof (dnr x y t _ _ D1 D2 R0) as D. fold (r t) in D. pose proof (r2 t) as R2. split.
 - replace (-(y t*L t/r t^3)) with ((u t*r t-x t*((x t*u t+y t*v t)/r t))/r t^2). apply (is_derive_div x r t _ _ D1 D). lra. unfold L. replace (r t^3) with (r t*(r t*r t)) by ring. replace (r t^2) with (r t*r t) by ring. replace (u t*r t-x t*((x t*u t+y t*v t)/r t)) with ((u t*(r t*r t)-x t*(x t*u t+y t*v t))/r t) by (field; lra). rewrite R2. assert (0<x t^2+y t^2) by nra. field. split; lra.
 - replace (x t*L t/r t^3) with ((v t*r t-y t*((x t*u t+y t*v t)/r t))/r t^2). apply (is_derive_div y r t _ _ D2 D). lra. unfold L. replace (r t^3) with (r t*(r t*r t)) by ring. replace (r t^2) with (r t*r t) by ring. replace (v t*r t-y t*((x t*u t+y t*v t)/r t)) with ((v t*(r t*r t)-y t*(x t*u t+y t*v t))/r t) by (field; lra). rewrite R2. assert (0<x t^2+y t^2) by nra. field. split; lra. Qed.
Lemma dA t : 0<=t<=T -> is_derive A1 t ((x t*gy t-y t*gx t)*v t+L t*gy t) /\ is_derive A2 t (-((x t*gy t-y t*gx t)*u t+L t*gx t)).
Proof. intro Ht. pose proof (Rp t Ht) as R0. destruct (dxr t Ht) as [D1 D2]. pose proof (Du t Ht) as D3. pose proof (Dv t Ht) as D4. assert (D5: is_derive (fun t => L t/eps) t (x t*gy t-y t*gx t)). { apply (is_derive_ext (fun t => /eps*L t)). intro s. eqR. field. lra. replace (x t*gy t-y t*gx t) with (/eps*(eps*(x t*gy t-y t*gx t))) by (field; lra). apply (is_derive_scal L t (/eps)). now apply dL. }
 split.
 - replace ((x t*gy t-y t*gx t)*v t+L t*gy t) with (((x t*gy t-y t*gx t)*v t+L t/eps*(eps*(-Mb*(y t/r t^3)+gy t)))-Mb*(-(y t*L t/r t^3))) by (field; lra). apply (is_derive_minus (fun t => L t/eps*v t) (fun t => Mb*(x t/r t))). apply (is_derive_mult (K:=R_AbsRing) (fun t => L t/eps) v); auto; intros; apply Rmult_comm. apply (is_derive_scal (fun t => x t/r t)); auto.
 - replace (-((x t*gy t-y t*gx t)*u t+L t*gx t)) with (-((x t*gy t-y t*gx t)*u t+L t/eps*(eps*(-Mb*(x t/r t^3)+gx t)))-Mb*(x t*L t/r t^3)) by (field; lra). apply (is_derive_minus (fun t => -(L t/eps*u t)) (fun t => Mb*(y t/r t))). apply (is_derive_opp (fun t => L t/eps*u t)). apply (is_derive_mult (K:=R_AbsRing) (fun t => L t/eps) u); auto; intros; apply Rmult_comm. apply (is_derive_scal (fun t => y t/r t)); auto. Qed.
Definition K6 := 6*G*V1*K5.
Lemma Afen t : t<=T -> 1-dl<=t<=1+dl -> Rabs (A1 t-A1 (1-dl))<=dl^2*K6 /\ Rabs (A2 t-A2 (1-dl))<=dl^2*K6.
Proof. intros Ht H. pose proof K50. pose proof V1_1 as [v1 _]. pose proof eps1 as [_ [e1 _]].
 assert (Z: forall s, 1-dl<=s<=t -> Rabs ((x s*gy s-y s*gx s)*v s+L s*gy s)<=3*(G*(V1*(dl*K5))) /\ Rabs (-((x s*gy s-y s*gx s)*u s+L s*gx s))<=3*(G*(V1*(dl*K5)))).
 { intros s Hs. destruct (gfen s ltac:(lra) ltac:(lra)) as [F1 F2]. destruct (fen s ltac:(lra) ltac:(lra)) as [F3 _]. pose proof (cin s dl ltac:(lra) e1) as C. fold (Q_ dl s) in C. assert (C': r s*nr (u s) (v s)<=V1*(dl*K5)). { eapply Rle_trans. exact C. apply Rmult_le_compat_l; lra. }
   assert (Y: forall z w g, Rabs z<=r s -> Rabs w<=nr (u s) (v s) -> Rabs g<=G -> Rabs (z*w*g)<=G*(V1*(dl*K5))). { intros z w g Hz Hw Hg. rewrite (Rmult_comm G). apply abm; auto. eapply Rle_trans; [|exact C']. now apply abm. }
   assert (YL: forall g, Rabs g<=G -> Rabs (L s*g)<=G*(V1*(dl*K5))). { intros g Hg. rewrite (Rmult_comm G). apply abm; auto. eapply Rle_trans; [|exact C']. apply nr_cr. }
   replace (3*(G*(V1*(dl*K5)))) with (G*(V1*(dl*K5))+G*(V1*(dl*K5))+G*(V1*(dl*K5))) by ring. pose proof (nr_x (x s) (y s)). pose proof (nr_y (x s) (y s)). pose proof (nr_x (u s) (v s)). pose proof (nr_y (u s) (v s)). split.
   - replace ((x s*gy s-y s*gx s)*v s+L s*gy s) with (x s*v s*gy s+y s*v s*(-gx s)+L s*gy s) by ring. apply ab2; [apply ab2|]; auto. apply Y; auto. now rewrite Rabs_Ropp.
   - replace (-((x s*gy s-y s*gx s)*u s+L s*gx s)) with (x s*u s*(-gy s)+y s*u s*gx s+L s*(-gx s)) by ring. apply ab2; [apply ab2|]; auto. apply Y; auto. now rewrite Rabs_Ropp. apply YL. now rewrite Rabs_Ropp. }
 assert (Pk: 0<=3*(G*(V1*(dl*K5)))). { apply Rmult_le_pos. lra. apply Rmult_le_pos; auto. apply Rmult_le_pos. lra. apply Rmult_le_pos; lra. } assert (Fin: 3*(G*(V1*(dl*K5)))*(t-(1-dl))<=dl^2*K6). { apply Rle_trans with (3*(G*(V1*(dl*K5)))*(2*dl)). apply Rmult_le_compat_l; lra. right. unfold K6. ring. }
 split; (eapply Rle_trans; [|exact Fin]).
 - apply (acca A1 (fun t => (x t*gy t-y t*gx t)*v t+L t*gy t)). lra. intros s Hs. apply dA. lra. intros s Hs. apply Z. lra. - apply (acca A2 (fun t => -((x t*gy t-y t*gx t)*u t+L t*gx t))). lra. intros s Hs. apply dA. lra. intros s Hs. apply Z. lra. Qed.
(* la sortie : la direction ne depend que du moment cinetique a l'entree *)
Variable La : R. Hypotheses (HLa : 0<=La) (HT : 1+dl<=T) (Hl0 : Rabs (L (1-dl)/eps)<=La).
Definition l0 := L (1-dl)/eps.
Definition Z1 l := (((l*p)^2-Mb^2)*P1-2*l*p*Mb*P2)/(Mb^2+(l*p)^2).
Definition Z2 l := (((l*p)^2-Mb^2)*P2+2*l*p*Mb*P1)/(Mb^2+(l*p)^2).
Lemma Zn l : Z1 l^2+Z2 l^2 = p^2.
Proof. pose proof p2 as [p3 _]. assert (0<Mb^2+(l*p)^2) by nra. transitivity (P1^2+P2^2). unfold Z1,Z2. field. lra. rewrite <- p3. ring. Qed.
Lemma entree : Rabs (x (1-dl)/r (1-dl)+P1/p)<=dl*(6*E5/p0) /\ Rabs (y (1-dl)/r (1-dl)+P2/p)<=dl*(6*E5/p0).
Proof. destruct (avant (1-dl) ltac:(lra) ltac:(lra)) as [_ [_ [B1 B2]]]. replace (1-(1-dl)) with dl in * by ring. destruct (avant_r (1-dl) ltac:(lra) ltac:(lra)) as [_ R0]. pose proof p2 as [_ [_ p3]]. pose proof (Rp (1-dl) ltac:(lra)) as R0'. set (t0 := 1-dl) in *. pose proof E40 as [_ [e5 _]]. pose proof dl4 as [_ [_ [_ [_ d5]]]].
 assert (N: Rabs (r t0-p*dl)<=2*(dl^2*E5)). { assert (Np: nr (-P1*dl) (-P2*dl) = p*dl). { unfold p,nr. replace ((-P1*dl)^2+(-P2*dl)^2) with ((P1^2+P2^2)*(dl*dl)) by ring. rewrite sqrt_mult_alt by nra. now rewrite sqrt_square by lra. } rewrite <- Np. eapply Rle_trans. apply nr_ec. eapply Rle_trans. apply nr_s. replace (x t0--P1*dl) with (x t0+P1*dl) by ring. replace (y t0--P2*dl) with (y t0+P2*dl) by ring. lra. }
 assert (Z: forall w Q, Rabs Q<=p -> Rabs (w+Q*dl)<=dl^2*E5 -> Rabs (w/r t0+Q/p)<=dl*(6*E5/p0)).
 { intros w Q HQ Hw. replace (w/r t0+Q/p) with (((w+Q*dl)*p+Q*(r t0-p*dl))*/(r t0*p)) by (field; lra). assert (Pi: 0</(r t0*p)) by (apply Rinv_0_lt_compat; apply Rmult_lt_0_compat; lra). rewrite Rabs_mult,(Rabs_right (/(r t0*p))) by lra. apply Rle_trans with ((dl^2*E5*p+p*(2*(dl^2*E5)))*/(r t0*p)).
   apply Rmult_le_compat_r. lra. apply ab2; apply abm; auto. rewrite Rabs_right; lra. replace ((dl^2*E5*p+p*(2*(dl^2*E5)))*/(r t0*p)) with (3*(dl^2*E5)*/r t0) by (field; lra). apply Rle_trans with (3*(dl^2*E5)*/(p0*dl/2)). apply Rmult_le_compat_l. nra. apply Rinv_le_contravar; auto. apply Rmult_lt_0_compat; nra. right. field. lra. }
 split; apply Z; auto; unfold p. apply nr_x. apply nr_y. Qed.
Definition ka := 2*(La+4*K5*G)/p0. Definition kb := 2*E2+4*Mb/p0+ka^2.
Definition K8 := K6+La*E4+Mb*(6*E5/p0)+(4*K5*G*(2*V+kb/p0)+La*(kb/p0)+(La+4*K5*G)*ka).
Definition K9 := kb/p0+2*V*(2*K8/Mb)+ka.
Lemma kpos : 0<=4*K5*G /\ 0<=ka /\ 0<=kb /\ 0<=kb/p0 /\ 0<=K6 /\ 0<=K8.
Proof. pose proof K50. pose proof V1_1 as [v1 _]. pose proof E40 as [e4 [e5 e6]]. assert (A: 0<=4*K5*G) by (apply Rmult_le_pos; lra). assert (B0: 0<=ka) by (unfold ka; apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra]). assert (C: 0<=kb). { unfold kb. pose proof (pow2_ge_0 ka). assert (0<4*Mb/p0) by (apply Rdiv_lt_0_compat; lra). lra. }
 assert (D: 0<=kb/p0) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra]). assert (E: 0<=K6). { unfold K6. apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; lra. } repeat split; auto. unfold K8. assert (0<=La*E4) by now apply Rmult_le_pos. assert (0<=Mb*(6*E5/p0)). { apply Rmult_le_pos. lra. apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra]. }
 assert (0<=4*K5*G*(2*V+kb/p0)) by (apply Rmult_le_pos; lra). assert (0<=La*(kb/p0)) by now apply Rmult_le_pos. assert (0<=(La+4*K5*G)*ka) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma p2V : p<=2*V. Proof. pose proof p2 as [_ [p3 p4]]. nra. Qed.
Lemma sortie : Rabs (u (1+dl)-Z1 l0)<=dl*K9 /\ Rabs (v (1+dl)-Z2 l0)<=dl*K9.
Proof. pose proof dl4 as [d1 [d2 [d3 [d4 d5]]]]. pose proof kpos as [k1 [k2 [k3 [k4 [k5 k6]]]]]. pose proof p2 as [p3 [_ p4]]. pose proof p2V as pV. pose proof E40 as [e4 [e5 _]]. set (t1 := 1+dl) in *. assert (E1: t1 = 1+dl) by reflexivity. assert (H1: 0<=t1<=T) by lra. pose proof (Rp t1 H1) as R0. pose proof (apres_r t1 H1 ltac:(lra)) as Rb. replace (t1-1) with dl in Rb by (unfold t1; ring).
 assert (Rb': p0*dl/2<=r t1) by nra. set (rr := r t1) in *. set (e1 := x t1/rr). set (e2 := y t1/rr). set (lm := L t1/eps). set (rd := (x t1*u t1+y t1*v t1)/rr). set (ta := L t1/rr). pose proof (r2 t1) as R2. fold rr in R2.
 assert (Ue: u t1 = rd*e1-ta*e2 /\ v t1 = rd*e2+ta*e1). { unfold rd,e1,e2,ta,L. assert (Z: x t1^2+y t1^2<>0) by nra. split; field_simplify; try lra; replace (rr^2) with (x t1^2+y t1^2) by nra; field; auto. }
 assert (E12: e1^2+e2^2 = 1). { unfold e1,e2. replace ((x t1/rr)^2+(y t1/rr)^2) with ((x t1^2+y t1^2)/(rr*rr)) by (field; lra). rewrite <- R2. field. lra. }
 assert (Be: Rabs e1<=1 /\ Rabs e2<=1) by (split; apply car_le; nra).
 assert (Lm: Rabs (lm-l0)<=dl^2*(4*K5*G)) by (apply Lfen; lra). assert (Lmb: Rabs lm<=La+4*K5*G). { replace lm with (l0+(lm-l0)) by ring. apply ab2; auto. eapply Rle_trans. exact Lm. rewrite <- (Rmult_1_l (4*K5*G)) at 2. apply Rmult_le_compat_r; auto. lra. }
 assert (Ta: Rabs ta<=dl*ka). { replace ta with (eps*lm*/rr) by (unfold ta,lm; field; lra). assert (Ir: 0</rr<=2/(p0*dl)). { split. now apply Rinv_0_lt_compat. replace (2/(p0*dl)) with (/(p0*dl/2)) by (field; lra). apply Rinv_le_contravar; auto. apply Rmult_lt_0_compat; nra. } rewrite !Rabs_mult,(Rabs_right eps),(Rabs_right (/rr)) by lra.
   apply Rle_trans with (dl^4*(La+4*K5*G)*(2/(p0*dl))). apply Rmult_le_compat; try lra. apply Rmult_le_pos. lra. apply Rabs_pos. apply Rmult_le_compat; try lra. apply Rabs_pos. replace (dl^4*(La+4*K5*G)*(2/(p0*dl))) with (dl^3*ka) by (unfold ka; field; lra). apply Rmult_le_compat_r; lra. }
 assert (Rd0: 0<rd). { destruct (W t1 H1) as [A _]. pose proof eE3 as E. assert (E': eps*E3<=p^2/4*dl). { apply Rle_trans with (p0^2/4*dl^3); auto. apply Rmult_le_compat; nra. } unfold rd. apply Rdiv_lt_0_compat; auto. pose proof E30. assert (z0: 0<=eps*E3) by (apply Rmult_le_pos; lra). assert (p5: 0<p^2) by nra. set (z := eps*E3) in *. assert (z1: z*dl<=z*(1/2)) by (apply Rmult_le_compat_l; lra). assert (z2: 0<p^2*dl) by (apply Rmult_lt_0_compat; lra). replace (-2*p^2+(2*p^2-2*z)*t1) with (2*(p^2*dl)-2*z-2*(z*dl)) in A by (rewrite E1; ring). lra. }
 assert (Cv: Rabs (u t1^2+v t1^2-p^2)<=dl*(2*E2+4*Mb/p0)). { pose proof (En t1 H1) as A. apply ab_ in A. fold rr in A. assert (Ep: 0<=eps*Mb/rr<=dl*(2*Mb/p0)). { assert (Ir: 0</rr<=2/(p0*dl)). { split. now apply Rinv_0_lt_compat. replace (2/(p0*dl)) with (/(p0*dl/2)) by (field; lra). apply Rinv_le_contravar; auto. apply Rmult_lt_0_compat; nra. } split. apply Rmult_le_pos; [apply Rmult_le_pos|]; lra. unfold Rdiv at 1. apply Rle_trans with (dl^2*Mb*(2/(p0*dl))). apply Rmult_le_compat; try lra. apply Rmult_le_pos; lra. apply Rmult_le_compat_r; lra. right. field. lra. }
   assert (Ee: 0<=eps*E2<=dl*E2). { split. apply Rmult_le_pos; lra. apply Rmult_le_compat_r; lra. } apply ab_. replace (dl*(2*E2+4*Mb/p0)) with (2*(dl*E2)+2*(dl*(2*Mb/p0))) by (field; lra). lra. }
 assert (Rd2: Rabs (rd^2-p^2)<=dl*kb). { assert (Q: rd^2 = u t1^2+v t1^2-ta^2). { destruct Ue as [-> ->]. replace ((rd*e1-ta*e2)^2+(rd*e2+ta*e1)^2-ta^2) with ((rd^2+ta^2)*(e1^2+e2^2)-ta^2) by ring. rewrite E12. ring. } rewrite Q. assert (T2: 0<=ta^2<=dl*ka^2). { split. apply pow2_ge_0. apply ab_ in Ta. assert (ta^2<=(dl*ka)^2) by nra. assert ((dl*ka)^2<=dl*ka^2). { replace ((dl*ka)^2) with (dl^2*ka^2) by ring. apply Rmult_le_compat_r. apply pow2_ge_0. lra. } lra. } apply ab_ in Cv. apply ab_. unfold kb. nra. }
 assert (Rd: Rabs (rd-p)<=dl*(kb/p0)). { apply ab_ in Rd2. assert (Z: Rabs (rd-p)*p0<=dl*kb). { apply Rle_trans with (Rabs (rd-p)*(rd+p)). apply Rmult_le_compat_l. apply Rabs_pos. lra. rewrite <- (Rabs_right (rd+p)) by lra. rewrite <- Rabs_mult. apply ab_. replace ((rd-p)*(rd+p)) with (rd^2-p^2) by ring. exact Rd2. } apply Rmult_le_reg_r with p0; auto. replace (dl*(kb/p0)*p0) with (dl*kb) by (field; lra). exact Z. }
 assert (Rdb: Rabs rd<=2*V+kb/p0). { replace rd with (p+(rd-p)) by ring. apply ab2. rewrite Rabs_right; lra. eapply Rle_trans. exact Rd. rewrite <- (Rmult_1_l (kb/p0)) at 2. apply Rmult_le_compat_r; lra. }
 destruct (Afen t1 ltac:(lra) ltac:(lra)) as [F1 F2]. destruct entree as [G1 G2]. destruct (avant (1-dl) ltac:(lra) ltac:(lra)) as [H2 [H3 _]]. unfold A1,A2 in F1,F2. fold l0 in F1,F2. fold lm rr in F1,F2. fold e1 in F1. fold e2 in F2.
 assert (Er: Rabs (lm*rd-l0*p)<=dl*(4*K5*G*(2*V+kb/p0)+La*(kb/p0))). { replace (lm*rd-l0*p) with ((lm-l0)*rd+l0*(rd-p)) by ring. replace (dl*(4*K5*G*(2*V+kb/p0)+La*(kb/p0))) with (dl*(4*K5*G)*(2*V+kb/p0)+La*(dl*(kb/p0))) by ring. apply ab2; apply abm; auto. eapply Rle_trans. exact Lm. apply Rmult_le_compat_r; lra. }
 assert (Et: Rabs (lm*ta)<=dl*((La+4*K5*G)*ka)). { replace (dl*((La+4*K5*G)*ka)) with ((La+4*K5*G)*(dl*ka)) by ring. now apply abm. }
 assert (Kd: dl^2*K6<=dl*K6) by (apply Rmult_le_compat_r; lra). assert (Ed: dl^2*E4<=dl*E4) by (apply Rmult_le_compat_r; lra).
 assert (X1: Rabs (l0*p*e2-Mb*e1-(l0*P2+Mb*(P1/p)))<=dl*K8).
 { replace (l0*p*e2-Mb*e1-(l0*P2+Mb*(P1/p))) with ((lm*v t1-Mb*e1-(l0*v (1-dl)-Mb*(x (1-dl)/r (1-dl))))+l0*(v (1-dl)-P2)+(-Mb)*(x (1-dl)/r (1-dl)+P1/p)+(-(lm*rd-l0*p)*e2+-(lm*ta)*e1)) by (destruct Ue as [_ ->]; ring).
   replace (dl*K8) with (dl*K6+La*(dl*E4)+Mb*(dl*(6*E5/p0))+(dl*(4*K5*G*(2*V+kb/p0)+La*(kb/p0))*1+dl*((La+4*K5*G)*ka)*1)) by (unfold K8; ring). apply ab2; [apply ab2; [apply ab2|]|apply ab2].
   lra. apply abm; auto. lra. apply abm; auto. rewrite Rabs_Ropp,Rabs_right; lra. apply abm; try apply Be. now rewrite Rabs_Ropp. apply abm; try apply Be. now rewrite Rabs_Ropp. }
 assert (X2: Rabs (-(l0*p*e1)-Mb*e2-(-(l0*P1)+Mb*(P2/p)))<=dl*K8).
 { replace (-(l0*p*e1)-Mb*e2-(-(l0*P1)+Mb*(P2/p))) with ((-(lm*u t1)-Mb*e2-(-(l0*u (1-dl))-Mb*(y (1-dl)/r (1-dl))))+-l0*(u (1-dl)-P1)+(-Mb)*(y (1-dl)/r (1-dl)+P2/p)+((lm*rd-l0*p)*e1+-(lm*ta)*e2)) by (destruct Ue as [-> _]; ring).
   replace (dl*K8) with (dl*K6+La*(dl*E4)+Mb*(dl*(6*E5/p0))+(dl*(4*K5*G*(2*V+kb/p0)+La*(kb/p0))*1+dl*((La+4*K5*G)*ka)*1)) by (unfold K8; ring). apply ab2; [apply ab2; [apply ab2|]|apply ab2].
   lra. apply abm. rewrite Rabs_Ropp; auto. lra. apply abm; auto. rewrite Rabs_Ropp,Rabs_right; lra. apply abm; auto. apply Be. apply abm; try apply Be. now rewrite Rabs_Ropp. }
 set (S_ := Mb^2+(l0*p)^2). assert (S0: 0<S_) by (unfold S_; pose proof (pow2_ge_0 (l0*p)); nra). assert (Sb: (Mb+Rabs (l0*p))/S_<=2/Mb). { apply Rmult_le_reg_r with (S_*Mb). apply Rmult_lt_0_compat; lra. replace ((Mb+Rabs (l0*p))/S_*(S_*Mb)) with ((Mb+Rabs (l0*p))*Mb) by (field; lra). replace (2/Mb*(S_*Mb)) with (2*S_) by (field; lra). unfold S_. rewrite <- (pow2_abs (l0*p)). pose proof (pow2_ge_0 (Mb-Rabs (l0*p))). pose proof (Rabs_pos (l0*p)). nra. }
 assert (Cb: forall a b, Rabs a<=dl*K8 -> Rabs b<=dl*K8 -> Rabs ((Mb*a+l0*p*b)/S_)<=dl*(2*K8/Mb)).
 { intros a b Ha Hb. unfold Rdiv at 1. rewrite Rabs_mult,(Rabs_right (/S_)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). apply Rle_trans with ((Mb*(dl*K8)+Rabs (l0*p)*(dl*K8))*/S_). apply Rmult_le_compat_r. now apply Rlt_le,Rinv_0_lt_compat. apply ab2; apply abm; auto. rewrite Rabs_right; lra. lra.
   replace ((Mb*(dl*K8)+Rabs (l0*p)*(dl*K8))*/S_) with (dl*K8*((Mb+Rabs (l0*p))/S_)) by (field; lra). apply Rle_trans with (dl*K8*(2/Mb)). apply Rmult_le_compat_l; auto. apply Rmult_le_pos; lra. right. field. lra. }
 assert (Y1: Rabs (e1-Z1 l0/p)<=dl*(2*K8/Mb)). { unfold Z1. rewrite (alg1 Mb l0 p P1 P2 e1 e2 p4 HM). apply Cb; now rewrite Rabs_Ropp. }
 assert (Y2: Rabs (e2-Z2 l0/p)<=dl*(2*K8/Mb)). { unfold Z2. rewrite (alg2 Mb l0 p P1 P2 e1 e2 p4 HM). apply Cb; auto. now rewrite Rabs_Ropp. }
 assert (Pp: Rabs p<=2*V) by (rewrite Rabs_right; lra). split.
 - replace (u t1-Z1 l0) with ((rd-p)*e1+p*(e1-Z1 l0/p)+-ta*e2) by (destruct Ue as [-> _]; field; lra). replace (dl*K9) with (dl*(kb/p0)*1+2*V*(dl*(2*K8/Mb))+dl*ka*1) by (unfold K9; ring). apply ab2; [apply ab2|]; apply abm; auto; try apply Be. now rewrite Rabs_Ropp.
 - replace (v t1-Z2 l0) with ((rd-p)*e2+p*(e2-Z2 l0/p)+ta*e1) by (destruct Ue as [_ ->]; field; lra). replace (dl*K9) with (dl*(kb/p0)*1+2*V*(dl*(2*K8/Mb))+dl*ka*1) by (unfold K9; ring). apply ab2; [apply ab2|]; apply abm; auto; try apply Be. Qed.
(* apres la sortie : la vitesse ne change presque plus *)
Lemma loin s t : 1+dl<=s<=t -> t<=T -> Rabs (u t-u s)<=eps*E4/(s-1) /\ Rabs (v t-v s)<=eps*E4/(s-1).
Proof. intros Hs Ht. pose proof E40 as [e4 [_ e6]]. pose proof p2 as [_ [_ p4]].
 assert (F: forall a, s<=a<=t -> Rabs (eps*(-Mb*(x a/r a^3)+gx a))<=eps*E4/(a-1)^2 /\ Rabs (eps*(-Mb*(y a/r a^3)+gy a))<=eps*E4/(a-1)^2).
 { intros a Ha. assert (a1: 0<a-1) by lra. pose proof (apres_r a ltac:(lra) ltac:(lra)) as Rb. assert (c0: 0<p0*(a-1)/2) by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra|lra]). destruct (force (p0*(a-1)/2) a ltac:(lra) c0 ltac:(nra)) as [F1 F2].
   assert (Z: eps*(Mb/(p0*(a-1)/2)^2+G/(1+a)^2)<=eps*E4/(a-1)^2). { replace (eps*E4/(a-1)^2) with (eps*(E4*/(a-1)^2)) by (field; lra). apply Rmult_le_compat_l. lra. assert (Z1: Mb/(p0*(a-1)/2)^2 = 4*Mb/p0^2*/(a-1)^2) by (field; lra). rewrite Z1. unfold E4. rewrite Rmult_plus_distr_r. apply Rplus_le_compat_l. apply Rmult_le_compat_l; auto. apply Rinv_le_contravar; nra. } lra. }
 assert (Dg: forall a, s<=a<=t -> is_derive (fun a => -(eps*E4/(a-1))) a (eps*E4/(a-1)^2)). { intros a Ha. auto_derive. lra. field. lra. }
 assert (Fi: -(eps*E4/(t-1)) - -(eps*E4/(s-1))<=eps*E4/(s-1)). { assert (0<=eps*E4/(t-1)). { apply Rmult_le_pos. apply Rmult_le_pos; lra. apply Rlt_le,Rinv_0_lt_compat; lra. } lra. }
 split; (eapply Rle_trans; [|exact Fi]).
 - apply (accg u (fun a => eps*(-Mb*(x a/r a^3)+gx a)) (fun a => -(eps*E4/(a-1))) (fun a => eps*E4/(a-1)^2)); auto. lra. intros; apply Du; lra. intros; apply F; lra.
 - apply (accg v (fun a => eps*(-Mb*(y a/r a^3)+gy a)) (fun a => -(eps*E4/(a-1))) (fun a => eps*E4/(a-1)^2)); auto. lra. intros; apply Dv; lra. intros; apply F; lra. Qed.
Definition K10 := K9+E4. Definition K11 := K5+2*V+K10.
Lemma K9p : 0<=K9 /\ 0<=K10 /\ 0<=K11.
Proof. pose proof kpos as [k1 [k2 [k3 [k4 [k5 k6]]]]]. pose proof E40 as [e4 [e5 e6]]. pose proof K50. assert (0<=K9). { unfold K9. assert (0<=2*V*(2*K8/Mb)). { apply Rmult_le_pos. lra. apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra]. } lra. } unfold K11,K10. lra. Qed.
Lemma Zb l : Rabs (Z1 l)<=2*V /\ Rabs (Z2 l)<=2*V.
Proof. pose proof (Zn l) as N. pose proof p2V. pose proof p2 as [_ [_ p4]]. split; apply Rle_trans with p; auto; apply car_le; try lra; nra. Qed.
Lemma fin_v t : 1+dl<=t<=T -> Rabs (u t-Z1 l0)<=dl*K10 /\ Rabs (v t-Z2 l0)<=dl*K10.
Proof. intro Ht. destruct sortie as [S1 S2]. destruct (loin (1+dl) t ltac:(lra) ltac:(lra)) as [N1 N2]. pose proof E40 as [e4 _]. pose proof dl4 as [d1 [d2 [d3 [d4 d5]]]]. replace (1+dl-1) with dl in * by ring.
 assert (Z: eps*E4/dl<=dl*E4). { apply Rmult_le_reg_r with dl. lra. replace (eps*E4/dl*dl) with (eps*E4) by (field; lra). replace (dl*E4*dl) with (dl^2*E4) by ring. apply Rmult_le_compat_r; lra. } unfold K10. rewrite Rmult_plus_distr_l. split.
 replace (u t-Z1 l0) with ((u (1+dl)-Z1 l0)+(u t-u (1+dl))) by ring. apply ab2; lra. replace (v t-Z2 l0) with ((v (1+dl)-Z2 l0)+(v t-v (1+dl))) by ring. apply ab2; lra. Qed.
Lemma fin_x t : 1+dl<=t<=T -> Rabs (x t-Z1 l0*(t-1))<=dl*K11*(1+t) /\ Rabs (y t-Z2 l0*(t-1))<=dl*K11*(1+t).
Proof. intro Ht. destruct (fen (1+dl) ltac:(lra) ltac:(lra)) as [_ F]. pose proof (nr_x (x (1+dl)) (y (1+dl))) as N1. pose proof (nr_y (x (1+dl)) (y (1+dl))) as N2. fold (r (1+dl)) in N1,N2. destruct (Zb l0) as [B1 B2]. pose proof K9p as [k9 [k10 k11]]. pose proof K50. pose proof kpos.
 assert (A1_: Rabs ((x t-Z1 l0*t)-(x (1+dl)-Z1 l0*(1+dl)))<=dl*K10*(t-(1+dl))). { apply (acca (fun t => x t-Z1 l0*t) (fun t => u t-Z1 l0)). lra. intros s Hs. apply (is_derive_minus x (fun t => Z1 l0*t)). apply Dx; lra. auto_derive; auto; ring. intros s Hs. apply fin_v. lra. }
 assert (A2_: Rabs ((y t-Z2 l0*t)-(y (1+dl)-Z2 l0*(1+dl)))<=dl*K10*(t-(1+dl))). { apply (acca (fun t => y t-Z2 l0*t) (fun t => v t-Z2 l0)). lra. intros s Hs. apply (is_derive_minus y (fun t => Z2 l0*t)). apply Dy; lra. auto_derive; auto; ring. intros s Hs. apply fin_v. lra. }
 assert (Kf: dl*K5+2*V*dl+dl*K10*(t-(1+dl))<=dl*K11*(1+t)). { unfold K11. assert (0<=dl*K5*t) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). assert (0<=dl*(2*V)*t) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). assert (0<=dl*K10*(2+dl)) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). nra. }
 split; (eapply Rle_trans; [|exact Kf]).
 - replace (x t-Z1 l0*(t-1)) with (x (1+dl)+-Z1 l0*dl+((x t-Z1 l0*t)-(x (1+dl)-Z1 l0*(1+dl)))) by ring. apply ab2; [apply ab2|]; auto. lra. apply abm. now rewrite Rabs_Ropp. rewrite Rabs_right; lra.
 - replace (y t-Z2 l0*(t-1)) with (y (1+dl)+-Z2 l0*dl+((y t-Z2 l0*t)-(y (1+dl)-Z2 l0*(1+dl)))) by ring. apply ab2; [apply ab2|]; auto. lra. apply abm. now rewrite Rabs_Ropp. rewrite Rabs_right; lra. Qed.
(* tant que le moment cinetique n'est pas nul, les deux corps ne se touchent pas *)
Definition cc lm := Rmin 1 (lm^2/(4*V1)).
Lemma cc0 lm : 0<lm -> 0<cc lm<=1. Proof. intro H. pose proof V1_1. unfold cc. split. apply Rmin_glb_lt. lra. apply Rdiv_lt_0_compat; nra. apply Rmin_l. Qed.
Lemma sans_choc lm t : 0<lm -> 0<=t<=T -> lm<=Rabs (L t/eps) -> cc lm*eps<=r t.
Proof. intros Hl Ht H. pose proof (cc0 lm Hl) as [c0 c1]. pose proof V1_1 as [v1 _]. pose proof (Rp t Ht) as R0. pose proof (En t Ht) as E. apply ab_ in E. pose proof eps1 as [e1 _]. pose proof p2 as [_ [p3 _]]. apply Rnot_lt_le. intro N.
 assert (B0: 0<=Rabs (L t)) by apply Rabs_pos. assert (B1: Rabs (L t) = eps*Rabs (L t/eps)). { rewrite <- (Rabs_right eps) at 1 by lra. rewrite <- Rabs_mult. f_equal. field. lra. } pose proof (nr_cr (x t) (y t) (u t) (v t)) as C. fold (L t) in C. fold (r t) in C.
 assert (B2: (eps*lm)^2<=r t^2*(u t^2+v t^2)). { rewrite <- nr2. pose proof (nr0 (u t) (v t)). assert (Q: 0<=eps*lm) by (apply Rmult_le_pos; lra). assert (eps*lm<=r t*nr (u t) (v t)). { eapply Rle_trans; [|exact C]. rewrite B1. apply Rmult_le_compat_l; lra. } nra. }
 assert (B3: r t^2*(u t^2+v t^2)<=V1*(r t^2+2*eps*r t)). { assert (F: u t^2+v t^2<=p^2+2*(eps*E2)+2*eps*Mb/r t) by (unfold Rdiv in *; lra). apply Rle_trans with (r t^2*(p^2+2*(eps*E2)+2*eps*Mb/r t)). apply Rmult_le_compat_l; [nra|auto]. replace (r t^2*(p^2+2*(eps*E2)+2*eps*Mb/r t)) with ((p^2+2*(eps*E2))*r t^2+Mb*(2*eps*r t)) by (field; lra).
   rewrite Rmult_plus_distr_l. apply Rplus_le_compat. apply Rmult_le_compat_r. nra. unfold V1. nra. apply Rmult_le_compat_r. nra. unfold V1. pose proof (pow2_ge_0 V). lra. }
 assert (B4: r t^2+2*eps*r t<=3*(cc lm*eps^2)). { assert (r t^2<=cc lm*eps*(cc lm*eps)) by nra. assert (cc lm*eps*(cc lm*eps)<=cc lm*eps^2). { replace (cc lm*eps*(cc lm*eps)) with (cc lm*eps^2*cc lm) by ring. rewrite <- (Rmult_1_r (cc lm*eps^2)) at 2. apply Rmult_le_compat_l; nra. } nra. }
 assert (B5: cc lm*(4*V1)<=lm^2). { apply Rle_trans with (lm^2/(4*V1)*(4*V1)). apply Rmult_le_compat_r. lra. apply Rmin_r. right. field. lra. } assert (B6: V1*(r t^2+2*eps*r t)<=V1*(3*(cc lm*eps^2))) by (apply Rmult_le_compat_l; lra). assert (E0: 0<eps^2) by nra. assert (B7: V1*(3*(cc lm*eps^2))<=3/4*lm^2*eps^2) by nra. assert (B8: 0<lm^2*eps^2) by (apply Rmult_lt_0_compat; nra). nra. Qed.
(* le bilan, avant et pendant *)
Theorem bilan1 t : 0<=t<=T ->
 (t<=1-dl -> Rabs (u t-P1)<=dl*E4 /\ Rabs (v t-P2)<=dl*E4 /\ Rabs (x t+P1*(1-t))<=dl*E5 /\ Rabs (y t+P2*(1-t))<=dl*E5 /\ p0*dl/2<=r t) /\
 (1-dl<=t<=1+dl -> r t<=dl*K5 /\ Rabs (L t/eps-L (1-dl)/eps)<=dl*(4*K5*G)) /\ (1+dl<=t -> p0*(t-1)/2<=r t) /\ r t<=V2*(1+t) /\ (forall lm, 0<lm -> lm<=Rabs (L t/eps) -> cc lm*eps<=r t).
Proof. intro Ht. pose proof dl4 as [d1 [d2 [d3 [d4 d5]]]]. pose proof E40 as [e4 [e5 e6]]. pose proof K50. assert (A: forall k, 0<=k -> dl^2*k<=dl*k) by (intros; apply Rmult_le_compat_r; lra). split; [|split; [|split; [|split]]].
 - intro H1. destruct (avant t Ht H1) as [B1 [B2 [B3 B4]]]. pose proof (A E4 e4). pose proof (A E5 e5). destruct (avant_r t Ht H1) as [_ B5]. repeat split; lra.
 - intro H1. split. apply fen; lra. eapply Rle_trans. apply Lfen; lra. apply A. apply Rmult_le_pos; lra.
 - intro H1. pose proof (apres_r t Ht H1). pose proof p2 as [_ [_ p4]]. nra. - now apply R1. - intros lm H1 H2. now apply sans_choc. Qed.
End K.
