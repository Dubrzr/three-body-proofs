(* Le rebond ideal : les corps 1 et 2 viennent de se quitter (a = Y au milieu du trajet), 3 et 2 se frolent au temps 1, et 1 et 2 se retrouvent ensuite.
   La vitesse de sortie est l'image de Q dans le miroir perpendiculaire a Y ; la vitesse de 1 par rapport a 2 change de signe et est multipliee par rr. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep Cote2 Passage27 Leg27 Reg27. Open Scope R_scope.
Section Rb.
Variables m2 m3 Y1 Y2 Q1 Q2 : R. Hypotheses (M2 : 0<m2) (M3 : 0<m3).
Notation Mb := (m2+m3). Notation nu := (m3/(m2+m3)).
Definition gg := Y1*Q1+Y2*Q2. Definition yy := Y1^2+Y2^2. Definition cr := Y1*Q2-Y2*Q1.
Definition rr_ := 2*nu*(gg/yy)-1.
Definition qr1 := Q1-2*(gg/yy)*Y1. Definition qr2 := Q2-2*(gg/yy)*Y2.
Definition lcc := lcx m2 m3 (ide Y1 Y2 Q1 Q2).
Hypotheses (Hg : 0<gg) (Hc : cr<>0) (Hr : 0<rr_).
Lemma yy0 : 0<yy. Proof. clear Hc Hr. unfold yy,gg in *. pose proof (pow2_ge_0 Y1). pose proof (pow2_ge_0 Y2). destruct (Rle_or_lt (Y1^2+Y2^2) 0); auto. assert (Y1 = 0) by nra. assert (Y2 = 0) by nra. subst. lra. Qed.
Lemma qq0 : 0<Q1^2+Q2^2. Proof. clear Hc Hr. unfold gg in *. pose proof (pow2_ge_0 Q1). pose proof (pow2_ge_0 Q2). destruct (Rle_or_lt (Q1^2+Q2^2) 0); auto. assert (Q1 = 0) by nra. assert (Q2 = 0) by nra. subst. lra. Qed.
Lemma nu0 : 0<nu. Proof. apply Rdiv_lt_0_compat; lra. Qed.
Lemma lcc_t : lcc*p Q1 Q2/Mb = cr/gg.
Proof. pose proof qq0 as q0. pose proof (nr_p Q1 Q2 q0) as p0. unfold lcc,lcx. cbn [ide]. fold (p Q1 Q2) in p0. fold cr. fold gg. field. repeat split; lra. Qed.
Lemma lcc0 : lcc<>0.
Proof. intro E. pose proof lcc_t as T. rewrite E in T. replace (0*p Q1 Q2/Mb) with 0 in T by (field; lra). apply Hc. replace cr with (cr/gg*gg) by (field; lra). rewrite <- T. ring. Qed.
Lemma sortie_id : Z1 Mb Q1 Q2 lcc = qr1 /\ Z2 Mb Q1 Q2 lcc = qr2.
Proof. assert (HM: 0<Mb) by lra. destruct (Zz Mb Q1 Q2 lcc HM) as [-> ->]. rewrite lcc_t. pose proof yy0 as y0. assert (S: 0<gg^2+cr^2) by (pose proof (pow2_ge_0 cr); assert (0<gg^2) by (now apply pow_lt); lra).
 assert (E1: z1c (cr/gg) = (cr^2-gg^2)/(gg^2+cr^2)) by (unfold z1c; field; split; lra). assert (E2: z2c (cr/gg) = 2*cr*gg/(gg^2+cr^2)) by (unfold z2c; field; split; lra). rewrite E1,E2. assert (N: gg^2+cr^2 = yy*(Q1^2+Q2^2)) by (unfold gg,cr,yy; ring). pose proof qq0 as q0. unfold qr1,qr2. split.
 - apply Rmult_eq_reg_r with (yy*(gg^2+cr^2)); [|apply Rmult_integral_contrapositive_currified; lra]. replace (((cr^2-gg^2)/(gg^2+cr^2)*Q1-2*cr*gg/(gg^2+cr^2)*Q2)*(yy*(gg^2+cr^2))) with (((cr^2-gg^2)*Q1-2*cr*gg*Q2)*yy) by (field; lra). replace ((Q1-2*(gg/yy)*Y1)*(yy*(gg^2+cr^2))) with ((Q1*yy-2*gg*Y1)*(gg^2+cr^2)) by (field; lra). unfold gg,cr,yy. ring.
 - apply Rmult_eq_reg_r with (yy*(gg^2+cr^2)); [|apply Rmult_integral_contrapositive_currified; lra]. replace (((cr^2-gg^2)/(gg^2+cr^2)*Q2+2*cr*gg/(gg^2+cr^2)*Q1)*(yy*(gg^2+cr^2))) with (((cr^2-gg^2)*Q2+2*cr*gg*Q1)*yy) by (field; lra). replace ((Q2-2*(gg/yy)*Y2)*(yy*(gg^2+cr^2))) with ((Q2*yy-2*gg*Y2)*(gg^2+cr^2)) by (field; lra). unfold gg,cr,yy. ring. Qed.
Lemma so_id : so m2 m3 (ide Y1 Y2 Q1 Q2) lcc 4 = -(rr_*Y1) /\ so m2 m3 (ide Y1 Y2 Q1 Q2) lcc 5 = -(rr_*Y2) /\ so m2 m3 (ide Y1 Y2 Q1 Q2) lcc 6 = qr1 /\ so m2 m3 (ide Y1 Y2 Q1 Q2) lcc 7 = qr2.
Proof. destruct sortie_id as [E1 E2]. unfold so. cbv zeta. cbn [ide]. rewrite E1,E2. unfold qr1,qr2,rr_. repeat split; ring. Qed.
Lemma tens_id : tens (ide Y1 Y2 Q1 Q2) = 1. Proof. pose proof qq0. unfold tens. cbn [ide]. field. lra. Qed.
Definition Hh := 1+3/(2*rr_). Definition D0h := sqrt yy/(16*(1+Hh)).
Lemma Hh1 : 1<Hh /\ rr_*(Hh-1) = 3/2. Proof. unfold Hh. assert (0<3/(2*rr_)) by (apply Rdiv_lt_0_compat; lra). split. lra. field. lra. Qed.
Lemma D0h0 : 0<D0h. Proof. destruct Hh1. apply Rdiv_lt_0_compat. apply sqrt_lt_R0,yy0. lra. Qed.
Theorem GeoF t : 0<=t -> t<=Hh -> 8*D0h*(1+t)<=nr (al1 m2 m3 Q1 Q2 Y1 Y1 lcc t) (al2 m2 m3 Q1 Q2 Y2 Y2 lcc t) /\ 8*D0h*(1+t)<=nr (al1 m2 m3 Q1 Q2 Y1 Y1 lcc t-bl1 m2 m3 Q1 Q2 lcc t) (al2 m2 m3 Q1 Q2 Y2 Y2 lcc t-bl2 m2 m3 Q1 Q2 lcc t).
Proof. intros H0 H1. destruct Hh1 as [h1 h2]. pose proof yy0 as y0. pose proof qq0 as q0. assert (s0: 0<sqrt yy) by now apply sqrt_lt_R0. assert (s2: sqrt yy*sqrt yy = yy) by (apply sqrt_sqrt; lra).
 assert (Le: 8*D0h*(1+t)<=sqrt yy/2). { unfold D0h. apply Rle_trans with (8*(sqrt yy/(16*(1+Hh)))*(1+Hh)). apply Rmult_le_compat_l; [|lra]. apply Rmult_le_pos. lra. apply Rlt_le,Rdiv_lt_0_compat; lra. right. field. lra. }
 assert (Lo: forall x y, yy/4<=x^2+y^2 -> 8*D0h*(1+t)<=nr x y). { intros x y H. apply Rle_trans with (sqrt yy/2); auto. apply nr_bas. lra. replace ((sqrt yy/2)^2) with (sqrt yy*sqrt yy/4) by field. rewrite s2. auto. }
 unfold al1,al2,bl1,bl2. change (Passage27.nu m2 m3) with nu. change (Passage27.Mb m2 m3) with Mb. destruct (Rle_dec t 1) as [L|L].
 - split; apply Lo.
   + replace (Y1+nu*Q1+(Y1-nu*Q1)*t+nu*-(Q1*(1-t))) with (Y1*(1+t)) by ring. replace (Y2+nu*Q2+(Y2-nu*Q2)*t+nu*-(Q2*(1-t))) with (Y2*(1+t)) by ring. replace ((Y1*(1+t))^2+(Y2*(1+t))^2) with (yy*(1+t)^2) by (unfold yy; ring). assert (1<=(1+t)^2) by nra. nra.
   + replace (Y1+nu*Q1+(Y1-nu*Q1)*t+nu*-(Q1*(1-t))--(Q1*(1-t))) with (Y1*(1+t)+Q1*(1-t)) by ring. replace (Y2+nu*Q2+(Y2-nu*Q2)*t+nu*-(Q2*(1-t))--(Q2*(1-t))) with (Y2*(1+t)+Q2*(1-t)) by ring. replace ((Y1*(1+t)+Q1*(1-t))^2+(Y2*(1+t)+Q2*(1-t))^2) with (yy*(1+t)^2+2*((1+t)*(1-t))*gg+(1-t)^2*(Q1^2+Q2^2)) by (unfold yy,gg; ring).
     assert (0<=(1+t)*(1-t)) by (apply Rmult_le_pos; lra). assert (0<=2*((1+t)*(1-t))*gg) by (apply Rmult_le_pos; lra). assert (0<=(1-t)^2*(Q1^2+Q2^2)) by (apply Rmult_le_pos; [apply pow2_ge_0|lra]). assert (1<=(1+t)^2) by nra. nra.
 - destruct sortie_id as [-> ->]. set (s := t-1). assert (s0': 0<s) by (unfold s; lra). set (k := 2-rr_*s). assert (k0: 1/2<=k) by (unfold k,s; nra).
   assert (A1: Y1+nu*Q1+(Y1-nu*Q1)*t+nu*(qr1*s) = Y1*k) by (unfold k,qr1,rr_,s; ring). assert (A2: Y2+nu*Q2+(Y2-nu*Q2)*t+nu*(qr2*s) = Y2*k) by (unfold k,qr2,rr_,s; ring). rewrite A1,A2.
   assert (k2: 1/4<=k^2) by nra. split; apply Lo.
   + replace ((Y1*k)^2+(Y2*k)^2) with (yy*k^2) by (unfold yy; ring). nra.
   + replace ((Y1*k-qr1*s)^2+(Y2*k-qr2*s)^2) with (yy*k^2-2*(k*s)*(Y1*qr1+Y2*qr2)+s^2*(qr1^2+qr2^2)) by (unfold yy; ring). assert (E: Y1*qr1+Y2*qr2 = -gg). { unfold qr1,qr2. replace (Y1*(Q1-2*(gg/yy)*Y1)+Y2*(Q2-2*(gg/yy)*Y2)) with (gg-2*(gg/yy)*yy) by (unfold gg,yy; ring). field. lra. } rewrite E.
     assert (0<k*s) by (apply Rmult_lt_0_compat; lra). assert (0<k*s*gg) by (apply Rmult_lt_0_compat; lra). assert (0<=s^2*(qr1^2+qr2^2)) by (apply Rmult_le_pos; [apply pow2_ge_0|pose proof (pow2_ge_0 qr1); pose proof (pow2_ge_0 qr2); lra]). nra. Qed.
(* le temps au milieu du trajet suivant *)
Definition Tr := 1+1/rr_. Definition Hh' := 1+5/(4*rr_).
Lemma Tr1 : 1<Tr /\ Tr<Hh' /\ Hh'<Hh /\ rr_*(Tr-1) = 1.
Proof. unfold Tr,Hh',Hh. assert (I: 0</rr_) by now apply Rinv_0_lt_compat. replace (1/rr_) with (/rr_) by (field; lra). replace (5/(4*rr_)) with (5/4*/rr_) by (field; lra). replace (3/(2*rr_)) with (3/2*/rr_) by (field; lra). repeat split; try lra. field. lra. Qed.
Lemma hzz : exists r0, 0<r0 /\ forall tau t, Rabs (tau-1)<=r0 -> 0<=t -> tau*t<=Hh' -> t<=Hh.
Proof. destruct Tr1 as [t1 [t2 [t3 _]]]. exists (1-Hh'/Hh). assert (E: Hh'/Hh*Hh = Hh') by (field; lra). assert (Q: Hh'/Hh<1) by (apply Rmult_lt_reg_r with Hh; lra). assert (Q0: 0<Hh'/Hh) by (apply Rdiv_lt_0_compat; lra). split. lra. intros tau t H H0 H1. apply ab_ in H. destruct (Rle_or_lt t Hh); auto. exfalso. assert (Hh'/Hh*Hh<Hh'/Hh*t) by (apply Rmult_lt_compat_l; auto). assert (Hh'/Hh*t<=tau*t) by (apply Rmult_le_compat_r; lra). lra. Qed.
End Rb.
