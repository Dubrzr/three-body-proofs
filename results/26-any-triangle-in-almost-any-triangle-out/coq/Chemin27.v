(* L'assemblage pour un etat du milieu donne : l'arrivee A est exacte, le depart est exact pour toutes les formes d'un voisinage d'une forme T2 choisie tout pres de la forme voulue. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Kep Couvre Fam26 Cote2 Milieu Vol27 Leg27 Reg27 Fut27 Outil27 Rebond27 Pas27 Pas27b Base27 Suite27 Chaine27 Vise27 Joint27 Viser27. Import ListNotations. Open Scope R_scope.
(* tourner l'arrivee *)
Lemma fini_rot m1 m2 m3 Y1 Y2 Q1 Q2 T k s : k^2+s^2 = 1 -> fini m1 m2 m3 Y1 Y2 Q1 Q2 T -> fini m1 m2 m3 (k*Y1+s*Y2) (k*Y2-s*Y1) (k*Q1+s*Q2) (k*Q2-s*Q1) T.
Proof. intros Hk [r0 [cc [ss [r00 [Hcs H]]]]]. cbv zeta in H. cbn [tour] in H. set (z0 := r0*(cc*T 0%nat-ss*T 1%nat)) in *. set (z1 := r0*(ss*T 0%nat+cc*T 1%nat)) in *. set (z2 := r0*(cc*T 2%nat-ss*T 3%nat)) in *. set (z3 := r0*(ss*T 2%nat+cc*T 3%nat)) in *. destruct H as [Hn [[V1 V2] [C1 [C2 C3]]]].
 assert (Rc: forall a b a' b', (k*a+s*b)*(k*b'-s*a')-(k*b-s*a)*(k*a'+s*b') = a*b'-b*a') by (intros; transitivity ((k^2+s^2)*(a*b'-b*a')); [ring|rewrite Hk; ring]). assert (Rn: forall a b, (k*a+s*b)^2+(k*b-s*a)^2 = a^2+b^2) by (intros; transitivity ((k^2+s^2)*(a^2+b^2)); [ring|rewrite Hk; ring]).
 exists r0,(k*cc+s*ss),(k*ss-s*cc). split; auto. split. transitivity ((k^2+s^2)*(cc^2+ss^2)). ring. rewrite Hk,Hcs. ring. cbv zeta. cbn [tour].
 replace (r0*((k*cc+s*ss)*T 0%nat-(k*ss-s*cc)*T 1%nat)) with (k*z0+s*z1) by (unfold z0,z1; ring). replace (r0*((k*ss-s*cc)*T 0%nat+(k*cc+s*ss)*T 1%nat)) with (k*z1-s*z0) by (unfold z0,z1; ring).
 replace (r0*((k*cc+s*ss)*T 2%nat-(k*ss-s*cc)*T 3%nat)) with (k*z2+s*z3) by (unfold z2,z3; ring). replace (r0*((k*ss-s*cc)*T 2%nat+(k*cc+s*ss)*T 3%nat)) with (k*z3-s*z2) by (unfold z2,z3; ring).
 split; [|split; [split|split; [|split]]].
 - rewrite !Rn. exact Hn.
 - replace (k*z0+s*z1-m3/(m2+m3)*(k*z2+s*z3)) with (k*(z0-m3/(m2+m3)*z2)+s*(z1-m3/(m2+m3)*z3)) by ring. rewrite V1,V2. ring.
 - replace (k*z1-s*z0-m3/(m2+m3)*(k*z3-s*z2)) with (k*(z1-m3/(m2+m3)*z3)-s*(z0-m3/(m2+m3)*z2)) by ring. rewrite V1,V2. ring.
 - rewrite Rc. exact C1.
 - replace (k*z1-s*z0-(k*z3-s*z2)) with (k*(z1-z3)-s*(z0-z2)) by ring. replace (k*z0+s*z1-(k*z2+s*z3)) with (k*(z0-z2)+s*(z1-z3)) by ring. rewrite Rc. exact C2.
 - rewrite Rc. exact C3. Qed.
(* le repere ou la vitesse du corps 1 est horizontale *)
Lemma repere m1 m2 m3 W1 W2 P1 P2 : 0<m1 -> 0<m2 -> 0<m3 -> kin m1 m2 m3 W1 W2 P1 P2 = 1 -> cr W1 W2 P1 P2<>0 -> let MM := m1+m2+m3 in let p1 := W1-(m1*W1+m3*P1)/MM in let p2 := W2-(m1*W2+m3*P2)/MM in let q1 := P1-(m1*W1+m3*P1)/MM in let q2 := P2-(m1*W2+m3*P2)/MM in let X := q1^2+q2^2 in let Y := p1^2+p2^2 in
 exists sg k s, (sg = 1 \/ sg = -1) /\ k^2+s^2 = 1 /\ bon m1 m2 m3 X Y /\ (Wx m1 m2 m3 X Y = k*W1+s*W2 /\ Wy m1 m2 m3 sg X Y = k*W2-s*W1) /\ (Px m1 m2 m3 X Y = k*P1+s*P2 /\ Py m1 m2 m3 sg X Y = k*P2-s*P1).
Proof. intros M1 M2 M3 Hk Hc MM p1 p2 q1 q2 X Y. assert (HM: 0<MM) by (unfold MM; lra).
 assert (Ev: m1*p1+m3*q1 = -m2*(-(m1*W1+m3*P1)/MM) /\ m1*p2+m3*q2 = -m2*(-(m1*W2+m3*P2)/MM)) by (unfold p1,p2,q1,q2,MM; split; field; unfold MM in HM; lra). destruct Ev as [Ev1 Ev2].
 assert (EW: forall w u, w = (w-(m1*w+m3*u)/MM)+(m1*(w-(m1*w+m3*u)/MM)+m3*(u-(m1*w+m3*u)/MM))/m2) by (intros; unfold MM in *; field; lra). assert (EP: forall w u, u = (u-(m1*w+m3*u)/MM)+(m1*(w-(m1*w+m3*u)/MM)+m3*(u-(m1*w+m3*u)/MM))/m2) by (intros; unfold MM in *; field; lra).
 pose proof (EW W1 P1) as EW1. pose proof (EW W2 P2) as EW2. pose proof (EP W1 P1) as EP1. pose proof (EP W2 P2) as EP2. fold p1 q1 in EW1,EP1. fold p2 q2 in EW2,EP2. clear EW EP.
 set (cr0 := p1*q2-p2*q1). assert (Ecr: cr W1 W2 P1 P2 = MM/m2*cr0) by (unfold cr; rewrite EW1,EW2,EP1,EP2; unfold cr0,MM; field; lra). assert (Hc0: cr0<>0) by (intro E; apply Hc; rewrite Ecr,E; ring). assert (Cr2: 0<cr0^2) by nra.
 assert (Hd: p1*q1+p2*q2 = dd m1 m2 m3 X Y). { unfold kin in Hk. fold MM in Hk. fold p1 p2 q1 q2 in Hk. assert (E1: (m1*W1+m3*P1)/MM = (m1*p1+m3*q1)/m2) by (rewrite Ev1; field; lra). assert (E2: (m1*W2+m3*P2)/MM = (m1*p2+m3*q2)/m2) by (rewrite Ev2; field; lra). rewrite E1,E2 in Hk. fold Y in Hk. fold X in Hk.
   assert (Q: m2*(((m1*p1+m3*q1)/m2)^2+((m1*p2+m3*q2)/m2)^2) = (m1^2*Y+m3^2*X+2*m1*m3*(p1*q1+p2*q2))/m2) by (unfold X,Y; field; lra). rewrite Q in Hk. unfold dd. apply Rmult_eq_reg_l with (2*m1*m3/m2). 2: { assert (0<2*m1*m3/m2) by (apply Rdiv_lt_0_compat; [repeat apply Rmult_lt_0_compat; lra|lra]). lra. }
   transitivity ((m1^2*Y+m3^2*X+2*m1*m3*(p1*q1+p2*q2))/m2-(m1^2*Y+m3^2*X)/m2). field. lra. replace ((m1^2*Y+m3^2*X+2*m1*m3*(p1*q1+p2*q2))/m2) with (1-m1*Y-m3*X) by lra. field. lra. }
 assert (Y0: 0<Y). { unfold Y. pose proof (pow2_ge_0 p1). pose proof (pow2_ge_0 p2). destruct (Rle_or_lt (p1^2+p2^2) 0) as [L|L]; auto. exfalso. assert (E1: p1 = 0) by nra. assert (E2: p2 = 0) by nra. apply Hc0. unfold cr0. rewrite E1,E2. ring. }
 assert (X0: 0<X). { unfold X. pose proof (pow2_ge_0 q1). pose proof (pow2_ge_0 q2). destruct (Rle_or_lt (q1^2+q2^2) 0) as [L|L]; auto. exfalso. assert (E1: q1 = 0) by nra. assert (E2: q2 = 0) by nra. apply Hc0. unfold cr0. rewrite E1,E2. ring. }
 assert (Dc: X*Y-dd m1 m2 m3 X Y^2 = cr0^2) by (rewrite <- Hd; unfold X,Y,cr0; ring). assert (Hb: bon m1 m2 m3 X Y) by (split; [auto|split; [auto|rewrite Dc; auto]]).
 set (sg := if Rle_dec 0 cr0 then 1 else -1). assert (Hsg: sg=1\/sg=-1) by (unfold sg; destruct (Rle_dec 0 cr0); auto). assert (Sg: sg*sqrt (cr0^2) = cr0). { unfold sg. rewrite <- (Rsqr_pow2 cr0),sqrt_Rsqr_abs. destruct (Rle_dec 0 cr0); [rewrite Rabs_right|rewrite Rabs_left]; lra. }
 set (sY := sqrt Y). assert (sY0: 0<sY) by now apply sqrt_lt_R0. assert (sYY: sY*sY = Y) by (apply sqrt_sqrt; lra). set (k0 := p1/sY). set (s0 := p2/sY).
 assert (K0: k0^2+s0^2 = 1) by (unfold k0,s0; replace ((p1/sY)^2+(p2/sY)^2) with (Y/(sY*sY)) by (unfold Y; field; lra); rewrite sYY; field; lra).
 assert (Er1: r1 m1 m2 m3 X Y = k0*q1+s0*q2) by (unfold r1; rewrite <- Hd; fold sY; unfold k0,s0; field; lra). assert (Er2: r2 m1 m2 m3 sg X Y = k0*q2-s0*q1) by (unfold r2; rewrite Dc,Sg; fold sY; unfold cr0,k0,s0; field; lra).
 assert (Ep: sY = k0*p1+s0*p2) by (unfold k0,s0; replace (p1/sY*p1+p2/sY*p2) with (Y/sY) by (unfold Y; field; lra); rewrite <- sYY; field; lra). assert (Ep': 0 = k0*p2-s0*p1) by (unfold k0,s0; field; lra).
 exists sg,k0,s0. split; auto. split; auto. split; auto. split; split.
 - unfold Wx,vx. rewrite Er1. fold sY. rewrite Ep,EW1,EW2. field. lra.
 - unfold Wy,vy. rewrite Er2. replace (- (-(m3*(k0*q2-s0*q1))/m2)) with ((k0*p2-s0*p1)-(-(m1*(k0*p2-s0*p1)+m3*(k0*q2-s0*q1))/m2)) by (rewrite <- Ep'; field; lra). rewrite EW1,EW2. field. lra.
 - unfold Px,vx. rewrite Er1. fold sY. rewrite Ep,EP1,EP2. field. lra.
 - unfold Py,vy. rewrite Er2. replace (-(m3*(k0*q2-s0*q1))/m2) with (-(m1*(k0*p2-s0*p1)+m3*(k0*q2-s0*q1))/m2) by (rewrite <- Ep'; field; lra). rewrite EP1,EP2. field. lra. Qed.
(* PH ne depend que des vitesses, et s'annule sur l'etat ideal *)
Lemma PH_ext n : forall m1 m2 m3 Y1 Y2 Q1 Q2 T x x', (forall i, (4<=i<8)%nat -> x i = x' i) -> PH n m1 m2 m3 Y1 Y2 Q1 Q2 T x = PH n m1 m2 m3 Y1 Y2 Q1 Q2 T x'.
Proof. induction n as [|n IH]; intros m1 m2 m3 Y1 Y2 Q1 Q2 T x x' E; pose proof (E 4%nat ltac:(lia)) as e4; pose proof (E 5%nat ltac:(lia)) as e5; pose proof (E 6%nat ltac:(lia)) as e6; pose proof (E 7%nat ltac:(lia)) as e7.
 - cbn [PH]. unfold pho,ecz,n2,fin. cbn [Nat.add]. now rewrite e4,e5,e6,e7.
 - cbn [PH]. apply IH. intros i Hi. assert (H: forall j, (4<=j<8)%nat -> so m2 m3 x (lcx m2 m3 x) j = so m2 m3 x' (lcx m2 m3 x') j). { intros j Hj. unfold so,lcx. rewrite e4,e5,e6,e7. reflexivity. }
   destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; try lia; unfold sg,suiv,fam; cbn [Nat.ltb Nat.leb]; rewrite H by lia; reflexivity. Qed.
Lemma tour_kin m1 m2 m3 r c s T : 0<m1 -> 0<m2 -> 0<m3 -> c^2+s^2 = 1 -> let z := tour r c s T in kin m1 m2 m3 (z 0%nat) (z 1%nat) (z 2%nat) (z 3%nat) = r^2*kT m1 m2 m3 T /\ n2 m1 m2 m3 z = r^2*n2 m1 m2 m3 T.
Proof. intros M1 M2 M3 H z. unfold z. cbn [tour]. split. unfold kT,kin. transitivity ((c^2+s^2)*(r^2*(m1*((T 0%nat-(m1*T 0%nat+m3*T 2%nat)/(m1+m2+m3))^2+(T 1%nat-(m1*T 1%nat+m3*T 3%nat)/(m1+m2+m3))^2)+m2*(((m1*T 0%nat+m3*T 2%nat)/(m1+m2+m3))^2+((m1*T 1%nat+m3*T 3%nat)/(m1+m2+m3))^2)+m3*((T 2%nat-(m1*T 0%nat+m3*T 2%nat)/(m1+m2+m3))^2+(T 3%nat-(m1*T 1%nat+m3*T 3%nat)/(m1+m2+m3))^2)))). field. lra. rewrite H. ring.
 unfold n2,va. cbn [tour]. transitivity ((c^2+s^2)*(r^2*(((m2+m3)/(m1+m2+m3)*(T 0%nat-m3/(m2+m3)*T 2%nat))^2+((m2+m3)/(m1+m2+m3)*(T 1%nat-m3/(m2+m3)*T 3%nat))^2))). ring. rewrite H. ring. Qed.
Lemma PH_zero n : forall m1 m2 m3 Y1 Y2 Q1 Q2 T, 0<m1 -> 0<m2 -> 0<m3 -> kT m1 m2 m3 T = 1 -> Bout n m1 m2 m3 Y1 Y2 Q1 Q2 T -> PH n m1 m2 m3 Y1 Y2 Q1 Q2 T (ide Y1 Y2 Q1 Q2) = 0.
Proof. induction n as [|n IH]; intros m1 m2 m3 Y1 Y2 Q1 Q2 T M1 M2 M3 KT H.
 - destruct H as [r0 [cc [ss [r00 [Hcs H]]]]]. destruct (tour_kin m1 m2 m3 r0 cc ss T M1 M2 M3 Hcs) as [E1 E2]. cbv zeta in H,E1,E2. set (z := tour r0 cc ss T) in *. destruct H as [Hn [[V1 V2] _]]. rewrite KT,Rmult_1_r in E1.
   set (v := fin (ide Y1 Y2 Q1 Q2)). assert (N: n2 m1 m2 m3 v = n2 m1 m2 m3 z) by (unfold n2,va,v,fin; cbn [Nat.add ide]; now rewrite V1,V2). cbn [PH]. unfold pho,ecz. fold v. rewrite N. change (v 2%nat) with Q1. change (v 3%nat) with Q2. rewrite <- Hn.
   change (kin m1 m2 m3 (z 0%nat) (z 1%nat) (z 2%nat) (z 3%nat)) with (kT m1 m2 m3 z) in E1. rewrite (kin_n m1 m2 m3 M1 M2 M3 z) in E1. rewrite E1,E2. ring.
 - destruct H as [Hg [Hr H]]. cbn [PH]. rewrite <- (IH m3 m2 m1 _ _ _ _ (swT T) M3 M2 M1) with (2:=H). 2: { rewrite <- KT. unfold kT. cbn [swT]. now apply kin_sw. } apply PH_ext. destruct (so_id m2 m3 Y1 Y2 Q1 Q2 M2 M3 Hg) as [s4 [s5 [s6 s7]]]. unfold lcc in *.
   intros i Hi. destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; try lia; unfold sg,suiv,fam; cbn [Nat.ltb Nat.leb ide]; rewrite ?s4,?s5,?s6,?s7; unfold Yp1,Yp2; try reflexivity; field; lra. Qed.
