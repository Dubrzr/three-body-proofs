(* Choisir la forme finale : tout pres d'une forme donnee T0, une forme T que la chaine atteint exactement et sans accident, des que la derniere longueur est presque la bonne. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Kep Couvre Fam26 Cote2 Vol27 Leg27 Reg27 Fut27 Outil27 Rebond27 Pas27 Pas27b Base27 Suite27 Chaine27. Import ListNotations. Open Scope R_scope.
Lemma unite x y : exists u1 u2 n, u1^2+u2^2 = 1 /\ 0<=n /\ x = n*u1 /\ y = n*u2 /\ n^2 = x^2+y^2.
Proof. pose proof (pow2_ge_0 x). pose proof (pow2_ge_0 y). destruct (Rle_lt_or_eq_dec 0 (x^2+y^2) ltac:(lra)) as [P|P].
 - set (n := sqrt (x^2+y^2)). assert (n0: 0<n) by now apply sqrt_lt_R0. assert (nn: n*n = x^2+y^2) by (apply sqrt_sqrt; lra). exists (x/n),(y/n),n. split. transitivity ((x^2+y^2)/(n*n)). field. lra. rewrite nn. field. lra. split. lra. split. field. lra. split. field. lra. lra.
 - assert (x = 0) by nra. assert (y = 0) by nra. exists 1,0,0. subst. repeat split; lra. Qed.
Lemma sq_pr x y s : 0<=x -> 0<=y -> 0<=s -> Rabs (x^2-y^2)<=s^2 -> Rabs (x-y)<=s.
Proof. intros Hx Hy Hs H. apply Rnot_lt_le. intro G. assert (Rabs (x-y)<=x+y) by (apply Rabs_le; lra). assert (E: Rabs (x^2-y^2) = Rabs (x-y)*(x+y)). { replace (x^2-y^2) with ((x-y)*(x+y)) by ring. rewrite Rabs_mult,(Rabs_right (x+y)); lra. } rewrite E in H. assert (s*s<Rabs (x-y)*(x+y)); [|lra]. apply Rle_lt_trans with (Rabs (x-y)*s). apply Rmult_le_compat_r; lra. apply Rmult_lt_compat_l; lra. Qed.
Lemma cs_pr t : Rabs (cos t-1)<=Rabs t /\ Rabs (sin t)<=Rabs t.
Proof. split. pose proof (ligne_l (0,1,0) t 0) as H. unfold ligne in H. cbn [fst snd] in H. rewrite cos_0,sin_0 in H. replace (0+1*cos t+0*sin t-(0+1*1+0*0)) with (cos t-1) in H by ring. rewrite Rabs_R0,(Rabs_right 1),Rminus_0_r in H by lra; lra.
 pose proof (ligne_l (0,0,1) t 0) as H. unfold ligne in H. cbn [fst snd] in H. rewrite cos_0,sin_0 in H. replace (0+0*cos t+1*sin t-(0+0*1+1*0)) with (sin t) in H by ring. rewrite Rabs_R0,(Rabs_right 1),Rminus_0_r in H by lra; lra. Qed.
Fixpoint tb (n:nat) (m1 m2 m3:R) (T:vec) {struct n} : R := match n with O => m3*(m1+m2)/(m1+m2+m3)*(T 2%nat^2+T 3%nat^2) | S k => tb k m3 m2 m1 (swT T) end.
Lemma Bout_ext n : forall m1 m2 m3 Y1 Y2 Q1 Q2 T T', (forall i, (i<4)%nat -> T i = T' i) -> Bout n m1 m2 m3 Y1 Y2 Q1 Q2 T -> Bout n m1 m2 m3 Y1 Y2 Q1 Q2 T'.
Proof. induction n as [|n IH]; intros m1 m2 m3 Y1 Y2 Q1 Q2 T T' E H.
 - destruct H as [r0 [cc [ss H]]]. exists r0,cc,ss. cbv zeta in *. cbn [tour] in *. rewrite <- (E 0%nat),<- (E 1%nat),<- (E 2%nat),<- (E 3%nat) by lia. exact H.
 - destruct H as [H1 [H2 H]]. split; auto. split; auto. apply (IH _ _ _ _ _ _ _ (swT T)); auto. intros i Hi. destruct i as [|[|[|[|i]]]]; [| | | |lia]; cbn [swT]; apply E; lia. Qed.
Lemma abs_le x y : Rabs (x-y)<=Rabs (y-x). Proof. rewrite Rabs_minus_sym. lra. Qed.
Lemma u1b u1 u2 : u1^2+u2^2 = 1 -> Rabs u1<=1 /\ Rabs u2<=1. Proof. intro H. split; apply Rabs_le; nra. Qed.
Section V0.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Mb := (m2+m3). Notation MM := (m1+m2+m3). Notation nu := (m3/(m2+m3)). Notation kP := (m2*m3/(m2+m3)). Notation kV := (m1*(m1+m2+m3)/(m2+m3)).
Variable T0 : vec. Hypothesis KT : kT m1 m2 m3 T0 = 1.
Lemma vise0 e : 0<e -> exists mu, 0<mu /\ forall Y1 Y2 Q1 Q2 a b c, 0<a -> 0<b -> abc m1 m2 m3 Y1 Y2 Q1 Q2 a b c -> cr Y1 Y2 Q1 Q2<>0 -> Rabs (b^2-tb 0 m1 m2 m3 T0*(a^2+b^2-2*c*a*b))<=mu*(a^2+b^2-2*c*a*b) ->
 exists T, kT m1 m2 m3 T = 1 /\ (forall i, (i<4)%nat -> Rabs (T i-T0 i)<=e) /\ fini m1 m2 m3 Y1 Y2 Q1 Q2 T.
Proof. intro He. destruct (kP0 m1 m2 m3 M1 M2 M3) as [k1 [k2 _]].
 destruct (unite (va m1 m2 m3 (T0 0%nat) (T0 2%nat)) (va m1 m2 m3 (T0 1%nat) (T0 3%nat))) as [u1 [u2 [om0 [Hu [o0 [U1 [U2 Eo]]]]]]]. destruct (unite (T0 2%nat) (T0 3%nat)) as [w1 [w2 [la0 [Hw [l0 [W1 [W2 El]]]]]]].
 assert (KT': kP*la0^2+kV*om0^2 = 1) by (rewrite <- KT,(kin_n m1 m2 m3 M1 M2 M3 T0); unfold n2; rewrite El,Eo; ring).
 set (C := MM/Mb+(1+/kP)*2+1). assert (S1: 0<MM/Mb) by (apply Rdiv_lt_0_compat; lra). assert (S2: 0</kP) by now apply Rinv_0_lt_compat. assert (C0: 0<C) by (unfold C; lra). set (s := e/(2*C)). assert (s0: 0<s) by (apply Rdiv_lt_0_compat; lra).
 (* mu : l'ecart permis *)
 set (mu := Rmin (s^2*(m3*(m1+m2)/MM)) (s^2*(kV/kP)*(m3*(m1+m2)/MM))). assert (F0: 0<m3*(m1+m2)/MM) by (apply Rdiv_lt_0_compat; [apply Rmult_lt_0_compat; lra|lra]). assert (F1: 0<kV/kP) by now apply Rdiv_lt_0_compat. assert (ss: 0<s^2) by now apply pow_lt.
 exists mu. split. { unfold mu. apply Rmin_glb_lt. apply Rmult_lt_0_compat; assumption. apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat|]; assumption. } intros Y1 Y2 Q1 Q2 a b c a0 b0 HA Hc Hm.
 pose proof (kin_abc _ _ _ _ _ _ _ _ _ _ M1 M2 M3 HA) as Ek. set (kap := kin m1 m2 m3 Y1 Y2 Q1 Q2) in *. set (I := a^2+b^2-2*c*a*b) in *. destruct HA as [A [B C_]].
 set (z0 := fun i:nat => match i with 0%nat => Y1 | 1%nat => Y2 | 2%nat => Q1 | _ => Q2 end). assert (EK: kap = kP*(Q1^2+Q2^2)+kV*n2 m1 m2 m3 z0) by exact (kin_n m1 m2 m3 M1 M2 M3 z0).
 assert (q0: 0<Q1^2+Q2^2). { apply Rmult_lt_reg_r with (m1+m2). lra. rewrite Rmult_0_l,B. apply Rmult_lt_0_compat; auto. now apply pow_lt. }
 set (V1 := va m1 m2 m3 Y1 Q1). set (V2 := va m1 m2 m3 Y2 Q2). change (n2 m1 m2 m3 z0) with (V1^2+V2^2) in EK. assert (v0: 0<V1^2+V2^2). { pose proof (pow2_ge_0 V1). pose proof (pow2_ge_0 V2). destruct (Rle_or_lt (V1^2+V2^2) 0) as [L|L]; auto. exfalso. assert (E1: V1 = 0) by nra. assert (E2: V2 = 0) by nra. apply Hc. unfold cr. assert (S3: Mb/MM<>0) by (assert (0<Mb/MM) by (apply Rdiv_lt_0_compat; lra); lra).
   apply Rmult_eq_reg_l with (Mb/MM); auto. transitivity (V1*Q2-V2*Q1). unfold V1,V2,va. ring. rewrite E1,E2. ring. }
 assert (kap0: 0<kap). { rewrite EK. assert (0<kP*(Q1^2+Q2^2)) by now apply Rmult_lt_0_compat. assert (0<kV*(V1^2+V2^2)) by now apply Rmult_lt_0_compat. lra. }
 set (r := sqrt kap). assert (r0: 0<r) by now apply sqrt_lt_R0. assert (rr: r*r = kap) by (apply sqrt_sqrt; lra).
 set (la := sqrt (Q1^2+Q2^2)/r). set (om := sqrt (V1^2+V2^2)/r). assert (sq: 0<sqrt (Q1^2+Q2^2)) by now apply sqrt_lt_R0. assert (sv: 0<sqrt (V1^2+V2^2)) by now apply sqrt_lt_R0. assert (la_0: 0<la) by now apply Rdiv_lt_0_compat. assert (om_0: 0<om) by now apply Rdiv_lt_0_compat.
 assert (Rq: sqrt (Q1^2+Q2^2)*sqrt (Q1^2+Q2^2) = Q1^2+Q2^2) by (apply sqrt_sqrt; lra). assert (Rv: sqrt (V1^2+V2^2)*sqrt (V1^2+V2^2) = V1^2+V2^2) by (apply sqrt_sqrt; lra).
 assert (l2: la^2*kap = Q1^2+Q2^2) by (rewrite <- rr,<- Rq; unfold la; field; lra). assert (o2: om^2*kap = V1^2+V2^2) by (rewrite <- rr,<- Rv; unfold om; field; lra).
 assert (E1: kP*la^2+kV*om^2 = 1). { apply Rmult_eq_reg_r with kap; [|lra]. transitivity (kP*(la^2*kap)+kV*(om^2*kap)). ring. rewrite l2,o2,<- EK. ring. }
 (* les longueurs sont proches *)
 assert (Dl: Rabs (la^2-la0^2)*(m3*(m1+m2)/MM)<=mu). { rewrite <- (Rabs_right (m3*(m1+m2)/MM)) by lra. rewrite <- Rabs_mult. assert (I0: 0<I). { apply Rmult_lt_reg_l with (m1*m3/MM). apply Rdiv_lt_0_compat; [now apply Rmult_lt_0_compat|lra]. rewrite Rmult_0_r. rewrite <- Ek. auto. }
   apply Rmult_le_reg_r with I; auto. rewrite <- (Rabs_right I) at 1 by lra. rewrite <- Rabs_mult. assert (Eq: (la^2-la0^2)*(m3*(m1+m2)/MM)*I = b^2-tb 0 m1 m2 m3 T0*I). { cbn [tb]. rewrite <- El. assert (Eb: b^2 = (Q1^2+Q2^2)*(m1+m2)/m1) by (rewrite B; field; lra). rewrite Eb,<- l2,Ek. field. repeat split; lra. } rewrite Eq. exact Hm. }
 assert (Dl1: Rabs (la-la0)<=s). { apply sq_pr; try lra. apply Rmult_le_reg_r with (m3*(m1+m2)/MM); auto. eapply Rle_trans. exact Dl. apply Rmin_l. }
 assert (Do1: Rabs (om-om0)<=s). { apply sq_pr; try lra. assert (Eo': om^2-om0^2 = -(kP/kV)*(la^2-la0^2)). { apply Rmult_eq_reg_l with kV; [|lra]. replace (kV*(-(kP/kV)*(la^2-la0^2))) with (-(kP*(la^2-la0^2))) by (field; repeat split; lra). lra. } rewrite Eo',Rabs_mult,Rabs_Ropp,Rabs_right by (apply Rle_ge,Rlt_le,Rdiv_lt_0_compat; auto).
   apply Rmult_le_reg_r with (kV/kP*(m3*(m1+m2)/MM)). now apply Rmult_lt_0_compat. replace (kP/kV*Rabs (la^2-la0^2)*(kV/kP*(m3*(m1+m2)/MM))) with (Rabs (la^2-la0^2)*(m3*(m1+m2)/MM)) by (field; repeat split; lra). eapply Rle_trans. exact Dl. replace (s^2*(kV/kP*(m3*(m1+m2)/MM))) with (s^2*(kV/kP)*(m3*(m1+m2)/MM)) by ring. apply Rmin_r. }
 assert (Lb: la<=1+/kP). { assert (la^2<=/kP). { apply Rmult_le_reg_l with kP; auto. rewrite Rinv_r by lra. assert (0<=kV*om^2) by (apply Rmult_le_pos; [lra|apply pow2_ge_0]). lra. } nra. }
 (* la rotation *)
 set (N := sqrt (V1^2+V2^2)) in *. set (cc := (u1*V1+u2*V2)/N). set (s1 := (u1*V2-u2*V1)/N). assert (Hcs: cc^2+s1^2 = 1). { unfold cc,s1. transitivity ((u1^2+u2^2)*(V1^2+V2^2)/(N*N)). field. lra. rewrite Hu,Rv. field. lra. }
 assert (Ro1: N*(cc*u1-s1*u2) = V1). { unfold cc,s1. transitivity ((u1^2+u2^2)*V1). field. lra. rewrite Hu. ring. } assert (Ro2: N*(s1*u1+cc*u2) = V2). { unfold cc,s1. transitivity ((u1^2+u2^2)*V2). field. lra. rewrite Hu. ring. }
 set (x1 := cc*w1-s1*w2). set (x2 := s1*w1+cc*w2). assert (Hx: x1^2+x2^2 = 1) by (transitivity ((cc^2+s1^2)*(w1^2+w2^2)); [unfold x1,x2; ring|rewrite Hcs,Hw; ring]).
 set (qn := sqrt (Q1^2+Q2^2)) in *. assert (Yn: 0<Y1^2+Y2^2). { apply Rmult_lt_reg_r with Mb. lra. rewrite Rmult_0_l,A. apply Rmult_lt_0_compat; auto. now apply pow_lt. }
 assert (Nl: forall p1 p2 k, 0<p1^2+p2^2 -> k<>0 -> (k*(p1*x2-p2*x1))^2+(k*(p1*x1+p2*x2))^2<>0). { intros p1 p2 k Hp Hk. replace ((k*(p1*x2-p2*x1))^2+(k*(p1*x1+p2*x2))^2) with (k^2*((p1^2+p2^2)*(x1^2+x2^2))) by ring. rewrite Hx. assert (0<k^2) by nra. assert (0<k^2*((p1^2+p2^2)*1)) by (apply Rmult_lt_0_compat; lra). lra. }
 assert (nu0: 0<nu) by (apply Rdiv_lt_0_compat; lra). assert (nu1: nu-1<>0) by (replace (nu-1) with (-(m2/Mb)) by (field; lra); assert (0<m2/Mb) by (apply Rdiv_lt_0_compat; lra); lra).
 destruct (evite [(-nu*cr Y1 Y2 Q1 Q2,nu*qn*(Y1*x2-Y2*x1),nu*qn*(Y1*x1+Y2*x2));(-nu*cr Y1 Y2 Q1 Q2,(nu-1)*qn*(Y1*x2-Y2*x1),(nu-1)*qn*(Y1*x1+Y2*x2));(0,qn*(Q1*x2-Q2*x1),qn*(Q1*x1+Q2*x2))]) with (c:=0) (d:=s) as [ph [dp [dp0 [I2 N2]]]]; auto.
 { intros q Hq. cbn [In] in Hq. destruct Hq as [<-|[<-|[<-|[]]]]; cbn [fst snd]; apply Nl; auto; try lra. apply Rmult_integral_contrapositive_currified; lra. apply Rmult_integral_contrapositive_currified; lra. }
 assert (Dd0: forall d, 0<=d -> Rabs (ph-ph)<=d) by (intros d Hd; rewrite Rminus_diag_eq,Rabs_R0; auto). assert (phs: Rabs ph<=s) by (replace ph with (ph-0) by ring; apply I2; apply Dd0; lra). specialize (N2 ph (Dd0 dp ltac:(lra))).
 set (t1 := la*(cos ph*w1-sin ph*w2)). set (t2 := la*(sin ph*w1+cos ph*w2)). set (T := fun i:nat => match i with 0%nat => MM/Mb*(om*u1)+nu*t1 | 1%nat => MM/Mb*(om*u2)+nu*t2 | 2%nat => t1 | _ => t2 end).
 assert (cs2: sin ph^2+cos ph^2 = 1) by (pose proof (sin2_cos2 ph) as Q; unfold Rsqr in Q; lra). assert (Vt: va m1 m2 m3 (T 0%nat) (T 2%nat) = om*u1 /\ va m1 m2 m3 (T 1%nat) (T 3%nat) = om*u2) by (unfold va,T; split; field; split; lra). destruct Vt as [Vt1 Vt2].
 assert (Nt: t1^2+t2^2 = la^2) by (transitivity (la^2*((sin ph^2+cos ph^2)*(w1^2+w2^2))); [unfold t1,t2; ring|rewrite cs2,Hw; ring]).
 exists T. split; [|split].
 - rewrite (kin_n m1 m2 m3 M1 M2 M3). unfold n2. rewrite Vt1,Vt2. cbn [T]. rewrite Nt. replace ((om*u1)^2+(om*u2)^2) with (om^2*(u1^2+u2^2)) by ring. rewrite Hu,Rmult_1_r. exact E1.
 - destruct (cs_pr ph) as [cp1 cp2]. destruct (u1b _ _ Hu) as [bu1 bu2]. destruct (u1b _ _ Hw) as [bw1 bw2].
   assert (G: forall x y, Rabs x<=1 -> Rabs y<=1 -> Rabs (la*(cos ph*x+sin ph*y)-la0*x)<=s+(1+/kP)*(2*s)). { intros x y Hx' Hy'. replace (la*(cos ph*x+sin ph*y)-la0*x) with ((la-la0)*x+la*((cos ph-1)*x+sin ph*y)) by ring. apply ab2. rewrite <- (Rmult_1_r s). apply abm; auto. apply abm. rewrite Rabs_right; lra. replace (2*s) with (s*1+s*1) by ring. apply ab2; apply abm; auto; lra. }
   assert (G1: Rabs (t1-T0 2%nat)<=s+(1+/kP)*(2*s)). { rewrite W1. unfold t1. replace (cos ph*w1-sin ph*w2) with (cos ph*w1+sin ph*-w2) by ring. apply G; auto. now rewrite Rabs_Ropp. } assert (G2: Rabs (t2-T0 3%nat)<=s+(1+/kP)*(2*s)). { rewrite W2. unfold t2. replace (sin ph*w1+cos ph*w2) with (cos ph*w2+sin ph*w1) by ring. apply G; auto. }
   assert (Cs: s*C = e/2) by (unfold s; field; lra). assert (Cq: MM/Mb*s+(s+(1+/kP)*(2*s)) = s*C) by (unfold C; ring).
   assert (P1: 0<=MM/Mb*s) by (apply Rmult_le_pos; lra). assert (P2: 0<=s+(1+/kP)*(2*s)) by (assert (0<=(1+/kP)*(2*s)) by (apply Rmult_le_pos; lra); lra). assert (nu2: nu<=1) by (apply Rmult_le_reg_r with Mb; [lra|]; replace (m3/Mb*Mb) with m3 by (field; lra); lra).
   assert (Tw: forall w u, w = MM/Mb*va m1 m2 m3 w u+nu*u) by (intros; unfold va; field; lra).
   assert (H1: forall u t t0 w, Rabs u<=1 -> w = MM/Mb*(om0*u)+nu*t0 -> Rabs (t-t0)<=s+(1+/kP)*(2*s) -> Rabs (MM/Mb*(om*u)+nu*t-w)<=e). { intros u t t0 w Hu1 -> Ht. replace (MM/Mb*(om*u)+nu*t-(MM/Mb*(om0*u)+nu*t0)) with (MM/Mb*((om-om0)*u)+nu*(t-t0)) by ring. apply Rle_trans with (MM/Mb*(s*1)+1*(s+(1+/kP)*(2*s))). apply ab2; apply abm; auto. rewrite Rabs_right; lra. now apply abm. rewrite Rabs_right; lra. lra. }
   intros i Hi. destruct i as [|[|[|[|i]]]]; [| | | |lia]; cbn [T].
   + apply (H1 u1 t1 (T0 2%nat)); auto. rewrite <- U1. apply Tw. + apply (H1 u2 t2 (T0 3%nat)); auto. rewrite <- U2. apply Tw. + lra. + lra.
 - exists r,cc,s1. split; auto. split; auto. cbv zeta. cbn [tour T].
   assert (la_r: r*la = qn) by (unfold la; field; lra). assert (om_r: r*om = N) by (unfold om; field; lra).
   set (z2 := r*(cc*t1-s1*t2)). set (z3 := r*(s1*t1+cc*t2)). assert (Z2: z2 = qn*(cos ph*x1-sin ph*x2)) by (unfold z2,t1,t2,x1,x2; rewrite <- la_r; ring). assert (Z3: z3 = qn*(sin ph*x1+cos ph*x2)) by (unfold z3,t1,t2,x1,x2; rewrite <- la_r; ring).
   assert (Z0: r*(cc*(MM/Mb*(om*u1)+nu*t1)-s1*(MM/Mb*(om*u2)+nu*t2)) = MM/Mb*V1+nu*z2). { unfold z2. rewrite <- Ro1,<- om_r. ring. } assert (Z1': r*(s1*(MM/Mb*(om*u1)+nu*t1)+cc*(MM/Mb*(om*u2)+nu*t2)) = MM/Mb*V2+nu*z3). { unfold z3. rewrite <- Ro2,<- om_r. ring. } rewrite Z0,Z1'.
   assert (VV1: MM/Mb*V1 = Y1-nu*Q1) by (unfold V1,va; field; lra). assert (VV2: MM/Mb*V2 = Y2-nu*Q2) by (unfold V2,va; field; lra). rewrite VV1,VV2.
   split; [|split; [split; ring|]]. { rewrite Z2,Z3. transitivity (qn*qn*((sin ph^2+cos ph^2)*(x1^2+x2^2))). ring. rewrite cs2,Hx. lra. }
   pose proof (N2 _ (or_introl eq_refl)) as R1. pose proof (N2 _ (or_intror (or_introl eq_refl))) as R2. pose proof (N2 _ (or_intror (or_intror (or_introl eq_refl)))) as R3. unfold ligne in R1,R2,R3. cbn [fst snd] in R1,R2,R3. rewrite Z2,Z3. split; [|split].
   + intro Z. apply R1. rewrite <- Z. unfold cr. ring. + intro Z. apply R2. rewrite <- Z. unfold cr. ring. + intro Z. apply R3. eapply eq_trans; [|exact Z]. ring. Qed.
End V0.
Theorem vise n : forall m1 m2 m3 T0 e, 0<m1 -> 0<m2 -> 0<m3 -> kT m1 m2 m3 T0 = 1 -> 0<e -> exists mu, 0<mu /\ forall Y1 Y2 Q1 Q2 a b c, abc m1 m2 m3 Y1 Y2 Q1 Q2 a b c -> cr Y1 Y2 Q1 Q2<>0 -> pos c a b (S n) -> ((0<n)%nat -> 0<c) ->
 Rabs (el c a b (S n)^2-tb n m1 m2 m3 T0*(a^2+b^2-2*c*a*b))<=mu*(a^2+b^2-2*c*a*b) -> exists T, kT m1 m2 m3 T = 1 /\ (forall i, (i<4)%nat -> Rabs (T i-T0 i)<=e) /\ Bout n m1 m2 m3 Y1 Y2 Q1 Q2 T.
Proof. induction n as [|n IH]; intros m1 m2 m3 T0 e M1 M2 M3 KT He.
 - destruct (vise0 m1 m2 m3 M1 M2 M3 T0 KT e He) as [mu [mu0 H]]. exists mu. split; auto. intros Y1 Y2 Q1 Q2 a b c HA Hc P _ Hm. apply (H Y1 Y2 Q1 Q2 a b c); auto. apply (P 0%nat). lia. apply (P 1%nat). lia.
 - assert (KT': kT m3 m2 m1 (swT T0) = 1) by (rewrite <- KT; unfold kT; cbn [swT]; now apply kin_sw). destruct (IH m3 m2 m1 (swT T0) e M3 M2 M1 KT' He) as [mu [mu0 H]]. exists mu. split; auto. intros Y1 Y2 Q1 Q2 a b c HA Hc P Hc0 Hm. specialize (Hc0 ltac:(lia)).
   assert (a0: 0<a) by (apply (P 0%nat); lia). assert (b0: 0<b) by (apply (P 1%nat); lia). assert (d0: 0<2*c*b-a) by (apply (P 2%nat); lia). destruct (rr_abc _ _ _ _ _ _ _ _ _ _ M2 M3 a0 HA) as [y0 Er]. set (R := rr_ m2 m3 Y1 Y2 Q1 Q2) in *. assert (R0: 0<R) by (rewrite Er; now apply Rdiv_lt_0_compat).
   pose proof (abc_suite _ _ _ _ _ _ _ _ _ _ R M1 M2 M3 a0 R0 HA) as HA'. fold R in HA'. replace (-(R*Y1)/R) with (-Y1) in HA' by (field; lra). replace (-(R*Y2)/R) with (-Y2) in HA' by (field; lra).
   assert (Ei: forall k, el c (b/R) ((2*c*b-a)/R) k = /R*el c a b (S k)). { intro k. change (el c a b (S k)) with (el c b (2*c*b-a) k). rewrite <- el_ech. f_equal; unfold Rdiv; ring. }
   assert (EI: (b/R)^2+((2*c*b-a)/R)^2-2*c*(b/R)*((2*c*b-a)/R) = (a^2+b^2-2*c*a*b)*/R^2) by (field; lra).
   destruct (H _ _ _ _ _ _ _ HA' (cr_suite _ _ _ _ _ _ R0 Hc)) as [T [K1 [K2 K3]]]; auto.
   { intros k Hk. rewrite Ei. apply Rmult_lt_0_compat. now apply Rinv_0_lt_compat. apply P. lia. }
   { rewrite Ei,EI. replace ((/R*el c a b (S (S n)))^2-tb n m3 m2 m1 (swT T0)*((a^2+b^2-2*c*a*b)*/R^2)) with ((el c a b (S (S n))^2-tb (S n) m1 m2 m3 T0*(a^2+b^2-2*c*a*b))*/R^2) by (cbn [tb]; field; lra). assert (iR: 0</R^2) by (apply Rinv_0_lt_compat; now apply pow_lt). rewrite Rabs_mult,(Rabs_right (/R^2)) by lra. rewrite <- Rmult_assoc. apply Rmult_le_compat_r; lra. }
   exists (swT T). split; [|split].
   + rewrite <- K1. unfold kT. cbn [swT]. now apply kin_sw. + intros i Hi. destruct i as [|[|[|[|i]]]]; [| | | |lia]; cbn [swT]; [exact (K2 2%nat ltac:(lia))|exact (K2 3%nat ltac:(lia))|exact (K2 0%nat ltac:(lia))|exact (K2 1%nat ltac:(lia))].
   + split; [|split; [exact R0|]]. { unfold gg. destruct HA as [_ [_ ->]]. repeat apply Rmult_lt_0_compat; auto. } apply (Bout_ext n _ _ _ _ _ _ _ T); auto. intros i Hi. destruct i as [|[|[|[|i]]]]; [| | | |lia]; reflexivity. Qed.
