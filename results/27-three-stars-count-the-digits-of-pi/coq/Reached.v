(* Le nombre de traversees permis par le demi-tour est atteint : on choisit la partie de ping-pong symetrique, sur une ligne, et on la suit avec de vrais mouvements. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Kep Fam26 Leg27 Vol27 Fut27 Pas27 Base27 Suite27 Chaine27 Vise27 Joint27 Chemin27b Chemin27c Angles27 Toutes27 Masses27 Visite28 Chaine28 Viser28 Chemin28 Bodies Crossing Meeting HalfTurn NeverMore Joint28. Import ListNotations. Open Scope R_scope.
Lemma sin_I x g : sin x^2+sin (x+g)^2-2*cos g*sin x*sin (x+g) = sin g^2.
Proof. rewrite sin_plus. pose proof (sin2_cos2 g) as q1. pose proof (sin2_cos2 x) as q2. unfold Rsqr in q1,q2. transitivity (sin x*sin x*(1-cos g*cos g)+cos x*cos x*(sin g*sin g)). ring. replace (1-cos g*cos g) with (sin g*sin g) by lra. transitivity ((sin x*sin x+cos x*cos x)*(sin g*sin g)). ring. rewrite q2. ring. Qed.
(* une forme finale dont la derniere paire a l'energie voulue *)
Lemma fin_libre m1 m2 m3 si : 0<m1 -> 0<m2 -> 0<m3 -> 0<si<1 -> exists T, kT m1 m2 m3 T = 1 /\ dist3 T /\ m2*m3/(m2+m3)*(T 2%nat^2+T 3%nat^2) = si.
Proof. intros M1 M2 M3 Hs. set (r := sqrt (si*((m2+m3)/(m2*m3)))). set (v := sqrt ((1-si)*((m2+m3)/(m1*(m1+m2+m3))))). assert (k1: 0<m2*m3) by now apply Rmult_lt_0_compat. assert (k2: 0<m1*(m1+m2+m3)) by (apply Rmult_lt_0_compat; lra).
 assert (r0: 0<si*((m2+m3)/(m2*m3))) by (apply Rmult_lt_0_compat; [lra|apply Rdiv_lt_0_compat; lra]). assert (v0: 0<(1-si)*((m2+m3)/(m1*(m1+m2+m3)))) by (apply Rmult_lt_0_compat; [lra|apply Rdiv_lt_0_compat; lra]).
 assert (rr: r*r = si*((m2+m3)/(m2*m3))) by (apply sqrt_sqrt; lra). assert (vv: v*v = (1-si)*((m2+m3)/(m1*(m1+m2+m3)))) by (apply sqrt_sqrt; lra). assert (r00: 0<r) by now apply sqrt_lt_R0. assert (v00: 0<v) by now apply sqrt_lt_R0.
 set (T := fun i:nat => match i with 0%nat => m3/(m2+m3)*r | 1%nat => v*((m1+m2+m3)/(m2+m3)) | 2%nat => r | _ => 0 end). exists T. assert (P1: 0<T 1%nat) by (unfold T; apply Rmult_lt_0_compat; auto; apply Rdiv_lt_0_compat; lra). assert (P2: 0<T 1%nat*T 1%nat) by now apply Rmult_lt_0_compat.
 split; [|split].
 - rewrite (kin_n m1 m2 m3 M1 M2 M3). unfold n2,va,T. transitivity (m2*m3/(m2+m3)*(r*r)+m1*(m1+m2+m3)/(m2+m3)*(v*v)). field. lra. rewrite rr,vv. field. repeat split; lra.
 - assert (0<r*r) by now apply Rmult_lt_0_compat. split; [|split]. pose proof (pow2_ge_0 (T 0%nat)). lra. change (0<r^2+0^2). lra. change (T 3%nat) with 0. pose proof (pow2_ge_0 (T 0%nat-T 2%nat)). lra.
 - unfold T. transitivity (m2*m3/(m2+m3)*(r*r)). ring. rewrite rr. field. repeat split; lra. Qed.
Lemma dist3_sw T : dist3 T -> dist3 (swT T). Proof. intros [D1 [D2 D3]]. unfold dist3. cbn [swT]. split; auto. split; auto. replace ((T 2%nat-T 0%nat)^2+(T 3%nat-T 1%nat)^2) with ((T 0%nat-T 2%nat)^2+(T 1%nat-T 3%nat)^2) by ring. auto. Qed.
Section Ex.
Variables m1 m2 m3 ga : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3) (G0 : 0<ga<PI/2) (Gc : cos ga = sqrt (m1*m3/((m1+m2)*(m2+m3)))).
Notation MM := (m1+m2+m3). Notation mu := (m1/(m1+m2)).
Theorem atteint n h eta : (0<n)%nat -> INR (S n)*ga<PI -> PI<INR (S n)*ga+2*ga -> 0<h -> 0<eta ->
 exists q, newton 3 2 (mas m1 m2 m3) q /\ no_collision 3 2 q /\ centred 3 2 (mas m1 m2 m3) q /\ (forall t, kinetic 3 2 (mas m1 m2 m3) q t-potential 3 2 (mas m1 m2 m3) q t = h) /\ crosses 2 (mas m1 m2 m3) q h eta (S n).
Proof. intros n0 H1 H2 Hh He. pose proof PI_RGT_0 as pi0. set (al := (PI-INR (S n)*ga)/2). assert (al0: 0<al<ga) by (unfold al; lra). assert (al2: al<PI/2) by lra. assert (Hal: al+INR (S n)*ga = PI-al) by (unfold al; field).
 assert (i0: 0<m1*m3) by now apply Rmult_lt_0_compat. assert (D0: 0<(m1+m2)*(m2+m3)) by (apply Rmult_lt_0_compat; lra). set (c := cos ga). set (s := sin ga). assert (c0: 0<c) by (apply cos_gt_0; lra). assert (s0: 0<s) by (apply sin_gt_0; lra). assert (sa: 0<sin al) by (apply sin_gt_0; lra). assert (ca: 0<cos al) by (apply cos_gt_0; lra).
 assert (cc: c*c = m1*m3/((m1+m2)*(m2+m3))). { unfold c. rewrite Gc. apply sqrt_sqrt. apply Rlt_le. now apply Rdiv_lt_0_compat. } assert (ss: s*s = m2*MM/((m1+m2)*(m2+m3))). { pose proof (sin2_cos2 ga) as Q. unfold Rsqr in Q. fold c s in Q. replace (s*s) with (1-c*c) by lra. rewrite cc. field. lra. }
 set (z := sqrt (MM/(m1*m3))). assert (z0: 0<z) by (apply sqrt_lt_R0; apply Rdiv_lt_0_compat; lra). assert (zz: z*z = MM/(m1*m3)) by (apply sqrt_sqrt; apply Rlt_le,Rdiv_lt_0_compat; lra).
 set (a := z*(sin al/s)). set (b := z*(sin (al+ga)/s)). assert (a0: 0<a) by (apply Rmult_lt_0_compat; auto; now apply Rdiv_lt_0_compat).
 assert (El: forall k, el c a b k = z*(sin (al+INR k*ga)/s)) by (intro k; unfold a,b; rewrite el_ech; f_equal; apply el_sin; fold s; lra).
 assert (Ps: Suite27.pos c a b (S n)). { intros k Hk. rewrite El. apply Rmult_lt_0_compat; auto. apply Rdiv_lt_0_compat; auto. assert (INR k*ga<=INR (S n)*ga) by (apply Rmult_le_compat_r; [lra|now apply le_INR]). pose proof (pos_INR k). assert (0<=INR k*ga) by (apply Rmult_le_pos; lra). apply sin_gt_0; lra. }
 assert (Ii: a^2+b^2-2*c*a*b = MM/(m1*m3)). { rewrite <- zz. unfold a,b. transitivity (z*z*((sin al^2+sin (al+ga)^2-2*c*sin al*sin (al+ga))/(s*s))). field. lra. unfold c. rewrite sin_I. fold s. field. lra. }
 set (k1 := sqrt (m1/(m1+m2))). set (k3 := sqrt (m3/(m2+m3))). assert (q1: 0<m1/(m1+m2)) by (apply Rdiv_lt_0_compat; lra). assert (q3: 0<m3/(m2+m3)) by (apply Rdiv_lt_0_compat; lra). assert (k10: 0<k1) by now apply sqrt_lt_R0. assert (k30: 0<k3) by now apply sqrt_lt_R0. assert (k11: k1*k1 = mu) by (apply sqrt_sqrt; lra). assert (k33: k3*k3 = m3/(m2+m3)) by (apply sqrt_sqrt; lra).
 assert (k13: k1*k3 = c). { unfold k1,k3,c. rewrite <- sqrt_mult by lra. rewrite Gc. f_equal. field. lra. }
 set (w := k3*a). set (p := k1*b). assert (w0: 0<w) by now apply Rmult_lt_0_compat. set (u := p-2*mu*w). assert (Eu: u = k1*(b-2*c*a)) by (unfold u,p,w; rewrite <- k11,<- k13; ring).
 assert (u0: 0<u). { rewrite Eu. apply Rmult_lt_0_compat; auto. replace (b-2*c*a) with (z*(sin (ga-al)/s)). apply Rmult_lt_0_compat; auto. apply Rdiv_lt_0_compat; auto. apply sin_gt_0; lra. unfold a,b. rewrite sin_minus,sin_plus. fold c s. field. lra. } assert (muw: 0<mu*w) by now apply Rmult_lt_0_compat.
 assert (HA: abc m1 m2 m3 w 0 p 0 a b c). { split; [|split]. - unfold w. transitivity (k3*k3*(m2+m3)*a^2). ring. rewrite k33. field. lra. - unfold p. transitivity (k1*k1*(m1+m2)*b^2). ring. rewrite k11. field. lra. - unfold w,p. rewrite <- k13. ring. }
 assert (K1: kin m1 m2 m3 w 0 p 0 = 1) by (rewrite (kin_abc _ _ _ _ _ _ _ _ _ _ M1 M2 M3 HA),Ii; field; repeat split; lra).
 assert (K2: kin m1 m2 m3 (-w) 0 u 0 = 1). { rewrite <- K1. replace u with ((p-mu*w)+mu*-w) by (unfold u; ring). replace p with ((p-mu*w)+mu*w) at 2 by ring. replace 0 with (0+mu*0) at 2 4 by ring. rewrite !(kin_g m1 m2 m3 M1 M2 M3). ring. }
 (* la forme finale *)
 assert (Sg: 0<sin al^2<1). { split. now apply pow_lt. pose proof (sin2_cos2 al) as Q. unfold Rsqr in Q. assert (0<cos al*cos al) by now apply Rmult_lt_0_compat. lra. }
 assert (HT: exists T0, kT m1 m2 m3 T0 = 1 /\ dist3 T0 /\ tb n m1 m2 m3 T0*(s*s) = sin al^2).
 { destruct (Nat.even (S n)) eqn:Ev.
   - destruct (fin_libre m3 m2 m1 (sin al^2) M3 M2 M1 Sg) as [T [T1 [T2 T3]]]. exists (swT T). split. rewrite <- T1. unfold kT. cbn [swT]. now apply kin_sw. split. now apply dist3_sw. rewrite ss,tb_val,Ev by auto. cbn [swT]. rewrite <- T3. field. lra.
   - destruct (fin_libre m1 m2 m3 (sin al^2) M1 M2 M3 Sg) as [T [T1 [T2 T3]]]. exists T. split; auto. split; auto. rewrite ss,tb_val,Ev by auto. exact T3. }
 destruct HT as [T0 [KT [DT ET]]]. destruct (dist3_ouv T0 DT) as [r [r0 Hr]].
 assert (Ee: el c a b (S n)^2 = tb n m1 m2 m3 T0*(a^2+b^2-2*c*a*b)). { rewrite El,Hal,sin_PI_x,Ii,<- zz. apply Rmult_eq_reg_r with (s*s). 2: { assert (0<s*s) by now apply Rmult_lt_0_compat. lra. } transitivity (z*z*(sin al^2)). field. lra. rewrite <- ET. ring. }
 destruct (cheminV m1 m2 m3 M1 M2 M3 eta n (-w) 0 u 0 w 0 a b c T0 He K2) with (eta:=r) as [T2 [d [KT2 [N2 [d0 J]]]]]; auto.
 - replace (u^2+0^2) with (u*u) by ring. now apply Rmult_lt_0_compat. - replace ((u--w)^2+(0-0)^2) with ((u+w)*(u+w)) by ring. apply Rmult_lt_0_compat; lra. - ring.
 - replace ((u-mu*-w)^2+(0-mu*0)^2) with ((u+mu*w)*(u+mu*w)) by ring. apply Rmult_lt_0_compat; lra.
 - replace (u-mu*-w+mu*w) with p by (unfold u; ring). replace (0-mu*0+mu*0) with 0 by ring. exact HA.
 - destruct (J T2 KT2) as [eps [x [x0 [Sx [A1 A2]]]]]. intros i Hi. rewrite Rminus_diag_eq,Rabs_R0; auto; lra. assert (D2: dist3 T2) by (apply Hr; exact N2). exact (joint28 m1 m2 m3 M1 M2 M3 n eta eps x _ T2 h Hh x0 He Sx D2 KT2 A1 A2). Qed.
End Ex.
(* les memes masses, donnees autrement *)
Lemma mas_ext m m' q h eta n : (forall i, (i<3)%nat -> m i = m' i) -> newton 3 2 m q /\ no_collision 3 2 q /\ centred 3 2 m q /\ (forall t, kinetic 3 2 m q t-potential 3 2 m q t = h) /\ crosses 2 m q h eta n ->
 newton 3 2 m' q /\ no_collision 3 2 q /\ centred 3 2 m' q /\ (forall t, kinetic 3 2 m' q t-potential 3 2 m' q t = h) /\ crosses 2 m' q h eta n.
Proof. intros E [H1 [H2 [H3 [H4 [t [side [C1 [C2 C3]]]]]]]]. assert (e0 := E 0%nat ltac:(lia)). assert (e1 := E 1%nat ltac:(lia)). assert (e2 := E 2%nat ltac:(lia)). split; [|split; [|split; [|split]]]; auto.
 - intros s i j Hi Hj. destruct (H1 s i j Hi Hj) as [A B]. split; auto. cbn [sum] in *. rewrite <- e0,<- e1,<- e2. exact B.
 - intros s j Hj. specialize (H3 s j Hj). cbn [sum] in *. now rewrite <- e0,<- e1,<- e2.
 - intro s. specialize (H4 s). unfold kinetic,potential in *. cbn [sum] in *. now rewrite <- e0,<- e1,<- e2.
 - exists t,side. split; auto. split; auto. intros k Hk. destruct (C2 k Hk) as [A B]. split; auto. unfold meeting,swelling,size in *. cbn [sum] in *. now rewrite <- e0,<- e1,<- e2. Qed.
Lemma crosses_le d m q h eta n k : (k<=n)%nat -> crosses d m q h eta n -> crosses d m q h eta k.
Proof. intros H [t [side [C1 [C2 C3]]]]. exists t,side. split; [|split]; intros; [apply C1|apply C2|apply C3]; lia. Qed.
Theorem reached : reached_statement.
Proof. intros m Hm n Hn h eta Hh He. pose proof PI_RGT_0 as pi0. destruct (M3 m Hm) as [M0 [M1 M2]]. destruct (c0_ m Hm) as [[c1 c2] _]. change (gap m) with (acos (c0 m)) in Hn. set (ga := acos (c0 m)) in *.
 assert (Gc: cos ga = c0 m) by (apply cos_acos; lra). assert (G0: 0<ga<PI/2). { destruct (acos_bound_lt (c0 m) ltac:(lra)) as [g1 g2]. fold ga in g1,g2. split; auto. apply Rnot_le_lt. intro L. assert (cos ga<=0) by (apply cos_le_0; lra). lra. }
 (* le plus grand nombre permis *)
 assert (Kl: forall k N, INR k*ga<PI -> PI<=INR (S N)*ga -> (k<=N)%nat). { intros k N H1 H2. assert (H: INR k<INR (S N)) by (apply Rmult_lt_reg_r with ga; lra). apply INR_lt in H. lia. }
 assert (G: exists N, (1<N)%nat /\ INR N*ga<PI /\ PI<INR N*ga+2*ga /\ PI<=INR (S N)*ga). { destruct (nfloor_ex (PI/ga)) as [N [N1 N2]]. apply Rlt_le,Rdiv_lt_0_compat; lra. apply Rmult_le_compat_r with (r:=ga) in N1; [|lra]. apply Rmult_lt_compat_r with (r:=ga) in N2; [|lra]. replace (PI/ga*ga) with PI in N1,N2 by (field; lra).
   assert (N0: (2<=N)%nat). { apply INR_le. simpl (INR 2). apply Rnot_lt_le. intro L. assert (N<=1)%nat by (change (1+1) with (INR 2) in L; apply INR_lt in L; lia). apply le_INR in H. simpl (INR 1) in H. assert ((INR N+1)*ga<=2*ga) by (apply Rmult_le_compat_r; lra). lra. }
   destruct (Req_dec (INR N*ga) PI) as [Eq|Ne]. 2: { exists N. rewrite S_INR. split. lia. split; [|split]; lra. } destruct N as [|N]. lia. rewrite S_INR in *. exists N. rewrite S_INR. split. { destruct (Nat.eq_dec N 1) as [->|K]; [|lia]. exfalso. simpl (INR 1) in Eq. lra. } split; [|split]; lra. }
 destruct G as [N [N1 [N2 [N3 N4]]]]. assert (Le := Kl n N Hn N4).
 destruct N as [|N]. lia. destruct (atteint (m 0%nat) (m 1%nat) (m 2%nat) ga M0 M1 M2 G0 Gc N h eta ltac:(lia) N2 N3 Hh He) as [q Hq]. exists q. apply (mas_ext _ m) in Hq. 2: { intros i Hi. destruct i as [|[|[|i]]]; auto; lia. } destruct Hq as [Q1 [Q2 [Q3 [Q4 Q5]]]]. split; auto. split; auto. split; auto. split; auto. now apply (crosses_le _ _ _ _ _ (S N)). Qed.
