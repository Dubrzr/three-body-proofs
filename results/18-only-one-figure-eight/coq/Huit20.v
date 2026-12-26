(* Deux douziemes de huit de memes parametres sont semblables. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Bloc4 Lien2 Lien4 Trois Nouv Aire Mono Libre ProgH Huit3 Huit5 Huit6 Huit7 Huit8 Huit11 Huit16 Huit17. Require Import Statement9. Import ListNotations. Open Scope R_scope.
Notation Yn := Lien4.Yn.
Section Lien.
Variables (m:motion)(A B T:R). Hypothesis H : eight_arc m A B T.
Notation Y := (Yn (fr m)).
Let R0 := RR0 m A B T H. Let r0 := rA0 m A B T H. Let s0 := srA0 m A B T H. Let cs := ar_cs m A B T H. Let q0 := ar_q m A B T H.
Lemma lire t : let u := t/RA m in let z := zA m u in
 Y t 0%nat = rA m*(cA m*z 0%nat-sA m*(qA m*z 1%nat)) /\ Y t 1%nat = rA m*(sA m*z 0%nat+cA m*(qA m*z 1%nat)) /\
 Y t 2%nat = rA m*(cA m*z 2%nat-sA m*(qA m*z 3%nat)) /\ Y t 3%nat = rA m*(sA m*z 2%nat+cA m*(qA m*z 3%nat)) /\
 Y t 4%nat = /srA m*(cA m*z 4%nat-sA m*(qA m*z 5%nat)) /\ Y t 5%nat = /srA m*(sA m*z 4%nat+cA m*(qA m*z 5%nat)) /\
 Y t 6%nat = /srA m*(cA m*z 6%nat-sA m*(qA m*z 7%nat)) /\ Y t 7%nat = /srA m*(sA m*z 6%nat+cA m*(qA m*z 7%nat)).
Proof. intros u z. assert (E: rr (rA m) (srA m)*u = t) by (change (rr (rA m) (srA m)) with (RA m); unfold u; field; lra). unfold z,zA. cbn [zz]. rewrite E.
 assert (C: sA m*sA m = 1-cA m*cA m) by lra. repeat split; (field_simplify_eq; [ring [C]|repeat split; try assumption; lra]). Qed.
(* le centre de masse ne bouge pas *)
Lemma somme t : A<t<B -> vx m 1 t+vx m 2 t+vx m 3 t = 0 /\ vy m 1 t+vy m 2 t+vy m 3 t = 0 /\ x m 1 t+x m 2 t+x m 3 t = x m 1 0+x m 2 0+x m 3 0 /\ y m 1 t+y m 2 t+y m 3 t = y m 1 0+y m 2 0+y m 3 0.
Proof. destruct (aT m A B T H) as [a0 [t0 tb]]. pose proof H as HH. destruct HH as [_ [_ [_ [N [[_ [_ [_ [_ [e3 e4]]]]] _]]]]]. assert (M: forall u, A<u<B -> vx m 1 u+vx m 2 u+vx m 3 u = 0 /\ vy m 1 u+vy m 2 u+vy m 3 u = 0). { intros u Hu. split. exact (lib_U (fr m) A B 0 N ltac:(lra) e3 u Hu). exact (lib_V (fr m) A B 0 N ltac:(lra) e4 u Hu). }
 intro Ht. destruct (M t Ht) as [M1 M2]. split; [exact M1|split; [exact M2|split]].
 - apply (cste (fun u => x m 1 u+x m 2 u+x m 3 u) A B); try lra. intros u Hu. destruct (N u Hu) as [_ K]. destruct (K 1%nat ltac:(unfold body; auto)) as [d1 _]. destruct (K 2%nat ltac:(unfold body; auto)) as [d2 _]. destruct (K 3%nat ltac:(unfold body; auto)) as [d3 _]. eapply dval. apply dadd; [apply dadd|]; eassumption. exact (proj1 (M u Hu)).
 - apply (cste (fun u => y m 1 u+y m 2 u+y m 3 u) A B); try lra. intros u Hu. destruct (N u Hu) as [_ K]. destruct (K 1%nat ltac:(unfold body; auto)) as [_ [d1 _]]. destruct (K 2%nat ltac:(unfold body; auto)) as [_ [d2 _]]. destruct (K 3%nat ltac:(unfold body; auto)) as [_ [d3 _]]. eapply dval. apply dadd; [apply dadd|]; eassumption. exact (proj2 (M u Hu)). Qed.
End Lien.
Notation semblable := same_arc.
Theorem memes m A B T m' A' B' T' : eight_arc m A B T -> eight_arc m' A' B' T' -> pA m = pA m' -> qA m*qA m = qA m'*qA m' -> T/RA m = T'/RA m' -> semblable m m' T T' (fun i => i).
Proof. intros H H' Ep Eq ET. pose proof (RR0 m A B T H) as R0. pose proof (RR0 m' A' B' T' H') as R0'. pose proof (rA0 m A B T H) as r0. pose proof (rA0 m' A' B' T' H') as r0'. pose proof (srA0 m A B T H) as s0. pose proof (srA0 m' A' B' T' H') as s0'. pose proof (srA2 m A B T H) as s2. pose proof (srA2 m' A' B' T' H') as s2'. pose proof (ar_cs m A B T H) as cs. pose proof (ar_cs m' A' B' T' H') as cs'.
 destruct (unites m A B T H) as [h1 [h2 h3]]. destruct (unites m' A' B' T' H') as [h1' [h2' h3']].
 (* memes solutions normalisees *)
 assert (EZ: forall u, 0<=u<=T/RA m -> eg12 (zA m u) (zA m' u)). { intros u Hu i Hi. apply (uniF (zA m) (zA m') (Rmax (A/RA m) (A'/RA m')) (Rmin (B/RA m) (B'/RA m')) 0); auto.
  apply (solF_inc _ (A/RA m) (B/RA m)); [apply Rmax_l|apply Rmin_l|exact (zA_sol m A B T H)]. apply (solF_inc _ (A'/RA m') (B'/RA m')); [apply Rmax_r|apply Rmin_r|exact (zA_sol m' A' B' T' H')].
  split; [now apply Rmax_lub_lt|apply Rmin_glb_lt; lra]. intros j Hj. rewrite (zA_0 m A B T H j Hj),(zA_0 m' A' B' T' H' j Hj),Ep,Eq. reflexivity.
  split; [apply Rlt_le_trans with 0; [now apply Rmax_lub_lt|lra]|apply Rle_lt_trans with (T/RA m); [lra|apply Rmin_glb_lt; lra]]. }
 (* le signe *)
 assert (Es: exists e, (e = 1 \/ e = -1) /\ qA m' = e*qA m). { assert ((qA m'-qA m)*(qA m'+qA m) = 0) by lra. apply Rmult_integral in H0 as [Z|Z]; [exists 1|exists (-1)]; split; auto; lra. }
 destruct Es as [e [He Qe]]. assert (ee: e*e = 1) by (destruct He as [->| ->]; ring).
 set (c := srA m'/srA m). set (a := cA m'*cA m+e*(sA m'*sA m)). set (b := e*(sA m'*cA m)-cA m'*sA m). assert (c0: 0<c) by (now apply Rdiv_lt_0_compat).
 assert (Ec: c^3 = RA m'/RA m) by (unfold c,RA,rr; rewrite <- s2,<- s2'; field; lra). assert (Ec2: c^2 = rA m'/rA m) by (unfold c; rewrite <- s2,<- s2'; field; lra).
 set (Sx := x m 1 0+x m 2 0+x m 3 0). set (Sy := y m 1 0+y m 2 0+y m 3 0). set (Sx' := x m' 1 0+x m' 2 0+x m' 3 0). set (Sy' := y m' 1 0+y m' 2 0+y m' 3 0).
 exists c,a,b,e,(Sx'/3-c^2*(a*(Sx/3)-b*(Sy/3))),(Sy'/3-c^2*(e*(b*(Sx/3)+a*(Sy/3)))). split; [exact c0|split; [|split; [exact He|split]]].
 { unfold a,b. transitivity (cA m'*cA m'*(cA m*cA m+sA m*sA m)+e*e*(sA m'*sA m'*(cA m*cA m+sA m*sA m))). ring. rewrite cs,ee. lra. }
 { rewrite Ec. replace T' with (RA m'*(T'/RA m')) by (field; lra). rewrite <- ET. field. lra. }
 destruct (aT m A B T H) as [a0 [t0 tb]]. destruct (aT m' A' B' T' H') as [a0' [t0' tb']].
 intros t i Ht Hi. assert (Eu: c^3*t/RA m' = t/RA m) by (rewrite Ec; field; lra). assert (Hu: 0<=t/RA m<=T/RA m). { split. apply Rle_mult_inv_pos; lra. unfold Rdiv. apply Rmult_le_compat_r. now apply Rlt_le,Rinv_0_lt_compat. lra. }
 assert (Ht': 0<=c^3*t<=T'). { assert (c30: 0<c^3) by (now apply pow_lt). split. apply Rmult_le_pos; lra. replace T' with (c^3*T). apply Rmult_le_compat_l; lra. rewrite Ec. replace T' with (RA m'*(T'/RA m')) by (field; lra). rewrite <- ET. field. lra. }
 pose proof (lire m A B T H t) as L. pose proof (lire m' A' B' T' H' (c^3*t)) as L'. cbv zeta in L,L'. rewrite Eu in L'. pose proof (EZ _ Hu) as Z. rewrite <- !Z in L' by lia. rewrite Qe in L'. destruct (somme m A B T H t ltac:(lra)) as [g1 [g2 [g3 g4]]]. destruct (somme m' A' B' T' H' (c^3*t) ltac:(lra)) as [g1' [g2' [g3' g4']]]. fold Sx in g3. fold Sy in g4. fold Sx' in g3'. fold Sy' in g4'.
 set (z := zA m (t/RA m)) in *. set (w := c^3*t) in *. clearbody w. destruct L as [y0 [y1 [y2 [y3 [y4 [y5 [y6 y7]]]]]]]. destruct L' as [y0' [y1' [y2' [y3' [y4' [y5' [y6' y7']]]]]]]. cbn [Yn fr X Lien4.Yn Trois.X Trois.Y Trois.U Trois.V] in *.
 assert (C: sA m*sA m = 1-cA m*cA m) by lra. assert (rc: rA m' = c^2*rA m) by (rewrite Ec2; field; lra). assert (sc: /srA m' = /c*/srA m) by (unfold c; field; lra).
 (* les ecarts et les vitesses sont transportes *)
 assert (TT: forall k p q, k*(cA m'*p-sA m'*(e*qA m*q)) = k*(a*(cA m*p-sA m*(qA m*q))-b*(sA m*p+cA m*(qA m*q))) /\ k*(sA m'*p+cA m'*(e*qA m*q)) = k*(e*(b*(cA m*p-sA m*(qA m*q))+a*(sA m*p+cA m*(qA m*q))))).
 { intros k p q. unfold a,b. split. transitivity (k*(cA m'*p*(cA m*cA m+sA m*sA m)-sA m'*(e*qA m*q)*(cA m*cA m+sA m*sA m))). rewrite cs. ring. ring. transitivity (k*(e*e*(sA m'*p)*(cA m*cA m+sA m*sA m)+cA m'*(e*qA m*q)*(cA m*cA m+sA m*sA m))). rewrite cs,ee. ring. ring. }
 rewrite rc in y0',y1',y2',y3'. rewrite sc in y4',y5',y6',y7'.
 rewrite (proj1 (TT _ _ _)) in y0'. rewrite (proj2 (TT _ _ _)) in y1'. rewrite (proj1 (TT _ _ _)) in y2'. rewrite (proj2 (TT _ _ _)) in y3'. rewrite (proj1 (TT _ _ _)) in y4'. rewrite (proj2 (TT _ _ _)) in y5'. rewrite (proj1 (TT _ _ _)) in y6'. rewrite (proj2 (TT _ _ _)) in y7'.
 assert (P0: x m' 3%nat w-x m' 2%nat w = c^2*(a*(x m 3%nat t-x m 2%nat t)-b*(y m 3%nat t-y m 2%nat t))) by (rewrite y0',y0,y1; ring). assert (P1: y m' 3%nat w-y m' 2%nat w = c^2*(e*(b*(x m 3%nat t-x m 2%nat t)+a*(y m 3%nat t-y m 2%nat t)))) by (rewrite y1',y0,y1; ring).
 assert (P2: x m' 1%nat w-x m' 3%nat w = c^2*(a*(x m 1%nat t-x m 3%nat t)-b*(y m 1%nat t-y m 3%nat t))) by (rewrite y2',y2,y3; ring). assert (P3: y m' 1%nat w-y m' 3%nat w = c^2*(e*(b*(x m 1%nat t-x m 3%nat t)+a*(y m 1%nat t-y m 3%nat t)))) by (rewrite y3',y2,y3; ring).
 assert (V2: vx m' 2%nat w = /c*(a*vx m 2%nat t-b*vy m 2%nat t)) by (rewrite y4',y4,y5; ring). assert (W2: vy m' 2%nat w = /c*(e*(b*vx m 2%nat t+a*vy m 2%nat t))) by (rewrite y5',y4,y5; ring).
 assert (V3: vx m' 3%nat w = /c*(a*vx m 3%nat t-b*vy m 3%nat t)) by (rewrite y6',y6,y7; ring). assert (W3: vy m' 3%nat w = /c*(e*(b*vx m 3%nat t+a*vy m 3%nat t))) by (rewrite y7',y6,y7; ring).
 clear y0 y1 y2 y3 y4 y5 y6 y7 y0' y1' y2' y3' y4' y5' y6' y7' TT.
 assert (D1: x m 1%nat t = Sx-x m 2%nat t-x m 3%nat t) by lra. assert (D2: y m 1%nat t = Sy-y m 2%nat t-y m 3%nat t) by lra. rewrite D1,D2 in P2,P3. set (k2 := c^2) in *. clearbody k2. set (ik := /c) in *. clearbody ik.
 destruct Hi as [->|[->| ->]].
 - rewrite D1,D2. replace (vx m 1%nat t) with (-(vx m 2%nat t+vx m 3%nat t)) by lra. replace (vy m 1%nat t) with (-(vy m 2%nat t+vy m 3%nat t)) by lra. repeat split; lra.
 - repeat split; lra. - repeat split; lra. Qed.
