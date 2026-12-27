(* Deux approches de meme energie et de meme masse restent proches : leur distance ne grandit que d'un facteur borne, aussi loin que l'on parte. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr. Open Scope R_scope.
Lemma ab_m x y a b : Rabs x<=a -> Rabs y<=b -> Rabs (x*y)<=a*b.
Proof. intros H K. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. Qed.
Lemma ab_p x y a b : Rabs x<=a -> Rabs y<=b -> Rabs (x+y)<=a+b.
Proof. intros H K. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma ab_s x y a b : Rabs x<=a -> Rabs y<=b -> Rabs (x-y)<=a+b.
Proof. intros H K. unfold Rminus. apply ab_p; auto. now rewrite Rabs_Ropp. Qed.
Lemma dro r1 z1 r2 z2 q1 q2 : 0<q1 -> 0<q2 -> q1^2 = r1^2+z1^2 -> q2^2 = r2^2+z2^2 -> Rabs (q1-q2)<=Rabs (r1-r2)+Rabs (z1-z2).
Proof. intros H1 H2 E1 E2. apply Rmult_le_reg_r with (q1+q2). lra. rewrite <- (Rabs_right (q1+q2)) at 1 by lra. rewrite <- Rabs_mult. replace ((q1-q2)*(q1+q2)) with ((r1-r2)*(r1+r2)+(z1-z2)*(z1+z2)) by (ring_simplify; lra).
 assert (A1: Rabs r1<=q1) by (apply Rsqr_incr_0_var; [|lra]; rewrite <- Rsqr_abs; unfold Rsqr; pose proof (pow2_ge_0 z1); lra). assert (A2: Rabs r2<=q2) by (apply Rsqr_incr_0_var; [|lra]; rewrite <- Rsqr_abs; unfold Rsqr; pose proof (pow2_ge_0 z2); lra).
 assert (A3: Rabs z1<=q1) by (apply Rsqr_incr_0_var; [|lra]; rewrite <- Rsqr_abs; unfold Rsqr; pose proof (pow2_ge_0 r1); lra). assert (A4: Rabs z2<=q2) by (apply Rsqr_incr_0_var; [|lra]; rewrite <- Rsqr_abs; unfold Rsqr; pose proof (pow2_ge_0 r2); lra).
 rewrite Rmult_plus_distr_r. apply ab_p; apply ab_m; auto using Rle_refl; apply ab_p; auto. Qed.
Lemma dk_ r1 z1 r2 z2 k1 k2 : 0<k1 -> 0<k2 -> k1^2*(r1^2+z1^2) = 1 -> k2^2*(r2^2+z2^2) = 1 -> Rabs (k1-k2)<=k1*k2*(Rabs (r1-r2)+Rabs (z1-z2)).
Proof. intros H1 H2 E1 E2. assert (Q1: (/k1)^2 = r1^2+z1^2) by (apply Rmult_eq_reg_l with (k1^2); [rewrite E1; field; lra|apply Rgt_not_eq,pow_lt; auto]). assert (Q2: (/k2)^2 = r2^2+z2^2) by (apply Rmult_eq_reg_l with (k2^2); [rewrite E2; field; lra|apply Rgt_not_eq,pow_lt; auto]).
 pose proof (dro r1 z1 r2 z2 (/k1) (/k2) (Rinv_0_lt_compat _ H1) (Rinv_0_lt_compat _ H2) Q1 Q2) as D. replace (k1-k2) with (-(k1*k2*(/k1-/k2))) by (field; lra). rewrite Rabs_Ropp,Rabs_mult,(Rabs_right (k1*k2)) by (apply Rle_ge,Rlt_le,Rmult_lt_0_compat; auto). apply Rmult_le_compat_l; auto. apply Rlt_le,Rmult_lt_0_compat; auto. Qed.
(* petites inegalites sur trois nombres positifs *)
Lemma t1_ a b c : 0<=a -> 0<=b -> 0<=c -> b*(a+b)<=3/2*(a^2+b^2+c^2). Proof. intros. nra. Qed.
Lemma t2_ a b c : 0<=a -> 0<=b -> 0<=c -> a*(b+c)<=a^2+b^2+c^2. Proof. intros. pose proof (pow2_ge_0 (a-b)). pose proof (pow2_ge_0 (a-c)). nra. Qed.
Lemma t3_ a b c : 0<=a -> 0<=b -> 0<=c -> c*(a+2*b+c)<=5/2*(a^2+b^2+c^2). Proof. intros. pose proof (pow2_ge_0 (a-c)). pose proof (pow2_ge_0 (b-c)). nra. Qed.
Section Alg.
Variables m e s : R. Hypotheses (Hm:0<m<=2)(Hs:0<s<1)(Es:s*s = e).
Record app (r p z w u k F:R) := App { a1:r*u = 1; a2:0<r<=1; a3:0<k<=1/2; a4:k^2*(r^2+z^2) = 1; a5:0<=u-1<=2*F; a6:Rabs p<=F; a7:0<=F<=4*m*k^3; a8:w^2 = 2*(2+m)/m*(e+4*m*k-((u-1)^2+p^2)/2); a9:2*s<=w }.
Variables r1 p1 z1 w1 u1 k1 F1 r2 p2 z2 w2 u2 k2 F2 : R. Hypotheses (A1:app r1 p1 z1 w1 u1 k1 F1)(A2:app r2 p2 z2 w2 u2 k2 F2).
Notation a := (Rabs (p1-p2)). Notation b := (Rabs (u1-u2)). Notation c := (Rabs (z1-z2)). Notation K := (k1^2+k2^2). Notation V := (a^2+b^2+c^2).
Lemma Fk r p z w u k F : app r p z w u k F -> F<=2*m*k^2 /\ F<=1 /\ 0<=k^2<=1/4.
Proof. intros [_ _ [k0 k5] _ _ _ [F0 F'] _ _]. assert (Q: 0<=k^2<=1/4) by (split; [apply pow2_ge_0|simpl; nra]). assert (R: F<=2*m*k^2). { eapply Rle_trans; [exact F'|]. replace (4*m*k^3) with ((2*m*k^2)*(2*k)) by ring. rewrite <- (Rmult_1_r (2*m*k^2)) at 2. apply Rmult_le_compat_l. apply Rmult_le_pos; lra. lra. } split; auto. split; auto. eapply Rle_trans; [exact R|]. nra. Qed.
Lemma dr_ : Rabs (r1-r2)<=b.
Proof. destruct A1 as [E1 [R1 S1] _ _ _ _ _ _ _]. destruct A2 as [E2 [R2 S2] _ _ _ _ _ _ _]. replace (r1-r2) with (-((r1*r2)*(u1-u2))). 2: { replace (-((r1*r2)*(u1-u2))) with (r1*(r2*u2)-r2*(r1*u1)) by ring. rewrite E1,E2. ring. }
 rewrite Rabs_Ropp,Rabs_mult,Rabs_right by (apply Rle_ge,Rmult_le_pos; lra). pose proof (Rabs_pos (u1-u2)). assert (0<=r1*r2<=1) by (split; [apply Rmult_le_pos; lra|nra]). nra. Qed.
Lemma dkk : Rabs (k1-k2)<=K/2*(b+c) /\ Rabs (k1-k2)<=1/4*(b+c).
Proof. pose proof dr_ as Dr. destruct A1 as [_ _ [k10 k11] E1 _ _ _ _ _]. destruct A2 as [_ _ [k20 k21] E2 _ _ _ _ _]. pose proof (dk_ r1 z1 r2 z2 k1 k2 k10 k20 E1 E2) as D. pose proof (Rabs_pos (z1-z2)) as c0. pose proof (Rabs_pos (r1-r2)) as d0.
 assert (P: 0<=k1*k2) by (apply Rmult_le_pos; lra). assert (Q: k1*k2<=K/2) by (pose proof (pow2_ge_0 (k1-k2)); nra). assert (Q': k1*k2<=1/4) by nra. split; (eapply Rle_trans; [exact D|]); apply Rmult_le_compat; lra. Qed.
Lemma terme1 : Rabs (2*(p1-p2)*(u1^2*(u1-1)-u2^2*(u2-1))-2*(u1-u2)*(p1*u1^2-p2*u2^2))<=144*K*V.
Proof. pose proof (Fk _ _ _ _ _ _ _ A1) as [G1 [H1 K1]]. pose proof (Fk _ _ _ _ _ _ _ A2) as [G2 [H2 K2]]. destruct A1 as [_ _ _ _ U1 _ _ _ _]. destruct A2 as [_ _ _ _ U2 P2 F20 _ _].
 replace (2*(p1-p2)*(u1^2*(u1-1)-u2^2*(u2-1))-2*(u1-u2)*(p1*u1^2-p2*u2^2)) with ((2*(u1+u2))*((u1-u2)*((p1-p2)*(u2-1)-(u1-u2)*p2))) by ring.
 pose proof (Rabs_pos (p1-p2)) as a0. pose proof (Rabs_pos (u1-u2)) as b0. pose proof (Rabs_pos (z1-z2)) as c0. pose proof (t1_ a b c a0 b0 c0) as T. assert (F2k: F2<=4*k2^2) by nra.
 apply Rle_trans with (12*(b*(a*(2*F2)+b*F2))). { apply ab_m. rewrite Rabs_right; lra. apply ab_m. lra. apply ab_s; apply ab_m; try lra. rewrite Rabs_right; lra. }
 apply Rle_trans with (12*(b*((a+b)*(8*k2^2)))). { apply Rmult_le_compat_l. lra. apply Rmult_le_compat_l; auto. nra. }
 replace (12*(b*((a+b)*(8*k2^2)))) with (96*k2^2*(b*(a+b))) by ring. apply Rle_trans with (96*k2^2*(3/2*V)). apply Rmult_le_compat_l; lra. assert (0<=V) by (pose proof (pow2_ge_0 a); pose proof (pow2_ge_0 b); pose proof (pow2_ge_0 c); lra). assert (0<=k1^2*V) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma drk : Rabs (r1*k1^3-r2*k2^3)<=K*(b+c).
Proof. pose proof dr_ as Dr. pose proof dkk as [_ Dk]. destruct A1 as [_ R1 [k10 k11] _ _ _ _ _ _]. destruct A2 as [_ R2 [k20 k21] _ _ _ _ _ _]. pose proof (Rabs_pos (u1-u2)) as b0. pose proof (Rabs_pos (z1-z2)) as c0.
 replace (r1*k1^3-r2*k2^3) with ((r1-r2)*k1^3+r2*((k1-k2)*(k1^2+k1*k2+k2^2))) by ring. assert (P: 0<=k1*k2) by (apply Rmult_le_pos; lra). assert (Q: k1*k2<=K/2) by (pose proof (pow2_ge_0 (k1-k2)); nra). pose proof (pow2_ge_0 k1) as s1. pose proof (pow2_ge_0 k2) as s2.
 apply Rle_trans with (b*(1/2*K)+1*(1/4*(b+c)*(3/2*K))).
 - apply ab_p. apply ab_m; auto. rewrite Rabs_right by (apply Rle_ge,pow_le; lra). replace (k1^3) with (k1*k1^2) by ring. apply Rmult_le_compat; lra. apply ab_m. rewrite Rabs_right; lra. apply ab_m; auto. rewrite Rabs_right; lra.
 - nra. Qed.
Lemma terme2 : Rabs (2*(p1-p2)*(4*m*(r1*k1^3-r2*k2^3)))<=16*K*V.
Proof. pose proof drk as D. pose proof (Rabs_pos (p1-p2)) as a0. pose proof (Rabs_pos (u1-u2)) as b0. pose proof (Rabs_pos (z1-z2)) as c0. pose proof (t2_ a b c a0 b0 c0) as T. pose proof (pow2_ge_0 k1). pose proof (pow2_ge_0 k2).
 replace (2*(p1-p2)*(4*m*(r1*k1^3-r2*k2^3))) with (8*m*((p1-p2)*(r1*k1^3-r2*k2^3))) by ring. apply Rle_trans with (16*(a*(K*(b+c)))). apply ab_m. rewrite Rabs_right; lra. apply ab_m; auto. lra.
 replace (16*(a*(K*(b+c)))) with (16*K*(a*(b+c))) by ring. apply Rmult_le_compat_l; lra. Qed.
Lemma dww : Rabs (w1-w2)*s<=8*K*(a+2*b+c).
Proof. pose proof dkk as [Dk _]. pose proof (Fk _ _ _ _ _ _ _ A1) as [G1 [H1 K1]]. pose proof (Fk _ _ _ _ _ _ _ A2) as [G2 [H2 K2]]. destruct A1 as [_ _ _ _ U1 P1 F10 W1 S1]. destruct A2 as [_ _ _ _ U2 P2 F20 W2 S2].
 pose proof (Rabs_pos (p1-p2)) as a0. pose proof (Rabs_pos (u1-u2)) as b0. pose proof (Rabs_pos (z1-z2)) as c0.
 assert (E: (w1-w2)*(w1+w2) = 8*(2+m)*(k1-k2)-(2+m)/m*((u1-u2)*((u1-1)+(u2-1))+(p1-p2)*(p1+p2))). { replace ((w1-w2)*(w1+w2)) with (w1^2-w2^2) by ring. rewrite W1,W2. field. lra. }
 assert (B: Rabs ((w1-w2)*(w1+w2))<=32*(K/2*(b+c))+16*K*(a+b)).
 { rewrite E. apply ab_s. apply ab_m; auto. rewrite Rabs_right; lra. replace ((2+m)/m*((u1-u2)*((u1-1)+(u2-1))+(p1-p2)*(p1+p2))) with ((2+m)*(((u1-u2)*((u1-1)+(u2-1))+(p1-p2)*(p1+p2))/m)) by (field; lra).
   replace (16*K*(a+b)) with (4*(4*K*(a+b))) by ring. apply ab_m. rewrite Rabs_right; lra. unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/m)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). apply Rmult_le_reg_r with m. lra. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra.
   apply Rle_trans with (b*(4*m*K)+a*(2*m*K)). apply ab_p; apply ab_m; try lra. rewrite Rabs_right; lra. eapply Rle_trans; [apply (ab_p _ _ _ _ P1 P2)|]. lra. assert (0<=m*K) by (apply Rmult_le_pos; lra). nra. }
 rewrite Rabs_mult,(Rabs_right (w1+w2)) in B by lra. pose proof (Rabs_pos (w1-w2)) as d0. apply Rmult_le_reg_l with 4. lra. apply Rle_trans with (Rabs (w1-w2)*(w1+w2)). assert (0<=Rabs (w1-w2)*(w1+w2-4*s)) by (apply Rmult_le_pos; lra). lra. eapply Rle_trans; [exact B|]. assert (0<=K*(a+2*b+c)) by (apply Rmult_le_pos; lra). lra. Qed.
Theorem croissance : Rabs (2*(p1-p2)*((u1^3-u1^2-4*m*r1*k1^3)-(u2^3-u2^2-4*m*r2*k2^3))+2*(u1-u2)*((-p1*u1^2)-(-p2*u2^2))+2*(z1-z2)*(w1-w2))<=200/s*K*((p1-p2)^2+(u1-u2)^2+(z1-z2)^2).
Proof. pose proof terme1 as T1. pose proof terme2 as T2. pose proof dww as D. pose proof (Rabs_pos (p1-p2)) as a0. pose proof (Rabs_pos (u1-u2)) as b0. pose proof (Rabs_pos (z1-z2)) as c0. pose proof (pow2_ge_0 k1). pose proof (pow2_ge_0 k2). pose proof (t3_ a b c a0 b0 c0) as T.
 rewrite <- (pow2_abs (p1-p2)),<- (pow2_abs (u1-u2)),<- (pow2_abs (z1-z2)). set (V' := V) in *. assert (V0: 0<=V') by (unfold V'; pose proof (pow2_ge_0 a); pose proof (pow2_ge_0 b); pose proof (pow2_ge_0 c); lra).
 assert (T3: Rabs (2*((z1-z2)*(w1-w2)))*s<=40*K*V'). { rewrite Rabs_mult,Rabs_mult,(Rabs_right 2) by lra. replace (2*(c*Rabs (w1-w2))*s) with (2*(c*(Rabs (w1-w2)*s))) by ring. apply Rle_trans with (2*(c*(8*K*(a+2*b+c)))). apply Rmult_le_compat_l. lra. apply Rmult_le_compat_l; auto.
   replace (2*(c*(8*K*(a+2*b+c)))) with (16*K*(c*(a+2*b+c))) by ring. apply Rle_trans with (16*K*(5/2*V')). apply Rmult_le_compat_l; lra. lra. }
 replace (2*(p1-p2)*((u1^3-u1^2-4*m*r1*k1^3)-(u2^3-u2^2-4*m*r2*k2^3))+2*(u1-u2)*((-p1*u1^2)-(-p2*u2^2))+2*(z1-z2)*(w1-w2))
  with ((2*(p1-p2)*(u1^2*(u1-1)-u2^2*(u2-1))-2*(u1-u2)*(p1*u1^2-p2*u2^2)-2*(p1-p2)*(4*m*(r1*k1^3-r2*k2^3)))+2*((z1-z2)*(w1-w2))) by ring.
 apply Rmult_le_reg_r with s. lra. replace (200/s*K*V'*s) with (200*K*V') by (field; lra). pose proof (ab_s _ _ _ _ T1 T2) as T12. set (X := Rabs (2*(p1-p2)*(u1^2*(u1-1)-u2^2*(u2-1))-2*(u1-u2)*(p1*u1^2-p2*u2^2)-2*(p1-p2)*(4*m*(r1*k1^3-r2*k2^3)))) in *.
 eapply Rle_trans. apply Rmult_le_compat_r. lra. apply Rabs_triang. fold X. rewrite Rmult_plus_distr_r. assert (X0: 0<=X) by apply Rabs_pos. assert (X*s<=X) by nra. lra. Qed.
End Alg.
