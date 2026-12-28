(* L'algebre de la stabilite : un systeme 2x2 en blocs, et ce que deviennent les multiplicateurs. *)
From Coq Require Import Reals Lra Psatz. From Coquelicot Require Import Coquelicot.
Open Scope R_scope.
Definition dt2 (a b c d:R) := a*d-b*c.
Section Alg.
Variables a11 a12 a21 a22 b11 b12 b21 b22 c11 c12 c21 c22 d11 d12 d21 d22 : R.
(* S = B adj(D) C *)
Definition s11 := (b11*d22-b12*d21)*c11+(b12*d11-b11*d12)*c21. Definition s12 := (b11*d22-b12*d21)*c12+(b12*d11-b11*d12)*c22.
Definition s21 := (b21*d22-b22*d21)*c11+(b22*d11-b21*d12)*c21. Definition s22 := (b21*d22-b22*d21)*c12+(b22*d11-b21*d12)*c22.
Definition k0 := dt2 d11 d12 d21 d22*dt2 a11 a12 a21 a22. Definition k2 := dt2 b11 b12 b21 b22*dt2 c11 c12 c21 c22.
Definition k1 := a11*s22+a22*s11-a12*s21-a21*s12.
Open Scope C_scope.
Lemma noyau (x1 x2 y1 y2 de ka:C) : de*(a11*x1+a12*x2) = ka*(b11*y1+b12*y2) -> de*(a21*x1+a22*x2) = ka*(b21*y1+b22*y2) ->
 ka*(c11*x1+c12*x2) = de*(d11*y1+d12*y2) -> ka*(c21*x1+c22*x2) = de*(d21*y1+d22*y2) -> dt2 d11 d12 d21 d22 <> 0%R -> de <> 0 ->
 (x1 = 0 /\ x2 = 0 /\ y1 = 0 /\ y2 = 0) \/ k0*(de*de*(de*de))-k1*(de*de*(ka*ka))+k2*(ka*ka*(ka*ka)) = 0.
Proof. intros E1 E2 E3 E4 Dd Hde. set (dD := dt2 d11 d12 d21 d22) in *. assert (DD: RtoC dD <> 0) by (intro H; apply Dd; now apply RtoC_inj).
 assert (Y1: de*dD*y1 = ka*((d22*c11-d12*c21)*x1+(d22*c12-d12*c22)*x2)). { transitivity (d22*(de*(d11*y1+d12*y2))-d12*(de*(d21*y1+d22*y2))). unfold dD,dt2. rewrite RtoC_minus,!RtoC_mult. ring. rewrite <- E3,<- E4. ring. }
 assert (Y2: de*dD*y2 = ka*((d11*c21-d21*c11)*x1+(d11*c22-d21*c12)*x2)). { transitivity (d11*(de*(d21*y1+d22*y2))-d21*(de*(d11*y1+d12*y2))). unfold dD,dt2. rewrite RtoC_minus,!RtoC_mult. ring. rewrite <- E3,<- E4. ring. }
 set (n11 := de*de*(dD*a11)-ka*ka*s11). set (n12 := de*de*(dD*a12)-ka*ka*s12). set (n21 := de*de*(dD*a21)-ka*ka*s21). set (n22 := de*de*(dD*a22)-ka*ka*s22).
 assert (N1: n11*x1+n12*x2 = 0). { transitivity (de*dD*(de*(a11*x1+a12*x2))-ka*ka*(s11*x1+s12*x2)). unfold n11,n12. ring. rewrite E1. transitivity (ka*(b11*(de*dD*y1)+b12*(de*dD*y2))-ka*ka*(s11*x1+s12*x2)). ring. rewrite Y1,Y2. unfold s11,s12. repeat rewrite ?RtoC_plus,?RtoC_minus,?RtoC_mult,?RtoC_opp. ring. }
 assert (N2: n21*x1+n22*x2 = 0). { transitivity (de*dD*(de*(a21*x1+a22*x2))-ka*ka*(s21*x1+s22*x2)). unfold n21,n22. ring. rewrite E2. transitivity (ka*(b21*(de*dD*y1)+b22*(de*dD*y2))-ka*ka*(s21*x1+s22*x2)). ring. rewrite Y1,Y2. unfold s21,s22. repeat rewrite ?RtoC_plus,?RtoC_minus,?RtoC_mult,?RtoC_opp. ring. }
 set (Q := k0*(de*de*(de*de))-k1*(de*de*(ka*ka))+k2*(ka*ka*(ka*ka))).
 assert (DN: n11*n22-n12*n21 = dD*Q). { unfold n11,n12,n21,n22,Q,k0,k1,k2,dD,dt2,s11,s12,s21,s22. repeat rewrite ?RtoC_plus,?RtoC_minus,?RtoC_mult,?RtoC_opp. ring. }
 assert (Z1: dD*Q*x1 = 0). { rewrite <- DN. transitivity (n22*(n11*x1+n12*x2)-n12*(n21*x1+n22*x2)). ring. rewrite N1,N2. ring. }
 assert (Z2: dD*Q*x2 = 0). { rewrite <- DN. transitivity (n11*(n21*x1+n22*x2)-n21*(n11*x1+n12*x2)). ring. rewrite N1,N2. ring. }
 destruct (Ceq_dec Q 0) as [H|H]; [now right|left]. assert (P: dD*Q <> 0) by (now apply Cmult_neq_0).
 assert (X1: x1 = 0) by (destruct (Ceq_dec x1 0); auto; exfalso; now apply (Cmult_neq_0 _ _ P n)). assert (X2: x2 = 0) by (destruct (Ceq_dec x2 0); auto; exfalso; now apply (Cmult_neq_0 _ _ P n)).
 assert (P': de*dD <> 0) by (now apply Cmult_neq_0). subst x1 x2. split; auto. split; auto. split.
 - destruct (Ceq_dec y1 0); auto. exfalso. apply (Cmult_neq_0 _ _ P' n). rewrite Y1. ring. - destruct (Ceq_dec y2 0); auto. exfalso. apply (Cmult_neq_0 _ _ P' n). rewrite Y2. ring. Qed.
End Alg.
Open Scope R_scope.
(* un multiplicateur dont le carre de (l+1)/(l-1) vaut -s, s>0, est sur le cercle, en un point qui ne depend que de s *)
Lemma cercle a b s : 0<s -> (Cplus (Cmult (a+1,b) (a+1,b)) (Cmult s (Cmult (a-1,b) (a-1,b))) = RtoC 0) -> a^2+b^2 = 1 /\ a = (s-1)/(s+1).
Proof. intros s0 E. apply (f_equal (fun z:C => (fst z,snd z))) in E. unfold Cplus,Cmult,RtoC in E. cbn [fst snd] in E. injection E as E1 E2.
 assert (F: b*((a+1)+s*(a-1)) = 0) by nra. apply Rmult_integral in F as [F|F].
 - subst b. exfalso. assert (0<=(a+1)^2) by apply pow2_ge_0. assert (0<=(a-1)^2) by apply pow2_ge_0. assert (H1: (a+1)^2+s*(a-1)^2 = 0) by nra. assert (0<=s*(a-1)^2) by (apply Rmult_le_pos; lra). assert (Z1: (a+1)^2 = 0) by lra. assert (Z2: s*(a-1)^2 = 0) by lra. apply Rmult_integral in Z2 as [Z2|Z2]; [lra|]. nra.
 - assert (A: a = (s-1)/(s+1)). { apply Rmult_eq_reg_r with (s+1); [|lra]. replace ((s-1)/(s+1)*(s+1)) with (s-1) by (field; lra). lra. } split; auto.
   assert (B: (s+1)*b^2 = (a+1)^2+s*(a-1)^2) by nra. assert (B': b^2 = 4*s/((s+1)*(s+1))). { apply Rmult_eq_reg_l with (s+1); [|lra]. rewrite B,A. field. lra. } rewrite B',A. field. lra. Qed.
(* les racines *)
Lemma racines (c0 c1 c2 u1 u2 u3 u4:R) : 0<c0*c2 -> c1*c2<0 -> 0<=u1<u2 -> u2<=u3<u4 ->
 0<c2*(c2*u1^2+c1*u1+c0) -> c2*(c2*u2^2+c1*u2+c0)<0 -> c2*(c2*u3^2+c1*u3+c0)<0 -> 0<c2*(c2*u4^2+c1*u4+c0) -> exists s t, u1<s<u2 /\ u3<t<u4 /\ 0<s /\ forall de ka:C, (Cplus (Cminus (Cmult c0 (Cmult (Cmult de de) (Cmult de de))) (Cmult c1 (Cmult (Cmult de de) (Cmult ka ka)))) (Cmult c2 (Cmult (Cmult ka ka) (Cmult ka ka))) = RtoC 0) ->
 Cplus (Cmult ka ka) (Cmult s (Cmult de de)) = RtoC 0 \/ Cplus (Cmult ka ka) (Cmult t (Cmult de de)) = RtoC 0.
Proof. intros P N U1 U2 W1 W2 W3 W4. assert (c2n: c2<>0) by (intros ->; lra). assert (cc: 0<c2*c2) by nra. set (A := c1/c2). set (B := c0/c2).
 assert (E1: c1 = c2*A) by (unfold A; field; auto). assert (E0: c0 = c2*B) by (unfold B; field; auto).
 assert (A0: A<0). { rewrite E1 in N. apply Rnot_le_lt. intro. assert (0<=c2*c2*A) by (apply Rmult_le_pos; lra). lra. } assert (B0: 0<B). { rewrite E0 in P. apply Rnot_le_lt. intro. assert (0<=c2*c2*(-B)) by (apply Rmult_le_pos; lra). lra. }
 assert (Sg: forall u, c2*(c2*u^2+c1*u+c0) = c2*c2*(u^2+A*u+B)) by (intro; rewrite E1,E0; ring). rewrite Sg in W1,W2,W3,W4.
 assert (Po: forall x, 0<c2*c2*x -> 0<x) by (intros x H; apply Rnot_le_lt; intro; assert (0<=c2*c2*(-x)) by (apply Rmult_le_pos; lra); lra). assert (Ne: forall x, c2*c2*x<0 -> x<0) by (intros x H; apply Rnot_le_lt; intro; assert (0<=c2*c2*x) by (apply Rmult_le_pos; lra); lra). apply Po in W1,W4. apply Ne in W2,W3.
 assert (De: 0<A^2-4*B). { assert (0<=(2*u2+A)^2) by apply pow2_ge_0. nra. }
 set (q := sqrt (A^2-4*B)). assert (q0: 0<q) by (apply sqrt_lt_R0; auto). assert (qq: q*q = A^2-4*B) by (apply sqrt_sqrt; lra). set (s := (-A-q)/2). set (t := (-A+q)/2). assert (st: s<t) by (unfold s,t; lra).
 assert (S1: s+t = -A) by (unfold s,t; field). assert (S2: s*t = B). { unfold s,t. replace ((-A-q)/2*((-A+q)/2)) with ((A^2-q*q)/4) by field. rewrite qq. field. }
 assert (Fa: forall u, u^2+A*u+B = (u-s)*(u-t)) by (intro u; replace A with (-(s+t)) by lra; rewrite <- S2; ring). rewrite Fa in W1,W2,W3,W4.
 assert (I: forall u, (u-s)*(u-t)<0 -> s<u<t). { intros u H. split; apply Rnot_le_lt; intro. assert (0<=(s-u)*(t-u)) by (apply Rmult_le_pos; lra). lra. assert (0<=(u-s)*(u-t)) by (apply Rmult_le_pos; lra). lra. }
 assert (O: forall u, 0<(u-s)*(u-t) -> u<s \/ t<u). { intros u H. destruct (Rlt_dec u s); auto. destruct (Rlt_dec t u); auto. exfalso. assert (0<=(u-s)*(t-u)) by (apply Rmult_le_pos; lra). lra. }
 pose proof (I _ W2) as I2. pose proof (I _ W3) as I3. exists s,t. split. destruct (O _ W1); lra. split. destruct (O _ W4); lra. split. assert (0<t) by lra. apply Rnot_le_lt. intro. assert (0<=(-s)*t) by (apply Rmult_le_pos; lra). lra.
 intros de ka E. assert (F: Cmult c2 (Cmult (Cplus (Cmult ka ka) (Cmult s (Cmult de de))) (Cplus (Cmult ka ka) (Cmult t (Cmult de de)))) = RtoC 0).
 { rewrite <- E. assert (H0: RtoC c0 = Cmult c2 (Cmult s t)) by (rewrite <- !RtoC_mult; f_equal; rewrite S2; exact E0). assert (H1: RtoC c1 = Copp (Cmult c2 (Cplus s t))) by (rewrite <- RtoC_plus,<- RtoC_mult,<- RtoC_opp; f_equal; rewrite S1,E1; ring). rewrite H0,H1. ring. }
 assert (C2: RtoC c2 <> RtoC 0) by (intro H; apply c2n; now apply RtoC_inj). destruct (Ceq_dec (Cplus (Cmult ka ka) (Cmult s (Cmult de de))) (RtoC 0)) as [|H1]; [now left|]. destruct (Ceq_dec (Cplus (Cmult ka ka) (Cmult t (Cmult de de))) (RtoC 0)) as [|H2]; [now right|]. exfalso. apply (Cmult_neq_0 _ _ C2 (Cmult_neq_0 _ _ H1 H2)). exact F. Qed.
