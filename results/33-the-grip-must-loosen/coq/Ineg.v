(* Les inegalites sur des nombres, sans mouvement : la perte avant x = sqrt 3, et la comparaison finale. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Serrage. Open Scope R_scope.
Lemma sqr_le a b : 0<=b -> a^2<=b^2 -> a<=b.
Proof. intros B H. apply Rnot_lt_le. intro N. assert (b*b<a*a) by (apply Rmult_le_0_lt_compat; lra). lra. Qed.
Lemma sqr_lt a b : 0<=b -> a^2<b^2 -> a<b.
Proof. intros B H. apply Rnot_le_lt. intro N. assert (b*b<=a*a) by (apply Rmult_le_compat; lra). lra. Qed.
(* b^2 <= l^2 + 64/27 : b^3 (l^2-1) <= 1.05 l (l^2+1)^2 *)
Lemma n0 l b : 0<=l -> 0<=b -> b^2<=l^2+64/27 -> b^3*(l^2-1)<=21/20*(l*(l^2+1)^2).
Proof. intros l0 b0 H. assert (B3: 0<=b^3) by now apply pow_le. assert (R0: 0<=l*(l^2+1)^2) by (apply Rmult_le_pos; auto; apply pow2_ge_0). destruct (Rle_dec (l^2) 1) as [G|G].
 assert (0<=b^3*(1-l^2)) by (apply Rmult_le_pos; lra). lra. apply Rnot_le_lt in G. apply sqr_le. lra.
 set (s := l^2-1) in *. assert (s0: 0<s) by (unfold s; lra). assert (El: l^2 = 1+s) by (unfold s; ring).
 replace ((21/20*(l*(l^2+1)^2))^2) with (441/400*(l^2*(l^2+1)^4)) by field. rewrite El in *. replace ((b^3*s)^2) with ((b^2)^3*s^2) by ring.
 apply Rle_trans with ((1+s+64/27)^3*s^2). apply Rmult_le_compat_r. apply pow2_ge_0. apply pow_incr. split; [apply pow2_ge_0|lra].
 assert (0<=s^3*(41/400*s^2-19/100*s+12/10)). { apply Rmult_le_pos. apply pow_le; lra. pose proof (pow2_ge_0 (s-1)). nra. } assert (0<=s^2) by apply pow2_ge_0. assert (0<=s^3) by (apply pow_le; lra). assert (0<=s^4) by (apply pow_le; lra).
 replace ((1+s+64/27)^3*s^2) with (s^5+91/9*s^4+8281/243*s^3+753571/19683*s^2) by field. replace (441/400*((1+s)*(1+s+1)^4)) with (441/400*(s^5+9*s^4+32*s^3+56*s^2+48*s+16)) by ring. nra. Qed.
Lemma n1 l q a : 0<=l -> 1/2<=q<=1 -> 0<=a -> a^2<=l^2+16*(1-q) -> a^3*(l^2*q^2-1)*q^2<=21/20*(l*(l^2*q^2+1)^2).
Proof. intros l0 Hq a0 H. assert (K: (a*q)^3*((l*q)^2-1)<=21/20*(l*q*((l*q)^2+1)^2)).
 { apply n0. apply Rmult_le_pos; lra. apply Rmult_le_pos; lra. replace ((a*q)^2) with (a^2*q^2) by ring. apply Rle_trans with ((l^2+16*(1-q))*q^2). apply Rmult_le_compat_r; auto. apply pow2_ge_0. assert (0<=(3*q-2)^2*(3*q+1)) by (apply Rmult_le_pos; [apply pow2_ge_0|lra]). nra. }
 apply Rmult_le_reg_r with q. lra. replace (a^3*(l^2*q^2-1)*q^2*q) with ((a*q)^3*((l*q)^2-1)) by ring. replace (21/20*(l*(l^2*q^2+1)^2)*q) with (21/20*(l*q*((l*q)^2+1)^2)) by ring. exact K. Qed.
Lemma n2 q : 0<q -> 5-4*q^2-/q<=2.
Proof. intro q0. assert (0<=(2*q-1)^2*(q+1)) by (apply Rmult_le_pos; [apply pow2_ge_0|lra]). apply Rmult_le_reg_r with q; auto. replace ((5-4*q^2-/q)*q) with (5*q-4*q^3-1) by (field; lra). nra. Qed.
Lemma n3 q : 1/2<=q<=1 -> /q^2-1<=16*(1-q).
Proof. intro Hq. apply Rmult_le_reg_r with (q^2). apply pow_lt; lra. replace ((/q^2-1)*q^2) with (1-q^2) by (field; lra). assert (0<=(1-q)*(16*q^2-(1+q))) by (apply Rmult_le_pos; nra). nra. Qed.
(* la comparaison finale *)
Lemma cp a b n k : 0<=a -> 0<=b -> 0<=a^n*b^k. Proof. intros A B. apply Rmult_le_pos; now apply pow_le. Qed.
Ltac bern c n := match n with
 | 3%nat => let t := constr:(1-c) in pose proof (cp c t 0 3 ltac:(lra) ltac:(lra)); pose proof (cp c t 1 2 ltac:(lra) ltac:(lra)); pose proof (cp c t 2 1 ltac:(lra) ltac:(lra)); pose proof (cp c t 3 0 ltac:(lra) ltac:(lra))
 | 4%nat => let t := constr:(1-c) in pose proof (cp c t 0 4 ltac:(lra) ltac:(lra)); pose proof (cp c t 1 3 ltac:(lra) ltac:(lra)); pose proof (cp c t 2 2 ltac:(lra) ltac:(lra)); pose proof (cp c t 3 1 ltac:(lra) ltac:(lra)); pose proof (cp c t 4 0 ltac:(lra) ltac:(lra)) end.
Lemma g1 c : 0<=c<=1 -> 419.341<(14.841-8*c)^2*(2+10*c). Proof. intro H. bern c 3%nat. lra. Qed.
Lemma g2 c : 0<=c<=1 -> 419.341-209.67*c<(14.841-8*c)^2*(2+8*c-2*c^2). Proof. intro H. bern c 4%nat. lra. Qed.
Lemma g3 c : 0<=c<=1 -> 26.21<2*(14.841-8*c)*(2+8*c-2*c^2). Proof. intro H. bern c 3%nat. lra. Qed.
Lemma g4 c : 0<=c<=1 -> 209.67<(14.841-8*c)^2*(1+5*c). Proof. intro H. pose proof (g1 c H). lra. Qed.
Lemma pol c A D : 0<=c<1 -> 16<=A -> 16-8*c<=D -> (1-c)*A<=D -> 26.2088*A<(D-1.159)^2*(2+c*(A-6)).
Proof. intros Hc HA H1 H2. set (e := 14.841-8*c). assert (e0: 6.841<=e) by (unfold e; lra). assert (F0: 0<=c*(A-6)) by (apply Rmult_le_pos; lra).
 destruct (Rle_dec ((1-c)*A) (16-8*c)) as [G|G].
 - apply Rlt_le_trans with (e^2*(2+c*(A-6))). 2: { apply Rmult_le_compat_r. lra. apply pow_incr. unfold e. lra. }
   set (d := A-16). assert (d0: 0<=d) by (unfold d; lra). replace A with (16+d) by (unfold d; ring). assert (dc: (1-c)*d<=8*c) by (unfold d; lra). replace (2+c*(16+d-6)) with (2+10*c+c*d) by ring.
   pose proof (g1 c ltac:(lra)) as G1. fold e in G1. destruct (Rle_dec 26.2088 (c*e^2)) as [K|K].
   + assert (0<=d*(c*e^2-26.2088)) by (apply Rmult_le_pos; lra). lra.
   + apply Rnot_le_lt in K. pose proof (g2 c ltac:(lra)) as G2. fold e in G2. assert (P: 0<=(8*c-(1-c)*d)*(26.2088-c*e^2)) by (apply Rmult_le_pos; lra). apply Rmult_lt_reg_l with (1-c). lra. lra.
 - apply Rnot_le_lt in G. set (y := (1-c)*A) in *. set (n := y-(16-8*c)). assert (n0: 0<n) by (unfold n; lra). apply Rmult_lt_reg_l with (1-c). lra.
   apply Rlt_le_trans with ((1-c)*((e+n)^2*(2+c*(A-6)))). 2: { apply Rmult_le_compat_l. lra. apply Rmult_le_compat_r. lra. apply pow_incr. unfold e,n. lra. }
   replace ((1-c)*((e+n)^2*(2+c*(A-6)))) with ((e+n)^2*(2+8*c-2*c^2+c*n)) by (unfold n,y; ring). replace ((1-c)*(26.2088*A)) with (26.2088*(16-8*c+n)) by (unfold n,y; ring).
   pose proof (g2 c ltac:(lra)) as G2. pose proof (g3 c ltac:(lra)) as G3. fold e in G2,G3. set (b := 2+8*c-2*c^2) in *. assert (b0: 2<=b) by (unfold b; nra). assert (0<=n*(2*e*b-26.21)) by (apply Rmult_le_pos; lra). assert (0<=n^2*b) by (apply Rmult_le_pos; [apply pow2_ge_0|lra]). assert (0<=(e+n)^2*(c*n)) by (apply Rmult_le_pos; [apply pow2_ge_0|apply Rmult_le_pos; lra]).
   replace ((e+n)^2*(b+c*n)) with (e^2*b+n*(2*e*b)+n^2*b+(e+n)^2*(c*n)) by ring. lra. Qed.
Lemma s3_ : 1.732<=sqrt 3. Proof. apply Rlt_le. rewrite <- (sqrt_Rsqr 1.732) by lra. apply sqrt_lt_1_alt. unfold Rsqr. lra. Qed.
(* comparer une fraction de denominateur Y = racine de y a un nombre *)
Lemma parY a y e : 0<=a -> 0<y -> 0<e -> a^2<e^2*y -> a/sqrt y<e.
Proof. intros a0 y0 e0 H. assert (Y0: 0<sqrt y) by now apply sqrt_lt_R0. assert (Y2: sqrt y*sqrt y = y) by (apply sqrt_sqrt; lra). apply Rmult_lt_reg_r with (sqrt y); auto. replace (a/sqrt y*sqrt y) with a by (field; lra). apply sqr_lt. apply Rmult_le_pos; lra. replace ((e*sqrt y)^2) with (e^2*(sqrt y*sqrt y)) by ring. now rewrite Y2. Qed.
Theorem comparaison m l v : 0<m -> 0<l -> 1<=v -> 16+4*m<=v*l^2 -> 11*v+5<=v*l^2 ->
 21/10/(v*l^3)+(PI-sqrt 3/l)/(v*sqrt (1+m/(2+m)*(Rmax 12 (l^2-4)/2-1))*Rmax 12 (l^2-4))<v*l/(8+4*m)-l/(1+l^2).
Proof. intros m0 l0 Hv H1 H2. pose proof s3_ as s3. pose proof pi_ as P. pose proof PI_RGT_0 as P0. set (c := m/(2+m)). set (B := Rmax 12 (l^2-4)). set (y := 1+c*(B/2-1)). set (A := l^2) in *. set (X := v*A) in *. set (D := (1-c)*X).
 assert (Ec: (1-c)*(8+4*m) = 8) by (unfold c; field; lra). assert (Ec2: (1-c)*(16+4*m) = 16-8*c) by (unfold c; field; lra). assert (c0: 0<=c). { unfold c. apply Rlt_le,Rdiv_lt_0_compat; lra. } assert (c1: c<1). { apply Rnot_le_lt. intro N. assert (0<=(c-1)*(8+4*m)) by (apply Rmult_le_pos; lra). lra. }
 assert (A0: 11<A). { apply Rnot_le_lt. intro N. assert (0<=v*(11-A)) by (apply Rmult_le_pos; lra). unfold X in H2. lra. }
 assert (AX: A<=X). { unfold X. assert (0<=(v-1)*A) by (apply Rmult_le_pos; lra). lra. }
 assert (D1: 16-8*c<=D). { rewrite <- Ec2. unfold D. apply Rmult_le_compat_l; lra. } assert (D2: (1-c)*A<=D) by (unfold D; apply Rmult_le_compat_l; lra).
 assert (B12: 12<=B) by apply Rmax_l. assert (y0: 1<=y). { unfold y. assert (0<=c*(B/2-1)) by (apply Rmult_le_pos; lra). lra. } assert (Y0: 0<sqrt y) by (apply sqrt_lt_R0; lra).
 (* le second membre *)
 assert (R1: D+16/17<=X^2/(8+4*m)-X*A/(1+A)).
 { replace (X^2/(8+4*m)) with (X*D/8). 2: { unfold D. apply Rmult_eq_reg_r with (8+4*m); [|lra]. replace (X*((1-c)*X)/8*(8+4*m)) with (X^2/8*((1-c)*(8+4*m))) by field. rewrite Ec. field. lra. }
   assert (X*(16-8*c)<=X*D) by (apply Rmult_le_compat_l; lra). replace (X*A/(1+A)) with (X-X/(1+A)) by (field; lra). assert (16/17<=X/(1+A)).
   { apply Rmult_le_reg_r with (1+A). lra. replace (X/(1+A)*(1+A)) with X by (field; lra). lra. }
   assert (X*(16-8*c)/8 = X+D) by (unfold D; field). lra. }
 (* le premier membre *)
 assert (L1: A*(PI*l-sqrt 3)/(sqrt y*B)<D-1.159).
 { assert (LP: 0<=PI*l-sqrt 3). { assert (sqrt 3<=2). { rewrite <- (sqrt_Rsqr 2) by lra. apply sqrt_le_1_alt. unfold Rsqr. lra. } assert (3<l) by (apply sqr_lt; [lra|unfold A in A0; lra]). pose proof PI2_3_2. assert (3/2*2<=PI) by lra. assert (3*3<=PI*l) by (apply Rmult_le_compat; lra). lra. }
   assert (Lp: PI*l<=3.1416*l) by (apply Rmult_le_compat_r; lra). destruct (Rle_dec 16 A) as [G|G].
   - assert (l4: 4<=l) by (apply sqr_le; [lra|unfold A in G; lra]). assert (EB: B = A-4) by (unfold B; apply Rmax_right; lra). apply Rle_lt_trans with (3.62*l/sqrt y).
     + replace (A*(PI*l-sqrt 3)/(sqrt y*B)) with (A*(PI*l-sqrt 3)/B/sqrt y) by (field; lra). unfold Rdiv at 1 3. apply Rmult_le_compat_r. now apply Rlt_le,Rinv_0_lt_compat. apply Rmult_le_reg_r with B. lra. replace (A*(PI*l-sqrt 3)/B*B) with (A*(PI*l-sqrt 3)) by (field; lra). rewrite EB.
       apply Rle_trans with (A*(3.1416*l-1.732)). apply Rmult_le_compat_l; lra. unfold A. assert (0<=l*(l-4)) by (apply Rmult_le_pos; lra). assert (0<=l*(0.4784*l^2+1.732*l-14.48)) by (apply Rmult_le_pos; lra). lra.
     + apply parY; try lra. pose proof (pol c A D (conj c0 c1) G D1 D2) as Q. unfold y. rewrite EB. assert (E13: (3.62*l)^2 = 13.1044*A) by (unfold A; simpl; lra). rewrite E13. replace ((D-1.159)^2*(1+c*((A-4)/2-1))) with ((D-1.159)^2*(2+c*(A-6))/2) by field. lra.
   - apply Rnot_le_lt in G. assert (l4: l<=4) by (apply sqr_le; [lra|unfold A in G; lra]). assert (EB: B = 12) by (unfold B; apply Rmax_left; lra). apply Rle_lt_trans with (14.47/sqrt y).
     + replace (A*(PI*l-sqrt 3)/(sqrt y*B)) with (A*(PI*l-sqrt 3)/B/sqrt y) by (field; lra). unfold Rdiv at 1 3. apply Rmult_le_compat_r. now apply Rlt_le,Rinv_0_lt_compat. rewrite EB. assert (A*(PI*l-sqrt 3)<=16*(3.1416*4-1.732)) by (apply Rmult_le_compat; lra). lra.
     + apply parY; try lra. pose proof (g4 c ltac:(lra)) as Q. unfold y. rewrite EB. replace (12/2-1) with 5 by field. assert ((14.841-8*c)^2<=(D-1.159)^2) by (apply pow_incr; lra). assert ((14.841-8*c)^2*(1+c*5)<=(D-1.159)^2*(1+c*5)) by (apply Rmult_le_compat_r; lra). lra. }
 (* on divise par v l^3 *)
 assert (l3: 0<l^3) by now apply pow_lt. assert (vl: 0<v*l^3) by (apply Rmult_lt_0_compat; lra). apply Rmult_lt_reg_r with (v*l^3); auto.
 replace ((21/10/(v*l^3)+(PI-sqrt 3/l)/(v*sqrt y*B))*(v*l^3)) with (21/10+A*(PI*l-sqrt 3)/(sqrt y*B)) by (unfold A; field; repeat split; lra).
 replace ((v*l/(8+4*m)-l/(1+A))*(v*l^3)) with (X^2/(8+4*m)-X*A/(1+A)) by (unfold X,A; field; split; [|lra]; pose proof (pow2_ge_0 l); lra). lra. Qed.
