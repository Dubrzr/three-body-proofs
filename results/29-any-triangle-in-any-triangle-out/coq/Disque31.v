(* Un petit fait de geometrie plane : deux disques et une bande ont toujours un point commun. *)
From Coq Require Import Reals Lra Lia Psatz. Open Scope R_scope.
Lemma tri_nr x l g k : 1<=g^2+k^2 -> 1<=sqrt (x^2+l^2)+sqrt ((x+g)^2+(l+k)^2).
Proof. intro H. set (a := sqrt (x^2+l^2)). set (b := sqrt ((x+g)^2+(l+k)^2)). assert (a0: 0<=a) by apply sqrt_pos. assert (b0: 0<=b) by apply sqrt_pos. assert (p1: 0<=x^2+l^2) by (pose proof (pow2_ge_0 x); pose proof (pow2_ge_0 l); lra). assert (p2: 0<=(x+g)^2+(l+k)^2) by (pose proof (pow2_ge_0 (x+g)); pose proof (pow2_ge_0 (l+k)); lra).
 assert (a2: a*a = x^2+l^2) by (now apply sqrt_sqrt). assert (b2: b*b = (x+g)^2+(l+k)^2) by (now apply sqrt_sqrt). apply Rnot_lt_le. intro N.
 (* g^2+k^2 = |v-u|^2 <= (a+b)^2 *)
 assert (C: (x*(x+g)+l*(l+k))^2<=(a*b)^2). { replace ((a*b)^2) with ((a*a)*(b*b)) by ring. rewrite a2,b2. assert (0<=(x*(l+k)-l*(x+g))^2) by apply pow2_ge_0. lra. }
 assert (D: -(x*(x+g)+l*(l+k))<=a*b). { assert (0<=a*b) by now apply Rmult_le_pos. apply Rnot_lt_le. intro L. assert ((a*b)^2<(x*(x+g)+l*(l+k))^2) by nra. lra. }
 assert (E: g^2+k^2 = a*a+b*b-2*(x*(x+g)+l*(l+k))) by (rewrite a2,b2; ring). assert ((a+b)*(a+b)<1) by nra. lra. Qed.
(* disque 1 : l^2+m^2+l x+m y <= 0 ; disque 2 ; bande 0 <= m <= nu *)
Lemma deux_disques x l t nu : 0<=nu -> 1<=(2*t+1)^2+(2*nu)^2 -> exists a m, a^2+m^2+a*x+m*l<=0 /\ (t-a)^2+(nu-m)^2<=(t-a)*(x+2*t+1)+(nu-m)*(l+2*nu) /\ 0<=m<=nu.
Proof. intros n0 H. set (g := 2*t+1) in *. set (k := 2*nu) in *.
 (* traduction : u = a + x/2, w = m + l/2 *)
 assert (Tr: forall u w, u^2+w^2<=(x^2+l^2)/4 -> (u+1/2)^2+w^2<=((x+g)^2+(l+k)^2)/4 -> l/2<=w<=l/2+nu -> exists a m, a^2+m^2+a*x+m*l<=0 /\ (t-a)^2+(nu-m)^2<=(t-a)*(x+2*t+1)+(nu-m)*(l+2*nu) /\ 0<=m<=nu).
 { intros u w A B C. exists (u-x/2),(w-l/2). split; [|split; [|lra]]. replace ((u-x/2)^2+(w-l/2)^2+(u-x/2)*x+(w-l/2)*l) with (u^2+w^2-(x^2+l^2)/4) by field. lra.
   assert (E: (t-(u-x/2))^2+(nu-(w-l/2))^2-((t-(u-x/2))*(x+2*t+1)+(nu-(w-l/2))*(l+2*nu)) = (u+1/2)^2+w^2-((x+g)^2+(l+k)^2)/4) by (unfold g,k; field). lra. }
 destruct (Rle_dec 0 l) as [L|L].
 - (* on reste au niveau de depart *)
   pose proof (tri_nr x 0 g k H) as T. replace (x^2+0^2) with (x^2) in T by ring. rewrite Rplus_0_l in T. set (b := sqrt ((x+g)^2+k^2)) in *. assert (b0: 0<=b) by apply sqrt_pos. assert (b2: b*b = (x+g)^2+k^2) by (apply sqrt_sqrt; pose proof (pow2_ge_0 (x+g)); pose proof (pow2_ge_0 k); lra). assert (ax: sqrt (x^2) = Rabs x) by (rewrite <- (sqrt_Rsqr_abs x); f_equal; unfold Rsqr; ring). rewrite ax in T.
   assert (lk: 0<=l*k) by (apply Rmult_le_pos; unfold k; lra). assert (x2: x^2 = Rabs x*Rabs x) by (rewrite <- pow2_abs; ring). pose proof (Rabs_pos x) as x0. destruct (Rle_dec 1 (Rabs x)) as [K|K].
   + assert (1*1<=Rabs x*Rabs x) by (apply Rmult_le_compat; lra). apply (Tr (-1/2) (l/2)). rewrite x2. lra. pose proof (pow2_ge_0 (x+g)). pose proof (pow2_ge_0 k). replace ((l+k)^2) with (l^2+2*(l*k)+k^2) by ring. replace ((-1/2+1/2)^2) with 0 by field. lra. lra.
   + apply (Tr (-(Rabs x)/2) (l/2)). rewrite x2. lra. assert (Q: (1-Rabs x)*(1-Rabs x)<=b*b) by (apply Rmult_le_compat; lra). replace ((l+k)^2) with (l^2+2*(l*k)+k^2) by ring. replace ((-Rabs x/2+1/2)^2) with ((1-Rabs x)*(1-Rabs x)/4) by field. lra. lra.
 - destruct (Rle_dec (l/2+nu) 0) as [M|M].
   + pose proof (tri_nr x (-k) g k H) as T. replace ((x+g)^2+(-k+k)^2) with ((x+g)^2) in T by ring. set (y := x+g) in *. set (b := sqrt (x^2+(-k)^2)) in *. assert (b0: 0<=b) by apply sqrt_pos. assert (b2: b*b = x^2+k^2) by (unfold b; rewrite sqrt_sqrt; [ring|pose proof (pow2_ge_0 x); pose proof (pow2_ge_0 (-k)); lra]). assert (ay: sqrt (y^2) = Rabs y) by (rewrite <- (sqrt_Rsqr_abs y); f_equal; unfold Rsqr; ring). rewrite ay in T.
     assert (y2: y^2 = Rabs y*Rabs y) by (rewrite <- pow2_abs; ring). pose proof (Rabs_pos y) as y0. assert (lk: 0<=-(2*(l*k))-2*(k*k)). { assert (0<=k*(-l-2*nu)) by (apply Rmult_le_pos; unfold k; lra). replace (2*nu) with k in H0 by reflexivity. lra. } destruct (Rle_dec 1 (Rabs y)) as [K|K].
     * assert (1*1<=Rabs y*Rabs y) by (apply Rmult_le_compat; lra). pose proof (pow2_ge_0 x). pose proof (pow2_ge_0 k). apply (Tr 0 (l/2+nu)). replace (l/2+nu) with ((l+k)/2) by (unfold k; field). lra. fold y. rewrite y2. replace (l/2+nu) with ((l+k)/2) by (unfold k; field). lra. lra.
     * assert (Q: (1-Rabs y)*(1-Rabs y)<=b*b) by (apply Rmult_le_compat; lra). apply (Tr (-(1-Rabs y)/2) (l/2+nu)). replace (l/2+nu) with ((l+k)/2) by (unfold k; field). lra. fold y. rewrite y2. replace (l/2+nu) with ((l+k)/2) by (unfold k; field). lra. lra.
   + pose proof (tri_nr x l g k H) as T. set (a := sqrt (x^2+l^2)) in *. set (b := sqrt ((x+g)^2+(l+k)^2)) in *. assert (a0: 0<=a) by apply sqrt_pos. assert (b0: 0<=b) by apply sqrt_pos. assert (a2: a*a = x^2+l^2) by (apply sqrt_sqrt; pose proof (pow2_ge_0 x); pose proof (pow2_ge_0 l); lra). assert (b2: b*b = (x+g)^2+(l+k)^2) by (apply sqrt_sqrt; pose proof (pow2_ge_0 (x+g)); pose proof (pow2_ge_0 (l+k)); lra).
     destruct (Rle_dec 1 a) as [K|K]. assert (1*1<=a*a) by (apply Rmult_le_compat; lra). assert (0<=b*b) by now apply Rmult_le_pos. apply (Tr (-1/2) 0); lra. assert (Q: (1-a)*(1-a)<=b*b) by (apply Rmult_le_compat; lra). apply (Tr (-a/2) 0); lra. Qed.
