(* Du triangle x au triangle equilateral : coordonnees de Lagrange, et les inegalites sur une forme. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Topo31 Relie31 Coupe31 RotS31 Seg31 Tour31 Cert31 Iso31 Hopf31 Equi31 Signe31. Open Scope R_scope.
Definition Us (z:vec) := t3 (fun e => /ns e z).
(* un terme *)
Lemma terme s : 0<s -> s*s<=2 -> 1-(s*s-1)/2+3/8*(s*s-1)^2-5/16*(s*s-1)^3+18/125*(s*s-1)^4<=/s.
Proof. intros s0 H. apply (Rmult_le_reg_r s); auto. rewrite Rinv_l by lra. assert (P: 0<=(1-s)^4*((2000+3337*s+1348*(s*s)-1103*(s*(s*s))-1152*((s*s)*(s*s))-288*(s*((s*s)*(s*s))))/2000)).
 { apply Rmult_le_pos. replace ((1-s)^4) with (((1-s)^2)^2) by ring. apply pow2_ge_0. assert (s1: s<=1.42). { apply Rnot_lt_le. intro N. assert (1.42*1.42<s*s) by (apply Rmult_le_0_lt_compat; lra). lra. } set (q := s*s) in *. assert (q0: 0<=q) by (unfold q; apply Rmult_le_pos; lra). assert (s*q<=s*2) by (apply Rmult_le_compat_l; lra). assert (q*q<=2*q) by (apply Rmult_le_compat_r; lra). assert (s*(q*q)<=s*4). { apply Rmult_le_compat_l. lra. lra. } lra. }
 replace ((1-s)^4*((2000+3337*s+1348*(s*s)-1103*(s*(s*s))-1152*((s*s)*(s*s))-288*(s*((s*s)*(s*s))))/2000)) with (1-(1-(s*s-1)/2+3/8*(s*s-1)^2-5/16*(s*s-1)^3+18/125*(s*s-1)^4)*s) in P by field. lra. Qed.
(* la somme des trois : l'exces du potentiel est au moins quadratique *)
Lemma somme3 a b c : 0<a -> 0<b -> 0<c -> a*a+b*b+c*c = 3 -> a*a<=2 -> b*b<=2 -> c*c<=2 -> 3+0.318*((a*a-1)^2+(b*b-1)^2+(c*c-1)^2)<=/a+/b+/c.
Proof. intros a0 b0 c0 S A B C. pose proof (terme a a0 A) as Ta. pose proof (terme b b0 B) as Tb. pose proof (terme c c0 C) as Tc. set (x := a*a-1) in *. set (y := b*b-1) in *. set (z := c*c-1) in *. assert (Sz: z = -x-y) by (unfold x,y,z; lra). clearbody x y z. clear S A B C.
 set (p2 := x^2+y^2+z^2). set (p3 := x^3+y^3+z^3). assert (p4: x^4+y^4+z^4 = p2^2/2) by (unfold p2; subst z; field). assert (D: p3^2<=p2^3/6). { assert (I: p2^3/6-p3^2 = ((x-y)*(2*x+y)*(x+2*y))^2/3) by (unfold p2,p3; subst z; field). pose proof (pow2_ge_0 ((x-y)*(2*x+y)*(x+2*y))). lra. }
 assert (P0: 0<=p2) by (unfold p2; pose proof (pow2_ge_0 x); pose proof (pow2_ge_0 y); pose proof (pow2_ge_0 z); lra).
 assert (K: 5/16*p3<=p2*(0.057+0.072*p2)). { apply Rnot_lt_le. intro N. assert (Q0: 0<=p2*(0.057+0.072*p2)) by (apply Rmult_le_pos; lra). assert (Q1: (p2*(0.057+0.072*p2))*(p2*(0.057+0.072*p2))<(5/16*p3)*(5/16*p3)) by (apply Rmult_le_0_lt_compat; lra).
   assert (Q2: (5/16*p3)*(5/16*p3)<=25/1536*p2^3) by (replace ((5/16*p3)*(5/16*p3)) with (25/256*p3^2) by field; lra). assert (Q3: 0<=p2^2*((0.057+0.072*p2)^2-25/1536*p2)). { apply Rmult_le_pos. apply pow2_ge_0. pose proof (pow2_ge_0 (p2-0.77817)). lra. } lra. }
 assert (E: /a+/b+/c>=3-(x+y+z)/2+3/8*p2-5/16*p3+18/125*(x^4+y^4+z^4)) by (unfold p2,p3; lra). rewrite p4 in E. replace (x+y+z) with 0 in E by lra. fold p2. replace (p2^2) with (p2*p2) in E by ring. lra. Qed.
(* l'inegalite finale, en une variable de forme C *)
Lemma facteur C : 0.9238<=C<=1 -> 1<=2.544*(C*C*(1+C)*((2*(C*C)-1)*(2*(C*C)-1))*(0.9883*C-0.40771)).
Proof. intro H. assert (c2: 0.8534<=C*C) by (replace 0.8534 with (0.8534/0.9238*0.9238) by lra; apply Rmult_le_compat; lra). assert (d2: 0.4995<=(2*(C*C)-1)*(2*(C*C)-1)) by (replace 0.4995 with (0.4995/0.7068*0.7068) by lra; apply Rmult_le_compat; lra).
 assert (e1: 1.6417<=C*C*(1+C)) by (replace 1.6417 with (1.6417/1.9238*1.9238) by lra; apply Rmult_le_compat; lra). assert (e2: 0.8199<=C*C*(1+C)*((2*(C*C)-1)*(2*(C*C)-1))) by (replace 0.8199 with (0.8199/0.4995*0.4995) by lra; apply Rmult_le_compat; lra).
 assert (e3: 0.4142<=C*C*(1+C)*((2*(C*C)-1)*(2*(C*C)-1))*(0.9883*C-0.40771)) by (replace 0.4142 with (0.4142/0.5052*0.5052) by lra; apply Rmult_le_compat; lra). lra. Qed.
Lemma finale C g : 0.9238<=C<=1 -> 0<=g -> 0.159*(16*(C*C*(1-C*C)*((2*(C*C)-1)*(2*(C*C)-1))))<=g -> (1-C/10+1/400)*(1+0.9883*g)<=(sqrt (1+g)-1/20)^2.
Proof. intros H g0 Hg. pose proof (facteur C H) as F. set (T := C*C*(1+C)*((2*(C*C)-1)*(2*(C*C)-1))) in *.
 assert (G1: 0.1*(1-C)<=g*(0.09883*C-0.040771)). { apply Rle_trans with (2.544*((1-C)*T)*(0.09883*C-0.040771)). replace (2.544*((1-C)*T)*(0.09883*C-0.040771)) with (0.1*(1-C)*(2.544*(T*(0.9883*C-0.40771)))) by lra. rewrite <- (Rmult_1_r (0.1*(1-C))) at 1. apply Rmult_le_compat_l; lra. apply Rmult_le_compat_r. lra. replace (2.544*((1-C)*T)) with (0.159*(16*(C*C*(1-C*C)*((2*(C*C)-1)*(2*(C*C)-1))))) by (unfold T; lra). exact Hg. }
 assert (s0: 0<=1+g) by lra. pose proof (sqrt_sqrt (1+g) s0) as E. set (w := sqrt (1+g)) in *. assert (w0: 0<=w) by apply sqrt_pos. assert (W: w<=1+g/2). { apply Rnot_lt_le. intro N. assert ((1+g/2)*(1+g/2)<w*w) by (apply Rmult_le_0_lt_compat; lra). pose proof (pow2_ge_0 g). lra. }
 replace ((w-1/20)^2) with (w*w-w/10+1/400) by field. rewrite E. lra. Qed.
