(* Le spineur : une racine carree commune aux trois racines des cotes.  Un point releve z porte (composantes 21 a 24) deux nombres complexes w1, w2 avec
   l_0 = (w1^2+w2^2)/2, l_1 = (w1^2-w2^2)/2, l_2 = w1 w2.  Chaque configuration a seize relevements. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Exis30 Euler30 Etat30. Open Scope R_scope.
Notation vec := (nat->R).
Definition wa (z:vec) := z 21%nat. Definition wb (z:vec) := z 22%nat. Definition wc (z:vec) := z 23%nat. Definition wd (z:vec) := z 24%nat.
Definition spr (z:vec) := 2*l1 0 z = wa z^2-wb z^2+wc z^2-wd z^2 /\ l2 0 z = wa z*wb z+wc z*wd z /\ 2*l1 1 z = wa z^2-wb z^2-wc z^2+wd z^2 /\ l2 1 z = wa z*wb z-wc z*wd z /\ l1 2 z = wa z*wc z-wb z*wd z /\ l2 2 z = wa z*wd z+wb z*wc z.
Definition xi (x y:vec) := wa x*wa y+wb x*wb y+wc x*wc y+wd x*wd y.
Definition et (x y:vec) := wa x*wb y-wb x*wa y+wc x*wd y-wd x*wc y.
Definition dt (e:nat) (x y:vec) := l1 e x*l1 e y+l2 e x*l2 e y.
Definition exw (x y:vec) := wa x = wa y /\ wb x = wb y /\ wc x = wc y /\ wd x = wd y.
Definition exS (x y:vec) := ext10 x y /\ exw x y.
Definition relS z := rel z /\ spr z.
Definition pw (z:vec) a b c d : vec := fun i => match i with 21%nat => a | 22%nat => b | 23%nat => c | 24%nat => d | _ => z i end.
Lemma pw_10 z a b c d : ext10 (pw z a b c d) z. Proof. intros i Hi. unfold pw. do 10 (destruct i as [|i]; [reflexivity|]). lia. Qed.
Lemma pw_w z a b c d : wa (pw z a b c d) = a /\ wb (pw z a b c d) = b /\ wc (pw z a b c d) = c /\ wd (pw z a b c d) = d. Proof. repeat split; reflexivity. Qed.
Lemma exS_r x : exS x x. Proof. split. intros i _; reflexivity. repeat split; reflexivity. Qed.
Lemma exS_s x y : exS x y -> exS y x. Proof. intros [A [B [C [D E]]]]. split. intros i Hi. now rewrite A. repeat split; auto. Qed.
Lemma exS_t x y z : exS x y -> exS y z -> exS x z. Proof. intros [A [B [C [D E]]]] [A' [B' [C' [D' E']]]]. split. intros i Hi. rewrite A; auto. repeat split; congruence. Qed.
Lemma spr_ext x y : exS x y -> spr x -> spr y.
Proof. intros [A [B [C [D E]]]] S. unfold spr in *. destruct (l_ext 0 _ _ ltac:(lia) A) as [<- <-]. destruct (l_ext 1 _ _ ltac:(lia) A) as [<- <-]. destruct (l_ext 2 _ _ ltac:(lia) A) as [<- <-]. now rewrite <- B,<- C,<- D,<- E. Qed.
Lemma relS_ext x y : exS x y -> relS x -> relS y. Proof. intros H [A B]. split. apply (rel_ext x y); auto. apply H. now apply (spr_ext x). Qed.
Lemma xi_ext x y x' y' : exw x x' -> exw y y' -> xi x y = xi x' y'. Proof. intros [A [B [C D]]] [A' [B' [C' D']]]. unfold xi. now rewrite A,B,C,D,A',B',C',D'. Qed.
Lemma xi_sy x y : xi x y = xi y x. Proof. unfold xi. ring. Qed.
Lemma dt_sy e x y : dt e x y = dt e y x. Proof. unfold dt. ring. Qed.
Lemma id31 x y : spr x -> spr y -> dt 0 x y+dt 1 x y+dt 2 x y = (xi x y^2-et x y^2)/2.
Proof. intros [a [b [c [d [e f]]]]] [a' [b' [c' [d' [e' f']]]]]. unfold dt. replace (l1 0 x) with ((wa x^2-wb x^2+wc x^2-wd x^2)/2) by lra. replace (l1 0 y) with ((wa y^2-wb y^2+wc y^2-wd y^2)/2) by lra. replace (l1 1 x) with ((wa x^2-wb x^2-wc x^2+wd x^2)/2) by lra. replace (l1 1 y) with ((wa y^2-wb y^2-wc y^2+wd y^2)/2) by lra. rewrite b,d,e,f,b',d',e',f'. unfold xi,et. field. Qed.
Lemma dt_n z e : rel z -> (e<3)%nat -> dt e z z = ns e z. Proof. intros Rz He. rewrite <- (l_n z e Rz He). unfold dt. ring. Qed.
Lemma xi_n z : relS z -> 0<xi z z /\ xi z z^2 = 2*(ns 0 z+ns 1 z+ns 2 z).
Proof. intros [Rz Sz]. pose proof (id31 z z Sz Sz) as I. rewrite (dt_n z 0 Rz),(dt_n z 1 Rz),(dt_n z 2 Rz) in I by lia. replace (et z z) with 0 in I by (unfold et; ring). destruct (Rz 0%nat ltac:(lia)) as [_ [_ n0]]. destruct (Rz 1%nat ltac:(lia)) as [_ [_ n1]]. destruct (Rz 2%nat ltac:(lia)) as [_ [_ n2]]. assert (P: 0<=xi z z) by (unfold xi; nra). split; [|lra]. destruct (Req_dec (xi z z) 0) as [E|E]; [|lra]. rewrite E in I. lra. Qed.
Lemma xi_nz x y : spr x -> spr y -> 0<dt 0 x y+dt 1 x y+dt 2 x y -> xi x y<>0. Proof. intros A B H E. pose proof (id31 x y A B) as I. rewrite E in I. nra. Qed.
(* existence d'un spineur au-dessus de trois racines *)
Lemma cplx0 a b c d : a*c-b*d = 0 -> a*d+b*c = 0 -> 0<c^2+d^2 -> a = 0 /\ b = 0.
Proof. intros H K P. assert (E: (a^2+b^2)*(c^2+d^2) = 0) by (replace ((a^2+b^2)*(c^2+d^2)) with ((a*c-b*d)^2+(a*d+b*c)^2) by ring; rewrite H,K; ring). assert (Z: a^2+b^2 = 0) by (apply Rmult_integral in E; destruct E; [auto|lra]). split; nra. Qed.
Lemma g_nz z : rel z -> 0<(l1 0 z+l1 1 z)^2+(l2 0 z+l2 1 z)^2.
Proof. intro Rz. apply Rnot_le_lt. intro N. pose proof (pow2_ge_0 (l1 0 z+l1 1 z)) as p1. pose proof (pow2_ge_0 (l2 0 z+l2 1 z)) as p2. assert (q1: l1 0 z+l1 1 z = 0) by (apply Rsqr_0_uniq; unfold Rsqr; lra). assert (q2: l2 0 z+l2 1 z = 0) by (apply Rsqr_0_uniq; unfold Rsqr; lra). assert (A: l1 0 z = -l1 1 z) by lra. assert (B: l2 0 z = -l2 1 z) by lra. destruct (Rz 0%nat ltac:(lia)) as [a [b _]]. destruct (Rz 1%nat ltac:(lia)) as [c [d _]]. destruct (Rz 2%nat ltac:(lia)) as [_ [_ n]]. rewrite A,B in a,b. cbn [s1 s2] in a,b,c,d.
 assert (Z1: s1 2 z = 0) by (cbn [s1]; lra). assert (Z2: s2 2 z = 0) by (cbn [s2]; lra). unfold ns in n. rewrite Z1,Z2 in n. unfold nr in n. replace (0^2+0^2) with 0 in n by ring. rewrite sqrt_0 in n. lra. Qed.
Lemma spr_de z a b : rel z -> a^2-b^2 = l1 0 z+l1 1 z -> 2*a*b = l2 0 z+l2 1 z -> spr (pw z a b ((l1 2 z*a+l2 2 z*b)/(a^2+b^2)) ((l2 2 z*a-l1 2 z*b)/(a^2+b^2))).
Proof. intros Rz A B. pose proof (g_nz z Rz) as G. rewrite <- A,<- B in G. replace ((a^2-b^2)^2+(2*a*b)^2) with ((a^2+b^2)^2) in G by ring. assert (N: 0<a^2+b^2) by nra. set (c := (l1 2 z*a+l2 2 z*b)/(a^2+b^2)). set (d := (l2 2 z*a-l1 2 z*b)/(a^2+b^2)).
 assert (E1: a*c-b*d = l1 2 z) by (unfold c,d; field; lra). assert (E2: a*d+b*c = l2 2 z) by (unfold c,d; field; lra). destruct (Rz 0%nat ltac:(lia)) as [a1 [a2 _]]. destruct (Rz 1%nat ltac:(lia)) as [b1 [b2 _]]. destruct (Rz 2%nat ltac:(lia)) as [c1 [c2 _]]. cbn [s1 s2] in a1,a2,b1,b2,c1,c2.
 destruct (cplx0 (c^2-d^2-(l1 0 z-l1 1 z)) (2*c*d-(l2 0 z-l2 1 z)) (a^2-b^2) (2*a*b)) as [H K].
 - assert (P: (c^2-d^2)*(a^2-b^2)-(2*c*d)*(2*a*b) = l1 2 z^2-l2 2 z^2) by (rewrite <- E1,<- E2; ring). assert (Q: (l1 0 z-l1 1 z)*(l1 0 z+l1 1 z)-(l2 0 z-l2 1 z)*(l2 0 z+l2 1 z) = l1 2 z^2-l2 2 z^2) by lra. rewrite A,B in *. lra.
 - assert (P: (c^2-d^2)*(2*a*b)+(2*c*d)*(a^2-b^2) = 2*l1 2 z*l2 2 z) by (rewrite <- E1,<- E2; ring). assert (Q: (l1 0 z-l1 1 z)*(l2 0 z+l2 1 z)+(l2 0 z-l2 1 z)*(l1 0 z+l1 1 z) = 2*l1 2 z*l2 2 z) by lra. rewrite A,B in *. lra.
 - replace ((a^2-b^2)^2+(2*a*b)^2) with ((a^2+b^2)^2) by ring. apply pow_lt. exact N.
 - unfold spr. destruct (l_ext 0 _ _ ltac:(lia) (pw_10 z a b c d)) as [-> ->]. destruct (l_ext 1 _ _ ltac:(lia) (pw_10 z a b c d)) as [-> ->]. destruct (l_ext 2 _ _ ltac:(lia) (pw_10 z a b c d)) as [-> ->]. destruct (pw_w z a b c d) as [-> [-> [-> ->]]]. repeat split; lra. Qed.
Lemma spr_ex z : rel z -> exists a b c d, spr (pw z a b c d).
Proof. intro Rz. destruct (rac_c (l1 0 z+l1 1 z) (l2 0 z+l2 1 z)) as [a [b [A B]]]. do 4 eexists. now apply (spr_de z a b). Qed.
(* deux spineurs au-dessus des memes racines sont egaux ou opposes ; et des racines proches donnent des spineurs proches, au signe pres *)
Definition dw (x y:vec) := (wa y-wa x)^2+(wb y-wb x)^2+(wc y-wc x)^2+(wd y-wd x)^2. Definition sw (x y:vec) := (wa y+wa x)^2+(wb y+wb x)^2+(wc y+wc x)^2+(wd y+wd x)^2.
Lemma dw0 x y : 0<=dw x y. Proof. unfold dw. pose proof (pow2_ge_0 (wa y-wa x)). pose proof (pow2_ge_0 (wb y-wb x)). pose proof (pow2_ge_0 (wc y-wc x)). pose proof (pow2_ge_0 (wd y-wd x)). lra. Qed.
Lemma dw_xi x y : dw x y = xi x x+xi y y-2*xi x y. Proof. unfold dw,xi. ring. Qed.
Lemma sw_xi x y : sw x y = xi x x+xi y y+2*xi x y. Proof. unfold sw,xi. ring. Qed.
Lemma dw_e x y : dw x y = 0 -> exw x y. Proof. unfold dw. intro H. pose proof (pow2_ge_0 (wa y-wa x)). pose proof (pow2_ge_0 (wb y-wb x)). pose proof (pow2_ge_0 (wc y-wc x)). pose proof (pow2_ge_0 (wd y-wd x)). repeat split; nra. Qed.
Definition ec (x y:vec) := (l1 0 y-l1 0 x)^2+(l2 0 y-l2 0 x)^2+(l1 1 y-l1 1 x)^2+(l2 1 y-l2 1 x)^2+(l1 2 y-l1 2 x)^2+(l2 2 y-l2 2 x)^2.
Lemma proche_ x y : spr x -> spr y -> dw x y*sw x y<=16*ec x y.
Proof. intros [a [b [c [d [e f]]]]] [a' [b' [c' [d' [e' f']]]]]. unfold ec,dw,sw.
 replace (l1 0 x) with ((wa x^2-wb x^2+wc x^2-wd x^2)/2) by lra. replace (l1 0 y) with ((wa y^2-wb y^2+wc y^2-wd y^2)/2) by lra. replace (l1 1 x) with ((wa x^2-wb x^2-wc x^2+wd x^2)/2) by lra. replace (l1 1 y) with ((wa y^2-wb y^2-wc y^2+wd y^2)/2) by lra. rewrite b,d,e,f,b',d',e',f'.
 set (p := wa x). set (q := wb x). set (r := wc x). set (s := wd x). set (p' := wa y). set (q' := wb y). set (r' := wc y). set (s' := wd y).
 (* D1 S1 = A, D2 S2 = B, D1 S2 + D2 S1 = 2 C *)
 set (A1 := p'^2-q'^2-(p^2-q^2)). set (A2 := 2*(p'*q'-p*q)). set (B1 := r'^2-s'^2-(r^2-s^2)). set (B2 := 2*(r'*s'-r*s)). set (C1 := p'*r'-q'*s'-(p*r-q*s)). set (C2 := p'*s'+q'*r'-(p*s+q*r)).
 set (d1 := (p'-p)^2+(q'-q)^2). set (d2 := (r'-r)^2+(s'-s)^2). set (t1 := (p'+p)^2+(q'+q)^2). set (t2 := (r'+r)^2+(s'+s)^2).
 assert (EA: d1*t1 = A1^2+A2^2) by (unfold d1,t1,A1,A2; ring). assert (EB: d2*t2 = B1^2+B2^2) by (unfold d2,t2,B1,B2; ring).
 (* u = d1 s2, v = d2 s1 : |u|^2+|v|^2 = |u+v|^2 - 2 u.v et |u.v| <= (|A|^2+|B|^2)/2 *)
 set (u1 := (p'-p)*(r'+r)-(q'-q)*(s'+s)). set (u2 := (p'-p)*(s'+s)+(q'-q)*(r'+r)). set (v1 := (r'-r)*(p'+p)-(s'-s)*(q'+q)). set (v2 := (r'-r)*(q'+q)+(s'-s)*(p'+p)).
 assert (EU: d1*t2 = u1^2+u2^2) by (unfold d1,t2,u1,u2; ring). assert (EV: d2*t1 = v1^2+v2^2) by (unfold d2,t1,v1,v2; ring). assert (S1_: u1+v1 = 2*C1) by (unfold u1,v1,C1; ring). assert (S2_: u2+v2 = 2*C2) by (unfold u2,v2,C2; ring).
 assert (UV: (u1*v1+u2*v2)^2<=(A1^2+A2^2)*(B1^2+B2^2)). { rewrite <- EA,<- EB. replace (d1*t1*(d2*t2)) with ((d1*t2)*(d2*t1)) by ring. rewrite EU,EV. assert (0<=(u1*v2-u2*v1)^2) by apply pow2_ge_0. lra. }
 assert (UV': -(u1*v1+u2*v2)<=(A1^2+A2^2+(B1^2+B2^2))/2). { apply Rnot_lt_le. intro N. assert (0<=(A1^2+A2^2-(B1^2+B2^2))^2) by apply pow2_ge_0. assert (0<=A1^2+A2^2) by nra. assert (0<=B1^2+B2^2) by nra. nra. }
 replace ((d1+(r'-r)^2+(s'-s)^2)*(t1+(r'+r)^2+(s'+s)^2)) with ((d1+d2)*(t1+t2)) by (unfold d2,t2; ring). replace ((d1+d2)*(t1+t2)) with (d1*t1+d2*t2+(d1*t2+d2*t1)) by ring. rewrite EA,EB,EU,EV.
 replace (u1^2+u2^2+(v1^2+v2^2)) with ((u1+v1)^2+(u2+v2)^2-2*(u1*v1+u2*v2)) by ring. rewrite S1_,S2_.
 replace ((p'^2-q'^2+r'^2-s'^2)/2-(p^2-q^2+r^2-s^2)/2) with ((A1+B1)/2) by (unfold A1,B1; field). replace (p'*q'+r'*s'-(p*q+r*s)) with ((A2+B2)/2) by (unfold A2,B2; field). replace ((p'^2-q'^2-r'^2+s'^2)/2-(p^2-q^2-r^2+s^2)/2) with ((A1-B1)/2) by (unfold A1,B1; field). replace (p'*q'-r'*s'-(p*q-r*s)) with ((A2-B2)/2) by (unfold A2,B2; field).
 fold C1. fold C2. assert (0<=C1^2) by apply pow2_ge_0. assert (0<=C2^2) by apply pow2_ge_0. assert (0<=A1^2) by apply pow2_ge_0. assert (0<=A2^2) by apply pow2_ge_0. assert (0<=B1^2) by apply pow2_ge_0. assert (0<=B2^2) by apply pow2_ge_0. lra. Qed.
Lemma proche_p x y : spr x -> spr y -> 0<=xi x y -> dw x y*xi x x<=16*ec x y.
Proof. intros A B H. eapply Rle_trans; [|apply (proche_ x y A B)]. apply Rmult_le_compat_l. apply dw0. rewrite sw_xi. assert (0<=xi y y) by (unfold xi; nra). lra. Qed.
Lemma spr_un x y : relS x -> relS y -> ext10 x y -> 0<=xi x y -> exS x y.
Proof. intros [Rx Sx] [Ry Sy] E H. split; auto. apply dw_e. pose proof (proche_p x y Sx Sy H) as P. unfold ec in P. destruct (l_ext 0 _ _ ltac:(lia) E) as [e1 e2]. destruct (l_ext 1 _ _ ltac:(lia) E) as [e3 e4]. destruct (l_ext 2 _ _ ltac:(lia) E) as [e5 e6]. rewrite e1,e2,e3,e4,e5,e6 in P. destruct (xi_n x (conj Rx Sx)) as [n0 _]. pose proof (dw0 x y). assert (dw x y*xi x x<=0) by (eapply Rle_trans; [exact P|right; ring]). nra. Qed.
