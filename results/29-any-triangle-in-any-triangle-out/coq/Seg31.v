(* Un segment droit entre deux releves proches, parcouru en tournant : il se releve, et l'on borne son cout. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Topo31 Lisse31 Relie31 RotS31 Coupe31. Open Scope R_scope.
Lemma seg_id X1 X2 Y1 Y2 t : ((1-t)*(X1^2-X2^2)+t*(Y1^2-Y2^2))*(X1*Y1-X2*Y2)+((1-t)*(2*X1*X2)+t*(2*Y1*Y2))*(X1*Y2+X2*Y1) = (X1*Y1+X2*Y2)*((1-t)*(X1^2+X2^2)+t*(Y1^2+Y2^2)). Proof. ring. Qed.
Lemma seg_po X1 X2 Y1 Y2 t : 0<=t<=1 -> 0<X1*Y1+X2*Y2 -> 0<(X1*Y1+X2*Y2)*((1-t)*(X1^2+X2^2)+t*(Y1^2+Y2^2)).
Proof. intros Ht H. assert (A: 0<X1^2+X2^2). { apply Rnot_le_lt. intro N. assert (X1 = 0) by nra. assert (X2 = 0) by nra. subst. lra. } assert (B: 0<Y1^2+Y2^2). { apply Rnot_le_lt. intro N. assert (Y1 = 0) by nra. assert (Y2 = 0) by nra. subst. lra. }
 apply Rmult_lt_0_compat; auto. destruct (Rle_dec t (1/2)). assert (0<(1-t)*(X1^2+X2^2)) by (apply Rmult_lt_0_compat; lra). assert (0<=t*(Y1^2+Y2^2)) by (apply Rmult_le_pos; lra). lra. assert (0<=(1-t)*(X1^2+X2^2)) by (apply Rmult_le_pos; lra). assert (0<t*(Y1^2+Y2^2)) by (apply Rmult_lt_0_compat; lra). lra. Qed.
Lemma seg_nz X1 X2 Y1 Y2 t : 0<=t<=1 -> 0<X1*Y1+X2*Y2 -> 0<((1-t)*(X1^2-X2^2)+t*(Y1^2-Y2^2))^2+((1-t)*(2*X1*X2)+t*(2*Y1*Y2))^2.
Proof. intros Ht H. pose proof (seg_id X1 X2 Y1 Y2 t) as I. pose proof (seg_po X1 X2 Y1 Y2 t Ht H) as P. rewrite <- I in P. set (z1 := (1-t)*(X1^2-X2^2)+t*(Y1^2-Y2^2)) in *. set (z2 := (1-t)*(2*X1*X2)+t*(2*Y1*Y2)) in *.
 apply Rnot_le_lt. intro N. assert (z1 = 0) by nra. assert (z2 = 0) by nra. rewrite H0,H1 in P. lra. Qed.
Lemma seg_ne X1 X2 Y1 Y2 t p q : 0<=t<=1 -> 0<X1*Y1+X2*Y2 -> p^2-q^2 = (1-t)*(X1^2-X2^2)+t*(Y1^2-Y2^2) -> 2*p*q = (1-t)*(2*X1*X2)+t*(2*Y1*Y2) -> X1*p+X2*q <> 0.
Proof. intros Ht H A B Z. pose proof (seg_id X1 X2 Y1 Y2 t) as I. pose proof (seg_po X1 X2 Y1 Y2 t Ht H) as P. rewrite <- I,<- A,<- B in P. set (la := q*X1-p*X2). set (n := X1^2+X2^2).
 assert (E1: p*n = -(la*X2)). { unfold n,la. replace (p*(X1^2+X2^2)) with (X1*(X1*p+X2*q)-(q*X1-p*X2)*X2) by ring. rewrite Z. ring. }
 assert (E2: q*n = la*X1). { unfold n,la. replace (q*(X1^2+X2^2)) with (X2*(X1*p+X2*q)+(q*X1-p*X2)*X1) by ring. rewrite Z. ring. }
 assert (E: n*n*((p^2-q^2)*(X1*Y1-X2*Y2)+2*p*q*(X1*Y2+X2*Y1)) = -(la^2*n*(X1*Y1+X2*Y2))).
 { replace (n*n*((p^2-q^2)*(X1*Y1-X2*Y2)+2*p*q*(X1*Y2+X2*Y1))) with (((p*n)^2-(q*n)^2)*(X1*Y1-X2*Y2)+2*(p*n)*(q*n)*(X1*Y2+X2*Y1)) by ring. rewrite E1,E2. unfold n. ring. }
 assert (n0: 0<n). { unfold n. apply Rnot_le_lt. intro N. assert (X1 = 0) by nra. assert (X2 = 0) by nra. subst X1 X2. lra. }
 assert (0<n*n*((p^2-q^2)*(X1*Y1-X2*Y2)+2*p*q*(X1*Y2+X2*Y1))) by (apply Rmult_lt_0_compat; auto; now apply Rmult_lt_0_compat). assert (0<=la^2*n*(X1*Y1+X2*Y2)). { apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; [|lra]. apply pow2_ge_0. } lra. Qed.
Lemma car0 a b : a^2+b^2 = 0 -> a = 0 /\ b = 0. Proof. intro H. pose proof (pow2_ge_0 a). pose proof (pow2_ge_0 b). split; apply Rsqr_0_uniq; unfold Rsqr; lra. Qed.
Definition ligne (x y:vec) (t:R) : vec := fun i => x i+t*(y i-x i).
Lemma ligne_s e x y t : s1 e (ligne x y t) = s1 e x+t*(s1 e y-s1 e x) /\ s2 e (ligne x y t) = s2 e x+t*(s2 e y-s2 e x).
Proof. unfold ligne. destruct e as [|[|e]]; cbn [s1 s2]; split; ring. Qed.
(* un segment releve qui evite les collisions *)
Lemma segS x y : relS x -> relS y -> (forall e, (e<3)%nat -> 0<dt e x y) -> 0<xi x y -> exists g:R->vec, (forall t i, (i<4)%nat -> g t i = ligne x y t i) /\ (forall t, 0<=t<=1 -> relS (g t)) /\ (forall t, 0<=t<=1 -> cw4 g t) /\ (forall t, 0<=t<=1 -> forall i, (i<10)%nat -> continuous (fun t => g t i) t) /\ exS (g 0) x /\ exS (g 1) y.
Proof. intros [Rx Sx] [Ry Sy] Hd Hx.
 assert (Rac: forall e, (e<3)%nat -> exists p q:R->R, (forall t, continuous p t) /\ (forall t, continuous q t) /\ p 0 = l1 e x /\ q 0 = l2 e x /\ forall t, 0<=t<=1 -> p t^2-q t^2 = s1 e (ligne x y t) /\ 2*p t*q t = s2 e (ligne x y t)).
 { intros e He. destruct (Rx e He) as [a1 [a2 a3]]. destruct (Ry e He) as [b1 [b2 b3]]. assert (Z: forall t, s1 e (ligne x y t) = (1-t)*(l1 e x^2-l2 e x^2)+t*(l1 e y^2-l2 e y^2) /\ s2 e (ligne x y t) = (1-t)*(2*l1 e x*l2 e x)+t*(2*l1 e y*l2 e y)).
   { intro t. destruct (ligne_s e x y t) as [-> ->]. rewrite a1,a2,b1,b2. split; ring. }
   destruct (rac_cont (fun t => s1 e (ligne x y t)) (fun t => s2 e (ligne x y t)) 0 1 (l1 e x) (l2 e x)) as [p [q [Cp [Cq [P0 [Q0 H]]]]]]. lra.
   - intro t. apply (continuous_ext (fun t => s1 e x+t*(s1 e y-s1 e x))). intro u. now rewrite (proj1 (ligne_s e x y u)). apply (ctp (fun _ => s1 e x) (fun t => t*(s1 e y-s1 e x))). apply continuous_const. apply (ctm (fun t => t) (fun _ => s1 e y-s1 e x)). apply continuous_id. apply continuous_const.
   - intro t. apply (continuous_ext (fun t => s2 e x+t*(s2 e y-s2 e x))). intro u. now rewrite (proj2 (ligne_s e x y u)). apply (ctp (fun _ => s2 e x) (fun t => t*(s2 e y-s2 e x))). apply continuous_const. apply (ctm (fun t => t) (fun _ => s2 e y-s2 e x)). apply continuous_id. apply continuous_const.
   - intros t Ht. destruct (Z t) as [-> ->]. apply seg_nz; auto. exact (Hd e He).
   - destruct (Z 0) as [-> _]. ring.
   - destruct (Z 0) as [_ ->]. ring.
   - exists p,q. auto. }
 destruct (Rac 0%nat ltac:(lia)) as [p0 [q0 [Cp0 [Cq0 [P0 [Q0 H0]]]]]]. destruct (Rac 1%nat ltac:(lia)) as [p1 [q1 [Cp1 [Cq1 [P1 [Q1 H1]]]]]]. destruct (Rac 2%nat ltac:(lia)) as [p2 [q2 [Cp2 [Cq2 [P2 [Q2 H2]]]]]]. clear Rac.
 set (f := fun t:R => (fun i => match i with 4%nat => p0 t | 5%nat => q0 t | 6%nat => p1 t | 7%nat => q1 t | 8%nat => p2 t | 9%nat => q2 t | _ => ligne x y t i end):vec).
 assert (F4: forall t, ext4 (f t) (ligne x y t)) by (intros t i Hi; do 4 (destruct i as [|i]; [reflexivity|]); lia).
 assert (Sf: forall e t, s1 e (f t) = s1 e (ligne x y t) /\ s2 e (f t) = s2 e (ligne x y t)) by (intros e t; destruct e as [|[|e]]; split; reflexivity).
 assert (Rf: forall t, 0<=t<=1 -> rel (f t)).
 { intros t Ht e He. destruct (Sf e t) as [-> ->]. assert (E: l1 e (f t)^2-l2 e (f t)^2 = s1 e (ligne x y t) /\ 2*l1 e (f t)*l2 e (f t) = s2 e (ligne x y t)). { destruct e as [|[|[|e]]]; [apply H0|apply H1|apply H2|lia]; auto. }
   destruct E as [E1 E2]. split; auto. split; auto. unfold ns. destruct (Sf e t) as [-> ->]. unfold nr. apply sqrt_lt_R0. destruct (Rx e He) as [a1 [a2 a3]]. destruct (Ry e He) as [b1 [b2 b3]]. destruct (ligne_s e x y t) as [-> ->]. rewrite <- a1,<- a2,<- b1,<- b2. pose proof (seg_nz (l1 e x) (l2 e x) (l1 e y) (l2 e y) t Ht (Hd e He)) as N. 
   replace (l1 e x^2-l2 e x^2+t*(l1 e y^2-l2 e y^2-(l1 e x^2-l2 e x^2))) with ((1-t)*(l1 e x^2-l2 e x^2)+t*(l1 e y^2-l2 e y^2)) by ring. replace (2*l1 e x*l2 e x+t*(2*l1 e y*l2 e y-2*l1 e x*l2 e x)) with ((1-t)*(2*l1 e x*l2 e x)+t*(2*l1 e y*l2 e y)) by ring. exact N. }
 assert (Cf: forall i, (i<10)%nat -> forall t, continuous (fun t => f t i) t).
 { intros i Hi t. assert (Li: continuous (fun t => ligne x y t i) t). { unfold ligne. apply (ctp (fun _ => x i) (fun t => t*(y i-x i))). apply continuous_const. apply (ctm (fun t => t) (fun _ => y i-x i)). apply continuous_id. apply continuous_const. }
   do 4 (destruct i as [|i]; [exact Li|]). destruct i as [|i]; [apply Cp0|]. destruct i as [|i]; [apply Cq0|]. destruct i as [|i]; [apply Cp1|]. destruct i as [|i]; [apply Cq1|]. destruct i as [|i]; [apply Cp2|]. destruct i as [|i]; [apply Cq2|]. lia. }
 assert (E0: ext10 x (f 0)). { intros i Hi. do 4 (destruct i as [|i]; [unfold f,ligne; ring|]). destruct i as [|i]; [now symmetry|]. destruct i as [|i]; [now symmetry|]. destruct i as [|i]; [now symmetry|]. destruct i as [|i]; [now symmetry|]. destruct i as [|i]; [now symmetry|]. destruct i as [|i]; [now symmetry|]. lia. }
 destruct (relev f 0 1 x ltac:(lra) Rf (fun i Hi t _ => Cf i Hi t) Sx E0) as [p [q [r [s [G0 [G1 G2]]]]]]. set (g := fun t => pw (f t) (p t) (q t) (r t) (s t)) in *. change (exS (g 0) x) in G0. change (forall t, 0<=t<=1 -> relS (g t)) in G1.
 assert (Eg: forall t, ext10 (g t) (f t)) by (intro t; apply pw_10).
 assert (D0: forall e, (e<3)%nat -> forall t, 0<=t<=1 -> 0<dt e x (g t)).
 { intros e He. assert (Le: forall t, l1 e (g t) = l1 e (f t) /\ l2 e (g t) = l2 e (f t)) by (intro t; now apply l_ext).
   assert (Cl: forall t, continuous (fun t => l1 e x*l1 e (f t)+l2 e x*l2 e (f t)) t). { intro t. apply (ctp (fun t => l1 e x*l1 e (f t)) (fun t => l2 e x*l2 e (f t))); [apply (ctm (fun _ => l1 e x) (fun t => l1 e (f t)))|apply (ctm (fun _ => l2 e x) (fun t => l2 e (f t)))]; try apply continuous_const; unfold l1,l2; apply Cf; lia. }
   intros t Ht. unfold dt. destruct (Le t) as [-> ->]. apply (signe_c (fun t => l1 e x*l1 e (f t)+l2 e x*l2 e (f t)) 0 1); auto. lra.
   - intros u Hu. destruct (Rx e He) as [a1 [a2 a3]]. destruct (Ry e He) as [b1 [b2 b3]]. destruct (Rf u Hu e He) as [c1 [c2 _]]. apply (seg_ne (l1 e x) (l2 e x) (l1 e y) (l2 e y) u); auto. exact (Hd e He).
     rewrite c1,a1,b1. destruct (Sf e u) as [-> _]. destruct (ligne_s e x y u) as [-> _]. ring. rewrite c2,a2,b2. destruct (Sf e u) as [_ ->]. destruct (ligne_s e x y u) as [_ ->]. ring.
   - cbv beta. destruct (l_ext e _ _ He E0) as [<- <-]. change (0<dt e x x). rewrite dt_n; auto. now destruct (Rx e He) as [_ [_ P]]. }
 exists g. split; [|split; [exact G1|split; [exact G2|split; [|split; [exact G0|]]]]].
 - intros t i Hi. rewrite (Eg t i) by lia. now apply F4.
 - intros t Ht i Hi. apply (continuous_ext (fun t => f t i)). intro u. symmetry. now apply Eg. now apply Cf.
 - assert (h1: 0<=1<=1) by lra. pose proof (G1 1 h1) as RG. assert (E4: ext4 (g 1) y). { intros i Hi. rewrite (Eg 1 i) by lia. rewrite (F4 1 i Hi). unfold ligne. ring. }
   assert (El: ext10 (g 1) y).
   { assert (Q: forall e, (e<3)%nat -> l1 e (g 1) = l1 e y /\ l2 e (g 1) = l2 e y).
     { intros e He. destruct RG as [Rg _]. destruct (Rg e He) as [c1 [c2 c3]]. destruct (Ry e He) as [b1 [b2 b3]]. destruct (s_ext e _ _ E4) as [e1 [e2 _]]. pose proof (eq_trans c1 (eq_trans e1 (eq_sym b1))) as c1'. pose proof (eq_trans c2 (eq_trans e2 (eq_sym b2))) as c2'. clear c1 c2. pose proof (D0 e He 1 h1) as d1. pose proof (Hd e He) as d2. unfold dt in d1,d2.
       set (P := l1 e (g 1)) in *. set (Q := l2 e (g 1)) in *. set (A := l1 e y) in *. set (B := l2 e y) in *.
       assert (N: (P-A)*(P+A) = (Q-B)*(Q+B)) by lra. assert (M: (P-A)*(Q+B)+(P+A)*(Q-B) = 0) by lra.
       assert (Z1: ((P-A)^2+(Q-B)^2)*((P+A)^2+(Q+B)^2) = 0). { replace (((P-A)^2+(Q-B)^2)*((P+A)^2+(Q+B)^2)) with (((P-A)*(P+A)-(Q-B)*(Q+B))^2+((P-A)*(Q+B)+(P+A)*(Q-B))^2) by ring. rewrite M,N. ring. }
       apply Rmult_integral in Z1. destruct Z1 as [Z1|Z1]; apply car0 in Z1; destruct Z1 as [z1 z2]. split; lra. exfalso. replace P with (-A) in d1 by lra. replace Q with (-B) in d1 by lra. assert (0<(l1 e x*A+l2 e x*B)+(l1 e x*-A+l2 e x*-B)) by lra. lra. }
     intros i Hi. do 4 (destruct i as [|i]; [apply E4; lia|]). destruct (Q 0%nat ltac:(lia)) as [a0 b0]. destruct (Q 1%nat ltac:(lia)) as [a1 b1]. destruct (Q 2%nat ltac:(lia)) as [a2 b2]. do 6 (destruct i as [|i]; [assumption|]). lia. }
   assert (X1: 0<xi x (g 1)). { apply (signe_c (fun t => xi x (g t)) 0 1); auto; try lra.
     - intros t Ht. destruct (G2 t Ht) as [c1 [c2 [c3 c4]]]. unfold xi. apply (ctp (fun t => wa x*wa (g t)+wb x*wb (g t)+wc x*wc (g t)) (fun t => wd x*wd (g t))). apply (ctp (fun t => wa x*wa (g t)+wb x*wb (g t)) (fun t => wc x*wc (g t))). apply (ctp (fun t => wa x*wa (g t)) (fun t => wb x*wb (g t))). apply (ctm (fun _ => wa x) (fun t => wa (g t))); auto. apply continuous_const. apply (ctm (fun _ => wb x) (fun t => wb (g t))); auto. apply continuous_const. apply (ctm (fun _ => wc x) (fun t => wc (g t))); auto. apply continuous_const. apply (ctm (fun _ => wd x) (fun t => wd (g t))); auto. apply continuous_const.
     - intros t Ht. apply xi_nz; auto. now apply G1. pose proof (D0 0%nat ltac:(lia) t Ht). pose proof (D0 1%nat ltac:(lia) t Ht). pose proof (D0 2%nat ltac:(lia) t Ht). lra.
     - cbv beta. rewrite (xi_ext x (g 0) x x); [|repeat split|exact (proj2 G0)]. now destruct (xi_n x (conj Rx Sx)). }
   destruct (Rle_dec 0 (xi (g 1) y)) as [P|N]. apply spr_un; auto. now split.
   exfalso. apply Rnot_le_lt in N. set (y' := pw y (-wa y) (-wb y) (-wc y) (-wd y)). assert (Sy': spr y'). { destruct (pw_w y (-wa y) (-wb y) (-wc y) (-wd y)) as [w1 [w2 [w3 w4]]]. fold y' in w1,w2,w3,w4. unfold spr. rewrite w1,w2,w3,w4. destruct Sy as [t0 [t1 [t2 [t3 [t4 t5]]]]]. unfold y',l1,l2 in *. cbn in *. repeat split; lra. }
   assert (Ry': rel y') by (apply (rel_ext y); auto; apply ext10_s,pw_10). assert (E': exS (g 1) y'). { apply spr_un; auto. now split. eapply ext10_t. exact El. apply ext10_s,pw_10. unfold xi in *. destruct (pw_w y (-wa y) (-wb y) (-wc y) (-wd y)) as [w1 [w2 [w3 w4]]]. fold y' in w1,w2,w3,w4. rewrite w1,w2,w3,w4. lra. }
   rewrite (xi_ext x (g 1) x y') in X1; [|repeat split|exact (proj2 E')]. unfold xi in *. destruct (pw_w y (-wa y) (-wb y) (-wc y) (-wd y)) as [w1 [w2 [w3 w4]]]. fold y' in w1,w2,w3,w4. rewrite w1,w2,w3,w4 in X1. lra. Qed.
