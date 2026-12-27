(* Agrandir un point releve avec son spineur ; relier deux points releves quelconques par un chemin sans collision ; le chemin d'essai entre n zA et n zB. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Donnee30 Spin31 Exis31 Conc31 Rel31 Lisse31. Open Scope R_scope.
Definition echS (s:R) (z:vec) : vec := fun i => match i with 0%nat|1%nat|2%nat|3%nat => s*z i | 21%nat|22%nat|23%nat|24%nat => sqrt (sqrt s)*z i | _ => sqrt s*z i end.
Lemma echS_10 s z : ext10 (echS s z) (ech s z). Proof. intros i Hi. do 10 (destruct i as [|i]; [reflexivity|]). lia. Qed.
Lemma echS_w s z : wa (echS s z) = sqrt (sqrt s)*wa z /\ wb (echS s z) = sqrt (sqrt s)*wb z /\ wc (echS s z) = sqrt (sqrt s)*wc z /\ wd (echS s z) = sqrt (sqrt s)*wd z. Proof. repeat split. Qed.
Lemma rr2 s : sqrt (sqrt s)*sqrt (sqrt s) = sqrt s. Proof. apply sqrt_sqrt. apply sqrt_pos. Qed.
Lemma echS_relS s z : 0<s -> relS z -> relS (echS s z).
Proof. intros s0 [Rz Sz]. split. apply (rel_ext (ech s z)). apply ext10_s,echS_10. now apply ech_rel. destruct (l_ext 0 _ _ ltac:(lia) (echS_10 s z)) as [a0 b0]. destruct (l_ext 1 _ _ ltac:(lia) (echS_10 s z)) as [a1 b1]. destruct (l_ext 2 _ _ ltac:(lia) (echS_10 s z)) as [a2 b2]. destruct (ech_l 0 s z ltac:(lia)) as [c0 d0]. destruct (ech_l 1 s z ltac:(lia)) as [c1 d1]. destruct (ech_l 2 s z ltac:(lia)) as [c2 d2].
 unfold spr. rewrite a0,b0,a1,b1,a2,b2,c0,d0,c1,d1,c2,d2. destruct (echS_w s z) as [-> [-> [-> ->]]]. destruct Sz as [e0 [e1 [e2 [e3 [e4 e5]]]]]. pose proof (rr2 s) as q. set (r := sqrt (sqrt s)) in *. rewrite <- q.
 repeat split. replace (2*(r*r*l1 0 z)) with (r*r*(2*l1 0 z)) by ring. rewrite e0. ring. rewrite e1. ring. replace (2*(r*r*l1 1 z)) with (r*r*(2*l1 1 z)) by ring. rewrite e2. ring. rewrite e3. ring. rewrite e4. ring. rewrite e5. ring. Qed.
Lemma echS_1 z : exS (echS 1 z) z. Proof. split. eapply ext10_t. apply echS_10. apply ech_1. destruct (echS_w 1 z) as [a [b [c d]]]. unfold exw. rewrite a,b,c,d,!sqrt_1. repeat split; ring. Qed.
Lemma echS_ext s x y : exS x y -> exS (echS s x) (echS s y). Proof. intros [E [a [b [c d]]]]. split. apply (ext10_t _ (ech s x)). apply echS_10. apply (ext10_t _ (ech s y)). exact (ech_ext s x y E). apply ext10_s,echS_10. destruct (echS_w s x) as [a' [b' [c' d']]]. destruct (echS_w s y) as [a2 [b2 [c2 d2]]]. unfold exw. rewrite a',b',c',d',a2,b2,c2,d2,a,b,c,d. auto. Qed.
Lemma ctsq (f:R->R) t : continuous f t -> continuous (fun t => f t^2) t. Proof. intro H. apply (continuous_ext (fun t => f t*f t)); [intro; eqR; ring|now apply ctm]. Qed.
Lemma ctdv (f:R->R) t : continuous f t -> continuous (fun t => f t/2) t. Proof. intro H. unfold Rdiv. apply ctm; [exact H|apply continuous_const]. Qed.
Ltac cto := match goal with
 | |- continuous (fun t => @?f t + @?g t) _ => apply (ctp f g); cto
 | |- continuous (fun t => @?f t - @?g t) _ => apply (ctn f g); cto
 | |- continuous (fun t => @?f t * @?g t) _ => apply (ctm f g); cto
 | |- continuous (fun t => @?f t / 2) _ => apply (ctdv f); cto
 | |- continuous (fun t => @?f t ^ 2) _ => apply (ctsq f); cto
 | |- _ => first [assumption|apply continuous_const] end.
(* le point releve porte par un spineur *)
Definition ptw (a b c d:R) : vec := fun i =>
 let u0 := (a^2-b^2+c^2-d^2)/2 in let v0 := a*b+c*d in let u1 := (a^2-b^2-c^2+d^2)/2 in let v1 := a*b-c*d in let u2 := a*c-b*d in let v2 := a*d+b*c in
 match i with 0%nat => u0^2-v0^2 | 1%nat => 2*u0*v0 | 2%nat => u1^2-v1^2 | 3%nat => 2*u1*v1 | 4%nat => u0 | 5%nat => v0 | 6%nat => u1 | 7%nat => v1 | 8%nat => u2 | 9%nat => v2 | 21%nat => a | 22%nat => b | 23%nat => c | 24%nat => d | _ => 0 end.
Definition nzw a b c d := 0<(a^2-b^2+c^2-d^2)^2+(2*(a*b+c*d))^2 /\ 0<(a^2-b^2-c^2+d^2)^2+(2*(a*b-c*d))^2 /\ 0<(a*c-b*d)^2+(a*d+b*c)^2.
Lemma ptw_spr a b c d : spr (ptw a b c d). Proof. unfold spr,wa,wb,wc,wd,l1,l2. cbn. repeat split; field. Qed.
Lemma nr_car x y u v : x^2-y^2 = u -> 2*x*y = v -> 0<x^2+y^2 -> 0<nr u v. Proof. intros <- <- H. unfold nr. apply sqrt_lt_R0. replace ((x^2-y^2)^2+(2*x*y)^2) with ((x^2+y^2)^2) by ring. now apply pow_lt. Qed.
Lemma ptw_rel a b c d : nzw a b c d -> rel (ptw a b c d).
Proof. intros [h0 [h1 h2]]. unfold rel. apply t3; unfold ns,l1,l2; cbn [s1 s2 Nat.mul Nat.add ptw].
 - split; [reflexivity|split; [reflexivity|]]. eapply nr_car; [reflexivity|reflexivity|]. replace (((a^2-b^2+c^2-d^2)/2)^2+(a*b+c*d)^2) with (((a^2-b^2+c^2-d^2)^2+(2*(a*b+c*d))^2)/4) by field. lra.
 - split; [reflexivity|split; [reflexivity|]]. eapply nr_car; [reflexivity|reflexivity|]. replace (((a^2-b^2-c^2+d^2)/2)^2+(a*b-c*d)^2) with (((a^2-b^2-c^2+d^2)^2+(2*(a*b-c*d))^2)/4) by field. lra.
 - split; [field|split; [field|]]. apply (nr_car (a*c-b*d) (a*d+b*c)); [field|field|exact h2]. Qed.
Lemma ptw_relS a b c d : nzw a b c d -> relS (ptw a b c d). Proof. intro H. split. now apply ptw_rel. apply ptw_spr. Qed.
Lemma relS_ptw z : relS z -> exS z (ptw (wa z) (wb z) (wc z) (wd z)) /\ nzw (wa z) (wb z) (wc z) (wd z).
Proof. intros [Rz [e0 [e1 [e2 [e3 [e4 e5]]]]]]. destruct (Rz 0%nat ltac:(lia)) as [a0 [b0 p0]]. destruct (Rz 1%nat ltac:(lia)) as [a1 [b1 p1]]. destruct (Rz 2%nat ltac:(lia)) as [a2 [b2 p2]]. pose proof (l_n z 0 Rz ltac:(lia)) as n0. pose proof (l_n z 1 Rz ltac:(lia)) as n1. pose proof (l_n z 2 Rz ltac:(lia)) as n2. cbn [s1 s2] in a0,b0,a1,b1. assert (E0: l1 0 z = (wa z^2-wb z^2+wc z^2-wd z^2)/2) by lra. assert (E1: l1 1 z = (wa z^2-wb z^2-wc z^2+wd z^2)/2) by lra. split.
 - split; [|repeat split]. unfold ext10. apply i10_; cbn [ptw]; rewrite <- ?E0,<- ?E1,<- ?e1,<- ?e3,<- ?e4,<- ?e5; auto; try reflexivity.
 - split; [|split]. replace ((wa z^2-wb z^2+wc z^2-wd z^2)^2+(2*(wa z*wb z+wc z*wd z))^2) with (4*(l1 0 z^2+l2 0 z^2)) by (rewrite E0,e1; field). lra. replace ((wa z^2-wb z^2-wc z^2+wd z^2)^2+(2*(wa z*wb z-wc z*wd z))^2) with (4*(l1 1 z^2+l2 1 z^2)) by (rewrite E1,e3; field). lra. rewrite <- e4,<- e5. lra. Qed.
(* une droite complexe evite un point *)
Lemma arc a1 a2 b1 b2 : 0<a1^2+a2^2 -> 0<b1^2+b2^2 -> exists c0, forall c, c0<c -> forall t, 0<=t<=1 -> 0<(a1+(t*(b1-a1)-c*(t*(1-t))*(b2-a2)))^2+(a2+(t*(b2-a2)+c*(t*(1-t))*(b1-a1)))^2.
Proof. intros Ha Hb. set (d1 := b1-a1). set (d2 := b2-a2). set (N := d1^2+d2^2). set (t0 := -(a1*d1+a2*d2)/N). set (c0 := -(a2*d1-a1*d2)/(N*(t0*(1-t0)))). exists c0. intros c Hc t Ht. set (x := a1+(t*d1-c*(t*(1-t))*d2)). set (y := a2+(t*d2+c*(t*(1-t))*d1)). destruct (Rlt_dec 0 (x^2+y^2)) as [L|L]; auto. exfalso. pose proof (pow2_ge_0 x). pose proof (pow2_ge_0 y). assert (x0: x = 0) by (apply Rsqr_0_uniq; unfold Rsqr; lra). assert (y0: y = 0) by (apply Rsqr_0_uniq; unfold Rsqr; lra).
 assert (Nt: t<>0) by (intros ->; unfold x,y in x0,y0; assert (a1 = 0) by lra; assert (a2 = 0) by lra; subst a1 a2; lra). assert (Nt1: t<>1) by (intros ->; unfold x,y,d1,d2 in x0,y0; assert (b1 = 0) by lra; assert (b2 = 0) by lra; subst b1 b2; lra). assert (tt: 0<t*(1-t)) by (apply Rmult_lt_0_compat; lra).
 assert (I1: a1*d1+a2*d2+t*N = 0) by (replace (a1*d1+a2*d2+t*N) with (x*d1+y*d2) by (unfold x,y,N; ring); rewrite x0,y0; ring). assert (I2: a2*d1-a1*d2+c*(t*(1-t))*N = 0) by (replace (a2*d1-a1*d2+c*(t*(1-t))*N) with (y*d1-x*d2) by (unfold x,y,N; ring); rewrite x0,y0; ring).
 assert (N0: N<>0). { intro Z. assert (d1 = 0) by (apply Rsqr_0_uniq; unfold Rsqr; unfold N in Z; pose proof (pow2_ge_0 d1); pose proof (pow2_ge_0 d2); lra). assert (d2 = 0) by (apply Rsqr_0_uniq; unfold Rsqr; unfold N in Z; pose proof (pow2_ge_0 d1); pose proof (pow2_ge_0 d2); lra). unfold x in x0. unfold y in y0. rewrite H1,H2 in x0,y0. assert (a1 = 0) by lra. assert (a2 = 0) by lra. subst a1 a2. lra. }
 assert (Et: t0 = t). { unfold t0. apply (Rmult_eq_reg_r N); auto. replace (-(a1*d1+a2*d2)/N*N) with (-(a1*d1+a2*d2)) by (field; auto). lra. } assert (Ec: c0 = c). { unfold c0. rewrite Et. apply (Rmult_eq_reg_r (N*(t*(1-t)))). 2:{ apply Rmult_integral_contrapositive_currified; lra. } replace (-(a2*d1-a1*d2)/(N*(t*(1-t)))*(N*(t*(1-t)))) with (-(a2*d1-a1*d2)) by (field; repeat split; try lra). lra. } lra. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation atteintS := (atteintS m1 m2 m3).
(* un chemin de spineurs derivables, sans collision, relie ses deux bouts a cout fini, le meme pour toute petite force *)
Lemma relie_w h (a b c d a' b' c' d':R->R) : 0<=h -> (forall t, 0<=t<=1 -> nzw (a t) (b t) (c t) (d t)) -> (forall t, 0<=t<=1 -> is_derive a t (a' t) /\ is_derive b t (b' t) /\ is_derive c t (c' t) /\ is_derive d t (d' t)) -> (forall t, 0<=t<=1 -> continuous a' t /\ continuous b' t /\ continuous c' t /\ continuous d' t) -> exists C, 0<=C /\ forall dl, 0<=dl<=1 -> atteintS dl h (ptw (a 0) (b 0) (c 0) (d 0)) (ptw (a 1) (b 1) (c 1) (d 1)) C.
Proof. intros Hh Hn Hd Hc. set (p := fun t => ptw (a t) (b t) (c t) (d t)).
 set (q := fun t => let u0 := (a t^2-b t^2+c t^2-d t^2)/2 in let v0 := a t*b t+c t*d t in let u1 := (a t^2-b t^2-c t^2+d t^2)/2 in let v1 := a t*b t-c t*d t in let du0 := a t*a' t-b t*b' t+c t*c' t-d t*d' t in let dv0 := a' t*b t+a t*b' t+c' t*d t+c t*d' t in let du1 := a t*a' t-b t*b' t-c t*c' t+d t*d' t in let dv1 := a' t*b t+a t*b' t-c' t*d t-c t*d' t in
   fun i:nat => match i with 0%nat => 2*u0*du0-2*v0*dv0 | 1%nat => 2*(du0*v0+u0*dv0) | 2%nat => 2*u1*du1-2*v1*dv1 | _ => 2*(du1*v1+u1*dv1) end).
 assert (Ca: forall t, 0<=t<=1 -> continuous a t /\ continuous b t /\ continuous c t /\ continuous d t) by (intros t Ht; destruct (Hd t Ht) as [x1 [x2 [x3 x4]]]; repeat split; eapply cont_d; eauto).
 assert (ck: forall (k t:R), continuous (fun _:R => k) t) by (intros; apply continuous_const).
 assert (Dp: forall t, 0<=t<=1 -> forall i, (i<4)%nat -> is_derive (fun t => p t i) t (q t i)). { intros t Ht. destruct (Hd t Ht) as [x1 [x2 [x3 x4]]]. assert (y1: Derive (fun x => a x) t = a' t) by (apply is_derive_unique; exact x1). assert (y2: Derive (fun x => b x) t = b' t) by (apply is_derive_unique; exact x2). assert (y3: Derive (fun x => c x) t = c' t) by (apply is_derive_unique; exact x3). assert (y4: Derive (fun x => d x) t = d' t) by (apply is_derive_unique; exact x4). pose proof (ex_intro _ _ x1 : ex_derive a t) as z1. pose proof (ex_intro _ _ x2 : ex_derive b t) as z2. pose proof (ex_intro _ _ x3 : ex_derive c t) as z3. pose proof (ex_intro _ _ x4 : ex_derive d t) as z4.
   apply q4; cbn [p ptw q]; auto_derive; auto 20; rewrite ?y1,?y2,?y3,?y4; field. }
 assert (Cq: forall t, 0<=t<=1 -> forall i, (i<4)%nat -> continuous (fun t => q t i) t). { intros t Ht. destruct (Ca t Ht) as [x1 [x2 [x3 x4]]]. destruct (Hc t Ht) as [y1 [y2 [y3 y4]]]. apply q4; cbn [q]; cbv zeta; cto. }
 assert (Cp: forall t, 0<=t<=1 -> forall i, (i<10)%nat -> continuous (fun t => p t i) t). { intros t Ht. destruct (Ca t Ht) as [x1 [x2 [x3 x4]]]. apply i10_; cbn [p ptw]; cto. }
 assert (Rp: forall t, 0<=t<=1 -> relS (p t)) by (intros t Ht; apply ptw_relS; auto).
 destruct (primAB (fun t => Kq (q t)/1+1*(W 1 (p t)+h)) 0 1 ltac:(lra)) as [G DG]. { intros t Ht. apply ctp. unfold Rdiv. apply ctm; auto. apply cKq. intros; now apply Cq. apply ctm; auto. apply ctp; auto. apply (cW m1 m2 m3 1 p q). now apply Dp. now apply Rp. }
 exists (G 1-G 0). assert (Pos: forall t, 0<=t<=1 -> forall dl, 0<=dl<=1 -> 0<=Kq (q t)/1+1*(W dl (p t)+h) /\ W dl (p t)<=W 1 (p t)). { intros t Ht dl Hl. pose proof (Kq0 m1 m2 m3 M1 M2 M3 (q t)). destruct (W0 m1 m2 m3 M1 M2 M3 dl (p t) ltac:(lra) (rel_n _ (proj1 (Rp t Ht))) 0%nat ltac:(lia)) as [a1 [b1 _]]. pose proof (W_mono m1 m2 m3 M1 M2 M3 dl 1 (p t) ltac:(lra) (rel_n _ (proj1 (Rp t Ht)))). lra. }
 split. { assert (0*(1-0)<=G 1-G 0); [|lra]. apply (accb G (fun t => Kq (q t)/1+1*(W 1 (p t)+h))); auto; try lra. intros t Ht. apply Pos; auto. lra. }
 intros dl Hl. change (ptw (a 0) (b 0) (c 0) (d 0)) with (p 0). change (ptw (a 1) (b 1) (c 1) (d 1)) with (p 1). apply (aS_ab m1 m2 m3 M1 M2 M3 dl h 0 1 p q (fun _ => 1) G (fun t => Kq (q t)/1+1*(W 1 (p t)+h))); auto; try lra.
 all: intros t Ht; first [exact (proj1 (Rp t Ht))|exact (proj2 (Rp t Ht))|exact (Ca t Ht)|lra|apply continuous_const|cbv beta; destruct (Pos t Ht dl Hl) as [_ x]; lra]. Qed.
Theorem relieS h X Y : 0<=h -> relS X -> relS Y -> exists C, 0<=C /\ forall dl, 0<=dl<=1 -> atteintS dl h X Y C.
Proof. intros Hh RX RY. destruct (relS_ptw X RX) as [EX NX]. destruct (relS_ptw Y RY) as [EY NY]. set (a := wa X) in *. set (b := wb X) in *. set (c := wc X) in *. set (d := wd X) in *. set (a1 := wa Y) in *. set (b1 := wb Y) in *. set (c1 := wc Y) in *. set (d1 := wd Y) in *. destruct NX as [x0 [x1 x2]]. destruct NY as [y0 [y1 y2]].
 (* les six facteurs lineaires *)
 assert (Fa: forall p q r s, 0<(p^2+q^2)*(r^2+s^2) -> 0<p^2+q^2 /\ 0<r^2+s^2). { intros p q r s H. pose proof (pow2_ge_0 p). pose proof (pow2_ge_0 q). pose proof (pow2_ge_0 r). pose proof (pow2_ge_0 s). split; apply Rnot_le_lt; intro N. assert (E: p^2+q^2 = 0) by lra. rewrite E in H. lra. assert (E: r^2+s^2 = 0) by lra. rewrite E in H. lra. }
 (* w1+iw2 = (a-d, b+c) ; w1-iw2 = (a+d, b-c) ; w1+w2, w1-w2, w1, w2 *)
 assert (F0: forall a b c d, 0<(a^2-b^2+c^2-d^2)^2+(2*(a*b+c*d))^2 -> 0<(a-d)^2+(b+c)^2 /\ 0<(a+d)^2+(b-c)^2) by (intros p q r s H; apply Fa; replace (((p-s)^2+(q+r)^2)*((p+s)^2+(q-r)^2)) with ((p^2-q^2+r^2-s^2)^2+(2*(p*q+r*s))^2) by ring; exact H).
 assert (F1: forall a b c d, 0<(a^2-b^2-c^2+d^2)^2+(2*(a*b-c*d))^2 -> 0<(a+c)^2+(b+d)^2 /\ 0<(a-c)^2+(b-d)^2) by (intros p q r s H; apply Fa; replace (((p+r)^2+(q+s)^2)*((p-r)^2+(q-s)^2)) with ((p^2-q^2-r^2+s^2)^2+(2*(p*q-r*s))^2) by ring; exact H).
 assert (F2: forall a b c d, 0<(a*c-b*d)^2+(a*d+b*c)^2 -> 0<a^2+b^2 /\ 0<c^2+d^2) by (intros p q r s H; apply Fa; replace ((p^2+q^2)*(r^2+s^2)) with ((p*r-q*s)^2+(p*s+q*r)^2) by ring; exact H).
 destruct (F0 _ _ _ _ x0) as [u1 u2]. destruct (F1 _ _ _ _ x1) as [u3 u4]. destruct (F2 _ _ _ _ x2) as [u5 u6]. destruct (F0 _ _ _ _ y0) as [v1 v2]. destruct (F1 _ _ _ _ y1) as [v3 v4]. destruct (F2 _ _ _ _ y2) as [v5 v6].
 destruct (arc _ _ _ _ u1 v1) as [k1 K1]. destruct (arc _ _ _ _ u2 v2) as [k2 K2]. destruct (arc _ _ _ _ u3 v3) as [k3 K3]. destruct (arc _ _ _ _ u4 v4) as [k4 K4]. destruct (arc _ _ _ _ u5 v5) as [k5 K5]. destruct (arc _ _ _ _ u6 v6) as [k6 K6].
 set (k := Rmax (Rmax k1 k2) (Rmax (Rmax k3 k4) (Rmax k5 k6))+1). pose proof (Rmax_l (Rmax k1 k2) (Rmax (Rmax k3 k4) (Rmax k5 k6))) as z1. pose proof (Rmax_r (Rmax k1 k2) (Rmax (Rmax k3 k4) (Rmax k5 k6))) as z2. pose proof (Rmax_l (Rmax k3 k4) (Rmax k5 k6)) as z3. pose proof (Rmax_r (Rmax k3 k4) (Rmax k5 k6)) as z4. pose proof (Rmax_l k1 k2). pose proof (Rmax_r k1 k2). pose proof (Rmax_l k3 k4). pose proof (Rmax_r k3 k4). pose proof (Rmax_l k5 k6). pose proof (Rmax_r k5 k6).
 specialize (K1 k ltac:(unfold k; lra)). specialize (K2 k ltac:(unfold k; lra)). specialize (K3 k ltac:(unfold k; lra)). specialize (K4 k ltac:(unfold k; lra)). specialize (K5 k ltac:(unfold k; lra)). specialize (K6 k ltac:(unfold k; lra)). clearbody k.
 destruct (relie_w h (fun t => a+(t*(a1-a)-k*(t*(1-t))*(b1-b))) (fun t => b+(t*(b1-b)+k*(t*(1-t))*(a1-a))) (fun t => c+(t*(c1-c)-k*(t*(1-t))*(d1-d))) (fun t => d+(t*(d1-d)+k*(t*(1-t))*(c1-c)))
   (fun t => (a1-a)-k*(1-2*t)*(b1-b)) (fun t => (b1-b)+k*(1-2*t)*(a1-a)) (fun t => (c1-c)-k*(1-2*t)*(d1-d)) (fun t => (d1-d)+k*(1-2*t)*(c1-c)) Hh) as [C [C0 HC]].
 - intros t Ht. specialize (K1 t Ht). specialize (K2 t Ht). specialize (K3 t Ht). specialize (K4 t Ht). specialize (K5 t Ht). specialize (K6 t Ht).
   set (A := a+(t*(a1-a)-k*(t*(1-t))*(b1-b))) in *. set (B := b+(t*(b1-b)+k*(t*(1-t))*(a1-a))) in *. set (C := c+(t*(c1-c)-k*(t*(1-t))*(d1-d))) in *. set (D := d+(t*(d1-d)+k*(t*(1-t))*(c1-c))) in *.
   split; [|split].
   + replace ((A^2-B^2+C^2-D^2)^2+(2*(A*B+C*D))^2) with (((A-D)^2+(B+C)^2)*((A+D)^2+(B-C)^2)) by ring. apply Rmult_lt_0_compat. eapply Rlt_le_trans; [exact K1|]. right. unfold A,B,C,D. ring. eapply Rlt_le_trans; [exact K2|]. right. unfold A,B,C,D. ring.
   + replace ((A^2-B^2-C^2+D^2)^2+(2*(A*B-C*D))^2) with (((A+C)^2+(B+D)^2)*((A-C)^2+(B-D)^2)) by ring. apply Rmult_lt_0_compat. eapply Rlt_le_trans; [exact K3|]. right. unfold A,B,C,D. ring. eapply Rlt_le_trans; [exact K4|]. right. unfold A,B,C,D. ring.
   + replace ((A*C-B*D)^2+(A*D+B*C)^2) with ((A^2+B^2)*(C^2+D^2)) by ring. apply Rmult_lt_0_compat. exact K5. exact K6.
 - intros t Ht. split; [|split; [|split]]; cbv beta; auto_derive; auto; ring.
 - intros t Ht. split; [|split; [|split]]; eapply cont_d; auto_derive; auto.
 - exists C. split; auto. intros dl Hl. specialize (HC dl Hl). cbv beta in HC. apply (aS_ext m1 m2 m3 dl h (ptw a b c d) (ptw a1 b1 c1 d1)). now apply exS_s. now apply exS_s. eapply (aS_ext m1 m2 m3 dl h); [| |exact HC].
   + replace (a+(0*(a1-a)-k*(0*(1-0))*(b1-b))) with a by ring. replace (b+(0*(b1-b)+k*(0*(1-0))*(a1-a))) with b by ring. replace (c+(0*(c1-c)-k*(0*(1-0))*(d1-d))) with c by ring. replace (d+(0*(d1-d)+k*(0*(1-0))*(c1-c))) with d by ring. apply exS_r.
   + replace (a+(1*(a1-a)-k*(1*(1-1))*(b1-b))) with a1 by ring. replace (b+(1*(b1-b)+k*(1*(1-1))*(a1-a))) with b1 by ring. replace (c+(1*(c1-c)-k*(1*(1-1))*(d1-d))) with c1 by ring. replace (d+(1*(d1-d)+k*(1*(1-1))*(c1-c))) with d1 by ring. apply exS_r. Qed.
(* aller tout droit de n z a z/2 *)
Lemma droitS z dl n : relS z -> 0<=dl<=1 -> 1<=n -> atteintS dl (Kq z) (echS n z) (echS (1/2) z) (2*Kq z*n+8*W 1 z*sqrt n).
Proof. intros RS Hd Hn. pose proof (proj1 RS) as Rz. pose proof (h0 m1 m2 m3 M1 M2 M3 z Rz) as h0. pose proof (W1_pos m1 m2 m3 M1 M2 M3 z Rz) as w0. set (K1 := 4*W 1 z). assert (sq: forall u, 0<=u<=n-1/2 -> 0<sqrt (n-u)) by (intros; apply sqrt_lt_R0; lra).
 pose proof (aS_maj m1 m2 m3 M1 M2 M3 dl (Kq z) (n-1/2) (fun u => echS (n-u) z) (fun u i => -z i) (fun _ => 1) (fun u => 2*Kq z*u-2*K1*sqrt (n-u)) (fun u => 2*Kq z+K1*/sqrt (n-u))) as Q. cbv beta in Q.
 replace (n-(n-1/2)) with (1/2) in Q by ring. rewrite Rminus_0_r in Q. apply (aS_le _ _ _ dl (Kq z) _ _ (2*Kq z*(n-1/2)-2*K1*sqrt (1/2)-(2*Kq z*0-2*K1*sqrt n))). { pose proof (sqrt_pos (1/2)). unfold K1. assert (0<=4*W 1 z*sqrt (1/2)) by (apply Rmult_le_pos; lra). lra. }
 apply Q; auto; try lra.
 - intros u Hu i Hi. apply (is_derive_ext (fun u => ech (n-u) z i)). intro w. symmetry. apply echS_10. lia. now apply ech_d.
 - intros; apply continuous_const.
 - intros u Hu i Hi. apply (continuous_ext (fun u => ech (n-u) z i)). intro w. symmetry. now apply echS_10. apply ech_c. lra. lia.
 - intros u Hu. apply echS_relS; auto. lra.
 - intros u Hu. apply echS_relS; auto. lra.
 - intros u Hu. assert (C2: continuous (fun u => sqrt (sqrt (n-u))) u). { apply (continuous_comp (fun u => sqrt (n-u)) sqrt); [|apply continuous_sqrt]. apply (continuous_comp (fun u => n-u) sqrt); [|apply continuous_sqrt]. eapply cont_d; auto_derive; auto. } split; [|split; [|split]]; unfold wa,wb,wc,wd; cbn [echS]; (apply ctm; [exact C2|apply continuous_const]).
 - intros; lra.
 - intros; apply continuous_const.
 - intros u Hu. pose proof (sq u Hu). auto_derive. lra. replace (n+-u) with (n-u) by ring. field. lra.
 - intros u Hu. pose proof (sq u Hu). rewrite Kq_op by auto. rewrite (W_ext m1 m2 m3 dl (echS (n-u) z) (ech (n-u) z)) by (apply ext10_4,echS_10). pose proof (W_loin m1 m2 m3 M1 M2 M3 z Rz dl (n-u) Hd ltac:(lra)) as w. fold K1 in w. lra. Qed.
Theorem essaiS zA zB : relS zA -> relS zB -> Kq zB = Kq zA -> exists C0, 0<=C0 /\ forall n dl, 1<=n -> 0<=dl<=1 -> atteintS dl (Kq zA) (echS n zA) (echS n zB) (4*Kq zA*n+C0*sqrt n).
Proof. intros RA RB EK. pose proof (h0 m1 m2 m3 M1 M2 M3 zA (proj1 RA)) as h0. pose proof (W1_pos m1 m2 m3 M1 M2 M3 zA (proj1 RA)) as wA. pose proof (W1_pos m1 m2 m3 M1 M2 M3 zB (proj1 RB)) as wB.
 destruct (relieS (Kq zA) (echS (1/2) zA) (echS (1/2) zB) ltac:(lra) ltac:(apply echS_relS; auto; lra) ltac:(apply echS_relS; auto; lra)) as [C2 [C20 H2]]. exists (8*W 1 zA+8*W 1 zB+C2). split. lra. intros n dl Hn Hd. assert (s1_: 1<=sqrt n) by (rewrite <- sqrt_1; now apply sqrt_le_1_alt).
 pose proof (droitS zA dl n RA Hd Hn) as A. pose proof (droitS zB dl n RB Hd Hn) as B. rewrite EK in B. apply (aS_rev m1 m2 m3 M1 M2 M3) in B; [|lra|apply echS_relS; auto; lra].
 apply (aS_le _ _ _ dl (Kq zA) _ _ (2*Kq zA*n+8*W 1 zA*sqrt n+(C2+(2*Kq zA*n+8*W 1 zB*sqrt n)))). { assert (C2*1<=C2*sqrt n) by (apply Rmult_le_compat_l; lra). lra. }
 apply (aS_tr m1 m2 m3 dl (Kq zA) _ (echS (1/2) zA)). exact A. apply (aS_tr m1 m2 m3 dl (Kq zA) _ (echS (1/2) zB)). now apply H2. exact B. Qed.
End C.
