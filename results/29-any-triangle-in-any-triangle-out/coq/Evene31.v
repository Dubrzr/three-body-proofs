(* Les evenements : un chemin de la classe choisie quitte forcement la region utile, ou franchit une coupe, une autre, puis la premiere.  D'ou une calibration. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Flot30 Conv30 Etat30 Rot30 Donnee30 Taille30 Triple30 Choix30 Coer30 Spin31 Exis31 Conc31 Rel31 Coupe31 Deck31 Traverse31 Topo31 Lisse31 Relie31 Tour31 Cert31 Iso31 Hopf31 Forme31 Desc31 Pli31 Choc31 Comp31 Mini31. Open Scope R_scope.
Lemma Q1_lin a x y z : Q1 z (fun i => a*x i+y i) = a*Q1 z x+Q1 z y. Proof. rewrite !Q1_e. field. Qed.
Lemma Q1_sy x y : Q1 x y = Q1 y x. Proof. rewrite !Q1_e. field. Qed.
Lemma Q1_K x : Q1 x x = 2*K1 x. Proof. rewrite Q1_e,K1_e. field. Qed.
Lemma Q1_x4 x x' y : ext4 x x' -> Q1 x y = Q1 x' y. Proof. intro H. rewrite !Q1_e,!H by lia. reflexivity. Qed.
Lemma K1_m x y : K1 (fun i => x i-y i) = K1 x-Q1 x y+K1 y. Proof. rewrite !K1_e,Q1_e. field. Qed.
Section V.
Variables (h:R) (X Y:vec) (dl:R) (f:R->vec) (A B T:R) (S:R->R). Hypotheses (h0 : 0<h) (d0 : 0<dl) (H : MiS h X Y dl f A B T S).
Lemma Wp_ t : 0<=t<=T -> 0<W1 dl (f t).
Proof. intro Ht. destruct (W0 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 dl (f t) ltac:(lra) (rel_n _ (proj1 (proj1 (miR _ _ _ _ _ _ _ _ _ H t Ht)))) 0%nat ltac:(lia)) as [a [b _]]. lra. Qed.
Lemma dQ V t : 0<=t<=T -> is_derive (fun t => Q1 (f t) V) t (Q1 (vt (f t)) V).
Proof. intro Ht. evar_last. apply (dDq 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 f (fun _ => V) (vt (f t)) (fun _ => 0)). intros i Hi. apply (mv_x 1 1 1 dl f A B (miM _ _ _ _ _ _ _ _ _ H)); auto. now apply (mr h X Y dl f A B T S H). intros i Hi. apply dcst. rewrite (Q1_e (f t) (fun _ => 0)). field. Qed.
Lemma dS_ t : 0<=t<=T -> is_derive S t (2*K1 (vt (f t))). Proof. intro Ht. apply (miS _ _ _ _ _ _ _ _ _ H). now apply (mr h X Y dl f A B T S H). Qed.
Lemma eE t : 0<=t<=T -> K1 (vt (f t)) = W1 dl (f t)+h. Proof. intro Ht. apply (miE _ _ _ _ _ _ _ _ _ H). now apply (mr h X Y dl f A B T S H). Qed.
(* une vitesse constante V d'energie au plus h donne une borne inferieure du cout *)
Lemma calV V a b : K1 V<=h -> 0<=a<=b -> b<=T -> Q1 (f b) V-Q1 (f a) V<=S b-S a.
Proof. intros HV Ha Hb. assert (S a-Q1 (f a) V<=S b-Q1 (f b) V); [|lra]. apply (mono_d (fun t => S t-Q1 (f t) V) (fun t => 2*K1 (vt (f t))-Q1 (vt (f t)) V)). lra. intros t Ht. apply dmo. apply dS_. lra. apply dQ. lra.
 intros t Ht. cbv beta. pose proof (Kq0 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 (fun i => vt (f t) i-V i)) as k. rewrite K1_m in k. pose proof (eE t ltac:(lra)) as e. pose proof (Wp_ t ltac:(lra)). lra. Qed.
End V.
Section Z.
Variables XA XB : vec. Variable ep : R. Hypotheses (RA : relS XA) (ep2 : ep*ep = 1) (epa : 0<ep*aire XA XB).
Notation Dd := (Dd XA XB). Notation r0 := (r0 XA XB ep). Notation coupe := (coupe XA XB ep). Notation nD := (nD XA XB).
Variable ref : vec. Hypotheses (Rf : relS ref) (Ef : ext4 ref r0).
Notation bon := (bon XA XB ref). Notation Gz := (Gz ref). Notation Can := (Can ref).
Definition Ev (q:vec) := Q1 Dd q<=0 \/ exists e, (e<3)%nat /\ coupe e q.
Variables (z x1 x2:nat) (sz:R). Hypotheses (Hz : (z<3)%nat) (H1 : (x1<3)%nat) (H2 : (x2<3)%nat) (n1 : z<>x1) (n2 : z<>x2) (n3 : x1<>x2) (Bz : bon z sz) (D1 : 0<nD x1<=nD z) (D2 : 0<nD x2<=nD z).
Hypotheses (CA : forall e, (e<3)%nat -> 0<dt e ref XA) (CX : 0<xi ref XA).
Variable Y : vec. Hypotheses (RY : relS Y) (EY : ext4 Y XB) (EK : K1 XB = K1 XA) (Y1 : 0<dt x1 ref Y) (Y2 : 0<dt x2 ref Y) (NY : ~Gz z sz Y).
Lemma nD0 e : 0<=nD e. Proof. unfold Coupe31.nD. pose proof (pow2_ge_0 (D1_ XA XB e)). pose proof (pow2_ge_0 (D2_ XA XB e)). lra. Qed.
Lemma cal_x x : x = x1 \/ x = x2 -> forall y, (y<3)%nat -> y<>x -> cal3 XA XB ep x y.
Proof. intros Hx y Hy Hxy. assert (Hx3: (x<3)%nat) by (destruct Hx; subst; auto). pose proof (som3 nD z x1 x2 Hz H1 H2 n1 n2 n3) as s. pose proof (nD0 x1). pose proof (nD0 x2). apply calib3; auto. apply Rlt_le; exact epa. destruct Hx; subst; lra. rewrite s. destruct Hx; subst; lra. Qed.
Section F.
Variables (n dl:R) (f:R->vec) (A B T:R) (S:R->R). Hypotheses (n0 : 0<n) (d0 : 0<dl) (H : MiS (K1 XA) (echS n XA) (echS n Y) dl f A B T S).
Notation h := (K1 XA).
Lemma dt_ech e c x y : (e<3)%nat -> dt e x (echS c y) = sqrt c*dt e x y.
Proof. intro He. unfold dt,l1,l2. destruct e as [|[|[|e]]]; try lia; cbn [echS Nat.add Nat.mul]; ring. Qed.
Lemma xi_ech c x y : xi x (echS c y) = sqrt (sqrt c)*xi x y.
Proof. unfold xi. destruct (echS_w c y) as [-> [-> [-> ->]]]. ring. Qed.
Lemma dt_exS e x y y' : (e<3)%nat -> exS y y' -> dt e x y = dt e x y'.
Proof. intros He [E _]. unfold dt. destruct (l_ext e y y' He E) as [-> ->]. reflexivity. Qed.
Lemma sn0 : 0<sqrt n /\ 0<sqrt (sqrt n). Proof. split; repeat apply sqrt_lt_R0; auto. Qed.
Lemma Can_ech x : Can (echS n x) <-> Can x.
Proof. destruct sn0 as [a b]. split; intros [P Q]; split.
 - intros e He. pose proof (P e He) as p. rewrite dt_ech in p by auto. apply (Rmult_le_reg_l (sqrt n)); auto. lra.
 - rewrite xi_ech in Q. apply (Rmult_lt_reg_l (sqrt (sqrt n))); auto. lra.
 - intros e He. rewrite dt_ech by auto. apply Rmult_le_pos; [lra|auto].
 - rewrite xi_ech. now apply Rmult_lt_0_compat. Qed.
Lemma Can_ext x y : exS x y -> Can x -> Can y.
Proof. intros E [P Q]. split. intros e He. rewrite <- (dt_exS e ref x y He E). auto. rewrite <- (exS_xi ref ref x y (exS_r ref) E). exact Q. Qed.
Lemma echS_gm_ c e s x : (e<3)%nat -> exS (gm e s (echS c x)) (echS c (gm e s x)).
Proof. intro He. split.
 - intros i Hi. unfold gm,echS. destruct e as [|[|[|e]]]; try lia; revert i Hi; apply i10_; simpl; ring.
 - unfold exw,wa,wb,wc,wd,gm,echS. destruct e as [|[|[|e]]]; try lia; simpl; repeat split; ring. Qed.
Lemma cont14 t i : 0<=t<=T -> I14 i -> continuous (fun t => f t i) t.
Proof. intros Ht Hi. destruct (miR _ _ _ _ _ _ _ _ _ H t Ht) as [_ [a [b [c d]]]]. destruct Hi as [Hi|Hi]. apply (mv_c 1 1 1 dl f A B (miM _ _ _ _ _ _ _ _ _ H)). now apply (mr h _ _ dl f A B T S H). lia. assert (K: i = 21%nat \/ i = 22%nat \/ i = 23%nat \/ i = 24%nat) by lia. destruct K as [->|[->|[->| ->]]]; assumption. Qed.
(* quitter la region, ou bien franchir x, y, x *)
Lemma motif : (exists t, 0<=t<=T /\ Q1 Dd (f t)<=0) \/ exists x y t1 t t2, (x = x1 \/ x = x2) /\ (y<3)%nat /\ y<>x /\ 0<=t1 /\ t1<t /\ t<t2 /\ t2<=T /\ dt x ref (f t1) = 0 /\ dt y ref (f t) = 0 /\ dt x ref (f t2) = 0.
Proof. destruct (classic (exists t, 0<=t<=T /\ Q1 Dd (f t)<=0)) as [L|L]; [now left|right]. apply NNPP. intro N. destruct sn0 as [s1_ s2_]. pose proof (miT _ _ _ _ _ _ _ _ _ H) as T0. pose proof (miX _ _ _ _ _ _ _ _ _ H) as E0. pose proof (miY _ _ _ _ _ _ _ _ _ H) as E1.
 assert (Cb: courbe XA XB f 0 T). { intros t Ht. split; [exact (proj1 (miR _ _ _ _ _ _ _ _ _ H t Ht))|split]. intros i Hi. now apply cont14. apply Rnot_le_lt. intro K. apply L. now exists t. }
 assert (d_0: forall e, (e<3)%nat -> 0<dt e ref (f 0)) by (intros e He; rewrite (dt_exS e ref _ _ He E0),dt_ech by auto; apply Rmult_lt_0_compat; auto).
 assert (d_T: forall e, (e<3)%nat -> dt e ref (f T) = sqrt n*dt e ref Y) by (intros e He; rewrite (dt_exS e ref _ _ He E1),dt_ech by auto; reflexivity).
 assert (G0: Gz z sz (f 0)). { left. apply (Can_ext (echS n XA)). now apply exS_s. apply Can_ech. split; auto. intros e He. apply Rlt_le. auto. }
 assert (GT: Gz z sz (f T)). { apply (topo XA XB ep epa ref Rf Ef f 0 T z x1 x2 sz); auto; try lra. rewrite d_T by auto. now apply Rmult_lt_0_compat. rewrite d_T by auto. now apply Rmult_lt_0_compat.
   intros x y t1 t t2 Hx Hy Hxy a1 a2 a3 a4 e1 e2 e3. apply N. exists x,y,t1,t,t2. repeat split; auto. }
 apply NY. destruct GT as [G|G]. left. apply Can_ech. apply (Can_ext (f T)); auto. right. apply Can_ech. apply (Can_ext (gm z sz (f T))); auto. apply (exS_t _ (gm z sz (echS n Y))). now apply gm_ext. now apply echS_gm_. Qed.
Theorem evenement : exists t1 t3, 0<=t1<=t3 /\ t3<=T /\ Ev (f t1) /\ Ev (f t3) /\ 4*n*h+((S t1+Q1 (f t1) XA)-(S 0+Q1 (f 0) XA))+((S T-Q1 (f T) XB)-(S t3-Q1 (f t3) XB))<=S T-S 0.
Proof. pose proof (miT _ _ _ _ _ _ _ _ _ H) as T0. pose proof (proj2 (Us0 XA RA)) as [h0 _].
 assert (E0: Q1 (f 0) XA = 2*n*h). { rewrite (Q1_x4 (f 0) (echS n XA) XA (ext10_4 _ _ (proj1 (miX _ _ _ _ _ _ _ _ _ H)))). rewrite K1_e,Q1_e. cbn [echS]. field. }
 assert (E1: Q1 (f T) XB = 2*n*h). { rewrite (Q1_x4 (f T) (echS n Y) XB (ext10_4 _ _ (proj1 (miY _ _ _ _ _ _ _ _ _ H)))). rewrite <- EK,K1_e,Q1_e. cbn [echS]. rewrite !EY by lia. field. }
 assert (Dv: forall q V, Q1 q (fun i => -XA i-V i) = -Q1 q XA-Q1 q V) by (intros; rewrite !Q1_e; field). assert (Dw: forall q V V', Q1 q (fun i => V i-V' i) = Q1 q V-Q1 q V') by (intros; rewrite !Q1_e; field).
 destruct motif as [[t [Ht L]]|[x [y [t1 [t [t2 [Hx [Hy [Hxy [a1 [a2 [a3 [a4 [e1 [e2 e3]]]]]]]]]]]]]]].
 - exists t,t. repeat split; try lra. now left. now left. assert (E: Q1 Dd (f t) = Q1 (f t) XA+Q1 (f t) XB) by (unfold Coupe31.Dd; rewrite !Q1_e; field). lra.
 - assert (Hx3: (x<3)%nat) by (destruct Hx; subst; auto). assert (Rl: forall t, 0<=t<=T -> rel (f t)) by (intros u Hu; exact (proj1 (proj1 (miR _ _ _ _ _ _ _ _ _ H u Hu)))).
   assert (c1: coupe x (f t1)) by (apply (dt_coupe XA XB ep ref Rf Ef); auto; apply Rl; lra). assert (c2: coupe y (f t)) by (apply (dt_coupe XA XB ep ref Rf Ef); auto; apply Rl; lra). assert (c3: coupe x (f t2)) by (apply (dt_coupe XA XB ep ref Rf Ef); auto; apply Rl; lra).
   exists t1,t2. split; [lra|]. split; auto. split. right; exists x; auto. split. right; exists x; auto.
   destruct (cal_x x Hx y Hy Hxy) as [V1 [V2 [k1 [k2 [j1 [j2 j3]]]]]]. pose proof (j1 _ c1) as q1. pose proof (j2 _ c2) as q2. pose proof (j3 _ c3) as q3. rewrite Dv in q1. rewrite Dw in q2,q3. rewrite EK in k2.
   pose proof (calV h _ _ dl f A B T S d0 H V1 t1 t k1 ltac:(lra) ltac:(lra)) as w1. pose proof (calV h _ _ dl f A B T S d0 H V2 t t2 k2 ltac:(lra) ltac:(lra)) as w2. lra. Qed.
End F.
End Z.
