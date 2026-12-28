(* Les classes « opposees » : la version generale des evenements, ou les calibrations a trois echanges sont des hypotheses ; puis la classe ou les trois racines changent. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 FlotH Vis Outil26 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Flot30 Conv30 Etat30 Rot30 Donnee30 Taille30 Triple30 Choix30 Coer30 Bornes30 Vol30 Exact Toujours30 Spin31 Exis31 Conc31 Rel31 Coupe31 Deck31 Traverse31 Topo31 Lisse31 Relie31 Tour31 Cert31 Iso31 Hopf31 Signe31 Forme31 Desc31 Pli31 Choc31 Comp31 Mini31 Classe31 Evene31 Echange33 Mots33. Open Scope R_scope.
Section Z.
Variables XA XB : vec. Variable ep : R. Hypotheses (RA : relS XA) (ep2 : ep*ep = 1) (epa : 0<ep*aire XA XB).
Notation Dd := (Dd XA XB). Notation r0 := (r0 XA XB ep). Notation coupe := (coupe XA XB ep). Notation nD := (nD XA XB).
Variable ref : vec. Hypotheses (Rf : relS ref) (Ef : ext4 ref r0).
Notation bon := (bon XA XB ref). Notation Gz := (Gz ref). Notation Can := (Can ref).
Notation Ev := (Ev XA XB ep).
Variables (z x1 x2:nat) (sz:R). Hypotheses (Hz : (z<3)%nat) (H1 : (x1<3)%nat) (H2 : (x2<3)%nat) (n1 : z<>x1) (n2 : z<>x2) (n3 : x1<>x2) (Bz : bon z sz) (Cal : forall x, x = x1 \/ x = x2 -> forall y, (y<3)%nat -> y<>x -> cal3 XA XB ep x y).
Hypotheses (CA : forall e, (e<3)%nat -> 0<dt e ref XA) (CX : 0<xi ref XA).
Variable Y : vec. Hypotheses (RY : relS Y) (EY : ext4 Y XB) (EK : K1 XB = K1 XA) (Y1 : 0<dt x1 ref Y) (Y2 : 0<dt x2 ref Y) (NY : ~Gz z sz Y).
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
   destruct (Cal x Hx y Hy Hxy) as [V1 [V2 [k1 [k2 [j1 [j2 j3]]]]]]. pose proof (j1 _ c1) as q1. pose proof (j2 _ c2) as q2. pose proof (j3 _ c3) as q3. rewrite Dv in q1. rewrite Dw in q2,q3. rewrite EK in k2.
   pose proof (calV h _ _ dl f A B T S d0 H V1 t1 t k1 ltac:(lra) ltac:(lra)) as w1. pose proof (calV h _ _ dl f A B T S d0 H V2 t t2 k2 ltac:(lra) ltac:(lra)) as w2. lra. Qed.
End F.
End Z.
(* les trois coupes sont franchies, dans un certain ordre *)
Definition long3 (x y:nat->R) (ep:R) (e f g:nat) := cro e f x y<=18*K1 x \/ cro f g x y<=18*K1 x \/ cro e g x y<=18*K1 x \/ exists w1 w2, mot3 x y ep e f g w1 w2.
Section V.
Variables XA XB : vec. Variable ep : R. Hypotheses (RA : relS XA) (ep2 : ep*ep = 1) (epa : 0<ep*aire XA XB) (EK : K1 XB = K1 XA).
Variable ref : vec. Hypotheses (Rf : relS ref) (Ef : ext4 ref (r0 XA XB ep)) (CA : forall e, (e<3)%nat -> 0<dt e ref XA).
Variable Y : vec. Hypotheses (EY : ext4 Y XB) (YN : forall k, (k<3)%nat -> dt k ref Y<0).
Hypothesis Lo : forall e f g, (e<3)%nat -> (f<3)%nat -> (g<3)%nat -> e<>f -> f<>g -> e<>g -> long3 XA XB ep e f g.
Theorem evt4 n dl g A B T S : 0<n -> 0<dl -> MiS (K1 XA) (echS n XA) (echS n Y) dl g A B T S -> exists t1 t3, 0<=t1<=t3 /\ t3<=T /\ Evene31.Ev XA XB ep (g t1) /\ Evene31.Ev XA XB ep (g t3) /\ 4*n*K1 XA+((S t1+Q1 (g t1) XA)-(S 0+Q1 (g 0) XA))+((S T-Q1 (g T) XB)-(S t3-Q1 (g t3) XB))<=S T-S 0.
Proof. intros n0 d0 H. pose proof (miT _ _ _ _ _ _ _ _ _ H) as T0. pose proof (proj2 (Us0 XA RA)) as [h0 _]. assert (sn: 0<sqrt n) by now apply sqrt_lt_R0.
 assert (Fr: forall k, (k<3)%nat -> exists t, 0<=t<=T /\ coupe XA XB ep k (g t)).
 { intros k Hk. pose proof (YN k Hk) as Yk. assert (C: forall t, 0<=t<=T -> continuous (fun t => -dt k ref (g t)) t). { intros t Ht. apply (continuous_opp (V:=R_NormedModule)). unfold dt,l1,l2. apply ctp; apply ctm; try apply continuous_const; apply (c14 _ _ _ dl g A B T S H t _ Ht); left; lia. }
   assert (T0': 0<=T) by lra. destruct (tvi (fun t => -dt k ref (g t)) 0 T 0 T0' C) as [t [Ht Et]].
   - rewrite (dt_ex k ref _ _ Hk (miX _ _ _ _ _ _ _ _ _ H)),(dt_ex k ref _ _ Hk (miY _ _ _ _ _ _ _ _ _ H)),!dt_echS by auto. assert (0<sqrt n*dt k ref XA) by (apply Rmult_lt_0_compat; auto). assert (0<sqrt n*(-dt k ref Y)) by (apply Rmult_lt_0_compat; lra). lra.
   - exists t. split; auto. apply (dt_coupe XA XB ep ref Rf Ef); auto. exact (proj1 (proj1 (miR _ _ _ _ _ _ _ _ _ H t Ht))). lra. }
 destruct (Fr 0%nat ltac:(lia)) as [u0 [H0 C0]]. destruct (Fr 1%nat ltac:(lia)) as [u1 [H1 C1]]. destruct (Fr 2%nat ltac:(lia)) as [u2 [H2 C2]].
 assert (E0: Q1 (g 0) XA = 2*n*K1 XA). { rewrite (Q1_x4 (g 0) (echS n XA) XA (ext10_4 _ _ (proj1 (miX _ _ _ _ _ _ _ _ _ H)))). rewrite K1_e,Q1_e. cbn [echS]. field. }
 assert (E1: Q1 (g T) XB = 2*n*K1 XA). { rewrite (Q1_x4 (g T) (echS n Y) XB (ext10_4 _ _ (proj1 (miY _ _ _ _ _ _ _ _ _ H)))). rewrite <- EK,K1_e,Q1_e. cbn [echS]. rewrite !EY by lia. field. }
 assert (Dv: forall q V, Q1 q (fun i => -XA i-V i) = -Q1 q XA-Q1 q V) by (intros; rewrite !Q1_e; field). assert (Dw: forall q V V', Q1 q (fun i => V i-V' i) = Q1 q V-Q1 q V') by (intros; rewrite !Q1_e; field).
 set (Con := exists t1 t3, 0<=t1<=t3 /\ t3<=T /\ Evene31.Ev XA XB ep (g t1) /\ Evene31.Ev XA XB ep (g t3) /\ 4*n*K1 XA+((S t1+Q1 (g t1) XA)-(S 0+Q1 (g 0) XA))+((S T-Q1 (g T) XB)-(S t3-Q1 (g t3) XB))<=S T-S 0).
 assert (F2: forall a b ta tb, (a<3)%nat -> (b<3)%nat -> a<>b -> cro a b XA XB<=18*K1 XA -> 0<=ta<=tb -> tb<=T -> coupe XA XB ep a (g ta) -> coupe XA XB ep b (g tb) -> Con).
 { intros a b ta tb Ha Hb Nab P Hta Htb Ca Cb. destruct (cal2 XA XB ep ltac:(lra) a b Ha Hb Nab P) as [V [k1 [j1 j2]]]. exists ta,tb. split; auto. split; auto. split. right; exists a; auto. split. right; exists b; auto.
   pose proof (j1 _ Ca) as q1. pose proof (j2 _ Cb) as q2. rewrite Dv in q1. rewrite Dw in q2. pose proof (calV (K1 XA) _ _ dl g A B T S d0 H V ta tb k1 Hta Htb) as w. lra. }
 assert (F3: forall a b c ta tb tc, (a<3)%nat -> (b<3)%nat -> (c<3)%nat -> a<>b -> b<>c -> a<>c -> 0<=ta<=tb -> tb<=tc -> tc<=T -> coupe XA XB ep a (g ta) -> coupe XA XB ep b (g tb) -> coupe XA XB ep c (g tc) -> Con).
 { intros a b c ta tb tc Ha Hb Hc Nab Nbc Nac Hta Htb Htc Ca Cb Cc. destruct (Lo a b c Ha Hb Hc Nab Nbc Nac) as [P|[P|[P|[w1 [w2 P]]]]].
   - apply (F2 a b ta tb); auto; lra. - apply (F2 b c tb tc); auto; lra. - apply (F2 a c ta tc); auto; lra.
   - destruct (cal3G XA XB ep a b c w1 w2 ltac:(lra) Ha Hb Hc Nab Nbc P) as [V1 [V2 [k1 [k2 [j1 [j2 j3]]]]]]. exists ta,tc. split; [lra|]. split; auto. split. right; exists a; auto. split. right; exists c; auto.
     pose proof (j1 _ Ca) as q1. pose proof (j2 _ Cb) as q2. pose proof (j3 _ Cc) as q3. rewrite Dv in q1. rewrite Dw in q2,q3. pose proof (calV (K1 XA) _ _ dl g A B T S d0 H V1 ta tb k1 Hta ltac:(lra)) as z1. pose proof (calV (K1 XA) _ _ dl g A B T S d0 H V2 tb tc k2 ltac:(lra) Htc) as z2. lra. }
 destruct (Rle_dec u0 u1) as [L|L]; destruct (Rle_dec u1 u2) as [L'|L']; destruct (Rle_dec u0 u2) as [L''|L''].
 - apply (F3 0%nat 1%nat 2%nat u0 u1 u2); auto; try lia; lra. - exfalso; lra.
 - apply (F3 0%nat 2%nat 1%nat u0 u2 u1); auto; try lia; lra. - apply (F3 2%nat 0%nat 1%nat u2 u0 u1); auto; try lia; lra.
 - apply (F3 1%nat 0%nat 2%nat u1 u0 u2); auto; try lia; lra. - apply (F3 1%nat 2%nat 0%nat u1 u2 u0); auto; try lia; lra.
 - exfalso; lra. - apply (F3 2%nat 1%nat 0%nat u2 u1 u0); auto; try lia; lra. Qed.
End V.
