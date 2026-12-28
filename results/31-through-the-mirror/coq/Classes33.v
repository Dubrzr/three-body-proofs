(* Les autres paires de sens contraires : les deux classes opposees, et la classe ou les trois racines changent. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 FlotH Vis Outil26 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Flot30 Conv30 Etat30 Rot30 Donnee30 Taille30 Triple30 Choix30 Bornes30 Vol30 Exact Toujours30 Spin31 Exis31 Conc31 Rel31 Coupe31 Deck31 Traverse31 Topo31 Relie31 Iso31 Hopf31 Signe31 Pli31 Choc31 Comp31 Mini31 Classe31 Generic31 Coeur31 Strict31 Choc33 Comp33 Coeur33 Echange33 Paires33 Mots33 Trois33. Open Scope R_scope.
Lemma releves x y : 0<K1 x -> K1 y = K1 x -> crs x*crs y<0 -> gene x y -> exists XA XB ep ref sg, relS XA /\ relS XB /\ ep*ep = 1 /\ 0<ep*aire XA XB /\ K1 XB = K1 XA /\ 0<K1 (dfr XA XB) /\ relS ref /\ ext4 ref (r0 XA XB ep) /\
 (forall e, (e<3)%nat -> 0<dt e ref XA) /\ 0<xi ref XA /\ (forall e, (e<3)%nat -> 0<dt e ref XB) /\ 0<xi ref XB /\ ext4 XA x /\ ext4 XB y /\ (forall f, (f<3)%nat -> pm (sg f)) /\ (forall f, (f<3)%nat -> 0<sg f*nio f XA) /\ (sg 0%nat*nio 0 XB)*(sg 1%nat*nio 1 XB)*(sg 2%nat*nio 2 XB)<0 /\ 0<ep*aire x y /\ K1 XA = K1 x.
Proof. intros Kx EK Cxy [g1 [g2 [[a0 [a1 a2]] [b0 [b1 b2]]]]]. assert (cx: crs x<>0) by (intro E; rewrite E in Cxy; lra). assert (cy: crs y<>0) by (intro E; rewrite E in Cxy; lra).
 destruct (sgn_ex _ g1) as [ep [Pe Hep]]. assert (ep2: ep*ep = 1) by (destruct Pe as [-> | ->]; ring).
 destruct (relevS4 x (crs_ns x cx)) as [X0 [RX0 EX0]]. destruct (relevS4 y (crs_ns y cy)) as [Y0 [RY0 EY0]].
 assert (cr: crs (r0 x y ep)<>0). { assert (E: crs (r0 x y ep) = 3*(ep*ep)*aire x y) by (unfold crs,aire,Coupe31.r0,v4; ring). rewrite E,ep2. intro Z. apply g1. lra. } destruct (relevS4 _ (crs_ns _ cr)) as [ref [Rf Er]].
 assert (Nc: forall u U, relS U -> ext4 U u -> G0 u (Dd x y)<>0 -> G1 u (Dd x y)<>0 -> G2 u (Dd x y)<>0 -> forall e, (e<3)%nat -> dt e ref U<>0).
 { intros u U RU EU n0 n1 n2 e He Z. destruct (dt_coupe x y ep ref Rf Er e U He (proj1 RU) Z) as [c [c0 [e1 e2]]]. destruct (s_ext e U u EU) as [f1 [f2 _]]. rewrite f1 in e1. rewrite f2 in e2. destruct e as [|[|[|e]]]; try lia; cbn [s1 s2] in e1,e2; unfold Coupe31.r0,v4 in e1,e2. apply n0. unfold G0. rewrite e1,e2. ring. apply n1. unfold G1. rewrite e1,e2. ring. apply n2. unfold G2. rewrite e1,e2. ring. }
 destruct (canon ref X0 Rf RX0 (Nc x X0 RX0 EX0 a0 a1 a2)) as [XA [RA [EA0 [CA XiA]]]]. destruct (canon ref Y0 Rf RY0 (Nc y Y0 RY0 EY0 b0 b1 b2)) as [XB [RB [EB0 [CB XiB]]]].
 assert (EA: ext4 XA x) by (intros i Hi; rewrite EA0 by auto; now apply EX0). assert (EB: ext4 XB y) by (intros i Hi; rewrite EB0 by auto; now apply EY0). pose proof (Dd_x4 XA x XB y EA EB) as ED.
 assert (Ea: aire XA XB = aire x y) by (unfold aire; rewrite !ED by lia; reflexivity). assert (epa: 0<ep*aire XA XB) by (rewrite Ea; exact Hep). assert (Ef: ext4 ref (r0 XA XB ep)) by (intros i Hi; rewrite Er by auto; revert i Hi; apply q4; unfold Coupe31.r0; cbn [v4]; rewrite !ED by lia; reflexivity).
 assert (KA: K1 XA = K1 x) by (apply Kq_ext; exact EA). assert (EKK: K1 XB = K1 XA) by (rewrite KA,(Kq_ext 1 1 1 _ _ EB); exact EK). assert (NDx: 0<K1 (dfr XA XB)) by (rewrite (Kq_ext 1 1 1 _ (dfr x y)); [exact g2|intros i Hi; unfold dfr; now rewrite EA,EB]).
 assert (cA: crs XA = crs x) by now apply crs_x4. assert (cB: crs XB = crs y) by now apply crs_x4.
 destruct (sgn_ex3 (fun f => nio f XA) (crs_n XA RA ltac:(rewrite cA; exact cx))) as [sg [Ps Sg]].
 exists XA,XB,ep,ref,sg. repeat (split; [first [assumption|exact KA]|]). split. apply prod_nio with (XA := XA); auto. rewrite cA,cB. exact Cxy. split; auto. Qed.
Lemma mot3_x4 x x' y y' ep e f g w1 w2 : ext4 x x' -> ext4 y y' -> mot3 x y ep e f g w1 w2 -> mot3 x' y' ep e f g w1 w2.
Proof. intros H K. assert (A1: forall k, T1_ k x = T1_ k x' /\ T2_ k x = T2_ k x') by (intros [|[|k]]; cbn [T1_ T2_]; rewrite !H by lia; auto). assert (A2: forall k, T1_ k y = T1_ k y' /\ T2_ k y = T2_ k y') by (intros [|[|k]]; cbn [T1_ T2_]; rewrite !K by lia; auto).
 assert (A3: forall k, T1_ k (Dd x y) = T1_ k (Dd x' y') /\ T2_ k (Dd x y) = T2_ k (Dd x' y')) by (intros [|[|k]]; cbn [T1_ T2_]; unfold Dd; rewrite !H,!K by lia; auto). assert (A4: K1 x = K1 x') by now apply Kq_ext.
 unfold mot3,chg. destruct (A1 e) as [-> ->]. destruct (A1 f) as [-> ->]. destruct (A2 f) as [-> ->]. destruct (A2 g) as [-> ->]. destruct (A3 e) as [-> ->]. destruct (A3 f) as [-> ->]. destruct (A3 g) as [-> ->]. rewrite A4. auto. Qed.
Lemma ext4_s (x y:vec) : ext4 x y -> ext4 y x. Proof. intros H i Hi. symmetry. now apply H. Qed.
(* chaque etoile prise seule : pas de raccourci « e, une autre, e » *)
Definition ferme1 (x y:nat->R) := forall ep, ep*ep = 1 -> 0<ep*aire x y -> forall e f, (e<3)%nat -> (f<3)%nat -> e<>f -> exists w1 w2, mot3 x y ep e f e w1 w2.
Theorem coeurV3 x y : 0<K1 x -> K1 y = K1 x -> crs x*crs y<0 -> gene x y -> ferme1 x y -> forall eps0, 0<eps0 -> Mvt x y eps0.
Proof. intros Kx EK Cxy Gn Fe eps0 e0. destruct (releves x y Kx EK Cxy Gn) as [XA [XB [ep [ref [sg [RA [RB [ep2 [epa [EKK [NDx [Rf [Ef [CA [XiA [CB [XiB [EA [EB [Ps [Sg [Pt [epx KA]]]]]]]]]]]]]]]]]]]]]]].
 assert (Cl: forall a b, (a<3)%nat -> (b<3)%nat -> b<>a -> cal3 XA XB ep a b). { intros a b Ha Hb N. destruct (Fe ep ep2 epx a b Ha Hb (not_eq_sym N)) as [w1 [w2 P]]. apply (mot3_x4 _ XA _ XB) in P; try now apply ext4_s. destruct (cal3G XA XB ep a b a w1 w2 ltac:(lra) Ha Hb Ha (not_eq_sym N) N P) as [V1 [V2 [k1 [k2 [j1 [j2 j3]]]]]]. exists V1,V2. split; auto. split; [lra|]. auto. }
 set (t := fun k => sg k*nio k XB). assert (Nt: forall k, (k<3)%nat -> t k<>0) by (apply (Base30.t3 (fun k => t k<>0)); intro E; unfold t in E; rewrite E in Pt; lra).
 (* le bon releve : meme motif que le depart, au signe pres *)
 assert (Zx: exists kz sz Zs, (kz<3)%nat /\ bon XA XB ref kz sz /\ relS Zs /\ ext4 Zs XB /\ (forall k, (k<3)%nat -> k<>kz -> 0<dt k ref Zs) /\ ~Gz ref kz sz Zs /\ forall k, (k<3)%nat -> 0< -sg k*nio k Zs).
 { destruct (motifs3 t Nt Pt) as [H|[g [Hg H]]].
   - destruct (traverse XA XB ep epa ref Rf Ef 0%nat ltac:(lia)) as [sz Bz]. exists 0%nat,sz,(neg XB). split; [lia|]. split; auto. split; [now apply neg_relS|]. split. intros i Hi. now apply neg_4. split. intros k Hk _. rewrite neg_dt by auto. auto. split.
     + intros [[_ C2]|[C1 _]]. rewrite neg_xi in C2. lra. pose proof (C1 0%nat ltac:(lia)) as c. rewrite gm_dt,Nat.eqb_refl,neg_dt in c by lia. pose proof (CB 0%nat ltac:(lia)). lra.
     + intros k Hk. rewrite neg_nio by auto. pose proof (H k Hk) as h. unfold t in h. lra.
   - set (kz := (2-g)%nat). assert (Hkz: (kz<3)%nat) by (unfold kz; lia). destruct (traverse XA XB ep epa ref Rf Ef kz Hkz) as [sz Bz]. assert (s2: sz*sz = 1) by apply Bz. assert (s2': (-sz)*(-sz) = 1) by lra. exists kz,sz,(gm kz (-sz) XB). split; auto. split; auto. split; [now apply gm_relS|]. split. intros i Hi. now apply gm_4. split; [|split].
     + intros k Hk N. rewrite gm_dt by auto. rewrite (proj2 (Nat.eqb_neq kz k)) by auto. auto.
     + intros [[C1 _]|[_ C2]]. pose proof (C1 kz Hkz) as c. rewrite gm_dt,Nat.eqb_refl in c by auto. pose proof (CB kz Hkz). lra. rewrite gm_gm_neg in C2 by auto. lra.
     + intros k Hk. rewrite nio_gm by auto. pose proof (H k Hk) as h. unfold flip,t in h. unfold eps,kz. destruct (Nat.eqb_spec g k) as [E|E]. subst k. replace (2-g+g)%nat with 2%nat by lia. rewrite Nat.eqb_refl. lra. rewrite (proj2 (Nat.eqb_neq (2-g+k) 2)) by lia. lra. }
 destruct Zx as [kz [sz [Zs [Hkz [Bz [RZ [EZ [Cz [NG Mz]]]]]]]]].
 assert (X12: exists x1 x2, (x1<3)%nat /\ (x2<3)%nat /\ kz<>x1 /\ kz<>x2 /\ x1<>x2). { destruct kz as [|[|[|kz]]]; [exists 1%nat,2%nat|exists 0%nat,2%nat|exists 0%nat,1%nat|lia]; repeat split; lia. } destruct X12 as [x1 [x2 [Hx1 [Hx2 [n1 [n2 n3]]]]]].
 assert (EV: forall n dl f A B T S, 0<n -> 0<dl -> MiS (K1 XA) (echS n XA) (echS n Zs) dl f A B T S -> exists t1 t3, 0<=t1<=t3 /\ t3<=T /\ Evene31.Ev XA XB ep (f t1) /\ Evene31.Ev XA XB ep (f t3) /\ 4*n*K1 XA+((S t1+Q1 (f t1) XA)-(S 0+Q1 (f 0) XA))+((S T-Q1 (f T) XB)-(S t3-Q1 (f t3) XB))<=S T-S 0).
 { intros n dl f A B T S n0 d0 HM. refine (Trois33.evenement XA XB ep RA epa ref Rf Ef kz x1 x2 sz Hkz Hx1 Hx2 n1 n2 n3 Bz _ CA XiA Zs EZ EKK (Cz x1 Hx1 (not_eq_sym n1)) (Cz x2 Hx2 (not_eq_sym n2)) NG n dl f A B T S n0 d0 HM). intros a [-> | ->] b Hb N; auto. }
 destruct compa as [M [M0 CO]]. destruct (coeur1 XA XB ep RA RB epa EKK NDx ref Rf Ef CA CB sg (fun k => -sg k) False M M0 (CO sg Ps) Sg Zs) with (eps := eps0) as [F [E [lm [lp [G Hl]]]]]; auto.
 exists F,E,lm,lp. split; auto. intros i Hi. destruct (Hl i Hi) as [[q1 q2] q3]. split; auto. rewrite EA in q1 by auto. rewrite EZ,EB in q2 by auto. auto. Qed.
(* les trois racines changent *)
Definition ferme3 (x y:nat->R) := forall ep, ep*ep = 1 -> 0<ep*aire x y -> forall e f g, (e<3)%nat -> (f<3)%nat -> (g<3)%nat -> e<>f -> f<>g -> e<>g -> long3 x y ep e f g.
Theorem coeurV4 x y : 0<K1 x -> K1 y = K1 x -> crs x*crs y<0 -> gene x y -> ferme3 x y -> forall eps0, 0<eps0 -> Mvt x y eps0.
Proof. intros Kx EK Cxy Gn Fe eps0 e0. destruct (releves x y Kx EK Cxy Gn) as [XA [XB [ep [ref [sg [RA [RB [ep2 [epa [EKK [NDx [Rf [Ef [CA [XiA [CB [XiB [EA [EB [Ps [Sg [Pt [epx KA]]]]]]]]]]]]]]]]]]]]]]].
 assert (Lo: forall e f g, (e<3)%nat -> (f<3)%nat -> (g<3)%nat -> e<>f -> f<>g -> e<>g -> long3 XA XB ep e f g).
 { intros e f g He Hf Hg a b c. destruct (Fe ep ep2 epx e f g He Hf Hg a b c) as [P|[P|[P|[w1 [w2 P]]]]]; [left|right; left|right; right; left|right; right; right; exists w1,w2]; [| | |apply (mot3_x4 _ XA _ XB) in P; auto; now apply ext4_s]; rewrite (cro_x4 _ _ XA x XB y EA EB),KA; exact P. }
 assert (o2: 1*1 = 1) by ring. set (Zs := gm 0 1 (gm 1 1 (gm 2 1 XB))). assert (RZ: relS Zs) by (apply gm_relS; [lia|auto|]; apply gm_relS; [lia|auto|]; now apply gm_relS; [lia| |]). assert (EZ: ext4 Zs XB) by (intros i Hi; unfold Zs; rewrite !gm_4 by auto; reflexivity).
 assert (DZ: forall k, (k<3)%nat -> dt k ref Zs<0). { intros k Hk. pose proof (CB k Hk) as c. unfold Zs. rewrite !gm_dt by lia. destruct k as [|[|[|k]]]; [| | |lia]; cbn [Nat.eqb]; lra. }
 assert (NZ: forall k, (k<3)%nat -> nio k Zs = nio k XB). { intros k Hk. unfold Zs. rewrite !nio_gm by (lia||auto). destruct k as [|[|[|k]]]; [| | |lia]; unfold eps; cbn [Nat.add Nat.eqb]; ring. }
 pose proof (evt4 XA XB ep RA epa EKK ref Rf Ef CA Zs EZ DZ Lo) as EV1.
 assert (EN: ext4 (neg Zs) XB) by (intros i Hi; rewrite neg_4 by auto; now apply EZ).
 pose proof (evt4 XA XB ep RA epa EKK ref Rf Ef CA (neg Zs) EN ltac:(intros k Hk; rewrite neg_dt by auto; now apply DZ) Lo) as EV2.
 set (t := fun k => sg k*nio k XB). assert (Nt: forall k, (k<3)%nat -> t k<>0) by (apply (Base30.t3 (fun k => t k<>0)); intro E; unfold t in E; rewrite E in Pt; lra).
 assert (Fin: Mvt XA Zs eps0).
 { destruct (motifs3 t Nt Pt) as [H|[g [Hg H]]].
   - destruct compa as [M [M0 CO]]. apply (coeur1 XA XB ep RA RB epa EKK NDx ref Rf Ef CA CB sg (fun k => -sg k) False M M0 (CO sg Ps) Sg Zs); auto. intros k Hk. rewrite NZ by auto. pose proof (H k Hk) as h. unfold t in h. lra.
   - destruct (compv g Hg) as [M [M0 CO]]. apply (coeur2 XA XB ep RA RB epa EKK NDx ref Rf Ef CA CB sg (flip g sg) True M M0 (CO sg Ps) Sg Zs); auto. intros k Hk. rewrite NZ by auto. pose proof (H k Hk) as h. unfold t in h. rewrite flip_s in h |- *. rewrite Rmult_assoc. exact h. }
 destruct Fin as [F [E [lm [lp [G Hl]]]]]. exists F,E,lm,lp. split; auto. intros i Hi. destruct (Hl i Hi) as [[q1 q2] q3]. split; auto. rewrite EA in q1 by auto. rewrite EZ,EB in q2 by auto. auto. Qed.
