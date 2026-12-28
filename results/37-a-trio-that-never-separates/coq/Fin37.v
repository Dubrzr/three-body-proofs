(* Assemblage final : des tests numeriques a l'enonce lisible. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality ClassicalChoice. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Long2 Orb2 Geo2 Nomb2 Exist2 Dep2 Etats2 Inv2 Rel2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pas3b Pas3ok Chaine3 Verif3 Fin3 Serie Alg Subst Subst2 Etat Kam1 Kam2 An Germ FlotA FlotB Racine Norm NormB Fin4 Kamap Juge Reel Arr Arr2 Arr3 Depart3 Vol Temps Carte4 Carte5 Carte6 Simi Semb Zero Arcm Demi Chemin Aire Enonce Statement15 Iner2. Import ListNotations. Open Scope R_scope.
(* un mouvement translate est un mouvement *)
Definition tl_ (q:motion) (gx gy:R) : motion := Mv (fun t => x1 q t+gx) (fun t => y1 q t+gy) (fun t => x2 q t+gx) (fun t => y2 q t+gy) (fun t => x3 q t+gx) (fun t => y3 q t+gy) (vx1 q) (vy1 q) (vx2 q) (vy2 q) (vx3 q) (vy3 q).
Lemma tl_D q gx gy t : D12 (tl_ q gx gy) t = D12 q t /\ D13 (tl_ q gx gy) t = D13 q t /\ D23 (tl_ q gx gy) t = D23 q t.
Proof. unfold D12,D13,D23,dist. cbn [x1 y1 x2 y2 x3 y3 tl_]. repeat split; f_equal; ring. Qed.
Lemma acc_tl m m' x x' x'' g d d' : acc m m' (x+g) (x'+g) (x''+g) d d' = acc m m' x x' x'' d d'. Proof. unfold acc. replace (x+g-(x'+g)) with (x-x') by ring. replace (x+g-(x''+g)) with (x-x'') by ring. reflexivity. Qed.
Lemma ds_ (f:R->R) g t l : is_derive f t l -> is_derive (fun t => f t+g) t l.
Proof. intro K. eapply dval; [apply (dadd f (fun _ => g)); [exact K|apply dcst]|ring]. Qed.
Lemma acc_d m m' x x' x'' g d d' e e' : d = e -> d' = e' -> acc m m' x x' x'' d d' = acc m m' (x+g) (x'+g) (x''+g) e e'. Proof. intros -> ->. symmetry. apply acc_tl. Qed.
Lemma tl_N m1 m2 m3 q gx gy t : newton m1 m2 m3 q t -> newton m1 m2 m3 (tl_ q gx gy) t.
Proof. intro N. destruct N as [c1 c2 c3 v1 v2 v3 v4 v5 v6 w1 w2 w3 w4 w5 w6]. destruct (tl_D q gx gy t) as [d1 [d2 d3]]. symmetry in d1,d2,d3. constructor.
 - rewrite <- d1. exact c1. - rewrite <- d2. exact c2. - rewrite <- d3. exact c3.
 - exact (ds_ (x1 q) gx t _ v1). - exact (ds_ (y1 q) gy t _ v2). - exact (ds_ (x2 q) gx t _ v3). - exact (ds_ (y2 q) gy t _ v4). - exact (ds_ (x3 q) gx t _ v5). - exact (ds_ (y3 q) gy t _ v6).
 - exact (dval (vx1 q) t _ _ w1 (acc_d _ _ _ _ _ gx _ _ _ _ d1 d2)). - exact (dval (vy1 q) t _ _ w2 (acc_d _ _ _ _ _ gy _ _ _ _ d1 d2)). - exact (dval (vx2 q) t _ _ w3 (acc_d _ _ _ _ _ gx _ _ _ _ d1 d3)). - exact (dval (vy2 q) t _ _ w4 (acc_d _ _ _ _ _ gy _ _ _ _ d1 d3)).
 - exact (dval (vx3 q) t _ _ w5 (acc_d _ _ _ _ _ gx _ _ _ _ d2 d3)). - exact (dval (vy3 q) t _ _ w6 (acc_d _ _ _ _ _ gy _ _ _ _ d2 d3)). Qed.
Lemma dist_b x y M : Rabs x<=M -> Rabs y<=M -> sqrt (x^2+y^2)<=2*M.
Proof. intros H K. pose proof (Rabs_pos x). apply Rle_trans with (sqrt ((2*M)*(2*M))). apply sqrt_le_1_alt. assert (x^2<=M*M). { replace (x^2) with (Rabs x*Rabs x) by (rewrite <- Rabs_mult; rewrite Rabs_right; [ring|nra]). apply Rmult_le_compat; lra. } assert (y^2<=M*M). { replace (y^2) with (Rabs y*Rabs y) by (rewrite <- Rabs_mult; rewrite Rabs_right; [ring|nra]). pose proof (Rabs_pos y). apply Rmult_le_compat; lra. } nra. rewrite sqrt_square; lra. Qed.
Section H.
Variables (h:R->vec)(M:R)(p:vec)(x:vec). Hypotheses (Sh:forall B, solB h (-B) B)(H0:forall i, (i<11)%nat -> h 0 i = full (st p x) i)(HB:forall t i, (i<11)%nat -> Rabs (h t i)<=M)(N:net (st p x))(Rest:forall i, (4<=i<8)%nat -> st p x i = 0).
Theorem reste_ensemble : stays_together (p 2%nat) (4*Rabs M+1) (-st p x 0%nat) (-st p x 1%nat).
Proof. assert (SQ: forall A B, solB h A B). { intros A B. pose proof (Rabs_pos A). pose proof (Rabs_pos B). pose proof (Rle_abs B). pose proof (Rle_abs (-A)) as k. rewrite Rabs_Ropp in k. apply (solB_inc h (-(Rabs A+Rabs B)) (Rabs A+Rabs B)); try lra. apply Sh. }
 assert (B0: bonG (h 0)). { destruct (full_bon _ N) as [b1 [b2 b3]]. unfold bonG,r3,r2,r1,X1,Y1 in *. rewrite !H0 by lia. auto. }
 set (gx := -x1 (mv h) 0). set (gy := -y1 (mv h) 0). exists (tl_ (mv h) gx gy). split; [|split; [|split; [|split; [|split]]]].
 - intro t. apply tl_N. now apply newton_mv.
 - unfold at_rest. cbn [vx1 vy1 vx2 vy2 vx3 vy3 tl_ mv]. unfold lc. rewrite !H0 by lia. rewrite !full_lt by lia. rewrite !Rest by lia. repeat split; ring.
 - cbn [x1 y1 tl_]. unfold gx,gy. split; ring.
 - cbn [x2 y2 tl_]. unfold gx,gy. cbn [x1 y1 x2 y2 mv]. unfold lc. rewrite !H0 by lia. rewrite !full_lt by lia. change (st p x 2%nat) with (p 2%nat). change (st p x 3%nat) with 0. split; field.
 - cbn [x3 y3 tl_]. unfold gx,gy. cbn [x1 y1 x3 y3 mv]. unfold lc. rewrite !H0 by lia. rewrite !full_lt by lia. split; field.
 - intro t. destruct (tl_D (mv h) gx gy t) as [-> [-> ->]]. destruct (dists h SQ B0 t) as [[p12 e12] [[p13 e13] [p23 e23]]]. pose proof (Bt h SQ B0 t) as [[b8 _] [[b9 _] [b10 _]]]. set (Rm := 4*Rabs M+1). pose proof (Rabs_pos M) as m0. pose proof (Rle_abs M) as m1.
   assert (L: forall g, 0<g -> Rabs g<=M -> /Rm<=/g). { intros g g0 Hg. apply Rinv_le_contravar; auto. rewrite Rabs_right in Hg by lra. unfold Rm. lra. }
   assert (U: forall i, (i<11)%nat -> Rabs (h t i)<=Rabs M) by (intros i Hi; eapply Rle_trans; [now apply HB|exact m1]).
   split; [|split]; split.
   + rewrite e12. apply L; [exact b9|apply HB; lia]. + unfold D12,dist. eapply Rle_trans; [apply (dist_b _ _ (2*Rabs M))|unfold Rm; lra]; cbn [x1 y1 x2 y2 mv]; unfold lc.
     replace (3/7*h t 0%nat+-12/35*h t 2%nat-(3/7*h t 0%nat+23/35*h t 2%nat)) with (-h t 2%nat) by field. rewrite Rabs_Ropp. pose proof (U 2%nat ltac:(lia)). lra. replace (3/7*h t 1%nat+-12/35*h t 3%nat-(3/7*h t 1%nat+23/35*h t 3%nat)) with (-h t 3%nat) by field. rewrite Rabs_Ropp. pose proof (U 3%nat ltac:(lia)). lra.
   + rewrite e13. apply L; [exact b8|apply HB; lia]. + unfold D13,dist. eapply Rle_trans; [apply (dist_b _ _ (2*Rabs M))|unfold Rm; lra]; cbn [x1 y1 x3 y3 mv]; unfold lc.
     replace (3/7*h t 0%nat+-12/35*h t 2%nat-(-4/7*h t 0%nat+-12/35*h t 2%nat)) with (h t 0%nat) by field. pose proof (U 0%nat ltac:(lia)). lra. replace (3/7*h t 1%nat+-12/35*h t 3%nat-(-4/7*h t 1%nat+-12/35*h t 3%nat)) with (h t 1%nat) by field. pose proof (U 1%nat ltac:(lia)). lra.
   + rewrite e23. apply L; [exact b10|apply HB; lia]. + unfold D23,dist. eapply Rle_trans; [apply (dist_b _ _ (2*Rabs M))|unfold Rm; lra]; cbn [x2 y2 x3 y3 mv]; unfold lc.
     replace (3/7*h t 0%nat+23/35*h t 2%nat-(-4/7*h t 0%nat+-12/35*h t 2%nat)) with (h t 0%nat+h t 2%nat) by field. eapply Rle_trans; [apply Rabs_triang|]. pose proof (U 0%nat ltac:(lia)). pose proof (U 2%nat ltac:(lia)). lra.
     replace (3/7*h t 1%nat+23/35*h t 3%nat-(-4/7*h t 1%nat+-12/35*h t 3%nat)) with (h t 1%nat+h t 3%nat) by field. eapply Rle_trans; [apply Rabs_triang|]. pose proof (U 1%nat ltac:(lia)). pose proof (U 3%nat ltac:(lia)). lra. Qed.
End H.
Lemma m_det : m0 0 0*m0 1 1-m0 0 1*m0 1 0<>0.
Proof. unfold m0. cbn [nth M0]. replace (IZR (-790632625)/2^50*(IZR (-13015282868)/2^50)-IZR (-1203861676)/2^50*(IZR (-2684885344)/2^50)) with ((IZR (-790632625)*IZR (-13015282868)-IZR (-1203861676)*IZR (-2684885344))/(2^50*2^50)) by field.
 rewrite <- !mult_IZR,<- minus_IZR. apply Rmult_integral_contrapositive_currified. apply not_0_IZR. vm_compute. discriminate. apply Rinv_neq_0_compat. apply Rmult_integral_contrapositive_currified; apply pow_nonzero; lra. Qed.
Theorem la_fin (Q:R->vec)(T:R)(p pT:vec)(sF:etat2)(DF:list dirv)(B:list (list bo))(N' K':nat) : orbite etat_0 Q T p pT -> T = duree lpas -> 0<a1f (full pT) -> 23-15*out (full pT) 0%nat<>0 ->
 wf sF -> mene etat_0 sF lpas -> okC etat_0 L20 lpas sF DF -> (forall m, (m<20)%nat -> fin3 N' K' sF (nth m DF D0) = Some (nth m B [])) -> juge (tabV B) = true -> the_statement.
Proof. intros O HTl Ap Nd HW HM HC HB HJ. destruct (arrivee Q T p pT O Ap) as [r [z [y [w [b [eta [e' [r0 [e0 [e1 [Hy [Hy0 [Hb [Hb0 H]]]]]]]]]]]]]].
 destruct (applique Q T p pT O HTl r z y w b eta e' r0 e0 e1 Hb Hb0 H sF DF B N' K' HW HM HC HB HJ) as [v [e [rho [rho0 [B1 [B2 HA]]]]]].
 assert (Nd': 23-15*out (b z0) 0%nat<>0). { rewrite (out_ext (b z0) (full pT) 0). exact Nd. intros i Hi. rewrite Hb0 by lia. unfold bas. now apply wi_lt. }
 destruct (chemin Q T p pT O Ap r z y w b eta e' r0 e0 e1 Hy Hy0 Hb Hb0 H Nd' v e B1 B2) as [eps0 [Mf [ep0 HC']]].
 destruct (bili_b _ B1) as [K1 [q1 [K1p [q1p [LP BP]]]]]. destruct (net_loc Q T p pT O) as [rn [rn0 HN]]. assert (qk: 0<rn/K1) by (apply Rdiv_lt_0_compat; auto).
 set (eps := Rmin (Rmin rho eps0) (Rmin q1 (rn/K1))). assert (le_: eps<=rho /\ eps<=eps0 /\ eps<=q1 /\ eps<=rn/K1). { unfold eps. pose proof (Rmin_l (Rmin rho eps0) (Rmin q1 (rn/K1))). pose proof (Rmin_r (Rmin rho eps0) (Rmin q1 (rn/K1))). pose proof (Rmin_l rho eps0). pose proof (Rmin_r rho eps0). pose proof (Rmin_l q1 (rn/K1)). pose proof (Rmin_r q1 (rn/K1)). repeat split; lra. }
 assert (ep: 0<eps) by (unfold eps; repeat apply Rmin_glb_lt; auto). destruct le_ as [l1 [l2 [l3 l4]]]. destruct (HA eps ltac:(lra)) as [c [c0 Hc]]. destruct (lin2 _ _ _ _ m_det) as [K2 [K2p HL]].
 set (A := reste (Pe v (Pp b) e) eps) in *. set (pos := fun zz_:R*R => (-st p (Phie v e (repos zz_)) 0%nat,-st p (Phie v e (repos zz_)) 1%nat)). set (Good := fun u:R*R => stays_together (p 2%nat) (4*Rabs Mf+1) (fst u) (snd u)).
 assert (AB_: forall zz_, A zz_ -> b4 (repos zz_) eps). { intros zz_ [Y [Y0 HY]] i Hi. rewrite <- Y0. exact (proj1 (HY 0%nat i Hi)). }
 assert (P0: forall zz_ i, (2<=i<4)%nat -> Phie v e (repos zz_) i = 0). { intros zz_ i Hi. assert (E: mir (Phie v e (repos zz_)) = Phie v e (repos zz_)). { rewrite <- Phie_mir. f_equal. apply functional_extensionality. intro k. unfold mir. destruct k as [|[|k]]; unfold sig,repos; cbn [Nat.ltb Nat.leb]; ring. } apply (f_equal (fun f => f i)) in E. unfold mir in E. destruct i as [|[|[|[|i]]]]; try lia; unfold sig in E; cbn [Nat.ltb Nat.leb] in E; lra. }
 assert (KK: 0<K1*K2) by now apply Rmult_lt_0_compat.
 exists (p 2%nat),(4*Rabs Mf+1),(c/(16*(K1*K2*(K1*K2)))). split. apply Rdiv_lt_0_compat; auto. assert (0<K1*K2*(K1*K2)) by now apply Rmult_lt_0_compat. lra. split. pose proof (Rabs_pos Mf). lra.
 intros cx cy hh t [C1 C2] Ht. apply (aire_lip A Good pos (K1*K2) c KK) with (Cv := fun n => (cx n,cy n,hh n)); auto.
 - intros zz_ Hz. unfold Good,pos. cbn [fst snd]. destruct (HC' zz_ eps ltac:(lra) Hz) as [h [Sh [H0 HB']]]. pose proof (AB_ zz_ Hz) as BZ.
   assert (BV: bv (Phie v e (repos zz_)) rn). { intro i. destruct (Nat.lt_ge_cases i 4) as [hi|hi]. eapply Rle_trans; [apply (BP (repos zz_) eps); auto; lra|]. apply Rle_trans with (K1*(rn/K1)). apply Rmult_le_compat_l; lra. right. field. lra. rewrite Phie_4 by auto. rewrite Rabs_R0. lra. }
   apply (reste_ensemble h Mf p (Phie v e (repos zz_)) Sh H0 HB' (HN _ BV)). intros i Hi. unfold st,depE,Eo. cas i 8%nat; try lia; rewrite ?(P0 zz_ 2%nat),?(P0 zz_ 3%nat) by lia; unfold m0; cbn [nth M0]; field.
 - intros zz_ zz' d Hz Hz' d0 [D1_ D2_]. unfold pos in D1_,D2_. cbn [fst snd] in D1_,D2_. pose proof (AB_ zz_ Hz) as BZ. pose proof (AB_ zz' Hz') as BZ'. set (X := Phie v e (repos zz_)) in *. set (X' := Phie v e (repos zz')) in *.
   assert (Ed: forall k, (k<2)%nat -> -st p X k--st p X' k = -(m0 k 0*(X 0%nat-X' 0%nat)+m0 k 1*(X 1%nat-X' 1%nat))). { intros k Hk. unfold st,depE,Eo. destruct k as [|[|k]]; try lia; unfold X,X'; rewrite !(P0 _ 2%nat),!(P0 _ 3%nat) by lia; ring. }
   rewrite Ed,Rabs_Ropp in D1_,D2_ by lia. destruct (proj2 (HL (X 0%nat-X' 0%nat) (X 1%nat-X' 1%nat) d d0) D1_ D2_) as [e0' e1'].
   assert (EX: e4 (K2*d) X X'). { intros i Hi. destruct i as [|[|[|[|i]]]]; try lia; auto; unfold X,X'; rewrite !P0 by lia; rewrite Rminus_diag_eq by reflexivity; rewrite Rabs_R0; apply Rmult_le_pos; lra. }
   assert (QQ: e4 (K1*(K2*d)) (repos zz_) (repos zz')). { apply (LP (repos zz_) (repos zz') (K2*d)); auto. now apply (b4_le _ eps). now apply (b4_le _ eps). apply Rmult_le_pos; lra. } unfold pr2. rewrite Rmult_assoc. split. exact (QQ 0%nat ltac:(lia)). exact (QQ 1%nat ltac:(lia)).
 - split. exact C1. intros [ux uy] Hu. destruct (C2 ux uy Hu) as [n Hn]. exists n. exact Hn. Qed.
Print Assumptions la_fin.
