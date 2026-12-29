(* La question 5, des tests numeriques a l'enonce lisible. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality ClassicalChoice. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Long2 Orb2 Geo2 Nomb2 Exist2 Dep2 Etats2 Inv2 Rel2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pas3b Pas3ok Chaine3 Verif3 Fin3 Serie Alg Subst Subst2 Etat Kam1 Kam2 An Germ FlotA FlotB Racine Norm NormB Fin4 Kamap Juge Reel Arr Arr2 Arr3 Depart3 Vol Temps Carte4 Carte5 Carte6 Simi Semb Zero Arcm Demi Chemin Aire Enonce Statement15 Iner2. 
Require Import Fin37 Kam5 App5 Chemin5 Enonce39 Dernier. Import ListNotations. Open Scope R_scope.
(* unite de longueur a (de signe quelconque : demi-tour si a < 0), et l'unite de temps qui va avec *)
Definition sc_ (q:motion) (a mu:R) : motion := Mv (fun t => x1 q (mu*t)/a) (fun t => y1 q (mu*t)/a) (fun t => x2 q (mu*t)/a) (fun t => y2 q (mu*t)/a) (fun t => x3 q (mu*t)/a) (fun t => y3 q (mu*t)/a)
 (fun t => mu/a*vx1 q (mu*t)) (fun t => mu/a*vy1 q (mu*t)) (fun t => mu/a*vx2 q (mu*t)) (fun t => mu/a*vy2 q (mu*t)) (fun t => mu/a*vx3 q (mu*t)) (fun t => mu/a*vy3 q (mu*t)).
Lemma dist_sc a x y x' y' : a<>0 -> dist (x/a) (y/a) (x'/a) (y'/a) = dist x y x' y'/Rabs a.
Proof. intro A. unfold dist. pose proof (Rabs_pos_lt a A) as P. apply Rmult_eq_reg_r with (Rabs a); [|lra]. unfold Rdiv at 5. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. rewrite <- (sqrt_Rsqr_abs a). rewrite <- sqrt_mult_alt by (apply Rplus_le_le_0_compat; apply pow2_ge_0). f_equal. unfold Rsqr. field. auto. Qed.
Lemma sc_acc a mu m m' x x' x'' d d' : a<>0 -> d<>0 -> d'<>0 -> mu*mu = Rabs a^3 -> mu/a*(mu*acc m m' x x' x'' d d') = acc m m' (x/a) (x'/a) (x''/a) (d/Rabs a) (d'/Rabs a).
Proof. intros A D D' E. pose proof (Rabs_pos_lt a A) as P. replace (mu/a*(mu*acc m m' x x' x'' d d')) with (mu*mu/a*acc m m' x x' x'' d d') by (field; auto). rewrite E. unfold acc. field. repeat split; auto; lra. Qed.
Lemma dsx (f:R->R) a mu t l : a<>0 -> is_derive f (mu*t) l -> is_derive (fun t => f (mu*t)/a) t (mu/a*l).
Proof. intros A D. eapply dval; [apply (is_derive_ext (fun t => /a*f (mu*t))); [intro; unfold Rdiv; apply Rmult_comm|]; apply (is_derive_scal (fun t => f (mu*t))); apply (is_derive_comp f (fun t => mu*t)); [exact D|auto_derive; auto; reflexivity]|]. change (/a*(mu*1*l) = mu/a*l). field. auto. Qed.
Lemma dsv (f:R->R) k mu t l : is_derive f (mu*t) l -> is_derive (fun t => k*f (mu*t)) t (k*(mu*l)).
Proof. intros D. eapply dval; [apply (is_derive_scal (fun t => f (mu*t))); apply (is_derive_comp f (fun t => mu*t)); [exact D|auto_derive; auto; reflexivity]|]. change (k*(mu*1*l) = k*(mu*l)). ring. Qed.
Lemma sc_N m1 m2 m3 q a mu t : a<>0 -> mu*mu = Rabs a^3 -> newton m1 m2 m3 q (mu*t) -> newton m1 m2 m3 (sc_ q a mu) t.
Proof. intros A E [c1 c2 c3 v1 v2 v3 v4 v5 v6 w1 w2 w3 w4 w5 w6]. pose proof (Rabs_pos_lt a A) as P.
 assert (d1: D12 (sc_ q a mu) t = D12 q (mu*t)/Rabs a) by (apply dist_sc; auto). assert (d2: D13 (sc_ q a mu) t = D13 q (mu*t)/Rabs a) by (apply dist_sc; auto). assert (d3: D23 (sc_ q a mu) t = D23 q (mu*t)/Rabs a) by (apply dist_sc; auto).
 constructor; rewrite ?d1,?d2,?d3; try (apply Rdiv_lt_0_compat; auto); try (cbn [x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3 sc_]; apply dsx; auto; fail).
 all: cbn [x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3 sc_]; rewrite <- (sc_acc a mu) by (auto; lra); apply dsv; auto. Qed.
Section H.
Variables (h:R->vec)(p x:vec)(D:R). Hypotheses (Sh:forall B, solB h (-B) B)(H0:forall i, (i<11)%nat -> h 0 i = full (st p x) i)(N:net (st p x))(Rest:forall i, (4<=i<8)%nat -> st p x i = 0)(D0:0<D)(HD:forall i, (i<11)%nat -> h D i = trv (h D) i)(P2:p 2%nat<>0).
Lemma SQ A B : solB h A B. Proof. pose proof (Rabs_pos A). pose proof (Rabs_pos B). pose proof (Rle_abs B). pose proof (Rle_abs (-A)) as k. rewrite Rabs_Ropp in k. apply (solB_inc h (-(Rabs A+Rabs B)) (Rabs A+Rabs B)); try lra. apply Sh. Qed.
Lemma sym0 t i : (i<11)%nat -> h (-t) i = trv (h t) i.
Proof. intro Hi. set (B := Rabs t+1). pose proof (Rabs_pos t). assert (Ht: -B<t<B) by (unfold B; pose proof (Rle_abs t); pose proof (Rle_abs (-t)) as k; rewrite Rabs_Ropp in k; lra).
 assert (E: forall k, (k<11)%nat -> trv (h (-t)) k = h t k).
 { intros k Hk. assert (K: solB (fun t => trv (h (-t))) (-B) B). { pose proof (solB_trv h (-B) B (SQ _ _)) as K. rewrite Ropp_involutive in K. exact K. }
   refine (uniB (fun t => trv (h (-t))) h (-B) B 0 K (SQ _ _) _ _ t Ht k Hk). lra. intros k' Hk'. rewrite Ropp_0. rewrite (trv_ext (h 0) (full (st p x)) k' H0 Hk'). rewrite H0 by auto. cas k' 11%nat; try lia; cbn [trv]; auto; rewrite full_lt by lia; rewrite Rest by lia; ring. }
 rewrite <- (trv_trv (h (-t)) i). apply trv_ext; auto. Qed.
Lemma symD t i : (i<11)%nat -> trv (h (2*D-t)) i = h t i.
Proof. intro Hi. set (B := Rabs t+D+1). pose proof (Rabs_pos t). assert (Ht: -B<t<B) by (unfold B; pose proof (Rle_abs t); pose proof (Rle_abs (-t)) as k; rewrite Rabs_Ropp in k; lra).
 assert (K: solB (fun t => trv (h (2*D-t))) (-B) B). { pose proof (solB_trv _ _ _ (solB_dec h (2*D) (-B+2*D) (B+2*D) (SQ _ _))) as K. replace (-(B+2*D-2*D)) with (-B) in K by ring. replace (-(-B+2*D-2*D)) with B in K by ring. intros u Hu k Hk. specialize (K u Hu k Hk). cbv beta in K. replace (2*D-u) with (-u+2*D) by ring. eapply is_derive_ext; [|exact K]. intro u'. cbv beta. do 2 f_equal. ring. }
 refine (uniB (fun t => trv (h (2*D-t))) h (-B) B D K (SQ _ _) _ _ t Ht i Hi). unfold B; lra. intros k Hk. replace (2*D-D) with D by ring. symmetry. now apply HD. Qed.
Lemma perh t i : (i<11)%nat -> h (t+2*D) i = h t i.
Proof. intro Hi. assert (A: forall k, (k<11)%nat -> trv (h (t+2*D)) k = trv (h t) k). { intros k Hk. rewrite <- (sym0 t k Hk). rewrite <- (symD (-t) k Hk). f_equal. f_equal. ring. } rewrite <- (trv_trv (h (t+2*D)) i),<- (trv_trv (h t) i). now apply trv_ext. Qed.
Theorem revient : periodic_start (-st p x 0%nat/p 2%nat) (-st p x 1%nat/p 2%nat).
Proof. assert (B0: bonG (h 0)). { destruct (full_bon _ N) as [b1 [b2 b3]]. unfold bonG,r3,r2,r1,X1,Y1 in *. rewrite !H0 by lia. auto. }
 set (a := p 2%nat) in *. pose proof (Rabs_pos_lt a P2) as ap. set (mu := sqrt (Rabs a^3)). assert (a3: 0<Rabs a^3) by now apply pow_lt. assert (m0_: 0<mu) by now apply sqrt_lt_R0. assert (mm_: mu*mu = Rabs a^3) by (apply sqrt_sqrt; lra).
 set (gx := -x1 (mv h) 0). set (gy := -y1 (mv h) 0). set (q1 := tl_ (mv h) gx gy). exists (sc_ q1 a mu),(2*D/mu). split; [apply Rdiv_lt_0_compat; lra|]. split; [|split; [|split; [|split; [|split]]]].
 - intro t. apply sc_N; auto. apply tl_N. apply newton_mv; auto. exact SQ.
 - unfold at_rest. cbn [vx1 vy1 vx2 vy2 vx3 vy3 sc_ q1 tl_ mv]. unfold lc. rewrite Rmult_0_r. rewrite !H0 by lia. rewrite !full_lt by lia. rewrite !Rest by lia. repeat split; ring.
 - cbn [x1 y1 sc_ q1 tl_]. rewrite Rmult_0_r. unfold gx,gy. split; field; auto.
 - cbn [x2 y2 sc_ q1 tl_]. rewrite Rmult_0_r. unfold gx,gy. cbn [x1 y1 x2 y2 mv]. unfold lc. rewrite !H0 by lia. rewrite !full_lt by lia. change (st p x 2%nat) with a. change (st p x 3%nat) with 0. split; field; auto.
 - cbn [x3 y3 sc_ q1 tl_]. rewrite Rmult_0_r. unfold gx,gy. cbn [x1 y1 x3 y3 mv]. unfold lc. rewrite !H0 by lia. rewrite !full_lt by lia. split; field; auto.
 - intro t. assert (E: mu*(t+2*D/mu) = mu*t+2*D) by (field; lra). unfold same_state. cbn [x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3 sc_ q1 tl_ mv]. unfold lc. rewrite E. rewrite !perh by lia. repeat split; reflexivity. Qed.
End H.
Theorem la_fin5 (Q:R->vec)(T:R)(p pT:vec)(sF:etat2)(DF:list dirv)(B:list (list bo))(N' K':nat) : orbite etat_0 Q T p pT -> T = duree lpas -> 0<a1f (full pT) -> 23-15*out (full pT) 0%nat<>0 ->
 wf sF -> mene etat_0 sF lpas -> okC etat_0 L20 lpas sF DF -> (forall m, (m<20)%nat -> fin3 N' K' sF (nth m DF D0) = Some (nth m B [])) -> juge (tabV B) = true -> question_5.
Proof. intros O HTl Ap Nd HW HM HC HB HJ. destruct (arrivee Q T p pT O Ap) as [r [z [y [w [b [eta [e' [r0 [e0 [e1 [Hy [Hy0 [Hb [Hb0 H]]]]]]]]]]]]]].
 destruct (applique5 Q T p pT O HTl r z y w b eta e' r0 e0 e1 Hb Hb0 H sF DF B N' K' HW HM HC HB HJ) as [v [e [rho [rho0 [B1 [B2 HA]]]]]].
 assert (Nd': 23-15*out (b z0) 0%nat<>0). { rewrite (out_ext (b z0) (full pT) 0). exact Nd. intros i Hi. rewrite Hb0 by lia. unfold bas. now apply wi_lt. }
 destruct (chemin5 Q T p pT O Ap r z y w b eta e' r0 e0 e1 Hy Hy0 Hb Hb0 H Nd' v e B1 B2) as [eps0 [Mf [ep0 HC']]].
 destruct (bili_b _ B1) as [K1 [q1 [K1p [q1p [LP BP]]]]]. destruct (net_loc Q T p pT O) as [rn [rn0 HN]]. assert (qk: 0<rn/K1) by (apply Rdiv_lt_0_compat; auto).
 set (eps := Rmin (Rmin rho eps0) (Rmin (q1/2) (rn/K1))). assert (le_: eps<=rho /\ eps<=eps0 /\ eps<=q1/2 /\ eps<=rn/K1). { unfold eps. pose proof (Rmin_l (Rmin rho eps0) (Rmin (q1/2) (rn/K1))). pose proof (Rmin_r (Rmin rho eps0) (Rmin (q1/2) (rn/K1))). pose proof (Rmin_l rho eps0). pose proof (Rmin_r rho eps0). pose proof (Rmin_l (q1/2) (rn/K1)). pose proof (Rmin_r (q1/2) (rn/K1)). repeat split; lra. }
 assert (ep: 0<eps) by (unfold eps; repeat apply Rmin_glb_lt; auto; lra). destruct le_ as [l1 [l2 [l3 l4]]]. destruct (HA eps ltac:(lra)) as [c [c0 Hc]]. destruct (lin2 _ _ _ _ m_det) as [K2 [K2p HL]].
 assert (P2: p 2%nat<0) by apply (oal _ _ _ _ _ O). set (a := p 2%nat) in *. assert (ap: 0<Rabs a) by (apply Rabs_pos_lt; lra).
 set (Ab := perio (Pe v (Pp b) e) eps). set (A := adh Ab) in *. set (X := fun zz_:R*R => Phie v e (repos zz_)). set (pos := fun zz_:R*R => (-st p (X zz_) 0%nat/a,-st p (X zz_) 1%nat/a)). set (Good := fun u:R*R => closure periodic_start (fst u) (snd u)).
 assert (AB_: forall zz_, Ab zz_ -> b4 (repos zz_) eps). { intros zz_ [N_ [Y [_ [Y0 [_ HY]]]]] i Hi. rewrite <- Y0. exact (proj1 (HY 0%nat i Hi)). }
 assert (r2_: forall zz_ zz' d, Rabs (fst zz_-fst zz')<=d -> Rabs (snd zz_-snd zz')<=d -> e4 d (repos zz_) (repos zz')). { intros zz_ zz' d h1 h2 i Hi. destruct i as [|[|i]]; cbn [repos]; auto. rewrite Rminus_eq_0,Rabs_R0. eapply Rle_trans; [apply Rabs_pos|exact h1]. }
 assert (AA_: forall zz_, A zz_ -> b4 (repos zz_) q1). { intros zz_ Hz. destruct (Hz eps ep) as [z' [Pz [h1 h2]]]. pose proof (AB_ z' Pz) as BZ. pose proof (r2_ z' zz_ eps h1 h2) as E4. intros i Hi. specialize (BZ i Hi). specialize (E4 i Hi). replace (repos zz_ i) with (repos z' i-(repos z' i-repos zz_ i)) by ring. eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp. lra. }
 assert (P0: forall zz_ i, (2<=i<4)%nat -> X zz_ i = 0). { intros zz_ i Hi. assert (E: mir (X zz_) = X zz_). { unfold X. rewrite <- Phie_mir. f_equal. apply functional_extensionality. intro k. unfold mir. destruct k as [|[|k]]; unfold Etat.sig,repos; cbn [Nat.ltb Nat.leb]; ring. } apply (f_equal (fun f => f i)) in E. unfold mir in E. destruct i as [|[|[|[|i]]]]; try lia; unfold Etat.sig in E; cbn [Nat.ltb Nat.leb] in E; lra. }
 assert (Ed: forall zz_ zz' k, (k<2)%nat -> -st p (X zz_) k/a--st p (X zz') k/a = -(m0 k 0*(X zz_ 0%nat-X zz' 0%nat)+m0 k 1*(X zz_ 1%nat-X zz' 1%nat))/a).
 { intros zz_ zz' k Hk. unfold st,depE,Eo. destruct k as [|[|k]]; try lia; rewrite !(P0 _ 2%nat),!(P0 _ 3%nat) by lia; field; lra. }
 assert (KK: 0<K1*(K2*Rabs a)) by (apply Rmult_lt_0_compat; auto; now apply Rmult_lt_0_compat). exists (c/(16*(K1*(K2*Rabs a)*(K1*(K2*Rabs a))))). split. apply Rdiv_lt_0_compat; auto. assert (0<K1*(K2*Rabs a)*(K1*(K2*Rabs a))) by now apply Rmult_lt_0_compat. lra.
 intros cx cy hh t [C1 C2] Ht. apply (aire_lip A Good pos (K1*(K2*Rabs a)) c KK) with (Cv := fun n => (cx n,cy n,hh n)); auto.
 - intros zz_ Hz. unfold Good. intros g g0. set (ms := Rabs (m0 0 0)+Rabs (m0 0 1)+(Rabs (m0 1 0)+Rabs (m0 1 1))). assert (ms0: 0<=ms) by (unfold ms; pose proof (Rabs_pos (m0 0 0)); pose proof (Rabs_pos (m0 0 1)); pose proof (Rabs_pos (m0 1 0)); pose proof (Rabs_pos (m0 1 1)); lra).
   set (d := g*Rabs a/(2*(K1*(ms+1)))). assert (kd: 0<2*(K1*(ms+1))) by (repeat apply Rmult_lt_0_compat; lra). assert (d0: 0<d) by (apply Rdiv_lt_0_compat; auto; now apply Rmult_lt_0_compat).
   destruct (Hz d d0) as [z' [Pz [h1 h2]]]. exists (fst (pos z')),(snd (pos z')). split.
   + destruct (HC' z' eps ltac:(lra) Pz) as [h [D [Sh [H0 [_ [D0_ HD]]]]]]. pose proof (AB_ z' Pz) as BZ.
     assert (BV: bv (Phie v e (repos z')) rn). { intro i. destruct (Nat.lt_ge_cases i 4) as [hi|hi]. eapply Rle_trans; [apply (BP (repos z') eps); auto; lra|]. apply Rle_trans with (K1*(rn/K1)). apply Rmult_le_compat_l; lra. right. field. lra. rewrite Phie_4 by auto. rewrite Rabs_R0. lra. }
     unfold pos. cbn [fst snd]. apply (revient h p (X z') D Sh H0 (HN _ BV)); auto; [|fold a; lra]. intros i Hi. unfold st,depE,Eo. cas i 8%nat; try lia; rewrite ?(P0 z' 2%nat),?(P0 z' 3%nat) by lia; unfold m0; cbn [nth M0]; field.
   + assert (BZ1: b4 (repos z') q1) by (intros i Hi; eapply Rle_trans; [apply (AB_ z' Pz i Hi)|lra]). pose proof (proj1 (LP (repos z') (repos zz_) d BZ1 (AA_ zz_ Hz) (Rlt_le _ _ d0)) (r2_ z' zz_ d h1 h2)) as E4. fold (X z') (X zz_) in E4.
     assert (G: forall k, (k<2)%nat -> Rabs (-st p (X z') k/a--st p (X zz_) k/a)<g). { intros k Hk. rewrite Ed by auto. unfold Rdiv. rewrite Rabs_mult,Rabs_Ropp,Rabs_inv. pose proof (E4 0%nat ltac:(lia)) as f0. pose proof (E4 1%nat ltac:(lia)) as f1. assert (kd0: 0<=K1*d) by (apply Rmult_le_pos; lra).
       assert (S_: Rabs (m0 k 0*(X z' 0%nat-X zz_ 0%nat)+m0 k 1*(X z' 1%nat-X zz_ 1%nat))<=ms*(K1*d)). { eapply Rle_trans. apply Rabs_triang. rewrite !Rabs_mult. pose proof (Rabs_pos (m0 k 0)). pose proof (Rabs_pos (m0 k 1)). apply Rle_trans with (Rabs (m0 k 0)*(K1*d)+Rabs (m0 k 1)*(K1*d)). apply Rplus_le_compat; apply Rmult_le_compat_l; auto. rewrite <- Rmult_plus_distr_r. apply Rmult_le_compat_r; auto. unfold ms. pose proof (Rabs_pos (m0 0 0)). pose proof (Rabs_pos (m0 0 1)). pose proof (Rabs_pos (m0 1 0)). pose proof (Rabs_pos (m0 1 1)). destruct k as [|[|k]]; try lia; lra. }
       assert (ia: 0</Rabs a) by now apply Rinv_0_lt_compat. apply Rle_lt_trans with (ms*(K1*d)*/Rabs a). apply Rmult_le_compat_r; lra. replace (ms*(K1*d)*/Rabs a) with (g*(ms/(2*(ms+1)))) by (unfold d; field; repeat split; lra). rewrite <- (Rmult_1_r g) at 2. apply Rmult_lt_compat_l; auto. apply Rmult_lt_reg_r with (2*(ms+1)). lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
     unfold pos. cbn [fst snd]. split; apply G; lia.
 - intros zz_ zz' d Hz Hz' d0 [D1_ D2_]. unfold pos in D1_,D2_. cbn [fst snd] in D1_,D2_. pose proof (AA_ zz_ Hz) as BZ. pose proof (AA_ zz' Hz') as BZ'. rewrite Ed in D1_,D2_ by lia. unfold Rdiv in D1_,D2_. rewrite Rabs_mult,Rabs_Ropp,Rabs_inv in D1_,D2_.
   assert (F: forall u, u*/Rabs a<=d -> u<=d*Rabs a). { intros u Hu. apply Rmult_le_compat_r with (r := Rabs a) in Hu; [|lra]. rewrite Rmult_assoc,Rinv_l in Hu by lra. lra. } apply F in D1_. apply F in D2_. assert (da: 0<=d*Rabs a) by (apply Rmult_le_pos; lra).
   destruct (proj2 (HL (X zz_ 0%nat-X zz' 0%nat) (X zz_ 1%nat-X zz' 1%nat) (d*Rabs a) da) D1_ D2_) as [e0' e1'].
   assert (EX: e4 (K2*(d*Rabs a)) (X zz_) (X zz')). { intros i Hi. destruct i as [|[|[|[|i]]]]; try lia; auto; rewrite !P0 by lia; rewrite Rminus_eq_0,Rabs_R0; apply Rmult_le_pos; lra. }
   assert (QQ: e4 (K1*(K2*(d*Rabs a))) (repos zz_) (repos zz')). { apply (LP (repos zz_) (repos zz') (K2*(d*Rabs a))); auto. apply Rmult_le_pos; lra. } unfold pr2. replace (K1*(K2*Rabs a)*d) with (K1*(K2*(d*Rabs a))) by ring. split. exact (QQ 0%nat ltac:(lia)). exact (QQ 1%nat ltac:(lia)).
 - split. exact C1. intros [ux uy] Hu. destruct (C2 ux uy Hu) as [n Hn]. exists n. exact Hn. Qed.
Theorem tests5 (sF:etat2)(DF:list dirv)(N' K':nat) : (exists Q p pT, orbite etat_0 Q (duree lpas) p pT) -> wf sF -> mene etat_0 sF lpas -> okC etat_0 L20 lpas sF DF ->
 ndb sF = true -> tousS (resB N' K' sF DF) = true -> juge (tabV (BB (resB N' K' sF DF))) = true -> question_5.
Proof. intros [Q [p [pT O]]] W HM HC H1 H2 H3. pose proof (resB_ok N' K' sF DF H2) as HB. apply (la_fin5 Q (duree lpas) p pT sF DF (BB (resB N' K' sF DF)) N' K'); auto.
 - exact (ap_ok Q (duree lpas) p pT sF O eq_refl HM W L20 DF _ N' K' eq_refl HC HB). - exact (nd_ok Q (duree lpas) p pT sF O eq_refl HM W H1). Qed.
Print Assumptions tests5.
