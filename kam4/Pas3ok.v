(* Justesse d'un pas : le developpement d'ordre 3 de l'arrivee en fonction du developpement du depart. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2 Orb2 Geo2 Nomb2 Exist2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pasn Pas3b. Import ListNotations. Open Scope R_scope.
Definition okV (s:etat2) (X:vec) (w:list bo) (n:BigZ.t) := exists v, suit s X v (q n) /\ length w = 8%nat /\ forall i, (i<8)%nat -> inb (v i) (nb i w).
Definition okD (s:etat2) (D:dirv) (X1 X2 X3:vec) := okV s X1 (dw1 D) (dn1 D) /\ okV s X2 (dw2 D) (dn2 D) /\ okV s X3 (dw3 D) (dn3 D).
Lemma okV_add s X w n Y (l:list bo) V : wf s -> okV s X w n -> l = map (fun r => dot P Sc r V) (exm (cC s)) -> length V = 8%nat -> (forall i, (i<8)%nat -> inb (Y i) (nb i V)) -> okV s (fun i => X i+Y i) (map2 (plus Sc) w l) (n+maxv l)%bigZ.
Proof. intros W [v [S [Lw Hw]]] El LV HV. pose proof (EC s W) as [LC RC]. assert (Ll: length l = 8%nat) by (rewrite El,map_length; exact LC).
 assert (Hl: forall i, (i<8)%nat -> inb (ap (mC s) Y i) (nb i l)). { intros i Hi. rewrite El. unfold nb. rewrite (nth_indep _ b0 (dot P Sc [] V)) by (rewrite map_length; lia). rewrite (map_nth (fun r => dot P Sc r V)). apply dot8. now apply RC. now apply rowE_mk. }
 destruct (maxv_ok l (ap (mC s) Y) Ll Hl) as [m0 Hm]. exists (fun i => v i+ap (mC s) Y i). split; [|split].
 - rewrite q_add. apply suit_add; auto. split; auto. split; auto. intros i Hi. rewrite Rminus_diag,Rabs_R0. apply Rmult_le_pos; auto. destruct (w1 s W) as [_ [_ [_ [_ [_ [z0 _]]]]]]. exact z0.
 - rewrite map2_len; lia. - intros i Hi. unfold nb. rewrite (map2_nth _ w l b0 b0) by lia. apply b_plus. now apply Hw. now apply Hl. Qed.
Lemma okV_suit s s' X w n X' : (forall v m, suit s X v m -> suit s' X' v m) -> okV s X w n -> okV s' X' w n. Proof. intros H [v [S Q]]. exists v. split; auto. Qed.
Lemma solJ_c (Z:R->env jt) T : solJ 11 p_base (oo o_base) Z T -> forall k i b, (i<11)%nat -> forall t, 0<=t<=T -> continuous (fun t => jc k (Z t i b)) t.
Proof. intros H k i b Hi t Ht. apply (ex_derive_continuous (V:=R_NormedModule)). eexists. exact (H t i b k Ht Hi). Qed.
Lemma jb_borne (Z:R->env jt) T : 0<=T -> solJ 11 p_base (oo o_base) Z T -> exists M, 0<=M /\ forall t i b, 0<=t<=T -> (i<11)%nat -> jb (Z t i b) M.
Proof. intros T0 S. assert (B: forall k, exists M, 0<=M /\ forall t, 0<=t<=T -> brn 11 (fun i b => jc k (Z t i b)) M). { intro k. apply (majn 11 (fun t i b => jc k (Z t i b))); auto. intros t i b Ht Hi. now apply solJ_c with (T := T). }
 destruct (B 0%nat) as [M0 [m0 H0]]. destruct (B 1%nat) as [M1 [m1 H1]]. destruct (B 2%nat) as [M2 [m2 H2]]. destruct (B 3%nat) as [M3 [m3 H3]]. exists (M0+M1+M2+M3). split. lra. intros t i b Ht Hi.
 pose proof (H0 t Ht i b Hi) as h0. pose proof (H1 t Ht i b Hi) as h1. pose proof (H2 t Ht i b Hi) as h2. pose proof (H3 t Ht i b Hi) as h3. cbn [jc] in *. unfold jb. repeat split; lra. Qed.
Lemma solV_sub f g u A B A' B' : A<=A' -> B'<=B -> solV f g u A B -> solV f g u A' B'. Proof. intros h k H t Ht. apply H. lra. Qed.
Lemma solB_sub f A B A' B' : A<=A' -> B'<=B -> solB f A B -> solB f A' B'. Proof. intros h k H t Ht. apply H. lra. Qed.
Lemma L_plus f g u v i : (i<11)%nat -> L f g (fun k => u k+v k) i = L f g u i+L f g v i.
Proof. intro H. cas i 11%nat; try lia; dep; ring. Qed.
Lemma L_moins f g u v i : (i<11)%nat -> L f g (fun k => u k-v k) i = L f g u i-L f g v i.
Proof. intro H. cas i 11%nat; try lia; dep; ring. Qed.
(* deux solutions de la meme equation affine u' = L u + c, parties du meme point *)
Lemma uniA f (c:R->vec) u w A B t0 : solB f A B -> (forall t, A<t<B -> forall i, (i<11)%nat -> is_derive (fun t => u t i) t (L (f t) (f t) (u t) i+c t i)) -> (forall t, A<t<B -> forall i, (i<11)%nat -> is_derive (fun t => w t i) t (L (f t) (f t) (w t) i+c t i)) -> A<t0<B -> (forall i, (i<11)%nat -> u t0 i = w t0 i) -> forall t, A<t<B -> forall i, (i<11)%nat -> u t i = w t i.
Proof. intros Sf Hu Hw H0 E t Ht i Hi. assert (D: solV f f (fun t k => u t k-w t k) A B). { intros r Hr k Hk. rewrite L_moins by auto. replace (L (f r) (f r) (u r) k-L (f r) (f r) (w r) k) with (minus (L (f r) (f r) (u r) k+c r k) (L (f r) (f r) (w r) k+c r k)) by (unfold minus,Hierarchy.plus,opp; cbn; ring). apply (is_derive_minus (V:=R_NormedModule) (fun t => u t k) (fun t => w t k)); auto. }
 assert (Z: solV f f (fun t k => 0) A B). { intros r Hr k Hk. replace (L (f r) (f r) (fun _ => 0) k) with 0. apply (is_derive_const (V:=R_NormedModule)). cas k 11%nat; try lia; dep; ring. }
 pose proof (uniV f f _ _ A B t0 Sf Sf D Z H0 (fun k Hk => Rminus_diag_eq _ _ (E k Hk)) t Ht i Hi) as Q. cbv beta in Q. lra. Qed.
Lemma FJ_ext k x a b c x' a' b' c' i : (forall i, (i<11)%nat -> x i = x' i) -> (forall i, (i<11)%nat -> a i = a' i) -> (forall i, (i<11)%nat -> b i = b' i) -> (forall i, (i<11)%nat -> c i = c' i) -> (i<11)%nat -> FJ k x a b c i = FJ k x' a' b' c' i.
Proof. intros H1 H2 H3 H4 Hi. unfold FJ. assert (E: forall j, (j<11)%nat -> eJ x a b c j false = eJ x' a' b' c' j false) by (intros j Hj; unfold eJ; now rewrite H1,H2,H3,H4).
 pose proof (E 0%nat ltac:(lia)). pose proof (E 1%nat ltac:(lia)). pose proof (E 2%nat ltac:(lia)). pose proof (E 3%nat ltac:(lia)). pose proof (E 4%nat ltac:(lia)). pose proof (E 5%nat ltac:(lia)). pose proof (E 6%nat ltac:(lia)). pose proof (E 7%nat ltac:(lia)). pose proof (E 8%nat ltac:(lia)). pose proof (E 9%nat ltac:(lia)). pose proof (E 10%nat ltac:(lia)).
 f_equal. clear -Hi H H0 H5 H6 H7 H8 H9 H10 H11 H12 H13. generalize dependent (eJ x a b c). generalize dependent (eJ x' a' b' c'). intros e e' h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10. cas i 11%nat; try lia; cbv [evJ ev p_base o_base oo nth opA cs]; rewrite ?h0,?h1,?h2,?h3,?h4,?h5,?h6,?h7,?h8,?h9,?h10; reflexivity. Qed.
Lemma nb_sk n i V : (i<8)%nat -> (n+8<=length V)%nat -> nb i (firstn 8 (skipn n V)) = nth (n+i) V b0.
Proof. intros Hi L. rewrite nb_first; auto. rewrite <- (firstn_skipn n V) at 2. rewrite app_nth2 by (rewrite firstn_length; lia). rewrite firstn_length. f_equal. lia. rewrite skipn_length. lia. Qed.
Lemma z8_ok i : (i<8)%nat -> inb (o_ i) (nb i z8). Proof. intro H. replace (nb i z8) with b0. apply i_0. cas i 8%nat; try lia; reflexivity. Qed.
Lemma nth3 (A B C:list bo) k i (d:bo) : length A = 11%nat -> length B = 11%nat -> length C = 11%nat -> (i<11)%nat -> (k<3)%nat -> nth (11*k+i) (A++B++C) d = nth i (match k with 0 => A | 1 => B | _ => C end%nat) d.
Proof. intros LA LB LC Hi Hk. cas k 3%nat; try lia. rewrite app_nth1 by lia. f_equal; lia. rewrite app_nth2,app_nth1 by lia. f_equal; lia. rewrite !app_nth2 by lia. f_equal; lia. Qed.
Lemma nth4 (A B C E:list bo) k i (d:bo) : length A = 11%nat -> length B = 11%nat -> length C = 11%nat -> length E = 11%nat -> (i<11)%nat -> (k<4)%nat -> nth (11*k+i) (A++B++C++E) d = nth i (match k with 0 => A | 1 => B | 2 => C | _ => E end%nat) d.
Proof. intros LA LB LC LE Hi Hk. cas k 4%nat; try lia. rewrite app_nth1 by lia. f_equal; lia. rewrite app_nth2,app_nth1 by lia. f_equal; lia. rewrite app_nth2,app_nth2,app_nth1 by lia. f_equal; lia. rewrite !app_nth2 by lia. f_equal; lia. Qed.
Lemma Lx f f' d d' i : (forall i, (i<11)%nat -> f i = f' i) -> (forall i, (i<11)%nat -> d i = d' i) -> (i<11)%nat -> L f f d i = L f' f' d' i.
Proof. intros H K Hi. rewrite <- (FJ1 f d o_ o_ i Hi),<- (FJ1 f' d' o_ o_ i Hi). now apply FJ_ext. Qed.
Lemma F_ext f f' i : (forall i, (i<11)%nat -> f i = f' i) -> (i<11)%nat -> F f i = F f' i.
Proof. intros H Hi. rewrite <- (FJ0 f o_ o_ o_ i Hi),<- (FJ0 f' o_ o_ o_ i Hi). now apply FJ_ext. Qed.
Lemma dplus (f g:R->R) t a b : is_derive f t a -> is_derive g t b -> is_derive (fun t => f t+g t) t (a+b).
Proof. intros. now apply (is_derive_plus (V:=R_NormedModule) f g). Qed.
Lemma jt_eq (a b:jt) : j0 a = j0 b -> j1 a = j1 b -> j2 a = j2 b -> j3 a = j3 b -> a = b. Proof. destruct a as [p0 p1 p2 p3],b as [q0 q1 q2 q3]; cbn [Jets.j0 Jets.j1 Jets.j2 Jets.j3]; intros; subst; reflexivity. Qed.
Definition phys (z:R->R->vec) T M r := forall e, Rabs e<=r -> (forall t i, 0<=t<=T -> (i<11)%nat -> is_derive (fun t => z e t i) t (F (z e t) i)) /\ (forall t i, 0<=t<=T -> (i<11)%nat -> Rabs (z e t i)<=M) /\ (forall t i, 0<=t<=T -> (i<11)%nat -> z e t i = full (z e t) i).
Section Pas.
Variables (N0 N1 N K K2:nat)(s s':etat2)(a:BigZ.t)(X0:list bo)(D D':dirv).
Hypotheses (W:wf s)(H2:pas2n N0 N1 K s a = Some s')(HX:complet (boite s) = Some X0)(H3:pas3 N K2 s a s' X0 D = Some D').
Theorem pas3_ok x X1 X2 X3 : dedans s x -> okD s D X1 X2 X3 -> exists X1' X2' X3', okD s' D' X1' X2' X3' /\
 forall (z:R->R->vec) M r, 0<r -> phys z (TT a) M r -> (forall i, (i<8)%nat -> J3 (fun e => z e 0 i) (e8J x X1 X2 X3 i)) -> forall i, (i<8)%nat -> J3 (fun e => z e (TT a) i) (e8J (Phi a x) X1' X2' X3' i).
Proof. intros Dx [O1 [O2 O3]]. destruct (pas2n_ok N0 N1 K s s' a W H2) as [W' [Ha [PA [_ PC]]]]. destruct (PA x Dx) as [Nx [Nx' [AB [Dx' _]]]]. pose proof (T0 a Ha) as [t1 t2]. set (T := TT a) in *.
 assert (Lb: length (boite s) = 8%nat). { unfold boite. pose proof (w1 s W) as [Lc [F1 _]]. rewrite map2_len; auto. rewrite ray_len,Lc. symmetry. now apply forme_ok. }
 destruct (complet_ok x (boite s) X0 (boite_ok s W x Dx) Lb HX) as [_ [L0 C0]].
 revert H3. unfold pas3. cbv zeta. set (BX1 := xb s (dw1 D) (dn1 D)). set (BX2 := xb s (dw2 D) (dn2 D)). destruct (compl3 X0 BX1 z8 z8) as [[A1 A2] A3] eqn:EA. destruct (compl3 X0 BX1 BX2 z8) as [[B1 B2] B3] eqn:EB3.
 destruct (runb p_j2 o_j2 N K2 a 48 (X0++A1++A2)) as [VA|] eqn:RA; [|discriminate]. destruct (runb p_j3 o_j3 N K2 a 48 (X0++B1++B2++B3)) as [VB|] eqn:RB; [|discriminate]. destruct (BigZ.leb (cz s) Un) eqn:Z1; [|discriminate]. intro Q. apply some_inj in Q.
 assert (cz1: q (cz s)<=1). { rewrite <- q_Un. apply q_le. rewrite BigZ.spec_leb in Z1. now apply Z.leb_le in Z1. }
 pose proof O1 as [v1 [S1 [L1 I1]]]. pose proof O2 as [v2 [S2 [L2 I2]]]. pose proof O3 as [v3 [S3 [L3 I3]]].
 destruct (xb_ok s X1 v1 (dw1 D) (dn1 D) W cz1 S1 L1 I1) as [LX1 IX1]. destruct (xb_ok s X2 v2 (dw2 D) (dn2 D) W cz1 S2 L2 I2) as [LX2 IX2]. fold BX1 in LX1,IX1. fold BX2 in LX2,IX2.
 pose proof (compl3_ok x X1 o_ o_ X0 BX1 z8 z8 C0 IX1 z8_ok z8_ok LX1 eq_refl eq_refl) as CA. rewrite EA in CA. destruct CA as [[LA1 [LA2 _]] JA]. pose proof (compl3_ok x X1 X2 o_ X0 BX1 BX2 z8 C0 IX1 IX2 z8_ok LX1 LX2 eq_refl) as CB. rewrite EB3 in CB. destruct CB as [[LB1 [LB2 LB3]] JB].
 destruct (run2 N K2 a Ha (X0++A1++A2) VA (cj x X1 o_ o_)) as [f [Df [f0' [LVA fT]]]]; auto. rewrite !app_length; lia. { intros k i Hk Hi. rewrite nth3 by auto. destruct (JA i Hi) as [q1 [q2 _]]. cas k 3%nat; try lia; cbn [jc]; auto. rewrite cj0 by auto. now apply C0. }
 destruct (run3 N K2 a Ha (X0++B1++B2++B3) VB (cj x X1 X2 o_)) as [g [Dg [g0' [LVB gT]]]]; auto. rewrite !app_length; lia. { intros k i Hk Hi. rewrite nth4 by auto. destruct (JB i Hi) as [q1 [q2 q3]]. cas k 4%nat; try lia; cbn [jc]; auto. rewrite cj0 by auto. now apply C0. }
 destruct (PC x X1 v1 _ Dx S1) as [X1' [S1' R1]]. destruct (PC x X2 v2 _ Dx S2) as [Y2 [S2' R2]]. destruct (PC x X3 v3 _ Dx S3) as [Y3 [S3' R3]].
 destruct (arcU_sol _ _ _ _ _ R1) as [b [u1 [e1 [p1 [_ [Sb [Su1 [b0' b1']]]]]]]]. destruct (arcU_sol _ _ _ _ _ R2) as [b2 [u2 [e2 [p2 [_ [Sb2 [Su2 [b02 b12]]]]]]]]. destruct (arcU_sol _ _ _ _ _ R3) as [b3 [u3 [e3 [p3 [_ [Sb3 [Su3 [b03 b13]]]]]]]]. fold T in Sb,Su1,b1',Sb2,Su2,b12,Sb3,Su3,b13.
 destruct (arcB_sol _ _ _ AB) as [bb0 [e4 [p4' [_ [Sb4 [b04 b14]]]]]]. fold T in Sb4,b14.
 assert (bT: forall i, (i<11)%nat -> b T i = full (Phi a x) i). { intros i Hi. rewrite <- b14 by auto. assert (em: 0<Rmin e1 e4) by now apply Rmin_glb_lt. pose proof (Rmin_l e1 e4). pose proof (Rmin_r e1 e4).
   apply (uniB b bb0 (-Rmin e1 e4) (T+Rmin e1 e4) 0); auto; try lra. apply (solB_sub b (-e1) (T+e1)); auto; lra. apply (solB_sub bb0 (-e4) (T+e4)); auto; lra. intros j Hj. rewrite b04 by auto. apply (b0' j Hj). }
 set (e0 := Rmin (HH a-T) (Rmin e1 (Rmin e2 e3))). assert (ep: 0<e0) by (unfold e0; repeat apply Rmin_glb_lt; lra). assert (l0: e0<=HH a-T) by apply Rmin_l. assert (l1: e0<=e1) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_l]).
 assert (l2: e0<=e2) by (eapply Rle_trans; [apply Rmin_r|]; eapply Rle_trans; [apply Rmin_r|apply Rmin_l]). assert (l3: e0<=e3) by (eapply Rle_trans; [apply Rmin_r|]; eapply Rle_trans; [apply Rmin_r|apply Rmin_r]). assert (I: -e0<0<T+e0) by lra.
 assert (sb: solB b (-e0) (T+e0)) by (apply (solB_sub b (-e1) (T+e1)); auto; lra). assert (sb2: solB b2 (-e0) (T+e0)) by (apply (solB_sub b2 (-e2) (T+e2)); auto; lra). assert (sb3: solB b3 (-e0) (T+e0)) by (apply (solB_sub b3 (-e3) (T+e3)); auto; lra).
 assert (E2: forall t, -e0<t<T+e0 -> forall i, (i<11)%nat -> b2 t i = b t i). { apply (uniB b2 b _ _ 0 sb2 sb I). intros i Hi. rewrite (proj1 (b02 i Hi)). symmetry. apply (b0' i Hi). }
 assert (E3: forall t, -e0<t<T+e0 -> forall i, (i<11)%nat -> b3 t i = b t i). { apply (uniB b3 b _ _ 0 sb3 sb I). intros i Hi. rewrite (proj1 (b03 i Hi)). symmetry. apply (b0' i Hi). }
 assert (sv1: solV b b u1 (-e0) (T+e0)) by (apply (solV_sub b b u1 (-e1) (T+e1)); auto; lra). assert (sv2: solV b b u2 (-e0) (T+e0)) by (apply (solV_base b2 b); auto; apply (solV_sub b2 b2 u2 (-e2) (T+e2)); auto; lra). assert (sv3: solV b b u3 (-e0) (T+e0)) by (apply (solV_base b3 b); auto; apply (solV_sub b3 b3 u3 (-e3) (T+e3)); auto; lra).
 assert (In: forall t, -e0<t<T+e0 -> -HH a<t<HH a) by (intros; lra).
 assert (F0': forall t, -e0<t<T+e0 -> forall i, (i<11)%nat -> f 0%nat t i = b t i). { apply (uniB (f 0%nat) b _ _ 0); auto. intros t Ht i Hi. pose proof (Df 0%nat t i ltac:(lia) (In t Ht) Hi) as Q1. rewrite FJ0 in Q1 by auto. exact Q1. intros i Hi. rewrite f0' by (auto; lia). cbn [jc]. rewrite cj0 by auto. symmetry. apply (b0' i Hi). }
 assert (G0': forall t, -e0<t<T+e0 -> forall i, (i<11)%nat -> g 0%nat t i = b t i). { apply (uniB (g 0%nat) b _ _ 0); auto. intros t Ht i Hi. pose proof (Dg 0%nat t i ltac:(lia) (In t Ht) Hi) as Q1. rewrite FJ0 in Q1 by auto. exact Q1. intros i Hi. rewrite g0' by (auto; lia). cbn [jc]. rewrite cj0 by auto. symmetry. apply (b0' i Hi). }
 assert (F1': forall t, -e0<t<T+e0 -> forall i, (i<11)%nat -> f 1%nat t i = u1 t i). { apply (uniV b b (f 1%nat) u1 _ _ 0); auto. intros t Ht i Hi. pose proof (Df 1%nat t i ltac:(lia) (In t Ht) Hi) as Q1. rewrite FJ1 in Q1 by auto. rewrite (Lx _ (b t) _ (f 1%nat t)) in Q1; auto. intros i Hi. rewrite f0' by (auto; lia). cbn [jc]. rewrite cj1_ext by auto. symmetry. apply (b0' i Hi). }
 assert (G1': forall t, -e0<t<T+e0 -> forall i, (i<11)%nat -> g 1%nat t i = u1 t i). { apply (uniV b b (g 1%nat) u1 _ _ 0); auto. intros t Ht i Hi. pose proof (Dg 1%nat t i ltac:(lia) (In t Ht) Hi) as Q1. rewrite FJ1 in Q1 by auto. rewrite (Lx _ (b t) _ (g 1%nat t)) in Q1; auto. intros i Hi. rewrite g0' by (auto; lia). cbn [jc]. rewrite cj1_ext by auto. symmetry. apply (b0' i Hi). }
 set (U2 := fun t i => u2 t i+f 2%nat t i). set (c2 := fun t i => FJ 2 (b t) (u1 t) o_ o_ i).
 assert (dU2: forall t, -e0<t<T+e0 -> forall i, (i<11)%nat -> is_derive (fun t => U2 t i) t (L (b t) (b t) (U2 t) i+c2 t i)).
 { intros t Ht i Hi. unfold U2. rewrite L_plus by auto. rewrite Rplus_assoc. apply dplus. now apply sv2. pose proof (Df 2%nat t i ltac:(lia) (In t Ht) Hi) as Q1. rewrite FJ2 in Q1 by auto. rewrite (Lx _ (b t) _ (f 2%nat t)) in Q1 by auto. rewrite (FJ_ext 2 _ _ _ _ (b t) (u1 t) o_ o_) in Q1 by auto. exact Q1. }
 assert (G2': forall t, -e0<t<T+e0 -> forall i, (i<11)%nat -> g 2%nat t i = U2 t i).
 { apply (uniA b c2 (g 2%nat) U2 _ _ 0); auto. intros t Ht i Hi. pose proof (Dg 2%nat t i ltac:(lia) (In t Ht) Hi) as Q1. rewrite FJ2 in Q1 by auto. rewrite (Lx _ (b t) _ (g 2%nat t)) in Q1 by auto. rewrite (FJ_ext 2 _ _ _ _ (b t) (u1 t) o_ o_) in Q1 by auto. exact Q1.
   intros i Hi. rewrite g0' by (auto; lia). unfold U2. rewrite f0' by (auto; lia). cbn [jc]. rewrite cj2_lin by auto. rewrite (proj2 (b02 i Hi)). reflexivity. }
 set (U3 := fun t i => u3 t i+g 3%nat t i). set (c3 := fun t i => FJ 3 (b t) (u1 t) (U2 t) o_ i).
 assert (dU3: forall t, -e0<t<T+e0 -> forall i, (i<11)%nat -> is_derive (fun t => U3 t i) t (L (b t) (b t) (U3 t) i+c3 t i)).
 { intros t Ht i Hi. unfold U3. rewrite L_plus by auto. rewrite Rplus_assoc. apply dplus. now apply sv3. pose proof (Dg 3%nat t i ltac:(lia) (In t Ht) Hi) as Q1. rewrite FJ3 in Q1 by auto. rewrite (Lx _ (b t) _ (g 3%nat t)) in Q1 by auto. rewrite (FJ_ext 3 _ _ _ _ (b t) (u1 t) (U2 t) o_) in Q1 by auto. exact Q1. }
 set (Z := fun t => eJ (b t) (u1 t) (U2 t) (U3 t)). assert (SZ: solJ 11 p_base (oo o_base) Z T).
 { intros t i bb k Ht Hi. assert (Ht': -e0<t<T+e0) by lra. unfold Z. rewrite FJ_b by auto. destruct k as [|[|[|k]]]; cbn [jc eJ j0 j1 j2 j3].
   - rewrite FJ0 by auto. now apply sb. - rewrite FJ1 by auto. now apply sv1. - rewrite FJ2 by auto. now apply dU2. - change (FJ (S (S (S k))) (b t) (u1 t) (U2 t) (U3 t) i) with (FJ 3 (b t) (u1 t) (U2 t) (U3 t) i). rewrite FJ3 by auto. now apply dU3. }
 destruct (jb_borne Z T ltac:(lra) SZ) as [MZ [mz BZ]].
 assert (IT': -e0<T<T+e0) by lra.
 exists X1',(fun i => Y2 i+f 2%nat T i),(fun i => Y3 i+g 3%nat T i). split.
 - subst D'. split; [|split]; cbn [dw1 dn1 dw2 dn2 dw3 dn3]. + exists v1. auto.
   + apply okV_add with (V := firstn 8 (skipn 22 VA)); auto. exists v2; auto. rewrite firstn_length,skipn_length. lia. intros i Hi. rewrite nb_sk by lia. apply (fT 2%nat i); lia.
   + apply okV_add with (V := firstn 8 (skipn 33 VB)); auto. exists v3; auto. rewrite firstn_length,skipn_length. lia. intros i Hi. rewrite nb_sk by lia. apply (gT 3%nat i); lia.
 - intros z M r r0 Hz Hz0 i Hi. set (M' := Rmax 0 M+MZ). pose proof (Rmax_l 0 M) as m1. pose proof (Rmax_r 0 M) as m2.
   pose proof (jet_flot 11 p_base (oo o_base) opB ooB Z T M' (fun e t i (_:bool) => z e t i) r ltac:(lra) SZ r0 ltac:(unfold M'; lra)) as JF. cbv beta in JF.
   assert (Q0: J3 (fun e => z e T i) (Z T i false)).
   { apply JF; [| | |lia].
     - intros t j bb Ht Hj. destruct (BZ t j bb Ht Hj) as [q0 [q1 [q2 q3]]]. unfold jb,M'. repeat split; lra.
     - intros e He. destruct (Hz e He) as [K1 [K2' K3]]. split. + intros t j bb Ht Hj. rewrite champ_base by auto. now apply K1. + intros t Ht j bb Hj. pose proof (K2' t j Ht Hj). unfold M'. lra.
     - intros j bb Hj. apply (J3_ext (fun e => full (z e 0) j)). exists r. split; auto. intros e He. destruct (Hz e He) as [_ [_ K3]]. symmetry. apply K3; auto. lra.
       replace (Z 0 j bb) with (cj x X1 X2 X3 j). now apply cj_J3. unfold Z,eJ. apply jt_eq; cbn [j0 j1 j2 j3].
       + rewrite cj0 by auto. symmetry. apply (b0' j Hj). + rewrite cj1_ext by auto. symmetry. apply (b0' j Hj). + rewrite cj2_lin by auto. unfold U2. rewrite f0' by (auto; lia). rewrite (proj2 (b02 j Hj)). reflexivity. + rewrite cj3_lin by auto. unfold U3. rewrite g0' by (auto; lia). rewrite (proj2 (b03 j Hj)). reflexivity. }
   replace (e8J (Phi a x) X1' (fun i => Y2 i+f 2%nat T i) (fun i => Y3 i+g 3%nat T i) i) with (Z T i false); auto. unfold Z,eJ,e8J. apply jt_eq; cbn [j0 j1 j2 j3].
   + rewrite bT by lia. now apply full_lt. + rewrite b1' by lia. now apply ext_lt. + unfold U2. rewrite b12 by lia. now rewrite ext_lt. + unfold U3. rewrite b13 by lia. now rewrite ext_lt. Qed.
End Pas.
