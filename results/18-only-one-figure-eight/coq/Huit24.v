(* Existence : la contraction donne un zero, le recollement une solution, la solution un vrai mouvement. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Huit5 Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Val Ech Point2 Repere Mono Pasok Pasok3 Coupe Depart ProgH Huit1 Huit2 Huit3 Huit4 Huit10 Huit11 Huit12 Huit13 Huit14 Huit15 Huit16 Huit22 Huit23 Centre. Require Statement9. Import ListNotations. Open Scope R_scope.
Lemma val_nul U n : (forall i, U i = 0) -> forall P, val U n P = iz (pc0 n P).
Proof. intro H. induction n as [|n IH]; intro P. reflexivity. destruct P as [|p L]. reflexivity. cbn [val pc0]. rewrite H,IH. ring. Qed.
Lemma d_centre x (T:t3) : Poly2.dans (U3 0 0 0) x T -> Rabs (x*u1-iz (c0 T))<=iz (er T).
Proof. intros [_ H]. rewrite (val_nul (U3 0 0 0) 3) in H by (intros [|[|i]]; reflexivity). exact H. Qed.
Section E.
Variables (k:boi)(C:list (list BigZ.t))(nu de:BigZ.t). Hypotheses (K:contracte k C nu de = true)(d0:(0<Num.zz de)%Z)(nd:(2*Num.zz nu<=Num.zz de)%Z)(Ce:centre k C = true).
Notation lar := (lar k). Notation cr := (cr C). Notation GB := (GB k).
Definition O3 : nat->R := fun _ => 0.
Lemma cube0 : cube O3. Proof. intros i _. unfold O3. rewrite Rabs_R0. lra. Qed.
(* tout ce que dit le calcul *)
Lemma dit : exists X C' V w, suiteD (bpas k) (debut (bp k) (bdp k) (bl k) (bdl k)) col0 = Some (X,C') /\ ser (bfin k) X = Some (V,w) /\ bonpas (bfin k) = true /\ constS (bfin k) = true /\
 bonS (tsu (fin (sS (bfin k)) 0%bigZ) (cst (beps k))) = true /\ bonS (tad (fin (sS (bfin k)) 0%bigZ) (cst (beps k))) = true /\ BigZ.ltb 0 (beps k) = true /\ monte (sD (bfin k)) (tsu (fin (sS (bfin k)) 0%bigZ) (cst (beps k))) V w cinq = true /\
 (let D := sD (bfin k) in let Z := vals D (fenS k) V w in posi (del D Z) = true /\ nonn (is1 Z) = true /\ bpas k<>[] /\ (0<Num.zz (bdp k))%Z /\ (0<Num.zz (bdl k))%Z /\ (0<Num.zz (bl k)-Num.zz (bdl k))%Z /\ iz (detC C)<>0 /\
  forall i, (i<3)%nat -> let G := [dpr D Z;w1t D Z;is2 Z] in let g := fun l => iz (c0 (nth l G t0)) in let e := fun l => iz (er (nth l G t0)) in
   (Rabs (iz (ci C i 0)*g 0%nat+iz (ci C i 1)*g 1%nat+iz (ci C i 2)*g 2%nat)+(Rabs (iz (ci C i 0))*e 0%nat+Rabs (iz (ci C i 1))*e 1%nat+Rabs (iz (ci C i 2))*e 2%nat))*(2*dd2 k)<=iz (ech k i)*u1).
Proof. destruct (ctr_M k C nu de K) as [M [HM _]]. unfold matrice in HM. unfold centre in Ce. destruct (suiteD (bpas k) (debut (bp k) (bdp k) (bl k) (bdl k)) col0) as [[X C']|] eqn:Su; [|discriminate]. destruct (ser (bfin k) X) as [[V w]|] eqn:Se; [|discriminate]. destruct (serD (bfin k) (map plat X++C')) as [[V2 w2]|] eqn:Sd; [|discriminate]. cbv zeta in HM,Ce.
 injection HM as HB _. apply andb_true_iff in HB as [HB S2]. unfold fenB in HB. cbv zeta in HB. apply andb_true_iff in HB as [HB Ng]. apply andb_true_iff in HB as [HB Mo]. apply andb_true_iff in HB as [HB Ep]. apply andb_true_iff in HB as [HB Bl]. apply andb_true_iff in HB as [HB Bm]. apply andb_true_iff in HB as [Bp Cs].
 unfold som2 in S2. apply andb_true_iff in S2 as [_ S2]. pose proof Ce as Q. apply andb_true_iff in Q as [Q q7]. apply andb_true_iff in Q as [Q q6]. apply andb_true_iff in Q as [Q q5]. apply andb_true_iff in Q as [Q q4]. apply andb_true_iff in Q as [Q q3]. apply andb_true_iff in Q as [q1 q2].
 exists X,C',V,w. split; [reflexivity|split; [exact Se|split; [exact Bp|split; [exact Cs|split; [exact Bm|split; [exact Bl|split; [exact Ep|split; [exact Mo|]]]]]]]]. cbv zeta. split; [exact S2|split; [exact q1|split; [intro E0; rewrite E0 in q2; discriminate|]]].
 rewrite BigZ.spec_ltb in q3,q4,q5. apply Z.ltb_lt in q3,q4,q5. rewrite BigZ.spec_sub in q5. split; [exact q3|split; [exact q4|split; [exact q5|split]]].
 - apply negb_true_iff in q6. rewrite BigZ.spec_eqb in q6. apply Z.eqb_neq in q6. intro Z. apply q6. change (Num.zz 0%bigZ) with 0%Z. now apply eq_IZR.
 - intros i Hi. rewrite forallb_forall in q7. specialize (q7 i ltac:(cbn; lia)). rewrite BigZ.spec_leb in q7. apply Z.leb_le in q7. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2 in q7 by (rewrite BigZ.spec_add; destruct (ctr_b k C nu de K) as [_ [z1 _]]; change (Num.zz 1%bigZ) with 1%Z; lia). apply IZR_le in q7. rewrite mult_IZR in q7. rewrite !zadd,!zmul,!zabs,!zadd,!zmul in q7. change (iz Un) with u1 in q7.
   assert (E2: IZR (2^Num.zz (sb (bfin k)+1)%bigZ) = 2*dd2 k). { unfold dd2. rewrite BigZ.spec_add. change (Num.zz 1%bigZ) with 1%Z. rewrite Z.pow_add_r by (try lia; apply (ctr_b k C nu de K)). rewrite mult_IZR. change (IZR (2^1)) with 2. ring. } rewrite E2 in q7. exact q7. Qed.
Lemma larp i : (i<3)%nat -> 0<lar i.
Proof. intro Hi. pose proof u1p as Up. destruct dit as [X [C' [V [w [_ [_ [_ [_ [_ [_ [_ [_ Q]]]]]]]]]]]]. cbv zeta in Q. destruct Q as [_ [_ [_ [p1 [p2 _]]]]]. destruct (ctr_b k C nu de K) as [q1 [q2 q3]]. destruct i as [|[|i]]; unfold Huit15.lar. apply Rdiv_lt_0_compat; auto. now apply IZR_lt. apply Rdiv_lt_0_compat; auto. now apply IZR_lt. apply Rmult_lt_0_compat; auto. unfold hc,hh. apply Rdiv_lt_0_compat. now apply IZR_lt. apply IZR_lt. apply Z.pow_pos_nonneg; lia. Qed.
Definition som_ (u:nat->R) (i:nat) := cr i 0*GB u 0+cr i 1*GB u 1+cr i 2*GB u 2.
Definition KK (u:nat->R) (i:nat) := u i-som_ u i/lar i.
Lemma demi_ : iz nu/iz de<=1/2.
Proof. pose proof nd as n2. apply IZR_le in n2. rewrite mult_IZR in n2. assert (0<iz de) by (now apply IZR_lt). apply (Rmult_le_reg_r (iz de)); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l; lra. Qed.
Lemma cube_pres u : pres 3 u O3 1 -> cube u. Proof. intros H i Hi. specialize (H i Hi). unfold O3 in H. now rewrite Rminus_0_r in H. Qed.
Lemma ctrK u u' m : 0<=m -> pres 3 u O3 1 -> pres 3 u' O3 1 -> pres 3 u u' m -> pres 3 (KK u) (KK u') (m/2).
Proof. intros m0 Hu Hu' H i Hi. pose proof (larp i Hi) as li. pose proof (contr k C nu de K d0 u u' m m0 (cube_pres _ Hu) (cube_pres _ Hu') H (fun j Hj => Rlt_le _ _ (larp j Hj)) i Hi) as Q. pose proof demi_ as dm.
 unfold KK. replace (u i-som_ u i/lar i-(u' i-som_ u' i/lar i)) with ((lar i*(u i-u' i)-(cr i 0*(GB u 0-GB u' 0)+cr i 1*(GB u 1-GB u' 1)+cr i 2*(GB u 2-GB u' 2)))/lar i) by (unfold som_; field; lra).
 unfold Rdiv at 1. rewrite Rabs_mult,(Rabs_right (/lar i)) by (apply Rle_ge,Rlt_le; now apply Rinv_0_lt_compat). apply (Rmult_le_reg_r (lar i)); auto. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. eapply Rle_trans; [exact Q|]. assert (0<=m*lar i) by (apply Rmult_le_pos; lra). apply Rle_trans with (1/2*(m*lar i)). now apply Rmult_le_compat_r. lra. Qed.
Lemma depK : pres 3 (KK O3) O3 (1/2).
Proof. intros i Hi. pose proof (larp i Hi) as li. unfold KK,O3 at 1 3. replace (0-som_ O3 i/lar i-0) with (-(som_ O3 i/lar i)) by ring. rewrite Rabs_Ropp. unfold Rdiv at 1. rewrite Rabs_mult,(Rabs_right (/lar i)) by (apply Rle_ge,Rlt_le; now apply Rinv_0_lt_compat). apply (Rmult_le_reg_r (lar i)); auto. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra.
 destruct dit as [X [C' [V [w [Su [Se [Bp [Cs [Bm [Bl [Ep [_ Q]]]]]]]]]]]]. cbv zeta in Q. destruct Q as [_ [_ [_ [_ [_ [_ [_ Q]]]]]]]. specialize (Q i Hi). set (D := sD (bfin k)) in *. set (Z := vals D (fenS k) V w) in *. set (G := [dpr D Z;w1t D Z;is2 Z]) in *. cbv zeta in Q. pose proof u1p as Up. pose proof (dd2p k C nu de K) as Dp.
 assert (EZ: etd (U3 0 0 0) (yB k O3) Z). { destruct (suiteD_ok 0 0 0 0 0 0 z01 z01 z01 z01 _ _ _ _ _ _ _ _ _ (RX0 k 0 0 z01 z01) (RX0 k 0 0 z01 z01) (RC0) ltac:(intros j Hj; ring) Su) as [K1 _]. pose proof (sB1 k Cs Bm Bl Ep 0 z01) as s1. exact (et_ok (bfin k) X V w 0 0 _ Bp Se z01 z01 K1 D 0 (sB k 0) (fenS k) z01 ltac:(rewrite Rabs_right; lra) (sBd k Cs 0 0 0 z01)). }
 assert (Bg: forall l, (l<3)%nat -> Rabs (GB O3 l*u1-iz (c0 (nth l G t0)))<=iz (er (nth l G t0))). { intros l Hl. apply d_centre. pose proof (U3b 0 0 0 z01 z01 z01) as HU. unfold Huit14.GB. destruct l as [|[|[|l]]]; try lia; cbn [nth G Gv]. now apply (dpr_ok _ HU). now apply (w1_ok _ HU). now apply (is2_ok _). }
 pose proof (Bg 0%nat ltac:(lia)) as B0. pose proof (Bg 1%nat ltac:(lia)) as B1. pose proof (Bg 2%nat ltac:(lia)) as B2. rewrite (ech_ok k C nu de K) in Q. unfold som_,Huit15.cr.
 set (a0 := iz (ci C i 0)) in *. set (a1 := iz (ci C i 1)) in *. set (a2 := iz (ci C i 2)) in *. set (g0 := iz (c0 (nth 0 G t0))) in *. set (g1 := iz (c0 (nth 1 G t0))) in *. set (g2 := iz (c0 (nth 2 G t0))) in *. set (h0 := iz (er (nth 0 G t0))) in *. set (h1 := iz (er (nth 1 G t0))) in *. set (h2 := iz (er (nth 2 G t0))) in *. set (x0 := GB O3 0) in *. set (x1 := GB O3 1) in *. set (x2 := GB O3 2) in *.
 assert (T: Rabs (a0/u1*x0+a1/u1*x1+a2/u1*x2)*(u1*u1)<=Rabs (a0*g0+a1*g1+a2*g2)+(Rabs a0*h0+Rabs a1*h1+Rabs a2*h2)).
 { rewrite <- (Rabs_right (u1*u1)) by (apply Rle_ge,Rlt_le,Rmult_lt_0_compat; exact Up). rewrite <- Rabs_mult. replace ((a0/u1*x0+a1/u1*x1+a2/u1*x2)*(u1*u1)) with ((a0*g0+a1*g1+a2*g2)+(a0*(x0*u1-g0)+a1*(x1*u1-g1)+a2*(x2*u1-g2))) by (field; lra).
   eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat_l. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat. all: rewrite Rabs_mult; apply Rmult_le_compat_l; [apply Rabs_pos|assumption]. }
 apply (Rmult_le_reg_r (u1*u1*(2*dd2 k))). repeat apply Rmult_lt_0_compat; try exact Up; try exact Dp; lra. apply Rle_trans with ((Rabs (a0*g0+a1*g1+a2*g2)+(Rabs a0*h0+Rabs a1*h1+Rabs a2*h2))*(2*dd2 k)). rewrite <- Rmult_assoc. apply Rmult_le_compat_r; lra. eapply Rle_trans; [exact Q|]. apply Req_le. field. Qed.
Lemma zero : exists u, cube u /\ forall l, (l<3)%nat -> GB u l = 0.
Proof. destruct (point_fixe 3 KK O3 1 ltac:(lra) ctrK depK) as [u [Hu F]]. exists u. split. now apply cube_pres.
 assert (S0: forall i, (i<3)%nat -> som_ u i = 0). { intros i Hi. pose proof (F i Hi) as Q. pose proof (larp i Hi) as li. unfold KK in Q. assert (E: som_ u i/lar i = 0) by lra. replace (som_ u i) with (som_ u i/lar i*lar i) by (field; lra). rewrite E. ring. }
 pose proof (S0 0%nat ltac:(lia)) as s0. pose proof (S0 1%nat ltac:(lia)) as s1. pose proof (S0 2%nat ltac:(lia)) as s2. unfold som_ in s0,s1,s2. destruct dit as [X [C' [V [w [_ [_ [_ [_ [_ [_ [_ [_ Q]]]]]]]]]]]]. cbv zeta in Q. destruct Q as [_ [_ [_ [_ [_ [_ [Nd _]]]]]]].
 assert (Nr: iz (detC C) = (cr 0 0*(cr 1 1*cr 2 2-cr 1 2*cr 2 1)-cr 0 1*(cr 1 0*cr 2 2-cr 1 2*cr 2 0)+cr 0 2*(cr 1 0*cr 2 1-cr 1 1*cr 2 0))*(u1*u1*u1)). { pose proof u1p as Up. unfold detC,Huit15.cr. repeat (rewrite ?zadd,?zsub,?zmul). field. lra. } rewrite Nr in Nd. set (dt := cr 0 0*(cr 1 1*cr 2 2-cr 1 2*cr 2 1)-cr 0 1*(cr 1 0*cr 2 2-cr 1 2*cr 2 0)+cr 0 2*(cr 1 0*cr 2 1-cr 1 1*cr 2 0)) in *. assert (Dn: dt<>0) by (intro Z; apply Nd; rewrite Z; ring).
 set (x0 := GB u 0) in *. set (x1 := GB u 1) in *. set (x2 := GB u 2) in *.
 assert (X0: dt*x0 = 0). { transitivity ((cr 1 1*cr 2 2-cr 1 2*cr 2 1)*(cr 0 0*x0+cr 0 1*x1+cr 0 2*x2)-(cr 0 1*cr 2 2-cr 0 2*cr 2 1)*(cr 1 0*x0+cr 1 1*x1+cr 1 2*x2)+(cr 0 1*cr 1 2-cr 0 2*cr 1 1)*(cr 2 0*x0+cr 2 1*x1+cr 2 2*x2)). unfold dt. ring. rewrite s0,s1,s2. ring. }
 assert (X1: dt*x1 = 0). { transitivity (-(cr 1 0*cr 2 2-cr 1 2*cr 2 0)*(cr 0 0*x0+cr 0 1*x1+cr 0 2*x2)+(cr 0 0*cr 2 2-cr 0 2*cr 2 0)*(cr 1 0*x0+cr 1 1*x1+cr 1 2*x2)-(cr 0 0*cr 1 2-cr 0 2*cr 1 0)*(cr 2 0*x0+cr 2 1*x1+cr 2 2*x2)). unfold dt. ring. rewrite s0,s1,s2. ring. }
 assert (X2: dt*x2 = 0). { transitivity ((cr 1 0*cr 2 1-cr 1 1*cr 2 0)*(cr 0 0*x0+cr 0 1*x1+cr 0 2*x2)-(cr 0 0*cr 2 1-cr 0 1*cr 2 0)*(cr 1 0*x0+cr 1 1*x1+cr 1 2*x2)+(cr 0 0*cr 1 1-cr 0 1*cr 1 0)*(cr 2 0*x0+cr 2 1*x1+cr 2 2*x2)). unfold dt. ring. rewrite s0,s1,s2. ring. }
 intros l Hl. assert (Z: forall a, dt*a = 0 -> a = 0) by (intros a Ha; apply Rmult_integral in Ha as [Ha|Ha]; [now elim Dn|exact Ha]). destruct l as [|[|[|l]]]; try lia; now apply Z. Qed.
(* la derivee de l'aire *)
Lemma ddel (z:R->vec) A B t : solF z A B -> A<t<B -> is_derive (fun t => Huit6delR (z t)) t (dpR (z t)).
Proof. intros S Ht. unfold Huit6delR. eapply dval. apply dsub; apply dmul; apply (S t Ht); lia. unfold dpR,a1R,b1R,c1R,d1R,Fh. ring. Qed.
(* la solution normalisee, du croisement au sommet *)
Definition douzieme (z:R->vec) (a B T p q:R) := solF z a B /\ a<0 /\ 0<T /\ T<B /\ 0<q /\ eg12 (z 0) (depv p (q*q)) /\ dpR (z T) = 0 /\ w1R (z T) = 0 /\ is2R (z T) = 0 /\ is1R (z T)<>0 /\ (forall t, 0<t<=T -> 0<Huit6delR (z t)).
Theorem existe_z : exists z a B T p q, douzieme z a B T p q.
Proof. destruct zero as [u [Cu Z]]. destruct dit as [X [C' [V [w [Su [Se [Bp [Cs [Bm [Bl [Ep [Mo Q]]]]]]]]]]]]. cbv zeta in Q. destruct Q as [Pd [N1 [Nl [p1 [p2 [p3 _]]]]]].
 pose proof (Cu 0%nat ltac:(lia)) as h0. pose proof (Cu 1%nat ltac:(lia)) as h1. pose proof (Cu 2%nat ltac:(lia)) as h2. set (c := bfin k) in *. set (D := sD c) in *. set (ZZ := vals D (fenS k) V w) in *. pose proof (hc0 c Bp) as hp. set (h := hc c) in *. pose proof u1p as Up.
 assert (lpos: (0 < lk k (u 1%nat))%R). { unfold lk. apply Rdiv_lt_0_compat; auto. apply IZR_lt in p2. apply IZR_lt in p3. rewrite minus_IZR in p3. apply Rabs_le_between in h1. assert (iz (bdl k)*-1<=iz (bdl k)*u 1%nat) by (apply Rmult_le_compat_l; lra). lra. }
 set (q := sqrt (lk k (u 1%nat))). assert (q0: 0<q) by (now apply sqrt_lt_R0). assert (qq: q*q = lk k (u 1%nat)) by (apply sqrt_sqrt; lra).
 set (y := etB k (u 0%nat) (u 1%nat)). pose proof (RX0 k _ _ h0 h1) as R0. destruct (suiteD_ok (u 0%nat) (u 1%nat) (u 0%nat) (u 1%nat) 0 0 h0 h1 h0 h1 _ _ _ _ _ _ _ _ _ R0 R0 RC0 ltac:(intros j Hj; ring) Su) as [K1 _]. fold (etB k (u 0%nat) (u 1%nat)) in K1. fold y in K1.
 pose proof (et_sol c X V w _ _ y Bp Se h0 h1 K1) as Sg. fold h in Sg. assert (g0: eg12 (et c y (0/h)) (etl (bpas k) (depv (pk k (u 0%nat)) (lk k (u 1%nat))))). { intros i Hi. replace (0/h) with 0 by (field; lra). rewrite et0. reflexivity. }
 destruct (prolonge (bpas k) _ _ _ _ _ _ _ (fun t => et c y (t/h)) (-h) h h0 h1 R0 Su Sg ltac:(lra) g0) as [z [a [a0 [Sz [Z0 Zt]]]]]. pose proof (dur_pos _ _ _ _ _ Su) as s0. set (s := dur (bpas k)) in *.
 pose proof (eB0 k Ep) as e0. pose proof (sBm k Cs Bm) as sm. pose proof (sBp k Cs Bl) as sp. fold c in sm,sp. pose proof (sB1 k Cs Bm Bl Ep _ h2) as s1. set (S1 := sB k (u 2%nat)) in *. set (T := s+h*S1).
 assert (hS: 0<h*S1<h) by (split; [apply Rmult_lt_0_compat; lra|nra]).
 (* la solution dans le dernier pas *)
 assert (ZF: forall v, 0<=v<1 -> eg12 (z (s+h*v)) (et c y v)). { intros v Hv i Hi. assert (0<=h*v<h) by (split; [apply Rmult_le_pos; lra|nra]). rewrite (Zt (h*v)) by (auto; lra). cbv beta. replace (h*v/h) with v by (field; lra). reflexivity. }
 assert (ZW: forall v, Rabs v<=1 -> etd (U3 (u 0%nat) (u 1%nat) v) (z (s+h*sB k v)) ZZ). { intros v Hv. pose proof (sB1 k Cs Bm Bl Ep v Hv) as sv. apply (etd_ext _ _ _ _ (eg_sym _ _ (ZF (sB k v) ltac:(lra)))). apply (et_ok c X V w _ _ y Bp Se h0 h1 K1 D v (sB k v) (fenS k) Hv ltac:(rewrite Rabs_right; lra) (sBd k Cs _ _ v Hv)). }
 assert (GT: forall l, (l<3)%nat -> Gv (z T) l = 0). { intros l Hl. unfold T. rewrite (Gv_ext _ _ l (ZF S1 ltac:(lra))). exact (Z l Hl). }
 (* l'aire est positive *)
 assert (Hd: forall t, 0<=t<=s+h*(sgr c-eB k) -> 0<dpR (z t)). { intros t Ht. destruct (Rle_dec t s) as [L|N].
   - apply (haut z a (s+h) Sz a0 (bpas k) _ _ _ _ 0 _ _ _ ltac:(lra) ltac:(fold s; lra) Z0 h0 h1 R0 Su t); auto. fold s. lra.
   - set (si := sgr c-eB k) in *. assert (hs: 0<h*si) by (apply Rmult_lt_0_compat; lra). set (th := (t-s)/(h*si)). assert (Hth: 0<=th<=1). { unfold th. split. apply Rle_mult_inv_pos; lra. apply (Rmult_le_reg_r (h*si)); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
     assert (Et: s+h*(si*th) = t) by (unfold th; field; split; lra). assert (Zs: eg12 (z s) y). { intros i Hi. pose proof (ZF 0 ltac:(lra) i Hi) as Q. rewrite Rmult_0_r,Rplus_0_r,et0 in Q. exact Q. }
     assert (HM': forall u2, Rabs u2<=1 -> Poly2.dans (U3 (u 0%nat) (u 1%nat) u2) si (tsu (fin (sS c) 0%bigZ) (cst (beps k)))) by (intros u2 H2; apply d_su; [now apply dsg|apply d_cst]).
     assert (hs2: h*si<h) by nra. pose proof (monte_ok z a (s+h) _ _ (solF_h _ _ _ Sz) a0 h0 h1 c X V w s Bp Se (RX_inv z X _ _ y s K1 Zs) s0 D _ si cinq HM' sm Mo couvre5 th Hth) as Q. fold h in Q. rewrite Et in Q. apply Q. lra. }
 assert (Dl: forall t, 0<t<=T -> 0<Huit6delR (z t)). { intros t Ht. destruct (Rle_dec t (s+h*(sgr c-eB k))) as [L|N].
   - assert (E0: Huit6delR (z 0) = 0) by (unfold Huit6delR; rewrite !(Z0 _) by lia; unfold depv; cbn [nth]; ring). rewrite <- E0. apply (monos (fun t => Huit6delR (z t)) (fun t => dpR (z t)) 0 t); try lra. intros x Hx. apply (ddel z a (s+h) x Sz). unfold T in Ht. lra. intros x Hx. apply Hd. lra.
   - set (v := ((t-s)/h-sgr c)/eB k). assert (Ev: s+h*sB k v = t) by (unfold sB,v; fold c; field; split; lra). assert (Hv: Rabs v<=1). { apply Rabs_le_between in h2. assert (L1: h*(sgr c-eB k)<h*sB k v) by lra. assert (L2: h*sB k v<=h*S1) by (unfold T in Ht; lra). apply Rmult_lt_reg_l in L1; auto. apply Rmult_le_reg_l in L2; auto. unfold S1 in L2. unfold sB in L1,L2. fold c in L1,L2. assert (eB k*-1<eB k*v) by lra. assert (eB k*v<=eB k*u 2%nat) by lra. assert (eB k*u 2%nat<=eB k*1) by (apply Rmult_le_compat_l; lra). apply Rabs_le. split; apply (Rmult_le_reg_l (eB k)); lra. }
     rewrite <- Ev. exact (posi_ok _ (U3b _ _ v h0 h1 Hv) _ _ (del_ok _ (U3b _ _ v h0 h1 Hv) D _ _ (ZW v Hv)) Pd). }
 exists z,a,(s+h),T,(pk k (u 0%nat)),q. split; [exact Sz|split; [exact a0|split; [unfold T; lra|split; [unfold T; lra|split; [exact q0|split; [rewrite qq; exact Z0|]]]]]].
 split; [exact (GT 0%nat ltac:(lia))|split; [exact (GT 1%nat ltac:(lia))|split; [exact (GT 2%nat ltac:(lia))|split; [|exact Dl]]]]. exact (nonn_ok _ (U3b _ _ _ h0 h1 h2) _ _ (is1_ok _ _ _ (ZW _ h2)) N1). Qed.
End E.
(* et le mouvement de Newton qu'elle decrit *)
Lemma douzieme_arc z a B T p q : douzieme z a B T p q -> Statement9.eight_arc (mou z q) a B T /\ Statement9.dist (mou z q) 1 3 T<>Statement9.dist (mou z q) 2 3 T.
Proof. intros [Sz [a0 [T0 [TB [q0 [Z0 [D [W0 [I2 [I1 Dl]]]]]]]]]]. assert (AB: a<0<B) by lra. assert (HT: a<T<B) by lra. split.
 - split; [exact a0|split; [exact T0|split; [exact TB|split; [|split; [|split]]]]].
   + exact (mou_newton z a B p q Sz AB Z0). + exact (mou_crossing z p q Z0).
   + right. left. pose proof (Dl T ltac:(lra)) as P. apply (mou_apex z a B p q); auto. lra.
   + intros t Ht Al. pose proof (Dl t Ht) as P. pose proof (mou_aligned z q q0 t Al). lra.
 - rewrite (d13 z q),(d23 z q). pose proof (ie_sq z a B p q Sz AB Z0 1 T ltac:(auto) HT) as i1. pose proof (ie_sq z a B p q Sz AB Z0 2 T ltac:(auto) HT) as i2. unfold is2R in I2. unfold is1R in I1. unfold ie in i1,i2. cbn [Nat.add] in i1,i2. intro E. rewrite <- E,<- i2 in i1. apply I1. lra. Qed.
Theorem existe k C nu de : contracte k C nu de = true -> (0<Num.zz de)%Z -> (2*Num.zz nu<=Num.zz de)%Z -> centre k C = true -> exists m A B T, Statement9.eight_arc m A B T /\ Statement9.dist m 1 3 T<>Statement9.dist m 2 3 T.
Proof. intros K d0 nd Ce. destruct (existe_z k C nu de K d0 nd Ce) as [z [a [B [T [p [q H]]]]]]. exists (mou z q),a,B,T. exact (douzieme_arc z a B T p q H). Qed.
