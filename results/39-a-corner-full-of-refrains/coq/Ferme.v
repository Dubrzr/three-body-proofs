(* Pres de chaque tore de la preuve, il y a des mouvements fermes qui partent de l'arret : le theoreme de recurrence donne le nombre de tours. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Arith ClassicalChoice FunctionalExtensionality. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat PasA PasB PasC Iter Tore Kam2 Proche Retour Tours Tore5. Require Miranda. Import ListNotations. Open Scope R_scope.
Lemma dirichlet (w:R*R) et N0 : 0<et -> exists N (m1 m2:Z), (1<=N)%nat /\ (N0<=N)%nat /\ b2 (INR N*fst w-2*PI*IZR m1,INR N*snd w-2*PI*IZR m2) et.
Proof. intro He. pose proof PI_RGT_0 as pp. set (c := fun i:nat => match i with O => fst w | _ => snd w end). set (y := fun (k i:nat) => INR k*c i/(2*PI)).
 destruct (Miranda.accun 2 (fun k x => x = fun i => frac_part (y k i))) as [z [_ Z2]]. { intro k. exists (fun i => frac_part (y k i)). split; auto. intros i Hi. destruct (base_fp (y k i)). lra. }
 set (r := et/(4*PI)). assert (r0: 0<r) by (apply Rdiv_lt_0_compat; lra). destruct (Z2 r 0%nat r0) as [k [x [_ [Ex [_ Hx]]]]]. destruct (Z2 r (k+N0+1)%nat r0) as [k' [x' [Hk [Ex' [_ Hx']]]]]. subst x x'.
 exists (k'-k)%nat,(Int_part (y k' 0%nat)-Int_part (y k 0%nat))%Z,(Int_part (y k' 1%nat)-Int_part (y k 1%nat))%Z. split. lia. split. lia.
 assert (G: forall i, (i<2)%nat -> Rabs (INR (k'-k)*c i-2*PI*IZR (Int_part (y k' i)-Int_part (y k i)))<=et).
 { intros i Hi. rewrite minus_INR by lia. rewrite minus_IZR. specialize (Hx i Hi). specialize (Hx' i Hi). unfold frac_part in Hx,Hx'. replace ((INR k'-INR k)*c i-2*PI*(IZR (Int_part (y k' i))-IZR (Int_part (y k i)))) with (2*PI*((y k' i-IZR (Int_part (y k' i))-z i)-(y k i-IZR (Int_part (y k i))-z i))) by (unfold y; field; lra).
   rewrite Rabs_mult,(Rabs_right (2*PI)) by lra. replace et with (2*PI*(r+r)) by (unfold r; field; lra). apply Rmult_le_compat_l. lra. now apply ab_mi. }
 split; [exact (G 0%nat ltac:(lia))|exact (G 1%nat ltac:(lia))]. Qed.
Lemma mm X : mir (mir X) = X. Proof. apply functional_extensionality. intro i. unfold mir. rewrite <- Rmult_assoc,sig2. ring. Qed.
(* d'un arret a l'autre, puis le film a l'envers, et ainsi de suite *)
Section Pr.
Variables (Pf:vec->nat->R)(N:nat)(Z:nat->vec). Hypotheses (HN:(1<=N)%nat)(H0:mir (Z 0%nat) = Z 0%nat)(H1:mir (Z N) = Z N)(HR:forall j i, (j<N)%nat -> (i<4)%nat -> Pf (mir (Z (S j))) i = sig i*Pf (Z j) i).
Definition Wz (r:nat) : vec := if (r<=?N)%nat then Z r else mir (Z (2*N-r)%nat).
Lemma Wz1 r : (r<=N)%nat -> Wz r = Z r. Proof. intro H. unfold Wz. now rewrite (proj2 (Nat.leb_le r N) H). Qed.
Lemma Wz2 r : (N<=r)%nat -> Wz r = mir (Z (2*N-r)%nat). Proof. intro H. unfold Wz. destruct (r<=?N)%nat eqn:E; auto. apply Nat.leb_le in E. assert (r = N) by lia. subst r. replace (2*N-N)%nat with N by lia. now symmetry. Qed.
Lemma Wz3 : Wz (2*N) = Wz 0. Proof. rewrite Wz2 by lia. rewrite Wz1 by lia. now rewrite Nat.sub_diag. Qed.
Lemma WzR r i : (r<2*N)%nat -> (i<4)%nat -> Pf (mir (Wz (S r))) i = sig i*Pf (Wz r) i.
Proof. intros Hr Hi. destruct (Nat.lt_ge_cases r N) as [h|h]. rewrite !Wz1 by lia. now apply HR. rewrite !Wz2 by lia. rewrite mm. set (k := (2*N-S r)%nat). replace (2*N-r)%nat with (S k) by (unfold k; lia). rewrite (HR k i) by (unfold k; lia). rewrite <- Rmult_assoc,sig2. ring. Qed.
Theorem prolonge : exists Y:nat->vec, Y 0%nat = Z 0%nat /\ Y N = Z N /\ (forall j i, (i<4)%nat -> Pf (mir (Y (S j))) i = sig i*Pf (Y j) i) /\ forall j, exists k, (k<=N)%nat /\ (Y j = Z k \/ Y j = mir (Z k)).
Proof. exists (fun j => Wz (j mod (2*N))). split; [|split; [|split]]. - rewrite Nat.mod_0_l by lia. apply Wz1. lia. - rewrite Nat.mod_small by lia. now apply Wz1.
 - intros j i Hi. pose proof (Nat.mod_upper_bound j (2*N) ltac:(lia)) as B. pose proof (Nat.div_mod j (2*N) ltac:(lia)) as D. set (r := (j mod (2*N))%nat) in *. set (d := (j/(2*N))%nat) in *. rewrite <- (WzR r i) by auto. do 2 f_equal. destruct (Nat.eq_dec (S r) (2*N)) as [E|E].
   + rewrite E,Wz3. f_equal. symmetry. apply (Nat.mod_unique _ _ (S d)); lia. + f_equal. symmetry. apply (Nat.mod_unique _ _ d); lia.
 - intro j. pose proof (Nat.mod_upper_bound j (2*N) ltac:(lia)) as B. set (r := (j mod (2*N))%nat) in *. destruct (Nat.le_gt_cases r N) as [h|h]. exists r. split; auto. left. now apply Wz1. exists (2*N-r)%nat. split. lia. right. apply Wz2. lia. Qed.
End Pr.
Section T.
Context {L:Type} {cb:(L->R)->R->Prop}. Hypothesis C : calg cb.
Variables (om:L->R*R)(Gm:R)(tau:nat)(s:R).
Hypotheses (Ht:(1<=tau)%nat)(G0:0<=Gm)(HsD:forall k l, k<>(0,0)%Z -> sin (ph k (om l)/2)<>0)(Hc:forall k, k<>(0,0)%Z -> cb (ct om k) (Gm*nf k^tau)).
Hypotheses (Hs:0<s<=1).
Notation bd := (@bd L cb).
Variables (Ps:nat->nat->list mot)(rho a e:R)(W:nat->R).
Hypotheses (HW:forall j, ser (fun n => wps rho (Ps j n)) (W j))(e0:0<e)(ap:0<=a)(ar:a+2*e<=rho).
Variables (r0 Y0 B0 a0 x0:R)(S0:stt L).
Hypotheses (Hr0:0<r0<=1)(Y4:4<=Y0)(YB:0<=B0/\B0+1<=Y0)(Yr:20/r0<=Y0)(YK:(1+Gm)*(s*s)*(INR (fact tau)*(20/r0)^tau)<=Y0)(C1:forall j, /e*W j<=Y0)(C2:forall j, 2*(/e*/e)*W j<=Y0*s).
Notation z0 := (z0 tau Y0 x0).
Hypotheses (Hx0:0<=x0)(Hz:z0<=1/2)(Ha0:0<=a0)(Haa:a0+2*(s*z0)<=a)(Hze:s*z0<=e)(G:good (cb:=cb) Ps om s r0 B0 a0 x0 S0).
Theorem tore5 : exists T0 T1:nat->L*(R*R)->R,
 ((forall i, (i<4)%nat -> bd (r0/2) (fun p => T0 i p-K0 S0 i p) (2*(s*z0)) /\ bd (r0/2) (fun p => T1 i p-K1 S0 i p) (2*(s*z0))) /\
 (forall i p, (i<4)%nat -> Rabs (T0 i p)<=a) /\ (forall j p, (j<4)%nat -> PV Ps j T0 p = T1 j p) /\
 (forall i, (i<4)%nat -> pairs (fun _ => (0,0)) (sig i) (T0 i) /\ pairs om (sig i) (T1 i))) /\
 forall l dlt, 0<dlt -> exists (N:nat)(Y:nat->vec), (1<=N)%nat /\ (forall i, (i<4)%nat -> Rabs (Y 0%nat i-T0 i (l,(0,0)))<=dlt) /\ (forall j i, Rabs (Y j i)<=a+dlt) /\ mir (Y 0%nat) = Y 0%nat /\ mir (Y N) = Y N /\
  (forall j i, (4<=i)%nat -> Y j i = 0) /\ forall j i, (i<4)%nat -> val (Ps i) (mir (Y (Datatypes.S j))) = sig i*val (Ps i) (Y j).
Proof. destruct (tore_lim C om Gm tau s Ht G0 HsD Hc Hs Ps rho a e W HW e0 ap ar r0 Y0 B0 a0 x0 S0 Hr0 Y4 YB Yr YK C2 Hx0 Hz Ha0 Haa Hze G) as [Sn [T0 [T1 [A [Hn Lm]]]]]. exists T0,T1. split. exact A. intros l dlt Hd.
 set (r1 := r0/2). set (B1 := B0+1). set (Wm := W 0%nat+W 1%nat+W 2%nat+W 3%nat). assert (r10: 0<r1) by (unfold r1; lra). assert (B10: 1<=B1) by (unfold B1; lra).
 assert (HWm: forall j, (j<4)%nat -> W j<=Wm). { assert (w: forall j, 0<=W j) by (intro j; apply (W0 Ps rho a e W HW e0 ap ar j)). pose proof (w 0%nat). pose proof (w 1%nat). pose proof (w 2%nat). pose proof (w 3%nat). intros j Hj. unfold Wm. destruct j as [|[|[|[|j]]]]; try lia; lra. }
 pose proof (csts s Ps rho a e W r1 B1 Wm Hs HW HWm e0 ap ar r10 B10) as [_ [[cc1 _] [ke [[k0' k1'] _]]]]. set (cc := Cc s a e r1 B1 Wm) in *. set (Ke_ := Ke r1) in *. set (kk_ := kk a e r1 B1) in *.
 assert (c7: 1<=cc*cc*cc*cc*cc*cc*cc) by (assert (1<=cc*cc) by nra; assert (1<=cc*cc*cc) by nra; assert (1<=cc*cc*cc*cc) by nra; assert (1<=cc*cc*cc*cc*cc) by nra; assert (1<=cc*cc*cc*cc*cc*cc) by nra; nra). set (c7_ := cc*cc*cc*cc*cc*cc*cc) in *.
 set (et := /(153600*c7_)). assert (et0: 0<et) by (apply Rinv_0_lt_compat; lra). assert (et1: 153600*c7_*et<=1) by (unfold et; rewrite Rinv_r; lra).
 assert (g1: 0<=20*(cc*cc)*et/kk_) by (apply Rmult_le_pos; [repeat apply Rmult_le_pos; lra|apply Rlt_le,Rinv_0_lt_compat; lra]). assert (g2: 0<=16*(B1*(cc*et))/dlt) by (apply Rmult_le_pos; [repeat apply Rmult_le_pos; lra|apply Rlt_le,Rinv_0_lt_compat; lra]).
 destruct (INR_unbounded (20*(cc*cc)*et/kk_+16*(B1*(cc*et))/dlt)) as [Nm HNm]. destruct (dirichlet (om l) et Nm et0) as [N [m1 [m2 [N1 [N2 D]]]]]. apply le_INR in N2. pose proof (le_INR _ _ N1) as N3. cbn [INR] in N3. set (NN := INR N) in *.
 assert (gk: 20*(cc*cc)*(et/NN)<=kk_). { apply Rmult_le_reg_r with NN. lra. replace (20*(cc*cc)*(et/NN)*NN) with ((20*(cc*cc)*et/kk_)*kk_) by (field; lra). rewrite Rmult_comm. apply Rmult_le_compat_l; lra. }
 assert (gd: 16*(B1*(cc*(et/NN)))<=dlt). { apply Rmult_le_reg_r with NN. lra. replace (16*(B1*(cc*(et/NN)))*NN) with ((16*(B1*(cc*et))/dlt)*dlt) by (field; lra). rewrite Rmult_comm. apply Rmult_le_compat_l; lra. }
 set (ka := 20*(cc*cc)*(et/NN)) in *. assert (ka0: 0<ka). { unfold ka. apply Rmult_lt_0_compat. nra. apply Rdiv_lt_0_compat; lra. }
 set (tol := Rmin (dlt/2) (Rmin (/(16*Ke_)) (cc*(ka*ka)/Ke_))). assert (t0: 0<tol). { unfold tol. repeat apply Rmin_glb_lt. lra. apply Rinv_0_lt_compat. lra. apply Rdiv_lt_0_compat; [|lra]. apply Rmult_lt_0_compat; [lra|]. now apply Rmult_lt_0_compat. }
 assert (t1: tol<=dlt/2 /\ tol<=/(16*Ke_) /\ tol<=cc*(ka*ka)/Ke_). { unfold tol. pose proof (Rmin_l (dlt/2) (Rmin (/(16*Ke_)) (cc*(ka*ka)/Ke_))). pose proof (Rmin_r (dlt/2) (Rmin (/(16*Ke_)) (cc*(ka*ka)/Ke_))). pose proof (Rmin_l (/(16*Ke_)) (cc*(ka*ka)/Ke_)). pose proof (Rmin_r (/(16*Ke_)) (cc*(ka*ka)/Ke_)). lra. }
 assert (E: exists n, /2^n<=tol /\ forall i, (i<4)%nat -> Rabs (K0 (Sn n) i (l,(0,0))-T0 i (l,(0,0)))<=dlt/2).
 { assert (Ev: forall (u:nat->R) (m:R), is_lim_seq u m -> exists M, forall n, (M<=n)%nat -> Rabs (u n-m)<=tol). { intros u m Hu. apply is_lim_seq_spec in Hu. destruct (Hu (mkposreal tol t0)) as [M HM]. exists M. intros n Hn'. apply Rlt_le. apply (HM n Hn'). }
   destruct (Ev _ _ (Lm 0%nat (l,(0,0)) ltac:(lia))) as [M0 h0]. destruct (Ev _ _ (Lm 1%nat (l,(0,0)) ltac:(lia))) as [M1 h1]. destruct (Ev _ _ (Lm 2%nat (l,(0,0)) ltac:(lia))) as [M2 h2]. destruct (Ev _ _ (Lm 3%nat (l,(0,0)) ltac:(lia))) as [M3 h3].
   assert (Ez: is_lim_seq (fun n => /2^n) 0). { apply (is_lim_seq_ext (fun n => (/2)^n)). intro n. apply pow_inv. apply is_lim_seq_geom. rewrite Rabs_right; lra. } destruct (Ev _ _ Ez) as [M4 h4].
   exists (M0+M1+M2+M3+M4)%nat. set (n := (M0+M1+M2+M3+M4)%nat). split. specialize (h4 n ltac:(unfold n; lia)). apply Rabs_le_between in h4. lra.
   intros i Hi. apply Rle_trans with tol; [|lra]. destruct i as [|[|[|[|i]]]]; try lia; [apply h0|apply h1|apply h2|apply h3]; unfold n; lia. }
 destruct E as [n [En Tn]]. destruct (Hn n) as [r [Bb [a' [xi [Hr [HB [Ha [Hx Gn]]]]]]]]. assert (x2: 0<=xi<=tol) by lra. pose proof (p2 n) as P2. assert (Hx1: 0<=xi<=1) by lra.
 assert (kx: Ke_*xi<=1/16). { apply Rle_trans with (Ke_*/(16*Ke_)). apply Rmult_le_compat_l; lra. right. field. lra. } assert (kx2: Ke_*xi<=cc*(ka*ka)). { apply Rle_trans with (Ke_*(cc*(ka*ka)/Ke_)). apply Rmult_le_compat_l; lra. right. field. lra. }
 destruct (tours C om s Ps rho a e W r1 B1 Wm Hs HW HWm e0 ap ar r10 B10 r Bb a' xi (Sn n) l Hr HB Ha Hx1 Gn N (2*PI*IZR m1,2*PI*IZR m2) et N1 et0 et1 gk kx kx2 D) as [b [J [b0 [bN [Jb Rl]]]]]. fold cc NN in Jb.
 set (psi_ := psi (k0 (Sn n) l) (n0 (Sn n) l)) in *. set (Zz := fun j => psi_ (b j) (J j)).
 assert (Pm: forall x J, mir (psi_ x J) = psi_ (neg x) J). { intros x J'. apply functional_extensionality. intro i. unfold mir,psi_,psi. destruct (i<?4)%nat eqn:Ei; [|ring]. apply Nat.ltb_lt in Ei. unfold k0,n0. rewrite (g_p0 _ _ _ _ _ _ _ _ Gn) by auto. rewrite !(g_q0 _ _ _ _ _ _ _ _ Gn) by (auto; lia). ring. }
 assert (Nz: neg (0,0) = (0,0)) by (unfold neg; cbn [fst snd]; now rewrite Ropp_0).
 assert (Per: forall J, psi_ (2*PI*IZR m1,2*PI*IZR m2) J = psi_ (0,0) J). { intro J'. apply functional_extensionality. intro i. unfold psi_,psi. destruct (i<?4)%nat eqn:Ei; auto. apply Nat.ltb_lt in Ei. unfold k0,n0. pose proof (bd_per r _ _ l (0,0) m1 m2 (g_K0 _ _ _ _ _ _ _ _ Gn i Ei)) as p0. pose proof (bd_per r _ _ l (0,0) m1 m2 (g_N0 _ _ _ _ _ _ _ _ Gn i 0%nat Ei ltac:(lia))) as p1. pose proof (bd_per r _ _ l (0,0) m1 m2 (g_N0 _ _ _ _ _ _ _ _ Gn i 1%nat Ei ltac:(lia))) as p2_. cbn [fst snd] in p0,p1,p2_. rewrite !Rplus_0_l in p0,p1,p2_. now rewrite p0,p1,p2_. }
 assert (Bz: forall j i, (j<=N)%nat -> Rabs (Zz j i-(if (i<?4)%nat then K0 (Sn n) i (l,b j) else 0))<=dlt/2).
 { intros j i Hj. unfold Zz,psi_,psi. destruct (i<?4)%nat eqn:Ei; [|rewrite Rminus_eq_0,Rabs_R0; lra]. apply Nat.ltb_lt in Ei. unfold k0,n0. replace (K0 (Sn n) i (l,b j)+(N0 (Sn n) i 0%nat (l,b j)*fst (J j)+N0 (Sn n) i 1%nat (l,b j)*snd (J j))-K0 (Sn n) i (l,b j)) with (N0 (Sn n) i 0%nat (l,b j)*fst (J j)+N0 (Sn n) i 1%nat (l,b j)*snd (J j)) by ring.
   destruct (Jb j Hj) as [j1 j2]. assert (v: forall c, (c<2)%nat -> Rabs (N0 (Sn n) i c (l,b j))<=B1). { intros c Hc'. eapply Rle_trans; [apply (bd_abs C r _ Bb)|unfold B1; lra]. lra. now apply (g_N0 _ _ _ _ _ _ _ _ Gn). }
   eapply Rle_trans. apply (ab_pl _ _ _ _ (ab_mul _ _ _ _ (v 0%nat ltac:(lia)) j1) (ab_mul _ _ _ _ (v 1%nat ltac:(lia)) j2)). lra. }
 assert (Bk: forall j i, (i<4)%nat -> Rabs (K0 (Sn n) i (l,b j))<=a). { intros j i Hi. eapply Rle_trans; [apply (bd_abs C r _ a')|lra]. lra. now apply (g_K0 _ _ _ _ _ _ _ _ Gn). }
 assert (Bzz: forall j i, (j<=N)%nat -> Rabs (Zz j i)<=a+dlt). { intros j i Hj. specialize (Bz j i Hj). destruct (i<?4)%nat eqn:Ei. - apply Nat.ltb_lt in Ei. specialize (Bk j i Ei). replace (Zz j i) with ((Zz j i-K0 (Sn n) i (l,b j))+K0 (Sn n) i (l,b j)) by ring. eapply Rle_trans. apply (ab_pl _ _ _ _ Bz Bk). lra. - rewrite Rminus_0_r in Bz. lra. }
 destruct (prolonge (fun X i => val (Ps i) X) N Zz N1) as [Y [Y1 [Y2 [Y3 Y5]]]].
 - unfold Zz. rewrite Pm,b0,Nz. reflexivity. - unfold Zz. rewrite Pm,bN,Per. replace (neg (2*PI*IZR m1,2*PI*IZR m2)) with (2*PI*IZR (-m1),2*PI*IZR (-m2)) by (unfold neg; cbn [fst snd]; rewrite !opp_IZR; f_equal; ring).
   apply functional_extensionality. intro i. unfold psi_,psi. destruct (i<?4)%nat eqn:Ei; auto. apply Nat.ltb_lt in Ei. unfold k0,n0. pose proof (bd_per r _ _ l (0,0) (-m1) (-m2) (g_K0 _ _ _ _ _ _ _ _ Gn i Ei)) as p0. pose proof (bd_per r _ _ l (0,0) (-m1) (-m2) (g_N0 _ _ _ _ _ _ _ _ Gn i 0%nat Ei ltac:(lia))) as p1. pose proof (bd_per r _ _ l (0,0) (-m1) (-m2) (g_N0 _ _ _ _ _ _ _ _ Gn i 1%nat Ei ltac:(lia))) as p2_. cbn [fst snd] in p0,p1,p2_. rewrite !Rplus_0_l in p0,p1,p2_. now rewrite p0,p1,p2_.
 - intros j i Hj Hi. cbv beta. unfold Zz. rewrite Pm. now apply Rl.
 - assert (sg: forall k X c, Rabs (X k)<=c -> Rabs (mir X k)<=c). { intros k X c H. unfold mir. rewrite Rabs_mult,sgb,Rmult_1_l. exact H. }
   exists N,Y. split; auto. split; [|split; [|split; [|split; [|split]]]].
   + intros i Hi. rewrite Y1. pose proof (Bz 0%nat i ltac:(lia)) as h. rewrite (proj2 (Nat.ltb_lt i 4) Hi) in h. rewrite b0 in h. replace (Zz 0%nat i-T0 i (l,(0,0))) with ((Zz 0%nat i-K0 (Sn n) i (l,(0,0)))+(K0 (Sn n) i (l,(0,0))-T0 i (l,(0,0)))) by ring. eapply Rle_trans. apply (ab_pl _ _ _ _ h (Tn i Hi)). lra.
   + intros j i. destruct (Y5 j) as [k [Hk [->| ->]]]. now apply Bzz. apply sg. now apply Bzz.
   + rewrite Y1. unfold Zz. rewrite Pm,b0,Nz. reflexivity.
   + rewrite Y2. unfold Zz. rewrite Pm,bN,Per. replace (neg (2*PI*IZR m1,2*PI*IZR m2)) with (2*PI*IZR (-m1),2*PI*IZR (-m2)) by (unfold neg; cbn [fst snd]; rewrite !opp_IZR; f_equal; ring).
     apply functional_extensionality. intro i. unfold psi_,psi. destruct (i<?4)%nat eqn:Ei; auto. apply Nat.ltb_lt in Ei. unfold k0,n0. pose proof (bd_per r _ _ l (0,0) (-m1) (-m2) (g_K0 _ _ _ _ _ _ _ _ Gn i Ei)) as p0. pose proof (bd_per r _ _ l (0,0) (-m1) (-m2) (g_N0 _ _ _ _ _ _ _ _ Gn i 0%nat Ei ltac:(lia))) as p1. pose proof (bd_per r _ _ l (0,0) (-m1) (-m2) (g_N0 _ _ _ _ _ _ _ _ Gn i 1%nat Ei ltac:(lia))) as p2_. cbn [fst snd] in p0,p1,p2_. rewrite !Rplus_0_l in p0,p1,p2_. now rewrite p0,p1,p2_.
   + intros j i Hi. assert (z: forall k, Zz k i = 0) by (intro k; unfold Zz,psi_,psi; now rewrite (proj2 (Nat.ltb_ge i 4) Hi)). destruct (Y5 j) as [k [Hk [->| ->]]]. apply z. unfold mir. rewrite z. ring.
   + intros j i Hi. now apply Y3. Qed.
End T.
Print Assumptions tore5.
