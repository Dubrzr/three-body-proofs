(* Le theoreme de KAM encore, avec la suite des tores presque invariants qui tend vers le tore ; puis, pres de chaque tore, des mouvements fermes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List ClassicalChoice FunctionalExtensionality. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat PasA PasB PasC Iter Tore Kam2 Proche Retour Tours. Import ListNotations. Open Scope R_scope.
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
Theorem tore_lim : exists (Sn:nat->stt L) (T0 T1:nat->L*(R*R)->R),
 ((forall i, (i<4)%nat -> bd (r0/2) (fun p => T0 i p-K0 S0 i p) (2*(s*z0)) /\ bd (r0/2) (fun p => T1 i p-K1 S0 i p) (2*(s*z0))) /\
 (forall i p, (i<4)%nat -> Rabs (T0 i p)<=a) /\ (forall j p, (j<4)%nat -> PV Ps j T0 p = T1 j p) /\
 (forall i, (i<4)%nat -> pairs (fun _ => (0,0)) (sig i) (T0 i) /\ pairs om (sig i) (T1 i))) /\
 (forall n, exists r B a' xi, r0/2<=r /\ 0<=B<=B0+1 /\ 0<=a'<=a /\ 0<=xi<=/2^n /\ good (cb:=cb) Ps om s r B a' xi (Sn n)) /\
 (forall i p, (i<4)%nat -> is_lim_seq (fun n => K0 (Sn n) i p) (T0 i p)).
Proof. destruct (suite C om Gm tau s Ht G0 HsD Hc Hs Ps rho a e W HW e0 ap ar r0 Y0 B0 a0 x0 S0 Hr0 Y4 YB Yr YK C2 Hx0 Hz Ha0 Haa Hze G) as [Sn [Sn0 HS]].
 pose proof (bd_calg C (r0/2) ltac:(lra)) as CB. pose proof (z00 tau Ht Y0 x0 Y4 Hx0) as z1.
 assert (Hsum: ser (fun n => s*(z0*/2^n)) (2*(s*z0))). { apply (ser_val _ (s*z0*2)); [|ring]. apply (ser_ext (fun n => s*z0*/2^n)). intro n. ring. apply ser_scal. exact geo2. }
 assert (zb: forall n, s*zn tau s Y0 x0 n<=s*(z0*/2^n)). { intro n. apply Rmult_le_compat_l. lra. apply (zn_b tau s Ht Hs r0 Y0 B0 x0 Hr0 Y4 YB Hx0 Hz n). }
 assert (X0: forall i, exists g:L*(R*R)->R, (i<4)%nat -> (forall p, is_lim_seq (fun n => K0 (Sn n) i p) (g p)) /\ bd (r0/2) (fun p => g p-K0 S0 i p) (2*(s*z0))).
 { intro i. destruct (Nat.lt_ge_cases i 4) as [Hi|Hi]; [|exists (fun _ => 0); lia]. destruct (lim_b CB (fun n => K0 (Sn n) i) (fun n => s*(z0*/2^n)) (2*(s*z0))) as [g [g1 g2]]; auto. intro n. eapply (b_le_ (cb:=cb)); [apply zb|]. now apply HS. exists g. intros _. rewrite Sn0 in g2. auto. }
 assert (X1: forall i, exists g:L*(R*R)->R, (i<4)%nat -> (forall p, is_lim_seq (fun n => K1 (Sn n) i p) (g p)) /\ bd (r0/2) (fun p => g p-K1 S0 i p) (2*(s*z0))).
 { intro i. destruct (Nat.lt_ge_cases i 4) as [Hi|Hi]; [|exists (fun _ => 0); lia]. destruct (lim_b CB (fun n => K1 (Sn n) i) (fun n => s*(z0*/2^n)) (2*(s*z0))) as [g [g1 g2]]; auto. intro n. eapply (b_le_ (cb:=cb)); [apply zb|]. now apply HS. exists g. intros _. rewrite Sn0 in g2. auto. }
 apply choice in X0 as [T0 HT0]. apply choice in X1 as [T1 HT1]. exists Sn,T0,T1. split; [|split; [|intros i p Hi; now apply HT0]].
 2:{ intro n. destruct (HS n) as [Bn _]. unfold bon in Bn. pose proof (p2 n) as P2. exists (rn r0 n),(Iter.Bn tau s Y0 B0 x0 n),(an tau s Y0 a0 x0 n),(xn tau s Y0 x0 n).
   pose proof (rn0 r0 Hr0 n) as Rn. pose proof (an_b tau s Ht Hs r0 Y0 B0 a0 x0 Hr0 Y4 YB Hx0 Hz n) as [A1 A2]. pose proof (Bn_b tau s Ht Hs r0 Y0 B0 x0 Hr0 Y4 YB Hx0 Hz n) as [b1 b2]. assert (sz: 0<=s*z0) by (apply Rmult_le_pos; lra).
   assert (h1: 2*(s*z0)*(1-/2^n)<=2*(s*z0)*1) by (apply Rmult_le_compat_l; lra). assert (h2: 2*z0*(1-/2^n)<=2*z0*1) by (apply Rmult_le_compat_l; lra).
   pose proof (xn0 tau s Ht Hs Y0 x0 Y4 Hx0 n) as x1. pose proof (zn_b tau s Ht Hs r0 Y0 B0 x0 Hr0 Y4 YB Hx0 Hz n) as [_ z2]. assert (xz: xn tau s Y0 x0 n<=zn tau s Y0 x0 n). { unfold zn. rewrite <- (Rmult_1_l (xn tau s Y0 x0 n)) at 1. apply Rmult_le_compat_r; auto. apply pow_R1_Rle. pose proof (Yn0 tau Ht Y0 Y4 (S n)). lra. }
   assert (h3: z0*/2^n<=1*/2^n) by (apply Rmult_le_compat_r; lra). split; [lra|]. split; [lra|]. split; [lra|]. split; [lra|]. exact Bn. }
 assert (Ka: forall n i p, (i<4)%nat -> Rabs (K0 (Sn n) i p)<=a). { intros n i p Hi. destruct (HS n) as [Bn _]. unfold bon in Bn. pose proof (g_K0 _ _ _ _ _ _ _ _ Bn i Hi) as Q. pose proof (rn0 r0 Hr0 n) as Rn. pose proof (ca_abs _ (bd_calg C (rn r0 n) ltac:(lra)) _ _ p Q) as Q'. eapply Rle_trans; [exact Q'|]. pose proof (an_b tau s Ht Hs r0 Y0 B0 a0 x0 Hr0 Y4 YB Hx0 Hz n) as [_ A2]. pose proof (p2 n) as P2. assert (0<=s*z0) by (apply Rmult_le_pos; lra). assert (2*(s*z0)*(1-/2^n)<=2*(s*z0)*1) by (apply Rmult_le_compat_l; lra). lra. }
 assert (Ta: forall i p, (i<4)%nat -> Rabs (T0 i p)<=a). { intros i p Hi. destruct (HT0 i Hi) as [L0 _]. specialize (L0 p). apply is_lim_seq_abs in L0. apply (is_lim_seq_le (fun n => Rabs (K0 (Sn n) i p)) (fun _ => a) (Rabs (T0 i p)) a); auto. apply is_lim_seq_const. }
 split; [|split; [exact Ta|split]].
 - intros i Hi. split. now apply HT0. now apply HT1.
 - intros j p Hj. assert (W0: 0<=W j). { eapply ser_pos; [|apply (HW j)]. intro n. apply wps0. lra. }
   (* les quatre coordonnees de K0 et celle de K1 sont proches de leurs limites a partir d'un rang *)
   assert (E: forall eta, 0<eta -> exists n, (forall i, (i<4)%nat -> Rabs (T0 i p-K0 (Sn n) i p)<=eta) /\ Rabs (T1 j p-K1 (Sn n) j p)<=eta /\ Rabs (eK Ps (Sn n) j p)<=eta).
   { intros eta He. assert (Ev: forall (u:nat->R) (l:R), is_lim_seq u l -> exists N, forall n, (N<=n)%nat -> Rabs (l-u n)<=eta). { intros u l Hu. apply is_lim_seq_spec in Hu. destruct (Hu (mkposreal eta He)) as [N HN]. exists N. intros n Hn. rewrite Rabs_minus_sym. apply Rlt_le. apply (HN n Hn). }
     destruct (Ev _ _ (proj1 (HT0 0%nat ltac:(lia)) p)) as [N0 h0]. destruct (Ev _ _ (proj1 (HT0 1%nat ltac:(lia)) p)) as [N1 h1]. destruct (Ev _ _ (proj1 (HT0 2%nat ltac:(lia)) p)) as [N2 h2]. destruct (Ev _ _ (proj1 (HT0 3%nat ltac:(lia)) p)) as [N3 h3]. destruct (Ev _ _ (proj1 (HT1 j Hj) p)) as [N4 h4].
     assert (Ez: is_lim_seq (fun n => /2^n) 0). { apply (is_lim_seq_ext (fun n => (/2)^n)). intro n. apply pow_inv. apply is_lim_seq_geom. rewrite Rabs_right; lra. } destruct (Ev _ _ Ez) as [N5 h5].
     exists (N0+N1+N2+N3+N4+N5)%nat. set (n := (N0+N1+N2+N3+N4+N5)%nat). split. intros [|[|[|[|i]]]] Hi; try lia; [apply h0|apply h1|apply h2|apply h3]; unfold n; lia. split. apply h4. unfold n; lia.
     destruct (HS n) as [Bn _]. unfold bon in Bn. pose proof (g_eK _ _ _ _ _ _ _ _ Bn j Hj) as Q. pose proof (rn0 r0 Hr0 n) as Rn. pose proof (ca_abs _ (bd_calg C (rn r0 n) ltac:(lra)) _ _ p Q) as Q'. eapply Rle_trans; [exact Q'|]. specialize (h5 n ltac:(unfold n; lia)). rewrite Rminus_0_l,Rabs_Ropp in h5. pose proof (p2 n) as P2. rewrite Rabs_right in h5 by lra.
     pose proof (xn0 tau s Ht Hs Y0 x0 Y4 Hx0 n) as x1. pose proof (zn_b tau s Ht Hs r0 Y0 B0 x0 Hr0 Y4 YB Hx0 Hz n) as [_ z2]. assert (xz: xn tau s Y0 x0 n<=zn tau s Y0 x0 n). { unfold zn. rewrite <- (Rmult_1_l (xn tau s Y0 x0 n)) at 1. apply Rmult_le_compat_r; auto. apply pow_R1_Rle. pose proof (Yn0 tau Ht Y0 Y4 (S n)). lra. }
     assert (s3: 0<=s*s*s<=1). { split. repeat apply Rmult_le_pos; lra. replace 1 with (1*1*1) by ring. repeat apply Rmult_le_compat; try lra; try (apply Rmult_le_pos; lra). } apply Rle_trans with (1*xn tau s Y0 x0 n). apply Rmult_le_compat_r; lra. assert (z0*/2^n<=1*/2^n) by (apply Rmult_le_compat_r; lra). lra. }
   apply Rminus_diag_uniq. apply Rabs_eq_0_le. intros eps Heps. set (K := (/e*1+/e*/e*(1*1))*W j+2). assert (ie: 0</e) by (apply Rinv_0_lt_compat; auto). assert (K0': 0<K). { unfold K. assert (0<=(/e*1+/e*/e*(1*1))*W j). apply Rmult_le_pos; auto. assert (0</e*/e) by now apply Rmult_lt_0_compat. lra. lra. }
   set (eta := Rmin (Rmin 1 e) (eps/K)). assert (eta0: 0<eta) by (unfold eta; apply Rmin_glb_lt; [apply Rmin_glb_lt; lra|now apply Rdiv_lt_0_compat]). assert (eta1: eta<=1) by (unfold eta; eapply Rle_trans; [apply Rmin_l|apply Rmin_l]). assert (eta2: eta<=e) by (unfold eta; eapply Rle_trans; [apply Rmin_l|apply Rmin_r]). assert (eta3: eta*K<=eps). { apply Rle_trans with (eps/K*K). apply Rmult_le_compat_r. lra. unfold eta. apply Rmin_r. right. field. lra. }
   destruct (E eta eta0) as [n [h1 [h2 h3]]]. unfold eK in h3.
   assert (V: Rabs (PV Ps j T0 p-PV Ps j (K0 (Sn n)) p)<=(/e*eta+/e*/e*(eta*eta))*W j).
   { unfold PV. rewrite (val_ext (Ps j) (at4 T0 p) (vad (at4 (K0 (Sn n)) p) (fun i => at4 T0 p i-at4 (K0 (Sn n)) p i))) by (intro i; unfold vad; ring). apply (val_cont (Ps j) rho (W j) a e); auto. lra. intro i. apply (at4_all _ (fun z => Rabs z<=a)). intros i' Hi'. now apply Ka. now rewrite Rabs_R0. intro i. unfold at4. destruct (i<?4)%nat eqn:Qi. apply h1. now apply Nat.ltb_lt. rewrite Rminus_eq_0,Rabs_R0. lra. }
   replace (PV Ps j T0 p-T1 j p) with ((PV Ps j T0 p-PV Ps j (K0 (Sn n)) p)+(PV Ps j (K0 (Sn n)) p-K1 (Sn n) j p)-(T1 j p-K1 (Sn n) j p)) by ring. eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp. eapply Rle_trans. apply Rplus_le_compat_r. apply Rabs_triang.
   assert (V2: (/e*eta+/e*/e*(eta*eta))*W j<=eta*((/e*1+/e*/e*(1*1))*W j)). { replace (eta*((/e*1+/e*/e*(1*1))*W j)) with ((/e*eta+/e*/e*(eta*1))*W j) by ring. apply Rmult_le_compat_r; auto. apply Rplus_le_compat_l. apply Rmult_le_compat_l. apply Rlt_le. now apply Rmult_lt_0_compat. apply Rmult_le_compat_l; lra. } unfold K in eta3. lra.
 - intros i Hi. assert (Pl: forall (u v:nat->R) (l m c:R), is_lim_seq u l -> is_lim_seq v m -> (forall n, u n = c*v n) -> l = c*m). { intros u v l m c Hu Hv E. apply (is_lim_seq_scal_l v c m) in Hv. cbn in Hv. apply (is_lim_seq_ext _ u) in Hv; [|intro n; now rewrite E]. apply is_lim_seq_unique in Hu,Hv. rewrite Hu in Hv. injection Hv as ->. reflexivity. }
   split; intros l x.
   + apply (Pl (fun n => K0 (Sn n) i (l,ref (0,0) x)) (fun n => K0 (Sn n) i (l,x))). apply HT0; auto. apply HT0; auto. intro n. rewrite ref0. destruct (HS n) as [Bn _]. now apply (g_p0 _ _ _ _ _ _ _ _ Bn).
   + apply (Pl (fun n => K1 (Sn n) i (l,ref (om l) x)) (fun n => K1 (Sn n) i (l,x))). apply HT1; auto. apply HT1; auto. intro n. destruct (HS n) as [Bn _]. now apply (g_p1 _ _ _ _ _ _ _ _ Bn). Qed.
End T.
