(* Une application analytique de R^4 dont la torsion n'est pas degeneree : le theoreme KAM s'applique, apres changement de variables. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat Echelle Init Init2 Init3 Kam1 Kam2 An Germ CosAn Norm Mots Grando Etape Etape2 Lineaire Base Forme Forme2 Dev Uni Fin4. Import ListNotations. Open Scope R_scope.
Lemma angle c s : c*c+s*s = 1 -> exists t, cos t = c /\ sin t = s.
Proof. intro H. assert (B: -1<=c<=1) by nra. pose proof (cos_acos c B) as E. pose proof (sin2_cos2 (acos c)) as Q. unfold Rsqr in Q. rewrite E in Q. assert (F: (sin (acos c)-s)*(sin (acos c)+s) = 0) by nra. apply Rmult_integral in F as [F|F]. exists (acos c). split; auto; lra. exists (-acos c). rewrite cos_neg,sin_neg. split; auto; lra. Qed.
Lemma cos1 x : Rabs (cos x-1)<=x*x/2.
Proof. pose proof (cos_2a_sin (x/2)) as E. replace (2*(x/2)) with x in E by field. rewrite E. replace (1-2*sin (x/2)*sin (x/2)-1) with (-(2*(sin (x/2)*sin (x/2)))) by ring. rewrite Rabs_Ropp,Rabs_right by nra. assert (H: Rabs (sin (x/2))<=Rabs (x/2)). { pose proof (bounded_variation sin (fun x => cos x) 1 0 (x/2)) as Q. rewrite sin_0,!Rminus_0_r,Rmult_1_l in Q. apply Q. intros t _. split. apply is_derive_sin. apply Rabs_le. apply COS_bound. }
 assert (sin (x/2)*sin (x/2)<=x/2*(x/2)). { rewrite <- (Rabs_right (sin (x/2)*sin (x/2))),<- (Rabs_right (x/2*(x/2))),!Rabs_mult by nra. apply Rmult_le_compat; auto; apply Rabs_pos. } lra. Qed.
Lemma sin1 x : Rabs x<=1 -> Rabs (sin x-x)<=x*x/2.
Proof. intro H. pose proof (bounded_variation (fun t => sin t-t) (fun t => cos t-1) (x*x/2) 0 x) as Q. cbv beta in Q. rewrite sin_0,!Rminus_0_r in Q. assert (Rabs (sin x-x)<=x*x/2*Rabs x). { apply Q. intros t Ht. split. auto_derive; auto; ring. eapply Rle_trans; [apply cos1|]. rewrite Rminus_0_r in Ht. assert (t*t<=x*x). { rewrite <- (Rabs_right (t*t)),<- (Rabs_right (x*x)),!Rabs_mult by nra. apply Rmult_le_compat; auto; apply Rabs_pos. } lra. }
 assert (x*x/2*Rabs x<=x*x/2*1) by (apply Rmult_le_compat_l; nra). lra. Qed.
Lemma OO_dl b c : OO 2 (fun X => RtoC (dl_ b c X)).
Proof. exists (Rabs (b c 0%nat)+Rabs (b c 1%nat)),1. pose proof (Rabs_pos (b c 0%nat)) as b0. pose proof (Rabs_pos (b c 1%nat)) as b1. split. lra. split. lra. intros t X Ht B. rewrite Cmod_R. unfold dl_. assert (Q: forall i, 0<=X i*X i<=t*t). { intro i. specialize (B i). split. nra. rewrite <- (Rabs_right (X i*X i)) by nra. rewrite Rabs_mult. pose proof (Rabs_pos (X i)). nra. }
 pose proof (Q 0%nat). pose proof (Q 1%nat). pose proof (Q 2%nat). pose proof (Q 3%nat). unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/2)) by lra. assert (Rabs (b c 0%nat*(X 0%nat*X 0%nat+X 2%nat*X 2%nat))<=Rabs (b c 0%nat)*(2*(t*t))) by (rewrite Rabs_mult; apply Rmult_le_compat_l; auto; rewrite Rabs_right; lra). assert (Rabs (b c 1%nat*(X 1%nat*X 1%nat+X 3%nat*X 3%nat))<=Rabs (b c 1%nat)*(2*(t*t))) by (rewrite Rabs_mult; apply Rmult_le_compat_l; auto; rewrite Rabs_right; lra).
 pose proof (Rabs_triang (b c 0%nat*(X 0%nat*X 0%nat+X 2%nat*X 2%nat)) (b c 1%nat*(X 1%nat*X 1%nat+X 3%nat*X 3%nat))). cbn [pow]. rewrite Rmult_1_r. lra. Qed.
Lemma OO_cs (d:vec->R) : OO 2 (fun X => RtoC (d X)) -> OO 4 (fun X => ((cos (d X),sin (d X))-(1,d X))%C).
Proof. intros [M [r [m0 [r0 H]]]]. exists (M*M),(Rmin r (/(M+1))). assert (P: 0</(M+1)) by (apply Rinv_0_lt_compat; lra). split. nra. split. now apply Rmin_glb_lt. intros t X Ht B. pose proof (Rmin_l r (/(M+1))). pose proof (Rmin_r r (/(M+1))). pose proof (H t X ltac:(lra) B) as h. rewrite Cmod_R in h.
 assert (t1: t<=1). { apply Rle_trans with (/(M+1)). lra. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. } assert (mt: M*t<=1). { apply Rle_trans with ((M+1)*/(M+1)). apply Rmult_le_compat; lra. right. field. lra. }
 assert (M*t^2<=1). { cbn [pow]. rewrite Rmult_1_r,<- Rmult_assoc. apply Rle_trans with (1*1). apply Rmult_le_compat; try lra. apply Rmult_le_pos; lra. lra. } assert (D: Rabs (d X)<=1) by lra. replace ((cos (d X),sin (d X))-(1,d X))%C with (cos (d X)-1,sin (d X)-d X) by (apply injective_projections; cbn; ring).
 eapply Rle_trans; [apply mod2|]. pose proof (cos1 (d X)). pose proof (sin1 (d X) D). assert (d X*d X<=M*M*t^4). { rewrite <- (Rabs_right (d X*d X)),Rabs_mult by nra. replace (M*M*t^4) with (M*t^2*(M*t^2)) by ring. apply Rmult_le_compat; auto; apply Rabs_pos. } lra. Qed.
Definition f4 (l:list mot) := filter (fun t => forallb (fun i => Nat.ltb i 4) (snd t)) l.
Lemma mon_tr w X : mon w (tr X) = if forallb (fun i => Nat.ltb i 4) w then mon w X else 0.
Proof. induction w as [|i w IH]; cbn [mon forallb]. reflexivity. rewrite IH. unfold tr at 1. destruct (Nat.ltb i 4); cbn [andb]. destruct (forallb _ w); ring. ring. Qed.
Lemma f4_pl X l : pl (fun w => mon w X) (f4 l) = pl (fun w => mon w (tr X)) l.
Proof. unfold f4. induction l as [|[c w] l IH]; cbn [filter snd]. reflexivity. rewrite pl_c. cbn [fst snd]. rewrite mon_tr,<- IH. destruct (forallb _ w); rewrite ?pl_c; cbn [fst snd]; ring. Qed.
Lemma petit_rayon (s:nat->list mot) r r' W : 0<r'<=r -> ser (fun n => wps r (s n)) W -> exists W', ser (fun n => wps r' (s n)) W'.
Proof. intros H HW. destruct (ser_ex (fun n => wps r' (s n)) (fun n => wps r (s n)) W) as [W' [H1 _]]; auto; [|now exists W']. intro n. rewrite Rabs_right by (apply Rle_ge,wps0; lra). unfold wps. induction (s n) as [|t l IH]; cbn [fold_right]. lra. apply Rplus_le_compat; auto. apply Rmult_le_compat_l. apply Rabs_pos. apply pow_incr. lra. Qed.
(* une fonction analytique de quatre variables, donnee par une serie sur ces quatre lettres *)
Lemma serie4 f : An f -> (forall X, f (tr X) = f X) -> exists r s W, 0<r /\ ser (fun n => wps r (s n)) W /\ forall X, bv (tr X) r -> val s X = f X.
Proof. intros [r [m [r0 [s [W [HW [_ Hf]]]]]]] HT. destruct (ser_ex (fun n => wps r (f4 (s n))) (fun n => wps r (s n)) W) as [W' [H1 _]]; auto. intro n. rewrite Rabs_right by (apply Rle_ge,wps0; lra). apply flt_wps. lra. exists r,(fun n => f4 (s n)),W'. split; auto. split; auto.
 intros X B. rewrite <- HT. pose proof (Hf (exist _ (tr X) B)) as V. unfold res in V. cbn [proj1_sig] in V. rewrite V. unfold val. apply Series_ext. intro n. apply f4_pl. Qed.
Definition bk (v:nat->nat->nat->R) (c k:nat) : R := 2*bR v c k.
Section K.
Variable v : nat->nat->nat->R. Variable P : vec->vec.
Hypotheses (dA:detr (lA v)<>0)(dD:detr (lD v)<>0)(dAU:detr (mmr (lA v) (UU v))<>0)(dCU:detr (mmr (lC v) (UU v))<>0)(p1:0<L1 v)(p2:0<L2 v)(ps:0<=dsc Rplus Rminus Rmult IZR (gr v)).
Hypothesis HPr : forall i, (i<4)%nat -> EQ 4 (fun X => lr (P X) i) (fun X => lr (lp v X) i+pw 2 (cq2 v i) (lr X)+pw 3 (cq3 v i) (lr X))%C.
Hypotheses (N2:nr v 2%nat)(N3:nr v 3%nat)(N4:nr v 4%nat)(HA:AnV P)(Db:bR v 0%nat 0%nat*bR v 1%nat 1%nat-bR v 0%nat 1%nat*bR v 1%nat 0%nat<>0).
Definition Phie (e:nat->list nat->C) (X:vec) : vec := S0 v (Ph 2 (F2 v) (Ph 3 (Fs (uR v) (d1R v)) (Ph 4 (Fs (uR v) e) X))).
Definition Psie (e:nat->list nat->C) (W:vec) : vec := Ph 4 (fun i w => -Gs (uR v) e i w)%C (Ph 3 (fun i w => -Gs (uR v) (d1R v) i w)%C (Ph 2 (fun i w => -G2 v i w)%C (S1 v W))).
Lemma tour_e e X : tour (uR v) 4 e (Pc v P) X = Psie e (P (Phie e X)). Proof. reflexivity. Qed.
Lemma AnV_Phie e : AnV (Phie e).
Proof. unfold Phie. apply (AnV_comp (fun X => Ph 2 _ (Ph 3 _ (Ph 4 _ X))) (S0 v)); [|apply AnV_S0]. apply (AnV_comp (fun X => Ph 3 _ (Ph 4 _ X)) (Ph 2 _)); [|apply AnV_Ph; lia]. apply (AnV_comp (Ph 4 _) (Ph 3 _)); apply AnV_Ph; lia. Qed.
Lemma AnV_Psie e : AnV (Psie e).
Proof. unfold Psie. apply (AnV_comp (fun X => Ph 3 _ (Ph 2 _ (S1 v X))) (Ph 4 _)); [|apply AnV_Ph; lia]. apply (AnV_comp (fun X => Ph 2 _ (S1 v X)) (Ph 3 _)); [|apply AnV_Ph; lia]. apply (AnV_comp (S1 v) (Ph 2 _)); [apply AnV_S1|apply AnV_Ph; lia]. Qed.
Definition Pe e X := Psie e (P (Phie e X)).
Lemma AnV_Pe e : AnV (Pe e). Proof. unfold Pe. apply (AnV_comp (fun X => P (Phie e X)) (Psie e)); [|apply AnV_Psie]. apply (AnV_comp (Phie e) P); auto. apply AnV_Phie. Qed.
(* la rotation RR, en lettres complexes *)
Lemma RR_zz al b X j t : (j<2)%nat -> co j al/2 = t -> zz (fun i => RR al b i X) j = ((cos t,sin t)*((cos (dl_ b j X),sin (dl_ b j X))*zz X j))%C.
Proof. intros Hj E. destruct j as [|[|j]]; try lia; unfold zz,RR; rewrite !ww_dl,E,cos_plus,sin_plus; apply injective_projections; cbn [fst snd Cmult]; ring. Qed.
Lemma RR_dev al t1 t2 : cos t1 = C1 v -> sin t1 = Lineaire.S1 v -> cos t2 = C2 v -> sin t2 = Lineaire.S2 v -> al = (2*t1,2*t2) -> forall j, (j<2)%nat -> EQ 5 (fun X => zz (fun i => RR al (bk v) i X) j) (fun X => uR v j*zz X j+pw 3 (ro3 v j) (zz X))%C.
Proof. intros c1' s1' c2' s2' E j Hj. assert (U: exists t, co j al/2 = t /\ uR v j = (cos t,sin t)). { subst al. destruct j as [|[|j]]; try lia; [exists t1|exists t2]; (split; [cbn [co fst snd]; field|]); unfold uR,u_; [rewrite c1',s1'|rewrite c2',s2']; reflexivity. }
 destruct U as [t [U1' U2']]. apply (OO_ext' 5 (fun X => (uR v j*(((cos (dl_ (bk v) j X),sin (dl_ (bk v) j X))-(1%R,dl_ (bk v) j X))*zz X j))%C)).
 - intro X. rewrite (RR_zz al (bk v) X j t Hj U1'),<- U2'. rewrite ro3_b by auto. assert (D: dl_ (bk v) j X = bR v j 0%nat*(X 0%nat*X 0%nat+X 2%nat*X 2%nat)+bR v j 1%nat*(X 1%nat*X 1%nat+X 3%nat*X 3%nat)) by (unfold dl_,bk; field). rewrite <- D. set (d := dl_ (bk v) j X). replace (1%R,d) with (1+Ci*RtoC d)%C by (apply injective_projections; cbn; ring). ring.
 - apply OO_scal. apply (OO_mult 4 1). apply OO_cs, OO_dl. apply OO_zz. lia. Qed.
Lemma zz_moins A B j : zz (fun i => A i-B i) j = (zz A j-zz B j)%C. Proof. destruct j as [|[|[|j]]]; unfold zz; apply injective_projections; cbn; ring. Qed.
Theorem kam_P : exists e rho, 0<rho /\ forall eps, 0<eps<=rho -> exists c, 0<c /\ forall (Cv:nat->R*R*R) t, recouvre Cv (reste (Pe e) eps) -> ser (fun n => snd (Cv n)*snd (Cv n)) t -> c<=t.
Proof. destruct (ordre4 v P dA dD dAU dCU p1 p2 ps HPr N2 N3 N4 HA) as [e E]. exists e. destruct (cs1 v p1 p2) as [e1 [e2 _]]. destruct (angle _ _ e1) as [t1 [c1' s1']]. destruct (angle _ _ e2) as [t2 [c2' s2']]. set (al := (2*t1,2*t2)).
 pose proof (RR_dev al t1 t2 c1' s1' c2' s2' eq_refl) as ER. set (D := fun j X => Pe e X j-RR al (bk v) j X).
 assert (Dz: forall j, (j<2)%nat -> OO 5 (fun X => zz (fun i => D i X) j)). { intros j Hj. apply (OO_ext' 5 (fun X => zz (Pe e X) j-zz (fun i => RR al (bk v) i X) j)%C). intro X. unfold D. now rewrite zz_moins. apply (EQ_trans 5 _ (fun X => (uR v j*zz X j+pw 3 (ro3 v j) (zz X))%C)). exact (E j Hj). apply EQ_sym. now apply ER. }
 assert (D5: forall j, (j<4)%nat -> OO 5 (fun X => RtoC (D j X))). { intros j Hj. assert (Q: exists i, (i<2)%nat /\ (forall X, D j X = fst (zz (fun i => D i X) i) \/ D j X = snd (zz (fun i => D i X) i))) by (destruct j as [|[|[|[|j]]]]; try lia; [exists 0%nat|exists 1%nat|exists 0%nat|exists 1%nat]; (split; [lia|intro X; unfold zz; cbn [fst snd]; auto])).
  destruct Q as [i [Hi Q]]. destruct (Dz i Hi) as [M [r [m0 [r0 H]]]]. exists M,r. split; auto. split; auto. intros t X Ht B. rewrite Cmod_R. eapply Rle_trans; [|exact (H t X Ht B)]. destruct (mod_fs (zz (fun i => D i X) i)) as [a b]. destruct (Q X) as [-> | ->]; auto. }
 assert (DA: forall j, An (D j)) by (intro j; apply An_minus; [exact (proj1 (proj1 (AnV_Pe e) j))|apply An_RR]).
 destruct (ordre5 _ (DA 0%nat) (D5 0%nat ltac:(lia))) as [r0 [g0 [V0 [a0 [b0 [o0 h0]]]]]]. destruct (ordre5 _ (DA 1%nat) (D5 1%nat ltac:(lia))) as [r1 [g1 [V1 [a1 [b1 [o1 h1]]]]]]. destruct (ordre5 _ (DA 2%nat) (D5 2%nat ltac:(lia))) as [r2 [g2 [V2 [a2 [b2 [o2 h2]]]]]]. destruct (ordre5 _ (DA 3%nat) (D5 3%nat ltac:(lia))) as [r3 [g3 [V3 [a3 [b3 [o3 h3]]]]]].
 assert (PA: forall j, exists r s W, 0<r /\ ser (fun n => wps r (s n)) W /\ forall X, bv (tr X) r -> val s X = Pe e X j) by (intro j; apply (serie4 (fun X => Pe e X j)); [exact (proj1 (proj1 (AnV_Pe e) j))|reflexivity]).
 destruct (PA 0%nat) as [R0' [q0 [w0 [A0 [B0 H0]]]]]. destruct (PA 1%nat) as [R1' [q1 [w1 [A1' [B1 H1]]]]]. destruct (PA 2%nat) as [R2' [q2' [w2 [A2 [B2 H2]]]]]. destruct (PA 3%nat) as [R3' [q3' [w3 [A3' [B3 H3]]]]].
 set (rho := Rmin (Rmin (Rmin r0 r1) (Rmin r2 r3)) (Rmin (Rmin R0' R1') (Rmin R2' R3'))). assert (rp: 0<rho) by (unfold rho; repeat apply Rmin_glb_lt; auto).
 assert (l0: rho<=r0 /\ rho<=r1 /\ rho<=r2 /\ rho<=r3 /\ rho<=R0' /\ rho<=R1' /\ rho<=R2' /\ rho<=R3'). { unfold rho. pose proof (Rmin_l (Rmin (Rmin r0 r1) (Rmin r2 r3)) (Rmin (Rmin R0' R1') (Rmin R2' R3'))). pose proof (Rmin_r (Rmin (Rmin r0 r1) (Rmin r2 r3)) (Rmin (Rmin R0' R1') (Rmin R2' R3'))).
   pose proof (Rmin_l (Rmin r0 r1) (Rmin r2 r3)). pose proof (Rmin_r (Rmin r0 r1) (Rmin r2 r3)). pose proof (Rmin_l r0 r1). pose proof (Rmin_r r0 r1). pose proof (Rmin_l r2 r3). pose proof (Rmin_r r2 r3). pose proof (Rmin_l (Rmin R0' R1') (Rmin R2' R3')). pose proof (Rmin_r (Rmin R0' R1') (Rmin R2' R3')). pose proof (Rmin_l R0' R1'). pose proof (Rmin_r R0' R1'). pose proof (Rmin_l R2' R3'). pose proof (Rmin_r R2' R3'). repeat split; lra. }
 destruct l0 as [l0 [l1 [l2 [l3 [m0 [m1 [m2 m3]]]]]]]. exists rho. split; auto. intros eps [ep el].
 destruct (petit_rayon g0 r0 rho V0 (conj rp l0) b0) as [V0' b0']. destruct (petit_rayon g1 r1 rho V1 (conj rp l1) b1) as [V1' b1']. destruct (petit_rayon g2 r2 rho V2 (conj rp l2) b2) as [V2' b2']. destruct (petit_rayon g3 r3 rho V3 (conj rp l3) b3) as [V3' b3'].
 destruct (petit_rayon q0 R0' rho w0 (conj rp m0) B0) as [w0' B0']. destruct (petit_rayon q1 R1' rho w1 (conj rp m1) B1) as [w1' B1']. destruct (petit_rayon q2' R2' rho w2 (conj rp m2) B2) as [w2' B2']. destruct (petit_rayon q3' R3' rho w3 (conj rp m3) B3) as [w3' B3'].
 set (vide := fun _:nat => @nil mot). assert (Ev: ser (fun n => wps rho (vide n)) 0). { match goal with |- ser ?f _ => apply (ser_val f (f 0%nat)); [apply (ser_un f); reflexivity|reflexivity] end. }
 set (qq := fun j => match j with 0 => q0 | 1 => q1 | 2 => q2' | 3 => q3' | _ => vide end%nat). set (gg := fun j => match j with 0 => g0 | 1 => g1 | 2 => g2 | 3 => g3 | _ => vide end%nat).
 set (Wq := fun j => match j with 0%nat => w0' | 1%nat => w1' | 2%nat => w2' | 3%nat => w3' | _ => 0 end). set (Vq := fun j => match j with 0%nat => V0' | 1%nat => V1' | 2%nat => V2' | 3%nat => V3' | _ => 0 end).
 assert (wp: forall s W, ser (fun n => wps rho (s n)) W -> 0<=W) by (intros s W H; eapply ser_pos; [|exact H]; intro; apply wps0; lra).
 pose proof (wp _ _ b0'). pose proof (wp _ _ b1'). pose proof (wp _ _ b2'). pose proof (wp _ _ b3'). pose proof (wp _ _ B0'). pose proof (wp _ _ B1'). pose proof (wp _ _ B2'). pose proof (wp _ _ B3').
 set (dt := bk v 0%nat 0%nat*bk v 1%nat 1%nat-bk v 0%nat 1%nat*bk v 1%nat 0%nat). assert (dn: dt<>0). { unfold dt,bk. intro Q. apply Db. lra. }
 set (bi := fun c k => match c,k with 0%nat,0%nat => bk v 1%nat 1%nat/dt | 0%nat,_ => -bk v 0%nat 1%nat/dt | _,0%nat => -bk v 1%nat 0%nat/dt | _,_ => bk v 0%nat 0%nat/dt end).
 destruct (kam_final al (bk v) bi qq gg rho Wq Vq (w0'+w1'+w2'+w3') (V0'+V1'+V2'+V3')) with (eps := eps) as [c [c0 Hc]]; auto.
 - intros c c' Hc Hc'. destruct c as [|[|c]]; destruct c' as [|[|c']]; try lia; unfold bi,dl; cbn [Nat.eqb]; unfold dt in *; field; exact dn.
 - intro j. destruct j as [|[|[|[|j]]]]; assumption.
 - intro j. destruct j as [|[|[|[|j]]]]; cbn [Wq]; lra.
 - intro j. destruct j as [|[|[|[|j]]]]; assumption.
 - intro j. destruct j as [|[|[|[|j]]]]; cbn [Vq]; lra.
 - intro j. destruct j as [|[|[|[|j]]]]; try assumption. intros n t It. destruct It.
 - intros j X Hj B. assert (BT: forall r, rho<=r -> bv (tr X) r) by (intros r Hr; apply (bv_le _ rho); auto; apply tr_bv; auto; lra). assert (BB: forall r, rho<=r -> bv X r) by (intros r Hr; now apply (bv_le _ rho)).
   destruct j as [|[|[|[|j]]]]; try lia; cbn [qq gg]; [rewrite H0,<- h0|rewrite H1,<- h1|rewrite H2,<- h2|rewrite H3,<- h3]; auto; unfold D; ring.
 - exists c. split; auto. intros Cv t [R1 R2] Hs. apply (Hc Cv t); auto. split; auto. intros z [Y [Y0 HY]]. apply R2. exists Y. split; auto. intros n i Hi. destruct (HY n i Hi) as [y1 y2]. split; auto.
   assert (Bt: forall Z, (forall i, (i<4)%nat -> Rabs (Z i)<=eps) -> forall r, rho<=r -> bv (tr Z) r). { intros Z HZ r Hr k. unfold tr. destruct (Nat.ltb_spec k 4) as [kl|kl]. specialize (HZ k kl). lra. rewrite Rabs_R0. lra. }
   assert (V4: forall Z, (forall i, (i<4)%nat -> Rabs (Z i)<=eps) -> val (qq i) Z = Pe e Z i). { intros Z HZ. destruct i as [|[|[|[|i]]]]; try lia; cbn [qq]; [apply H0|apply H1|apply H2|apply H3]; now apply Bt. }
   unfold Kam2.P in y2. rewrite !V4 in y2; auto. intros k Hk. exact (proj1 (HY n k Hk)). intros k Hk. unfold mir. rewrite Rabs_mult. pose proof (proj1 (HY (S n) k Hk)). assert (sg: Rabs (sig k) = 1). { unfold sig. destruct (k<?2)%nat; unfold Rabs; destruct (Rcase_abs _); lra. } rewrite sg. lra. Qed.
End K.
