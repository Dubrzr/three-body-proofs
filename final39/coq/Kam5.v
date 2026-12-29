(* La question 5 : l'adherence des departs fermes (de l'arret a l'arret, puis a l'envers, sans fin) n'est pas negligeable. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List ClassicalChoice FunctionalExtensionality. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat Echelle PasA PasB PasC Iter Tore Init Init2 Init3 Init4 Dioph Petit Couv Mauvais Mauvais2 Kam1 Kam2 Tore5 Ferme. Import ListNotations. Open Scope R_scope.
Section K.
Variables (al:R*R)(b bi:nat->nat->R)(q g:nat->nat->list mot)(rho:R)(Wq V:nat->R)(Wm Vm gam:R)(t1:nat).
Hypotheses (Hbi:forall c c', (c<2)%nat -> (c'<2)%nat -> b c 0%nat*bi 0%nat c'+b c 1%nat*bi 1%nat c' = dl c c').
Hypotheses (r0:0<rho)(Hq:forall j, ser (fun n => wps rho (q j n)) (Wq j))(HWm:forall j, Wq j<=Wm)(Hg:forall j, ser (fun n => wps rho (g j n)) (V j))(HV:forall j, V j<=Vm)(H5:forall j, ord5 (g j)).
Hypothesis NF : forall j X, (j<4)%nat -> bv X rho -> val (q j) X = RR al b j X+val (g j) X.
Hypotheses (Hgam:0<gam)(Ht1:(1<=t1)%nat).
Notation D s := (DD al b s gam t1). Notation tau := (tau t1). Notation Gg := (Gg b gam). Notation A1 := (A1 b).
Theorem kam15 s : 0<s<=(scst b bi rho Wm Vm gam t1) -> exists T0 T1:nat->Lam (D s)*(R*R)->R,
 (
 (forall i, (i<4)%nat -> @bd _ (cb (D s)) (1/2) (fun p => T0 i p-KK (rad (D s)) (h0 (D s)) i p) (2*(s*((Ccst b bi rho Wm Vm gam t1)*s)))) /\
 (forall i p, (i<4)%nat -> Rabs (T0 i p)<=A1+1) /\ (forall j p, (j<4)%nat -> PV (Ps s q) j T0 p = T1 j p) /\
 (forall i, (i<4)%nat -> pairs (fun _ => (0,0)) (sig i) (T0 i) /\ pairs (omL al b s (D s)) (sig i) (T1 i))) /\
 forall l dlt, 0<dlt -> exists (N:nat)(Y:nat->vec), (1<=N)%nat /\ (forall i, (i<4)%nat -> Rabs (Y 0%nat i-T0 i (l,(0,0)))<=dlt) /\ (forall j i, Rabs (Y j i)<=A1+1+dlt) /\ mir (Y 0%nat) = Y 0%nat /\ mir (Y N) = Y N /\
  (forall j i, (4<=i)%nat -> Y j i = 0) /\ forall j i, (i<4)%nat -> val (Ps s q i) (mir (Y (S j))) = sig i*val (Ps s q i) (Y j).
Proof. intros [s0 s1]. pose proof (scst0 b bi q g rho Wq V Wm Vm gam t1 r0 Hq HWm Hg HV Hgam) as [c0 c1]. pose proof (Ccst0 b bi q g rho Wq V Wm Vm gam t1 r0 Hq HWm Hg HV Hgam) as cc. pose proof (A3 b) as a3. pose proof (Wm0 q rho Wq Wm r0 Hq HWm) as w0. pose proof (Gg0 b gam Hgam) as g0. destruct (parts b bi q rho Wq Wm gam t1 r0 Hq HWm Hgam) as [p1 [p2 [p3 p4]]]. pose proof (Cx0 b g rho V Vm r0 Hg HV) as x0. assert (Hs: 0<s<=1) by lra.
 assert (s2: s*(A1+1)<=rho/2). { apply Rle_trans with (rho/(2*(A1+1))*(A1+1)). apply Rmult_le_compat_r. lra. apply Rle_trans with (scst b bi rho Wm Vm gam t1); auto. unfold scst. eapply Rle_trans; [apply Rmin_r|apply Rmin_l]. right. field. lra. }
 assert (s3: (Ccst b bi rho Wm Vm gam t1)*s<=1/2). { apply Rle_trans with (((Ccst b bi rho Wm Vm gam t1)+1)*/(2*((Ccst b bi rho Wm Vm gam t1)+1))). apply Rmult_le_compat; try lra. apply Rle_trans with (scst b bi rho Wm Vm gam t1); auto. unfold scst. eapply Rle_trans; [apply Rmin_r|apply Rmin_r]. right. field. lra. }
 assert (is0: 0</s) by (apply Rinv_0_lt_compat; lra). assert (ir: 0</rho) by now apply Rinv_0_lt_compat.
 pose proof (depart al b bi s (D s) Hs (HDD al b s gam t1) Hbi q g rho Wq V Vm r0 Hq Hg HV H5 NF s2 1 ltac:(lra)) as G.
 assert (Ez: z0 tau (Ycst b bi rho Wm gam t1) (s*Cx b rho Vm) = (Ccst b bi rho Wm Vm gam t1)*s) by (unfold z0,Ccst; ring).
 destruct (tore5 (CB (D s)) (omL al b s (D s)) (Gm b s gam) tau s) with (Ps := Ps s q) (rho := rho/s) (a := A1+1) (e := rho/(4*s)) (W := fun j => /s*Wq j) (r0 := 1) (Y0 := (Ycst b bi rho Wm gam t1)) (B0 := Bz b bi) (a0 := A1) (x0 := s*Cx b rho Vm) (S0 := S0 al b bi s (D s)) as [T0 [T1 [[H1 [H2 [H3 H4]]] H5a]]].
 all: try (rewrite Ez).
 - unfold Dioph.tau. lia.
 - unfold Gm. apply Rmult_le_pos; auto. apply Rlt_le,Rinv_0_lt_compat. nra.
 - intros k l Hk. now apply sin0D.
 - intros k Hk. now apply cotD.
 - exact Hs.
 - intro j. unfold Ps. apply ser_sc; [lra|apply Hq].
 - apply Rdiv_lt_0_compat; lra.
 - lra.
 - apply Rmult_le_reg_l with s; [lra|]. replace (s*(A1+1+2*(rho/(4*s)))) with (s*(A1+1)+rho/2) by (field; lra). replace (s*(rho/s)) with rho by (field; lra). lra.
 - lra.
 - unfold Ycst. lra.
 - pose proof (Bb0 b). pose proof (Bi0 bi). split. unfold Bz. lra. unfold Ycst. lra.
 - unfold Ycst. lra.
 - replace (20/1) with 20 by field. apply Rle_trans with ((1+Gg)*(INR (fact tau)*20^tau)). apply Rmult_le_compat_r. apply Rmult_le_pos. apply pos_INR. apply pow_le. lra. unfold Gm. replace ((1+Gg*/(s*s))*(s*s)) with (s*s+Gg) by (field; lra). nra. unfold Ycst. lra.
 - intro j. replace (2*(/(rho/(4*s))*/(rho/(4*s)))*(/s*Wq j)) with (32*Wq j*(/rho*/rho)*s) by (field; lra). apply Rmult_le_compat_r. lra. apply Rle_trans with (32*Wm*(/rho*/rho)). apply Rmult_le_compat_r. apply Rmult_le_pos; lra. specialize (HWm j). lra. unfold Ycst. lra.
 - apply Rmult_le_pos; lra.
 - exact s3.
 - lra.
 - assert (0<=s*((Ccst b bi rho Wm Vm gam t1)*s)) by (apply Rmult_le_pos; [lra|apply Rmult_le_pos; lra]). assert (s*((Ccst b bi rho Wm Vm gam t1)*s)<=1*(1/2)) by (apply Rmult_le_compat; try lra; apply Rmult_le_pos; lra). lra.
 - assert (s*((Ccst b bi rho Wm Vm gam t1)*s)<=1*(1/2)) by (apply Rmult_le_compat; try lra; apply Rmult_le_pos; lra). apply Rle_trans with 1. lra. apply Rmult_le_reg_l with s. lra. replace (s*(rho/(4*s))) with (rho/4) by (field; lra). assert (s*19<=s*(A1+1)) by (apply Rmult_le_compat_l; lra). lra.
 - exact G.
 - exists T0,T1. split; [|exact H5a]. split; [|split; [exact H2|split; [exact H3|exact H4]]]. intros i Hi. destruct (H1 i Hi) as [Q _]. rewrite Ez in Q. exact Q. Qed.
End K.
(* un depart ferme : apres N etapes les etoiles sont de nouveau a l'arret *)
Definition perio (P:vec->nat->R) (eps:R) (z:R*R) := exists (N:nat)(Y:nat->vec), (1<=N)%nat /\ (forall i, Y 0%nat i = repos z i) /\ (forall i, mir (Y N) i = Y N i) /\ forall n i, (i<4)%nat -> Rabs (Y n i)<=eps /\ P (mir (Y (S n))) i = sig i*P (Y n) i.
Definition adh (A:R*R->Prop) (z:R*R) := forall d, 0<d -> exists z', A z' /\ Rabs (fst z'-fst z)<=d /\ Rabs (snd z'-snd z)<=d.
Section K.
Variables (al:R*R)(b bi:nat->nat->R)(q g:nat->nat->list mot)(rho:R)(Wq V:nat->R)(Wm Vm:R).
Hypotheses (Hbi:forall c c', (c<2)%nat -> (c'<2)%nat -> b c 0%nat*bi 0%nat c'+b c 1%nat*bi 1%nat c' = dl c c').
Hypotheses (r0:0<rho)(Hq:forall j, ser (fun n => wps rho (q j n)) (Wq j))(HWm:forall j, Wq j<=Wm)(Hg:forall j, ser (fun n => wps rho (g j n)) (V j))(HV:forall j, V j<=Vm)(H5:forall j, ord5 (g j)).
Hypothesis NF : forall j X, (j<4)%nat -> bv X rho -> val (q j) X = RR al b j X+val (g j) X.
Notation A1 := (A1 b).
Section S.
Variables (gam s eps:R). Hypotheses (Hgam:0<gam)(Heps:0<eps).
Notation D := (DD al b s gam 3). Notation Cc := (Ccst b bi rho Wm Vm gam 3).
Hypotheses (Hs:0<s<=scst b bi rho Wm Vm gam 3)(He:s*(A1+2)<=eps)(Hc:2*(s*(Cc*s))<=1/8).
Lemma tores5 : exists T0:nat->Lam D*(R*R)->R, (forall l, adh (perio (P q) eps) (s*T0 0%nat (l,(0,0)),s*T0 1%nat (l,(0,0)))) /\ forall l l', dist D l l'<=2*(Rabs (T0 0%nat (l,(0,0))-T0 0%nat (l',(0,0)))+Rabs (T0 1%nat (l,(0,0))-T0 1%nat (l',(0,0)))).
Proof. destruct (kam15 al b bi q g rho Wq V Wm Vm gam 3 Hbi r0 Hq HWm Hg HV H5 NF Hgam ltac:(lia) s Hs) as [T0 [T1 [[H1 [H2 [H3 H4]]] H5a]]].
 pose proof (scst0 b bi q g rho Wq V Wm Vm gam 3 r0 Hq HWm Hg HV Hgam) as [c0 c1]. pose proof (A3 b) as a3. assert (s2: s*(A1+1)<=rho/2). { apply Rle_trans with (rho/(2*(A1+1))*(A1+1)). apply Rmult_le_compat_r. lra. eapply Rle_trans; [apply Hs|]. unfold scst. eapply Rle_trans; [apply Rmin_r|apply Rmin_l]. right. field. lra. }
 exists T0. split.
 - intros l d Hd. set (dl_ := Rmin 1 d). assert (d1: 0<dl_<=1 /\ dl_<=d). { unfold dl_. split. split. now apply Rmin_glb_lt; lra. apply Rmin_l. apply Rmin_r. } destruct (H5a l dl_ ltac:(lra)) as [N [Y [N1_ [Y0c [Yb [Ym0 [YmN [Y4 YR]]]]]]]].
   assert (s4: s*(A1+2)<=rho) by nra. exists (s*Y 0%nat 0%nat,s*Y 0%nat 1%nat). split; [|cbn [fst snd]; split; rewrite <- Rmult_minus_distr_l,Rabs_mult,(Rabs_right s) by lra; [pose proof (Y0c 0%nat ltac:(lia)) as h|pose proof (Y0c 1%nat ltac:(lia)) as h]; nra].
   exists N,(fun n i => s*Y n i). split; auto. split; [|split].
   + intro i. assert (Z: forall i, sig i = -1 -> Y 0%nat i = 0). { intros k Hk. pose proof (f_equal (fun f => f k) Ym0) as h. unfold mir in h. rewrite Hk in h. lra. } destruct i as [|[|[|[|i]]]]; cbn [repos fst snd]; auto. rewrite (Z 2%nat eq_refl). ring. rewrite (Z 3%nat eq_refl). ring. rewrite Y4 by lia. ring.
   + intro i. pose proof (f_equal (fun f => f i) YmN) as h. unfold mir in *. rewrite <- h at 2. ring.
   + assert (Pv: forall X j, (forall i, Rabs (X i)<=A1+2) -> P q (fun i => s*X i) j = s*val (Ps s q j) X). { intros X j HX. unfold P. rewrite (val_sc s ltac:(lra) (q j) rho (Wq j)); auto. intro i. rewrite Rabs_mult,(Rabs_right s) by lra. apply Rle_trans with (s*(A1+2)); auto. apply Rmult_le_compat_l; [lra|auto]. }
     assert (B: forall n i, Rabs (Y n i)<=A1+2) by (intros n i; pose proof (Yb n i); lra). intros n i Hi. split. rewrite Rabs_mult,(Rabs_right s) by lra. apply Rle_trans with (s*(A1+2)); auto. apply Rmult_le_compat_l; [lra|auto].
     replace (mir (fun i => s*Y (S n) i)) with (fun i => s*mir (Y (S n)) i) by (apply functional_extensionality; intro k; unfold mir; ring). rewrite !Pv; auto. rewrite YR by auto. ring. intro k. unfold mir. rewrite Rabs_mult. replace (Rabs (sig k)) with 1. rewrite Rmult_1_l. apply B. unfold sig. destruct (k<?2)%nat; unfold Rabs; destruct (Rcase_abs _); lra.
 - intros l l'. set (M := 2*(s*(Cc*s))) in *. assert (Dl: forall c, (c<2)%nat -> Rabs ((T0 c (l,(0,0))-rad D c l)-(T0 c (l',(0,0))-rad D c l'))<=1/8*dist D l l').
   { intros c Hc'. pose proof (bd_lip D (1/2) _ _ l l' (0,0) ltac:(lra) (H1 c ltac:(lia))) as Q. cbv beta in Q. assert (E: forall l, KK (rad D) (h0 D) c (l,(0,0)) = rad D c l). { intro l1. destruct c as [|[|c]]; try lia; cbn [KK]; unfold ev2,h0; cbn [fst snd co]; rewrite cos_0,sin_0; ring. } rewrite !E in Q. eapply Rle_trans; [exact Q|]. apply Rmult_le_compat_r; auto. apply dist0. }
   pose proof (Dl 0%nat ltac:(lia)) as d0. pose proof (Dl 1%nat ltac:(lia)) as d1. unfold rad in d0,d1. cbn [co] in d0,d1. unfold dist in *. set (x := fst (pr D l)-fst (pr D l')) in *. set (y := snd (pr D l)-snd (pr D l')) in *.
   set (u := T0 0%nat (l,(0,0))-T0 0%nat (l',(0,0))) in *. set (v := T0 1%nat (l,(0,0))-T0 1%nat (l',(0,0))) in *.
   assert (X: Rabs x<=Rabs u+1/8*(Rabs x+Rabs y)). { replace x with (u-((T0 0%nat (l,(0,0))-fst (pr D l))-(T0 0%nat (l',(0,0))-fst (pr D l')))) at 1 by (unfold u,x; ring). eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp. lra. }
   assert (Y: Rabs y<=Rabs v+1/8*(Rabs x+Rabs y)). { replace y with (v-((T0 1%nat (l,(0,0))-snd (pr D l))-(T0 1%nat (l',(0,0))-snd (pr D l')))) at 1 by (unfold v,y; ring). eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp. lra. }
   pose proof (Rabs_pos u). pose proof (Rabs_pos v). lra. Qed.
End S.
Theorem kam_final5 : forall eps, 0<eps -> exists c, 0<c /\ forall (C:nat->R*R*R) e, recouvre C (adh (perio (P q) eps)) -> ser (fun n => snd (C n)*snd (C n)) e -> c<=e.
Proof. intros eps Heps. destruct (INR_unbounded (2*Bb b+3)) as [K0 HK0]. set (Kc := 1728*INR K0*Bi bi). pose proof (Bi1 b bi Hbi) as bi1. assert (Kc0: 0<=Kc) by (unfold Kc; repeat apply Rmult_le_pos; try lra; apply pos_INR).
 set (gam := /(4*(Kc+1))). assert (Hgam: 0<gam) by (unfold gam; apply Rinv_0_lt_compat; lra). assert (Kg: Kc*gam<=1/4). { unfold gam. apply Rmult_le_reg_r with (4*(Kc+1)). lra. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 set (Cc := Ccst b bi rho Wm Vm gam 3). pose proof (Ccst0 b bi q g rho Wq V Wm Vm gam 3 r0 Hq HWm Hg HV Hgam) as cc0. fold Cc in cc0. pose proof (scst0 b bi q g rho Wq V Wm Vm gam 3 r0 Hq HWm Hg HV Hgam) as [sc0 sc1]. pose proof (A3 b) as a3.
 set (s := Rmin (scst b bi rho Wm Vm gam 3) (Rmin (eps/(A1+2)) (/(16*(Cc+1))))). assert (s0: 0<s). { unfold s. apply Rmin_glb_lt; auto. apply Rmin_glb_lt. apply Rdiv_lt_0_compat; lra. apply Rinv_0_lt_compat. lra. }
 assert (s1: s<=scst b bi rho Wm Vm gam 3) by apply Rmin_l. assert (He: s*(A1+2)<=eps). { apply Rle_trans with (eps/(A1+2)*(A1+2)). apply Rmult_le_compat_r. lra. unfold s. eapply Rle_trans; [apply Rmin_r|apply Rmin_l]. right. field. lra. }
 assert (Hc: 2*(s*(Cc*s))<=1/8). { assert (Q: (Cc+1)*s<=1/16). { apply Rle_trans with ((Cc+1)*/(16*(Cc+1))). apply Rmult_le_compat_l. lra. unfold s. eapply Rle_trans; [apply Rmin_r|apply Rmin_r]. right. field. lra. } assert (0<=Cc*s) by (apply Rmult_le_pos; lra). assert (s*(Cc*s)<=1*(Cc*s)) by (apply Rmult_le_compat_r; lra). lra. }
 destruct (tores5 gam s eps Hgam (conj s0 s1) He Hc) as [T0 [Re Li]]. exists (3/400*(s*s)). assert (ss: 0<s*s) by now apply Rmult_lt_0_compat. split. lra.
 intros C e [Hp Hr] HC. set (D := DD al b s gam 3) in *.
 (* a chaque carre correspond un rectangle qui contient tous les rayons concernes *)
 assert (X: forall n, exists m:R*R, forall l:Lam D, (let '(x,y,h) := C n in x<s*T0 0%nat (l,(0,0))<x+h /\ y<s*T0 1%nat (l,(0,0))<y+h) -> Rabs (fst (pr D l)-fst m)<5*(snd (C n)/s) /\ Rabs (snd (pr D l)-snd m)<5*(snd (C n)/s)).
 { intro n. destruct (C n) as [[x y] h] eqn:En. cbn [snd]. destruct (Classical_Prop.classic (exists l:Lam D, x<s*T0 0%nat (l,(0,0))<x+h /\ y<s*T0 1%nat (l,(0,0))<y+h)) as [[l0 [a1 a2]]|N]; [|exists (0,0); intros l Hl; exfalso; apply N; now exists l]. exists (pr D l0). intros l [b1 b2]. assert (h0': 0<h) by lra.
   assert (F: forall u v z, z<s*u<z+h -> z<s*v<z+h -> Rabs (u-v)<=h/s). { intros u v z hu hv. apply Rmult_le_reg_l with s; auto. replace (s*(h/s)) with h by (field; lra). rewrite <- (Rabs_right s) at 1 by lra. rewrite <- Rabs_mult. apply Rabs_le. lra. }
   pose proof (F _ _ _ b1 a1) as f0. pose proof (F _ _ _ b2 a2) as f1. pose proof (Li l l0) as Q. unfold dist in Q. pose proof (Rabs_pos (fst (pr D l)-fst (pr D l0))). pose proof (Rabs_pos (snd (pr D l)-snd (pr D l0))). assert (0<h/s) by now apply Rdiv_lt_0_compat. lra. }
 apply choice in X as [m Hm]. set (R0 := fun n => let h := 5*(snd (C n)/s) in (fst (m n)-h,fst (m n)+h,snd (m n)-h,snd (m n)+h)).
 assert (PD: petit D (100/(s*s)*e)). { exists (fun n => [R0 n]). split.
   - intros z Hz. set (l := exist _ z Hz : Lam D). destruct (Hr _ (Re l)) as [n Hn]. exists n,(R0 n). split. now left. destruct (Hm n l Hn) as [k1 k2]. change (pr D l) with z in k1,k2. unfold R0,intr. apply Rabs_lt_between in k1,k2. lra.
   - exists (100/(s*s)*e). split; [|lra]. apply (ser_ext (fun n => 100/(s*s)*(snd (C n)*snd (C n)))); [|now apply ser_scal]. intro n. unfold arl,R0. cbn [fold_right ar]. specialize (Hp n). assert (0<=snd (C n)/s) by (apply Rmult_le_pos; [auto|apply Rlt_le,Rinv_0_lt_compat; auto]). rewrite !Rmax_right by lra. field. lra. }
 pose proof (mauvais b bi K0 Hbi ltac:(lra) al s gam ltac:(lra) Hgam) as PM. fold Kc in PM. fold D in PM.
 pose proof (petit_carre 1 1 1 _ _ _ _ Rlt_0_1 PD PM) as Z. assert (Z': 1*1<=100/(s*s)*e+Kc*gam). { apply Z. intros z h1 h2. destruct (Classical_Prop.classic (D z)) as [h|h]; auto. right. split; auto. unfold carre. lra. }
 apply Rmult_le_reg_l with (100/(s*s)). apply Rdiv_lt_0_compat; lra. replace (100/(s*s)*(3/400*(s*s))) with (3/4) by (field; lra). lra. Qed.
End K.
Print Assumptions kam_final5.
