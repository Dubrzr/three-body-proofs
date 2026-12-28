(* Le mouvement regularise atteint tout instant ou le mouvement de Newton existe. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Bloc1 Bloc4 Bloc7 Evt Lien1 Lien2 Lien3 Lien4 Lien5 Lien6 Mot Trois Aire Mono Nouv Pres Val7 Proche. Require Ham. Import ListNotations. Open Scope R_scope.
Lemma Kx_Kix x : Kx x = Kix x-8*(R1 x*R2 x+R2 x*R3 x+R3 x*R1 x)+8*(R1 x*R2 x*R3 x)*x 8%nat.
Proof. unfold Kx,Kix,Ham.Kh,Ham.r1,Ham.r2,Ham.r3,Ham.s,Ham.m1,Ham.m2,Ham.m3,M1,M2,M3,R1,R2,R3,Ss. ring. Qed.
Lemma Tubok_local (x:vec) : exists f h, 0<h /\ depuis x f (-h) h.
Proof. set (M := som 9 (fun i => Rabs (x i))). assert (HM: 0<=M) by (apply som_pos; intros; apply Rabs_pos). destruct (local9 M HM) as [h [h0 H]]. destruct (H x) as [f [S E]]. intros i Hi. unfold M. apply (som_un 9 (fun i => Rabs (x i))); auto. intros; apply Rabs_pos. exists f,h. split; auto. split; [lra|split; [lra|split; auto]]. Qed.
Section A.
Variables (m:mouvement)(A B:R). Hypotheses (N:newton m A B)(A0:A<0)(B0:0<B)(Ar:arret m 0)(NA:~aligne m 0).
Section F.
Variables (f:R->vec)(Af Bf:R). Hypothesis D : depuis (y0 m) f Af Bf.
Lemma lien_tout : exists ep ps0, forall t5 T u, 0<t5<B -> 0<=T<Bf -> th f T<=t5 -> 0<=u<=T -> Lie m f ep ps0 u (th f u).
Proof. destruct (depart_ m A B N A0 B0 Ar NA f Af Bf D) as [ep [ps0 [Ep E0]]]. exists ep,ps0. intros t5 T u H5 HT Ht Hu. destruct (suivi m A B N A0 B0 Ar NA f Af Bf D ep ps0 Ep E0 t5 H5 T HT Ht u Hu) as [P E]. split; auto. Qed.
Lemma f8 u : Af<u<Bf -> f u 8%nat = y0 m 8%nat.
Proof. intro Hu. destruct D as [a0 [b0 [S E]]]. rewrite <- (E 8%nat) by lia. apply (par_cst f Af Bf S); try lra. lia. Qed.
End F.
Lemma h8 : y0 m 8%nat = hN m.
Proof. unfold y0,hN,Uy. cbn [Yn]. ring. Qed.
(* bornes sur [0,t5] *)
Lemma bornesN t5 : 0<t5<B -> exists M, 1<=M /\ forall f Af Bf u, depuis (y0 m) f Af Bf -> 0<=u<Bf -> th f u<=t5 -> brnv M (f u) /\ /M<=lam (f u).
Proof. intro H5. destruct (majn 11 (fun t i _ => Yn m t i) 0 t5 ltac:(lra)) as [M0' [M0p HM]]. { intros t i s Ht Hi. eapply cont_der. apply (dYN m A B N A0 B0 Ar t ltac:(lra) i Hi). }
 set (M := M0'+1). assert (Mge: 1<=M) by (unfold M; lra). set (h := Rabs (y0 m 8%nat)). assert (h0: 0<=h) by apply Rabs_pos. exists (216*M^4+3*M+1+h). assert (M4: 1<=M^4) by (apply pow_R1_Rle; auto). split. lra.
 intros f Af Bf u D Hu Ht. pose proof (th_mono m f Af Bf D 0 u ltac:(lra) ltac:(lra)) as T0. rewrite th0 in T0. destruct (lien_tout f Af Bf D) as [ep [ps0 L]]. pose proof (L t5 u u H5 Hu Ht ltac:(lra)) as Li. pose proof (cotes_R m f ep ps0 u (th f u) Li) as [E1 [E2 E3]].
 set (t := th f u) in *. assert (Yb: forall i, (i<11)%nat -> Rabs (Yn m t i)<=M) by (intros i Hi; pose proof (HM t ltac:(lra) i false Hi) as Q; cbv beta in Q; unfold M; lra).
 pose proof (cotesN m A B N t ltac:(lra)) as [p1 [p2 [p3 [k1 [k2 k3]]]]]. pose proof (Yb 8%nat ltac:(lia)) as Y8. pose proof (Yb 9%nat ltac:(lia)) as Y9. pose proof (Yb 10%nat ltac:(lia)) as Y10. rewrite Rabs_right in Y8,Y9,Y10 by lra. cbn [Yn] in Y8,Y9,Y10,p1,p2,p3. rewrite <- E1 in Y8,p1. rewrite <- E2 in Y9,p2. rewrite <- E3 in Y10,p3.
 assert (Inv: forall r, 0</r -> /r<=M -> 0<r /\ /M<=r). { intros r Hr Hm. assert (r0: 0<r) by (rewrite <- (Rinv_inv r); now apply Rinv_0_lt_compat). split; auto. rewrite <- (Rinv_inv r). apply Rinv_le_contravar; auto. }
 destruct (Inv _ p1 Y8) as [r1 l1]. destruct (Inv _ p2 Y9) as [r2 l2]. destruct (Inv _ p3 Y10) as [r3 l3].
 pose proof (Yb 0%nat ltac:(lia)) as B0'. pose proof (Yb 1%nat ltac:(lia)) as B1'. pose proof (Yb 2%nat ltac:(lia)) as B2'. pose proof (Yb 3%nat ltac:(lia)) as B3'. apply Rabs_le_between in B0',B1',B2',B3'.
 assert (Sq: forall z, -M<=z<=M -> z*z<=M*M) by (intros z Hz; nra). pose proof (Sq _ B0') as S0. pose proof (Sq _ B1') as S1. pose proof (Sq _ B2') as S2. pose proof (Sq _ B3') as S3.
 assert (U: forall r, 0<r -> r*r<=8*(M*M) -> r<=3*M) by (intros r Hr Hs; apply Rnot_lt_le; intro; nra).
 assert (u1: R1 (f u)<=3*M). { apply U; auto. rewrite E1,ec2. cbn [Yn] in S0,S1. nra. } assert (u2: R2 (f u)<=3*M). { apply U; auto. rewrite E2,ec2. cbn [Yn] in S2,S3. nra. }
 assert (u3: R3 (f u)<=3*M). { apply U; auto. rewrite E3,ec2. cbn [Yn] in S0,S1,S2,S3. pose proof (Rle_0_sqr ((X m 3 t-X m 2 t)-(X m 1 t-X m 3 t))) as J1. pose proof (Rle_0_sqr ((Y m 3 t-Y m 2 t)-(Y m 1 t-Y m 3 t))) as J2. unfold Rsqr in *. nra. }
 assert (iM: 0</M) by (apply Rinv_0_lt_compat; lra). assert (iMM: /M*M = 1) by (field; lra).
 pose proof (FK m A B N A0 B0 NA f Af Bf D u ltac:(pose proof (Jf m f Af Bf D); lra)) as K0. rewrite Kx_Kix in K0. set (x := f u) in *.
 assert (x8: 0<=x 8%nat /\ x 8%nat<=h). { unfold x. rewrite (f8 f Af Bf D u) by (pose proof (Jf m f Af Bf D); lra). split; [|unfold h; apply Rle_abs]. rewrite h8. apply Rlt_le,(hN_p m A B N A0 B0). }
 assert (KB: Kix x<=216*(M*M)). { assert (P: 0<=8*(R1 x*R2 x*R3 x)*x 8%nat) by (repeat apply Rmult_le_pos; lra). assert (R1 x*R2 x<=3*M*(3*M)) by (apply Rmult_le_compat; lra). assert (R2 x*R3 x<=3*M*(3*M)) by (apply Rmult_le_compat; lra). assert (R3 x*R1 x<=3*M*(3*M)) by (apply Rmult_le_compat; lra). lra. }
 assert (S1': /M<=Ss x). { assert (Ss x = x 0%nat*x 0%nat+R1 x) by (unfold Ss,R1; ring). pose proof (Rle_0_sqr (x 0%nat)). unfold Rsqr in *. lra. }
 assert (T3: forall r b z, 0<r -> 0<=r*(Ss x*b*b+z*z)). { intros r b z Hr. apply Rmult_le_pos. lra. pose proof (Rle_0_sqr b) as J1. pose proof (Rle_0_sqr z) as J2. unfold Rsqr in *. rewrite Rmult_assoc. assert (0<=Ss x*(b*b)) by (apply Rmult_le_pos; lra). lra. }
 assert (Bb: forall r b z, /M<=r -> r*(Ss x*b*b+z*z)<=216*(M*M) -> Rabs b<=216*M^4).
 { intros r b z Hr H. pose proof (Rle_0_sqr b) as J1. pose proof (Rle_0_sqr z) as J2. unfold Rsqr in *. assert (Q1: /M*(b*b)<=Ss x*b*b+z*z) by (rewrite (Rmult_assoc (Ss x)); assert (/M*(b*b)<=Ss x*(b*b)) by (apply Rmult_le_compat_r; lra); lra). assert (P1: 0<=/M*(b*b)) by (apply Rmult_le_pos; lra). assert (Q2: /M*(/M*(b*b))<=r*(Ss x*b*b+z*z)) by (apply Rmult_le_compat; lra).
   assert (Q3: b*b<=216*M^4). { assert (E0: b*b = (M*M)*(/M*(/M*(b*b)))) by (field; lra). rewrite E0. replace (216*M^4) with ((M*M)*(216*(M*M))) by ring. apply Rmult_le_compat_l; [nra|lra]. } apply Rabs_le. split; nra. }
 pose proof (T3 (R1 x) (x 1%nat) (M1 x) r1) as Z1. pose proof (T3 (R2 x) (x 3%nat) (M2 x) r2) as Z2. pose proof (T3 (R3 x) (x 5%nat) (M3 x) r3) as Z3. unfold Kix in KB.
 pose proof (Bb (R1 x) (x 1%nat) (M1 x) l1 ltac:(lra)) as b1. pose proof (Bb (R2 x) (x 3%nat) (M2 x) l2 ltac:(lra)) as b2. pose proof (Bb (R3 x) (x 5%nat) (M3 x) l3 ltac:(lra)) as b3.
 assert (Aa: forall a, a*a<=3*M -> Rabs a<=3*M) by (intros a Ha; apply Rabs_le; split; nra). pose proof (Rle_0_sqr (x 0%nat)) as q0. pose proof (Rle_0_sqr (x 2%nat)) as q2. pose proof (Rle_0_sqr (x 4%nat)) as q4. unfold Rsqr in *. unfold R1,R2 in u1,u2. pose proof (Aa (x 0%nat) ltac:(lra)) as a1. pose proof (Aa (x 2%nat) ltac:(lra)) as a2. pose proof (Aa (x 4%nat) ltac:(lra)) as a3.
 pose proof (Jf m f Af Bf D) as Jj. assert (x6: x 6%nat = 1) by (apply (F6 m f Af Bf D); lra). assert (x7: x 7%nat = 1) by (apply (F7 m f Af Bf D); lra). split.
 - intros i Hi. cas i 9%nat; try lia; try lra. rewrite x6,Rabs_R1. lra. rewrite x7,Rabs_R1. lra. rewrite Rabs_right by lra. lra.
 - assert (P2: /M*/M<=R1 x*R2 x) by (apply Rmult_le_compat; lra). assert (P3: /M*/M*/M<=R1 x*R2 x*R3 x) by (apply Rmult_le_compat; try lra; apply Rmult_le_pos; lra). apply Rle_trans with (/M*/M*/M); [|unfold lam; assert (0<=/M*/M*/M) by (repeat apply Rmult_le_pos; lra); lra].
   replace (/M*/M*/M) with (/(M^3)) by (field; lra). apply Rinv_le_contravar. apply pow_lt; lra. assert (M^3<=M^4) by (apply Rle_pow; [auto|lia]). lra. Qed.
Theorem atteint t : 0<=t<B -> exists f Af Bf u, depuis (y0 m) f Af Bf /\ 0<=u<Bf /\ th f u = t.
Proof. intro Ht. set (t5 := (t+B)/2). assert (H5: 0<t5<B) by (unfold t5; lra). destruct (bornesN t5 H5) as [M [M1 HM]]. destruct (local9 M ltac:(lra)) as [h1 [h0 Ex]].
 assert (G: forall n, (exists f Af Bf u, depuis (y0 m) f Af Bf /\ 0<=u<Bf /\ th f u = t) \/ exists f Af Bf, depuis (y0 m) f Af Bf /\ INR n*(h1/2)<Bf /\ th f (INR n*(h1/2))<t).
 { induction n as [|n [Y|[f [Af [Bf [D [HB HT]]]]]]]; [|now left|].
   - destruct (Tubok_local (y0 m)) as [f [h [Hh D]]]. pose proof (th0 f) as T0. destruct (Req_dec t 0) as [->|nz]. left. exists f,(-h),h,0. split; auto. split; auto. lra. right. exists f,(-h),h. split; auto. simpl. rewrite Rmult_0_l,T0. lra.
   - set (u := INR n*(h1/2)) in *. assert (u0: 0<=u) by (apply Rmult_le_pos; [apply pos_INR|lra]). destruct (HM f Af Bf u D ltac:(lra) ltac:(unfold t5; lra)) as [Bu _]. destruct (prolonge M h1 Ex h0 (y0 m) f Af Bf u D ltac:(lra) Bu) as [k [Dk Kk]]. set (u' := INR (Datatypes.S n)*(h1/2)). assert (Eu: u' = u+h1/2) by (unfold u',u; rewrite S_INR; ring).
     destruct (Rlt_dec (th k u') t) as [L|L]. right. exists k,Af,(u+h1). split; auto. split; [lra|auto]. left. destruct (tvi (th k) 0 u' t ltac:(lra)) as [v [Hv Ev]]. intros w Hw. apply (cth m k Af (u+h1) Dk). pose proof (Jf m k Af (u+h1) Dk). lra. rewrite th0. lra. exists k,Af,(u+h1),v. split; auto. split; auto. lra. }
 destruct (INR_archimed (h1/2*/M) t) as [n Hn]. apply Rmult_lt_0_compat. lra. apply Rinv_0_lt_compat. lra. destruct (G n) as [Y|[f [Af [Bf [D [HB HT]]]]]]; auto. exfalso. set (u := INR n*(h1/2)) in *. assert (u0: 0<=u) by (apply Rmult_le_pos; [apply pos_INR|lra]).
 assert (Q: th f 0-/M*0<=th f u-/M*u). { apply (mono (fun t => th f t-/M*t) (fun t => lam (f t)-/M)). auto. intros w Hw. apply (dsub (th f) (fun t => /M*t)). apply (dth m f Af Bf D). pose proof (Jf m f Af Bf D). lra. eapply dval. apply (dmul (fun _ => /M) (fun t => t)). apply dcst. apply (is_derive_id (K:=R_AbsRing)). change (@one R_AbsRing) with 1. ring.
   intros w Hw. pose proof (th_mono m f Af Bf D w u ltac:(lra) ltac:(lra)). destruct (HM f Af Bf w D ltac:(lra) ltac:(unfold t5; lra)) as [_ L]. lra. }
 rewrite th0 in Q. replace (INR n*(h1/2*/M)) with (/M*u) in Hn by (unfold u; ring). lra. Qed.
End A.
