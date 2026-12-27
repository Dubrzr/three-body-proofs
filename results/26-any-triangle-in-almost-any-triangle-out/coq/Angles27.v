(* La partie de ping-pong qu'il faut existe : un peu de trigonometrie, et le theoreme des valeurs intermediaires. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Kep Milieu Suite27 Chemin27b. Import ListNotations. Open Scope R_scope.
Definition As x := 2*atan (x/(1+sqrt (1-x^2))).
Lemma sin_2atan u : sin (2*atan u) = 2*u/(1+u^2).
Proof. assert (P: 0<1+u^2) by (pose proof (pow2_ge_0 u); lra). rewrite sin_2a,sin_atan,cos_atan. assert (E: 1+u² = 1+u^2) by (unfold Rsqr; ring). rewrite E. assert (S: sqrt (1+u^2)*sqrt (1+u^2) = 1+u^2) by (apply sqrt_sqrt; lra). assert (S0: 0<sqrt (1+u^2)) by now apply sqrt_lt_R0. transitivity (2*u/(sqrt (1+u^2)*sqrt (1+u^2))). field. lra. now rewrite S. Qed.
Lemma As_sin x : -1<=x<=1 -> sin (As x) = x /\ -(PI/2)<=As x<=PI/2.
Proof. intro H. assert (P: 0<=1-x^2) by nra. set (s := sqrt (1-x^2)). assert (s0: 0<=s) by apply sqrt_pos. assert (ss: s*s = 1-x^2) by (apply sqrt_sqrt; lra). unfold As. fold s. split.
 - rewrite sin_2atan. assert (E: 1+(x/(1+s))^2 = 2/(1+s)). { transitivity (((1+s)*(1+s)+x^2)/((1+s)*(1+s))). field. lra. replace ((1+s)*(1+s)+x^2) with (2*(1+s)) by lra. field. lra. } rewrite E. field. lra.
 - assert (U: -1<=x/(1+s)<=1). { split; apply Rmult_le_reg_r with (1+s); try lra; replace (x/(1+s)*(1+s)) with x by (field; lra); lra. } assert (M: forall u v, u<=v -> atan u<=atan v) by (intros u v [L|<-]; [apply Rlt_le; now apply atan_increasing|lra]). pose proof (M _ _ (proj1 U)) as m1. pose proof (M _ _ (proj2 U)) as m2. replace (-1) with (Ropp 1) in m1 by ring. rewrite atan_opp,atan_1 in m1. rewrite atan_1 in m2. lra. Qed.
Lemma As_gros x : 1<=x -> PI/2<=As x.
Proof. intro H. unfold As. rewrite sqrt_neg_0 by nra. rewrite Rplus_0_r,Rdiv_1_r. assert (atan 1<=atan x) by (destruct H as [L|<-]; [apply Rlt_le; now apply atan_increasing|lra]). rewrite atan_1 in *. lra. Qed.
Lemma As_inv t : 0<=t<=PI/2 -> As (sin t) = t.
Proof. intro H. destruct (As_sin (sin t) (SIN_bound t)) as [E B]. apply sin_inj; auto. pose proof PI_RGT_0. lra. Qed.
Lemma ct_As f z : ct f z -> ct (fun z => As (f z)) z.
Proof. intro F. unfold As. apply ct_mult. apply ct_c. apply (ct_f atan (fun z => f z/(1+sqrt (1-f z^2)))). apply (ex_derive_continuous atan). eexists. apply is_derive_atan. pose proof (sqrt_pos (1-f z^2)). apply (ct_div f (fun z => 1+sqrt (1-f z^2))); auto. lra. apply ct_plus. apply ct_c. apply (ct_sqrt (fun z => 1-f z^2)). apply ct_minus. apply ct_c. now apply ct_sq. Qed.
Lemma ct_sin f z : ct f z -> ct (fun z => sin (f z)) z. Proof. intro F. apply (ct_f sin f); auto. apply (ex_derive_continuous sin). eexists. apply is_derive_sin. Qed.
Lemma ct_min f c z : ct f z -> ct (fun z => Rmin (f z) c) z.
Proof. intros F h Hh. destruct (F h Hh) as [r [r0 H]]. exists r. split; auto. intros z' Hz. specialize (H z' Hz). apply ab_ in H. apply Rabs_le. unfold Rmin. destruct (Rle_dec (f z') c); destruct (Rle_dec (f z) c); lra. Qed.
Lemma tvi (f:R->R) a b : a<=b -> (forall x, ct (fun z => f (z 0%nat)) (fun _ => x)) -> 0<=f a -> f b<=0 -> exists x, a<=x<=b /\ f x = 0.
Proof. intros Hab C Ha Hb. assert (Cf: Ranalysis1.continuity f). { intros x. apply continuity_pt_filterlim. apply filterlim_locally. intros [e He]. destruct (C x (e/2) ltac:(lra)) as [r [r0 H]]. exists (mkposreal r r0). intros y Hy. change (Rabs (y-x)<r) in Hy. change (Rabs (f y-f x)<e). specialize (H (fun _ => y) ltac:(intros; lra)). cbv beta in H. lra. }
 destruct (IVT_gen f a b 0 Cf) as [x [Hx E]]. { unfold Rmin,Rmax. destruct (Rle_dec (f a) (f b)); lra. } rewrite Rmin_left,Rmax_right in Hx by auto. now exists x. Qed.
(* la suite est un sinus *)
Lemma sin_rec x g : sin (x+g+g) = 2*cos g*sin (x+g)-sin x.
Proof. rewrite (sin_plus (x+g) g). assert (E: sin x = sin (x+g)*cos g-cos (x+g)*sin g) by (rewrite <- sin_minus; f_equal; ring). rewrite E. ring. Qed.
Lemma el_sin (ga:R) k : sin ga<>0 -> forall x, el (cos ga) (sin x/sin ga) (sin (x+ga)/sin ga) k = sin (x+INR k*ga)/sin ga.
Proof. intro H. induction k as [|k IH]; intro x. cbn [el]. simpl INR. now rewrite Rmult_0_l,Rplus_0_r. cbn [el]. replace (2*cos ga*(sin (x+ga)/sin ga)-sin x/sin ga) with (sin (x+ga+ga)/sin ga) by (rewrite sin_rec; field; auto). rewrite IH. rewrite S_INR. do 2 f_equal. ring. Qed.
Lemma sin_mono x y : -(PI/2)<=x -> x<=y -> y<=PI/2 -> sin x<=sin y. Proof. intros H1 [H2|<-] H3; [|lra]. apply Rlt_le. apply sin_increasing_1; lra. Qed.
Theorem partie2 N de rho si : (2<=N)%nat -> 0<de<PI/2 -> 0<rho<PI/2 -> 0<si<=PI/2 -> Rabs (rho-si)<=INR N*de -> INR N*de<=PI-rho-si -> let a := sin rho/sin de in
 exists b c, 0<c /\ c^2<=cos de^2 /\ pos c a b N /\ a^2+b^2-2*c*a*b = 1 /\ el c a b N = sin si/sin de.
Proof. intros HN Hde Hrho Hsi H1 H2 a. pose proof PI_RGT_0 as pi0. assert (sd: 0<sin de) by (apply sin_gt_0; lra). assert (sr: 0<sin rho) by (apply sin_gt_0; lra). assert (ssi: 0<sin si) by (apply sin_gt_0; lra). assert (a0: 0<a) by now apply Rdiv_lt_0_compat. apply ab_ in H1.
 set (ga := fun al => As (sin al/a)). set (g := fun al => al+INR N*ga al). set (f := fun al => sin (Rmin (g al) PI)*sin rho-sin si*sin al).
 assert (Ga: forall al, sin al = sin rho -> ga al = de). { intros al E. unfold ga. rewrite E. replace (sin rho/a) with (sin de) by (unfold a; field; lra). apply As_inv. lra. }
 destruct (tvi f rho (PI-rho)) as [al [Hal E]]. lra.
 - intro x. assert (P0: ct (fun z => z 0%nat) (fun _ => x)) by (apply ct_p; lia). assert (S0: ct (fun z => sin (z 0%nat)) (fun _ => x)) by (now apply (ct_sin (fun z => z 0%nat))). assert (G0: ct (fun z => ga (z 0%nat)) (fun _ => x)) by (unfold ga; apply (ct_As (fun z => sin (z 0%nat)/a)); unfold Rdiv; apply ct_mult; auto; apply ct_c).
   unfold f. apply ct_minus. apply ct_mult; [|apply ct_c]. apply (ct_sin (fun z => Rmin (g (z 0%nat)) PI)). apply (ct_min (fun z => g (z 0%nat))). unfold g. apply ct_plus; auto. apply ct_mult; auto. apply ct_c. apply ct_mult; auto. apply ct_c.
 - unfold f,g. rewrite (Ga rho eq_refl). rewrite Rmin_left by lra. assert (S: sin si<=sin (rho+INR N*de)). { destruct (Rle_or_lt (rho+INR N*de) (PI/2)) as [L|L]. apply sin_mono; lra. rewrite <- (sin_PI_x (rho+INR N*de)). apply sin_mono; lra. } assert (0<=(sin (rho+INR N*de)-sin si)*sin rho) by (apply Rmult_le_pos; lra). lra.
 - unfold f,g. rewrite (Ga (PI-rho)) by apply sin_PI_x. rewrite sin_PI_x. set (m := Rmin (PI-rho+INR N*de) PI). assert (Hm: PI-si<=m<=PI) by (unfold m; split; [apply Rmin_glb; lra|apply Rmin_r]). assert (S: sin m<=sin si) by (rewrite <- (sin_PI_x m); apply sin_mono; lra). assert (0<=(sin si-sin m)*sin rho) by (apply Rmult_le_pos; lra). lra.
 - assert (sal: sin rho<=sin al). { destruct (Rle_or_lt al (PI/2)) as [L|L]. apply sin_mono; lra. rewrite <- (sin_PI_x al). apply sin_mono; lra. } unfold f in E. assert (E1: sin (Rmin (g al) PI)*sin rho = sin si*sin al) by lra. assert (P1: 0<sin si*sin al) by (apply Rmult_lt_0_compat; lra).
   assert (gp: g al<PI). { apply Rnot_le_lt. intro L. rewrite Rmin_right in E1 by auto. rewrite sin_PI in E1. lra. } rewrite Rmin_left in E1 by lra.
   assert (N2: 2<=INR N) by (apply le_INR in HN; simpl in HN; lra). assert (Le1: sin al/a<1). { apply Rnot_le_lt. intro L. pose proof (As_gros _ L) as G. fold (ga al) in G. assert (2*(PI/2)<=INR N*ga al) by (apply Rmult_le_compat; lra). unfold g in gp. lra. }
   assert (Ge0: 0<sin al/a) by (apply Rdiv_lt_0_compat; lra). destruct (As_sin (sin al/a) ltac:(lra)) as [Sg Bg]. fold (ga al) in Sg,Bg. set (c0 := ga al) in *. assert (g0: 0<c0). { apply Rnot_le_lt. intro L. assert (sin c0<=sin 0) by (apply sin_mono; lra). rewrite sin_0 in H. lra. }
   assert (g1: c0<PI/2). { apply Rnot_le_lt. intro L. assert (2*(PI/2)<=INR N*c0) by (apply Rmult_le_compat; lra). unfold g in gp. fold c0 in gp. lra. } assert (sg: 0<sin c0) by lra. assert (Ea: a = sin al/sin c0) by (rewrite Sg; field; split; lra).
   exists (sin (al+c0)/sin c0),(cos c0). split. apply cos_gt_0; lra. split. { pose proof (sin2_cos2 c0) as q1. pose proof (sin2_cos2 de) as q2. unfold Rsqr in q1,q2. assert (sin de<=sin c0). { rewrite Sg. unfold a. replace (sin al/(sin rho/sin de)) with (sin de*(sin al/sin rho)) by (field; lra). rewrite <- (Rmult_1_r (sin de)) at 1. apply Rmult_le_compat_l. lra. apply Rmult_le_reg_r with (sin rho); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l; lra. } assert (sin de*sin de<=sin c0*sin c0) by (apply Rmult_le_compat; lra). lra. }
   split; [|split].
   + intros k Hk. rewrite Ea,(el_sin c0) by lra. apply Rdiv_lt_0_compat; auto. assert (INR k*c0<=INR N*c0) by (apply Rmult_le_compat_r; [lra|now apply le_INR]). pose proof (pos_INR k). assert (0<=INR k*c0) by (apply Rmult_le_pos; lra). unfold g in gp. fold c0 in gp. apply sin_gt_0; lra.
   + rewrite Ea. rewrite sin_plus. pose proof (sin2_cos2 c0) as q1. pose proof (sin2_cos2 al) as q2. unfold Rsqr in q1,q2. apply Rmult_eq_reg_r with (sin c0*sin c0). 2: { assert (0<sin c0*sin c0) by now apply Rmult_lt_0_compat. lra. } transitivity ((sin al)^2+(sin al*cos c0+cos al*sin c0)^2-2*cos c0*sin al*(sin al*cos c0+cos al*sin c0)). field. lra.
     transitivity (sin al*sin al*(1-cos c0*cos c0)+cos al*cos al*(sin c0*sin c0)). ring. replace (1-cos c0*cos c0) with (sin c0*sin c0) by lra. transitivity ((sin al*sin al+cos al*cos al)*(sin c0*sin c0)). ring. rewrite q2. ring.
   + rewrite Ea,(el_sin c0) by lra. fold c0 in E1. change (al+INR N*c0) with (g al). assert (E2: sin (g al) = sin si*sin al/sin rho) by (rewrite <- E1; field; lra). rewrite E2,Sg. unfold a. field. repeat split; lra. Qed.
(* une seule traversee *)
Lemma encadre de rho si : 0<de<PI/2 -> 0<rho<=PI/2 -> 0<si<=PI/2 -> Rabs (rho-si)<=de -> de<=rho+si -> de<=PI-rho-si -> (sin rho^2+sin si^2-sin de^2)^2<=(2*cos de*(sin rho*sin si))^2.
Proof. intros Hd Hr Hs H1 H2 H3. pose proof PI_RGT_0 as pi0. apply ab_ in H1. assert (cd: 0<cos de) by (apply cos_gt_0; lra). assert (cr0: 0<=cos rho) by (apply cos_ge_0; lra). assert (cs0: 0<=cos si) by (apply cos_ge_0; lra). assert (sr: 0<sin rho) by (apply sin_gt_0; lra). assert (ss: 0<sin si) by (apply sin_gt_0; lra).
 set (S := sin rho*sin si). set (C := cos rho*cos si). assert (S0: 0<S) by now apply Rmult_lt_0_compat. assert (C0: 0<=C) by now apply Rmult_le_pos.
 assert (Dc: forall x y, 0<=x -> x<=y -> y<=PI -> cos y<=cos x) by (intros x y X1 [X2|<-] X3; [apply Rlt_le; apply cos_decreasing_1; lra|lra]).
 assert (K1: C-S<=cos de) by (unfold C,S; rewrite <- cos_plus; apply Dc; lra). assert (K2: cos de<=C+S). { unfold C,S. rewrite <- cos_minus. destruct (Rle_or_lt si rho). apply Dc; lra. rewrite <- (cos_neg (rho-si)). apply Dc; lra. } assert (K3: S-C<=cos de). { replace (S-C) with (-cos (rho+si)) by (rewrite cos_plus; unfold S,C; ring). replace (-cos (rho+si)) with (cos (PI-(rho+si))) by (rewrite cos_minus,cos_PI,sin_PI; ring). apply Dc; lra. }
 pose proof (sin2_cos2 rho) as q1. pose proof (sin2_cos2 si) as q2. pose proof (sin2_cos2 de) as q3. unfold Rsqr in q1,q2,q3. assert (E: sin rho^2+sin si^2-sin de^2 = cos de^2+S^2-C^2). { assert (CC: C^2 = (1-sin rho*sin rho)*(1-sin si*sin si)) by (unfold C; replace (1-sin rho*sin rho) with (cos rho*cos rho) by lra; replace (1-sin si*sin si) with (cos si*cos si) by lra; ring). rewrite CC. unfold S. replace (sin de^2) with (1-cos de*cos de) by lra. ring. }
 rewrite E. replace (sin rho*sin si) with S by reflexivity. assert (L1: -(2*cos de*S)<=cos de^2+S^2-C^2). { assert (0<=(cos de+S-C)*(cos de+S+C)) by (apply Rmult_le_pos; lra). lra. } assert (L2: cos de^2+S^2-C^2<=2*cos de*S). { assert (0<=(C-(cos de-S))*(C+(cos de-S))) by (apply Rmult_le_pos; lra). lra. }
 set (x := cos de^2+S^2-C^2) in *. set (y := 2*cos de*S) in *. assert (0<=(y-x)*(y+x)) by (apply Rmult_le_pos; lra). lra. Qed.
Theorem partie N de rho si : (1<=N)%nat -> 0<de<PI/2 -> 0<rho<PI/2 -> 0<si<=PI/2 -> Rabs (rho-si)<=INR N*de -> INR N*de<=PI-rho-si -> (N = 1%nat -> de<=rho+si) -> let a := sin rho/sin de in
 exists b c, ((1<N)%nat -> 0<c) /\ c^2<=cos de^2 /\ pos c a b N /\ a^2+b^2-2*c*a*b = 1 /\ el c a b N = sin si/sin de.
Proof. intros HN Hde Hrho Hsi H1 H2 H3 a. pose proof PI_RGT_0 as pi0. destruct (Nat.eq_dec N 1) as [->|NN]. 2: { destruct (partie2 N de rho si ltac:(lia) Hde Hrho Hsi H1 H2) as [b [c [K1 [K2 [K3 [K4 K5]]]]]]. exists b,c. repeat split; auto. }
 simpl INR in H1,H2. rewrite Rmult_1_l in H1,H2. specialize (H3 eq_refl). assert (sd: 0<sin de) by (apply sin_gt_0; lra). assert (sr: 0<sin rho) by (apply sin_gt_0; lra). assert (ss: 0<sin si) by (apply sin_gt_0; lra). pose proof (encadre de rho si Hde ltac:(lra) Hsi H1 H3 H2) as Q.
 exists (sin si/sin de),((sin rho^2+sin si^2-sin de^2)/(2*(sin rho*sin si))). assert (P: 0<sin rho*sin si) by now apply Rmult_lt_0_compat. split. lia. split; [|split; [|split]].
 - replace (((sin rho^2+sin si^2-sin de^2)/(2*(sin rho*sin si)))^2) with ((sin rho^2+sin si^2-sin de^2)^2/((2*(sin rho*sin si))*(2*(sin rho*sin si)))) by (field; lra). assert (P2: 0<(2*(sin rho*sin si))*(2*(sin rho*sin si))) by (apply Rmult_lt_0_compat; lra). apply Rmult_le_reg_r with ((2*(sin rho*sin si))*(2*(sin rho*sin si))); auto. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. eapply Rle_trans. exact Q. right. ring.
 - intros [|[|k]] Hk; [| |lia]; cbn [el]; now apply Rdiv_lt_0_compat.
 - unfold a. field. repeat split; lra. - reflexivity. Qed.
(* le bon nombre de rebonds existe toujours *)
Lemma premier_n (P:nat->Prop) : (forall n, P n \/ ~P n) -> forall k, (exists n, (n<=k)%nat /\ P (S n) /\ forall j, (j<n)%nat -> ~P (S j)) \/ forall j, (j<=k)%nat -> ~P (S j).
Proof. intros D k. induction k as [|k IH]. destruct (D 1%nat) as [H|H]. left. exists 0%nat. split; auto. split; auto. intros; lia. right. intros j Hj. assert (j=0%nat) by lia. now subst.
 destruct IH as [[n [H1 H2]]|H]. left. exists n. split; auto. destruct (D (S (S k))) as [G|G]. left. exists (S k). split; auto. split; auto. intros j Hj. apply H. lia. right. intros j Hj. destruct (Nat.eq_dec j (S k)) as [->|N]; auto. apply H. lia. Qed.
Definition alt (t0 t1:R) (N:nat) := if Nat.even N then t0 else t1.
Lemma alt_S t0 t1 N : (alt t0 t1 (S N) = t0 /\ alt t0 t1 N = t1) \/ (alt t0 t1 (S N) = t1 /\ alt t0 t1 N = t0). Proof. unfold alt. rewrite Nat.even_succ,<- Nat.negb_even. destruct (Nat.even N); cbn; auto. Qed.
Theorem combien de a t0 t1 : 0<de<PI/4 -> 0<a -> a<=t0 -> a<=t1 -> t0<=PI/2 -> t1<=PI/2 -> Rabs (t0-t1)<=de -> t0+t1<=PI-de -> exists N, (1<=N)%nat /\ let t := alt t0 t1 N in Rabs (a-t)<=INR N*de /\ INR N*de<=PI-a-t /\ (N = 1%nat -> de<=a+t) /\ (a<t0 -> a<t1 -> t<PI/2).
Proof. intros Hd a0 A0 A1 T0 T1 D S. pose proof PI_RGT_0 as pi0. apply ab_ in D. set (P := fun N => alt t0 t1 N-a<=INR N*de). assert (Dp: forall n, P n \/ ~P n) by (intro n; unfold P; destruct (Rle_dec (alt t0 t1 n-a) (INR n*de)); auto).
 destruct (nfloor_ex (PI/2/de)) as [K [_ HK]]. apply Rlt_le,Rdiv_lt_0_compat; lra. assert (Al: forall n, a<=alt t0 t1 n<=PI/2) by (intro n; unfold alt; destruct (Nat.even n); lra). destruct (premier_n P Dp K) as [[n [_ [H1 H2]]]|H].
 2: { exfalso. apply (H K (le_n K)). unfold P. assert (PI/2<=INR (Datatypes.S K)*de). { rewrite S_INR. apply Rle_trans with (PI/2/de*de). right. field. lra. apply Rmult_le_compat_r; lra. } pose proof (Al (Datatypes.S K)). lra. }
 unfold P in H1. destruct n as [|n].
 - simpl INR in H1. change (alt t0 t1 1) with t1 in H1. rewrite Rmult_1_l in H1. destruct (Rle_or_lt de (a+t1)) as [L|L].
   + exists 1%nat. split. auto. change (alt t0 t1 1) with t1. simpl INR. rewrite Rmult_1_l. cbv zeta. split. apply Rabs_le; lra. split. lra. split. auto. intros; lra.
   + exists 2%nat. split. auto. change (alt t0 t1 2) with t0. simpl INR. cbv zeta. split. apply Rabs_le; lra. split. lra. split. lia. intros; lra.
 - specialize (H2 n (Nat.lt_succ_diag_r n)). unfold P in H2. apply Rnot_le_lt in H2. rewrite (S_INR (Datatypes.S n)) in H1. exists (Datatypes.S (Datatypes.S n)). split. lia. cbv zeta. rewrite (S_INR (Datatypes.S n)). pose proof (Al (Datatypes.S (Datatypes.S n))) as B1. pose proof (Al (Datatypes.S n)) as B2. destruct (alt_S t0 t1 (Datatypes.S n)) as [[E1 E2]|[E1 E2]]; rewrite E1 in *; rewrite E2 in *; (split; [apply Rabs_le; lra|split; [lra|split; [lia|intros; lra]]]). Qed.
