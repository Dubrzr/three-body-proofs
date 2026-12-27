(* Pi n'est pas un quotient de deux entiers (preuve de Niven et Cartwright) : les integrales I(n) de (x(PI-x))^n/n! sin x, de 0 a PI, verifient I(n+2) = (4n+6) I(n+1)-PI^2 I(n). *)
From Coq Require Import Reals ZArith Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Ltac eqR := match goal with |- @eq _ ?a ?b => change (@eq R a b) end.
Definition Pn n x := (x*(PI-x))^n/INR (fact n).
Definition D1 n x := match n with O => 0 | S k => Pn k x*(PI-2*x) end.
Definition D2 n x := match n with O => 0 | S O => -2 | S (S k) => Pn k x*(PI-2*x)^2-2*Pn (S k) x end.
Lemma f0 n : 0<INR (fact n). Proof. apply lt_0_INR,lt_O_fact. Qed.
Lemma dPn n x : is_derive (Pn n) x (D1 n x).
Proof. destruct n as [|n]; unfold Pn,D1.
 - apply (is_derive_ext (fun _ => 1/INR (fact 0))). intro t. now rewrite pow_O. apply (is_derive_const (V:=R_NormedModule)).
 - pose proof (f0 n) as p. assert (E: INR (fact (S n)) = INR (S n)*INR (fact n)) by (rewrite fact_simpl; apply mult_INR). assert (q: 0<INR (S n)) by (apply lt_0_INR; lia).
   assert (Du: is_derive (fun x => x*(PI-x)) x (PI-2*x)) by (auto_derive; auto; ring). pose proof (is_derive_pow _ (S n) x _ Du) as D. apply (is_derive_scal _ _ (/INR (fact (S n)))) in D. eapply is_derive_ext; [|evar_last; [exact D|]].
   intro t. unfold mult; cbn -[fact INR pow]. unfold Rdiv. ring. unfold mult; cbn -[fact INR pow]. rewrite E. replace (Init.Nat.pred (S n)) with n by reflexivity. unfold Pn. field. lra. Qed.
Lemma dD1 n x : is_derive (D1 n) x (D2 n x).
Proof. destruct n as [|n]. apply (is_derive_const (V:=R_NormedModule)). assert (Du: is_derive (fun x => PI-2*x) x (-2)) by (auto_derive; auto; ring).
 evar_last. apply (is_derive_mult (Pn n) (fun x => PI-2*x) x _ _ (dPn n x) Du). intros; apply Rmult_comm. unfold plus,mult; cbn -[Pn]. destruct n as [|n]; unfold D1. unfold Pn. simpl. field. cbn -[Pn]. ring. Qed.
Definition Gn n x := D1 n x*sin x-Pn n x*cos x.
Lemma dGn n x : is_derive (Gn n) x ((Pn n x+D2 n x)*sin x).
Proof. pose proof (is_derive_sin x) as Ds. pose proof (is_derive_cos x) as Dc. evar_last. apply (is_derive_minus (fun x => D1 n x*sin x) (fun x => Pn n x*cos x)). apply (is_derive_mult (D1 n) sin x _ _ (dD1 n x) Ds). intros; apply Rmult_comm. apply (is_derive_mult (Pn n) cos x _ _ (dPn n x) Dc). intros; apply Rmult_comm. unfold minus,plus,opp,mult; cbn -[Pn D1 D2]. ring. Qed.
Lemma cP n x : continuous (Pn n) x. Proof. apply (ex_derive_continuous (V:=R_NormedModule)). eexists. apply dPn. Qed.
Lemma cs_ x : continuous sin x. Proof. apply (ex_derive_continuous (V:=R_NormedModule)). eexists. apply is_derive_sin. Qed.
Lemma cPs n x : continuous (fun x => Pn n x*sin x) x. Proof. apply (continuous_mult (K:=R_AbsRing)). apply cP. apply cs_. Qed.
Lemma cD2 n x : continuous (D2 n) x.
Proof. destruct n as [|[|n]]; cbn [D2]; try apply continuous_const. apply (continuous_minus (V:=R_NormedModule) (fun x => Pn n x*(PI-2*x)^2) (fun x => 2*Pn (S n) x)). apply (continuous_mult (K:=R_AbsRing)). apply cP. apply (ex_derive_continuous (V:=R_NormedModule)). auto_derive; auto. apply (continuous_mult (K:=R_AbsRing)). apply continuous_const. apply cP. Qed.
Definition In n := RInt (fun x => Pn n x*sin x) 0 PI.
Lemma In_is n : is_RInt (fun x => Pn n x*sin x) 0 PI (In n). Proof. exact (RInt_correct (V:=R_CompleteNormedModule) (fun x => Pn n x*sin x) 0 PI (ex_RInt_continuous (V:=R_CompleteNormedModule) _ 0 PI (fun z _ => cPs n z))). Qed.
Lemma tot n : is_RInt (fun x => (Pn n x+D2 n x)*sin x) 0 PI (Gn n PI-Gn n 0).
Proof. apply (is_RInt_derive (V:=R_CompleteNormedModule) (Gn n) (fun x => (Pn n x+D2 n x)*sin x) 0 PI). intros; apply dGn. intros. apply (continuous_mult (K:=R_AbsRing)); [|apply cs_]. apply (continuous_plus (V:=R_NormedModule)). apply cP. apply cD2. Qed.
Lemma bords n : (0<n)%nat -> Gn n PI-Gn n 0 = 0.
Proof. intro H. unfold Gn. rewrite sin_PI,sin_0. assert (Z: Pn n PI = 0 /\ Pn n 0 = 0). { unfold Pn. replace (PI*(PI-PI)) with 0 by ring. replace (0*(PI-0)) with 0 by ring. rewrite pow_i by lia. split; unfold Rdiv; ring. } destruct Z as [-> ->]. ring. Qed.
Lemma I0_ : In 0 = 2.
Proof. unfold In. apply (is_RInt_unique (V:=R_CompleteNormedModule)). replace 2 with (Gn 0 PI-Gn 0 0). eapply is_RInt_ext; [|apply tot]. intros x _. cbv beta. eqR. unfold D2. ring. unfold Gn,D1,Pn. rewrite cos_PI,cos_0. simpl. field. Qed.
Lemma lin3 f1 f2 f3 i1 i2 i3 c d : is_RInt f1 0 PI i1 -> is_RInt f2 0 PI i2 -> is_RInt f3 0 PI i3 -> is_RInt (fun x => f1 x+(c*f2 x+d*f3 x)) 0 PI (i1+(c*i2+d*i3)).
Proof. intros H1 H2 H3. exact (is_RInt_plus (V:=R_NormedModule) f1 _ 0 PI _ _ H1 (is_RInt_plus (V:=R_NormedModule) _ _ 0 PI _ _ (is_RInt_scal (V:=R_NormedModule) f2 0 PI c _ H2) (is_RInt_scal (V:=R_NormedModule) f3 0 PI d _ H3))). Qed.
Lemma I1_ : In 1 = 4.
Proof. pose proof (lin3 _ _ _ _ _ _ (-2) 0 (In_is 1) (In_is 0) (In_is 0)) as L. pose proof (tot 1) as T. rewrite (bords 1) in T by lia. assert (E: In 1+(-2*In 0+0*In 0) = 0). { rewrite <- (is_RInt_unique (V:=R_CompleteNormedModule) _ _ _ _ L). apply (is_RInt_unique (V:=R_CompleteNormedModule)). eapply is_RInt_ext; [|exact T]. intros x _. cbv beta. eqR. cbn [D2]. assert (E0: Pn 0 x = 1) by (unfold Pn; simpl; field). rewrite E0. ring. } rewrite I0_ in E. lra. Qed.
Lemma P_S n x : x*(PI-x)*Pn n x = INR (S n)*Pn (S n) x.
Proof. unfold Pn. pose proof (f0 n). assert (E: INR (fact (S n)) = INR (S n)*INR (fact n)) by (rewrite fact_simpl; apply mult_INR). assert (q: 0<INR (S n)) by (apply lt_0_INR; lia). rewrite E. simpl pow. field. lra. Qed.
Theorem rec_ n : In (S (S n)) = (4*INR n+6)*In (S n)-PI^2*In n.
Proof. pose proof (lin3 _ _ _ _ _ _ (-(4*INR n+6)) (PI^2) (In_is (S (S n))) (In_is (S n)) (In_is n)) as L. pose proof (tot (S (S n))) as T. rewrite (bords (S (S n))) in T by lia.
 assert (E: In (S (S n))+(-(4*INR n+6)*In (S n)+PI^2*In n) = 0). { rewrite <- (is_RInt_unique (V:=R_CompleteNormedModule) _ _ _ _ L). apply (is_RInt_unique (V:=R_CompleteNormedModule)). eapply is_RInt_ext; [|exact T]. intros x _. cbv beta. eqR. cbn [D2]. pose proof (P_S n x) as Q. rewrite S_INR in Q.
   replace (Pn n x*(PI-2*x)^2) with (PI^2*Pn n x-4*(x*(PI-x)*Pn n x)) by ring. rewrite Q. ring. } lra. Qed.
Lemma In_pos n : 0<In n.
Proof. pose proof PI_RGT_0. apply RInt_gt_0. lra. intros x Hx. apply Rmult_lt_0_compat. unfold Pn. apply Rdiv_lt_0_compat; [|apply f0]. apply pow_lt. apply Rmult_lt_0_compat; lra. apply sin_gt_0; lra. intros. apply cPs. Qed.
Lemma In_maj n : In n<=PI*((PI^2/4)^n/INR (fact n)).
Proof. pose proof PI_RGT_0. pose proof (f0 n) as p. assert (A: Rabs (In n)<=(PI-0)*((PI^2/4)^n/INR (fact n))). { apply abs_RInt_le_const. lra. eexists. apply In_is. intros x Hx. rewrite Rabs_right.
   - rewrite <- (Rmult_1_r ((PI^2/4)^n/INR (fact n))). apply Rmult_le_compat. unfold Pn. apply Rmult_le_pos. apply pow_le. apply Rmult_le_pos; lra. apply Rlt_le. now apply Rinv_0_lt_compat. apply sin_ge_0; lra. unfold Pn. apply Rmult_le_compat_r. apply Rlt_le. now apply Rinv_0_lt_compat. apply pow_incr. split. apply Rmult_le_pos; lra. pose proof (pow2_ge_0 (PI/2-x)). lra. apply SIN_bound.
   - apply Rle_ge,Rmult_le_pos. unfold Pn. apply Rmult_le_pos. apply pow_le. apply Rmult_le_pos; lra. apply Rlt_le. now apply Rinv_0_lt_compat. apply sin_ge_0; lra. } pose proof (Rle_abs (In n)). rewrite Rminus_0_r in A. lra. Qed.
Theorem pi_irrationnel (a b:nat) : (0<b)%nat -> INR b*PI<>INR a.
Proof. intros Hb E. pose proof PI_RGT_0 as pi0. assert (b0: 0<INR b) by (now apply lt_0_INR). set (B := INR b^2). assert (B0: 0<B) by now apply pow_lt. assert (EB: B*PI^2 = INR a^2) by (unfold B; rewrite <- E; ring).
 assert (Z: forall n, (exists z, B^n*In n = IZR z) /\ exists z, B^(S n)*In (S n) = IZR z).
 { induction n as [|n [[z1 H1] [z2 H2]]].
   - split. exists 2%Z. rewrite I0_. simpl. ring. exists (4*(Z.of_nat b*Z.of_nat b))%Z. rewrite I1_,!mult_IZR,<- INR_IZR_INZ. unfold B. simpl. ring.
   - split. now exists z2. exists ((4*Z.of_nat n+6)*(Z.of_nat b*Z.of_nat b)*z2-(Z.of_nat a*Z.of_nat a)*(Z.of_nat b*Z.of_nat b)*z1)%Z. rewrite minus_IZR,!mult_IZR,plus_IZR,mult_IZR,<- !INR_IZR_INZ,<- H1,<- H2,rec_. replace (INR a*INR a) with (B*PI^2) by (rewrite EB; ring). replace (INR b*INR b) with B by (unfold B; ring). simpl pow. ring. }
 destruct (cv_speed_pow_fact (B*(PI^2/4)) (/PI) ltac:(apply Rlt_gt; now apply Rinv_0_lt_compat)) as [N HN]. specialize (HN N (le_n N)). unfold R_dist in HN. rewrite Rminus_0_r in HN. destruct (proj1 (Z N)) as [z Hz].
 pose proof (In_pos N) as P. pose proof (In_maj N) as M. assert (BN: 0<B^N) by now apply pow_lt. assert (P1: 0<IZR z) by (rewrite <- Hz; now apply Rmult_lt_0_compat).
 assert (P2: IZR z<1). { rewrite <- Hz. apply Rle_lt_trans with (B^N*(PI*((PI^2/4)^N/INR (fact N)))). apply Rmult_le_compat_l; lra. replace (B^N*(PI*((PI^2/4)^N/INR (fact N)))) with (PI*((B*(PI^2/4))^N/INR (fact N))) by (rewrite Rpow_mult_distr; unfold Rdiv; ring). apply Rlt_le_trans with (PI*/PI). apply Rmult_lt_compat_l; auto. eapply Rle_lt_trans; [apply Rle_abs|exact HN]. right. field. lra. }
 apply (lt_IZR 0) in P1. apply (lt_IZR z 1) in P2. lia. Qed.
