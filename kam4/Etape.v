(* Une etape de la forme normale : on change les variables au depart et a l'arrivee par des termes d'ordre k. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Subst Subst2 Norm Mots Grando. Import ListNotations. Open Scope C_scope.
Definition EQ (k:nat) (f g:vec->C) := OO k (fun X => f X-g X).
Lemma EQ_refl k f : EQ k f f. Proof. apply (OO_ext' k (fun _ => 0)). intro; ring. apply OO_zero. Qed.
Lemma EQ_sym k f g : EQ k f g -> EQ k g f. Proof. intro H. apply (OO_ext' k (fun X => (-(1))*(f X-g X))). intro; ring. now apply OO_scal. Qed.
Lemma EQ_trans k f g h : EQ k f g -> EQ k g h -> EQ k f h. Proof. intros H K. apply (OO_ext' k (fun X => (f X-g X)+(g X-h X))). intro; ring. now apply OO_plus. Qed.
Lemma EQ_ext k f g f' g' : (forall X, f X = f' X) -> (forall X, g X = g' X) -> EQ k f g -> EQ k f' g'. Proof. intros E E' H. apply (OO_ext' k (fun X => f X-g X)); auto. intro X. now rewrite E,E'. Qed.
Lemma EQ_plus k f g f' g' : EQ k f g -> EQ k f' g' -> EQ k (fun X => f X+f' X) (fun X => g X+g' X). Proof. intros H K. apply (OO_ext' k (fun X => (f X-g X)+(f' X-g' X))). intro; ring. now apply OO_plus. Qed.
Lemma EQ_moins k f g f' g' : EQ k f g -> EQ k f' g' -> EQ k (fun X => f X-f' X) (fun X => g X-g' X). Proof. intros H K. apply (OO_ext' k (fun X => (f X-g X)-(f' X-g' X))). intro; ring. now apply OO_moins. Qed.
Lemma EQ_scal k c f g : EQ k f g -> EQ k (fun X => c*f X) (fun X => c*g X). Proof. intro H. apply (OO_ext' k (fun X => c*(f X-g X))). intro; ring. now apply OO_scal. Qed.
Lemma EQ_le k l f g : (l<=k)%nat -> EQ k f g -> EQ l f g. Proof. intros L H. now apply (OO_le k). Qed.
Lemma EQ_0 k f g : OO k g -> EQ k f (fun X => f X+g X). Proof. intro H. apply (OO_ext' k (fun X => (-(1))*g X)). intro; ring. now apply OO_scal. Qed.
Lemma EQ_OO k f g : EQ k f g -> OO k g -> OO k f. Proof. intros H K. apply (OO_ext' k (fun X => (f X-g X)+g X)). intro; ring. now apply OO_plus. Qed.
Definition O1 (Z:vec->nat->C) := forall i, (i<4)%nat -> OO 1 (fun X => Z X i).
Lemma fin4 (Q:nat->R->R->Prop) : (forall i M r M' r', Q i M r -> (M<=M')%R -> (0<r'<=r)%R -> Q i M' r') -> (forall i, (i<4)%nat -> exists M r, (0<=M)%R /\ (0<r)%R /\ Q i M r) -> exists M r, (0<=M)%R /\ (0<r)%R /\ forall i, (i<4)%nat -> Q i M r.
Proof. intros Mo H. destruct (H 0%nat ltac:(lia)) as [M0 [r0 [m0 [p0 q0]]]]. destruct (H 1%nat ltac:(lia)) as [M1 [r1 [m1 [p1 q1]]]]. destruct (H 2%nat ltac:(lia)) as [M2 [r2 [m2 [p2 q2]]]]. destruct (H 3%nat ltac:(lia)) as [M3 [r3 [m3 [p3 q3]]]].
 pose proof (Rmin_l (Rmin r0 r1) (Rmin r2 r3)). pose proof (Rmin_r (Rmin r0 r1) (Rmin r2 r3)). pose proof (Rmin_l r0 r1). pose proof (Rmin_r r0 r1). pose proof (Rmin_l r2 r3). pose proof (Rmin_r r2 r3). assert (P: (0<Rmin (Rmin r0 r1) (Rmin r2 r3))%R) by (repeat apply Rmin_glb_lt; auto).
 exists (M0+M1+M2+M3)%R,(Rmin (Rmin r0 r1) (Rmin r2 r3)). split. lra. split. exact P. intros i Hi. destruct i as [|[|[|[|i]]]]; try lia. apply (Mo _ M0 r0); auto; lra. apply (Mo _ M1 r1); auto; lra. apply (Mo _ M2 r2); auto; lra. apply (Mo _ M3 r3); auto; lra. Qed.
Lemma O4 k (Z:vec->nat->C) : (forall i, (i<4)%nat -> OO k (fun X => Z X i)) -> exists M r, (0<=M)%R /\ (0<r)%R /\ forall i, (i<4)%nat -> forall t X, (0<=t<=r)%R -> bv X t -> (Cmod (Z X i)<=M*t^k)%R.
Proof. intro H. apply (fin4 (fun i M r => forall t X, (0<=t<=r)%R -> bv X t -> (Cmod (Z X i)<=M*t^k)%R)). intros i M r M' r' Q L Hr t X Ht B. eapply Rle_trans; [apply (Q t X); auto; lra|]. apply Rmult_le_compat_r; auto. apply pow_le; lra. intros i Hi. exact (H i Hi). Qed.
Theorem EQ_pw k l c Z Z' : O1 Z -> O1 Z' -> (forall i, (i<4)%nat -> EQ l (fun X => Z X i) (fun X => Z' X i)) -> EQ (k+l) (fun X => pw (S k) c (Z X)) (fun X => pw (S k) c (Z' X)).
Proof. intros H H' D. destruct (O4 1 Z H) as [M [r [m0 [r0 Q]]]]. destruct (O4 1 Z' H') as [M' [r' [m0' [r0' Q']]]]. destruct (O4 l (fun X i => Z X i-Z' X i) D) as [N [s [n0 [s0 E]]]]. destruct (pw_lip k c) as [L [l0 HL]].
 exists (L*((M+M')^k*N))%R,(Rmin s (Rmin r r')). split. repeat apply Rmult_le_pos; auto. apply pow_le; lra. split. repeat apply Rmin_glb_lt; auto. intros t X Ht B. pose proof (Rmin_l s (Rmin r r')). pose proof (Rmin_r s (Rmin r r')). pose proof (Rmin_l r r'). pose proof (Rmin_r r r').
 pose proof (Rmult_le_pos _ _ m0 (proj1 Ht)) as z1. pose proof (Rmult_le_pos _ _ m0' (proj1 Ht)) as z2. eapply Rle_trans; [apply (HL (Z X) (Z' X) ((M+M')*t)%R (N*t^l)%R)|].
 - rewrite Rmult_plus_distr_r. lra. - apply Rmult_le_pos; auto. apply pow_le; lra. - intros i Hi. pose proof (Q i Hi t X ltac:(lra) B) as h. rewrite pow_1 in h. rewrite Rmult_plus_distr_r. lra. - intros i Hi. pose proof (Q' i Hi t X ltac:(lra) B) as h. rewrite pow_1 in h. rewrite Rmult_plus_distr_r. lra. - intros i Hi. apply (E i Hi t X); auto. lra. - rewrite Rpow_mult_distr,pow_add. right; ring. Qed.
Lemma EQ_pwk k l m c Z Z' : (1<=k)%nat -> (m<=k-1+l)%nat -> O1 Z -> O1 Z' -> (forall i, (i<4)%nat -> EQ l (fun X => Z X i) (fun X => Z' X i)) -> EQ m (fun X => pw k c (Z X)) (fun X => pw k c (Z' X)).
Proof. intros K M H H' D. destruct k as [|k]; [lia|]. apply (EQ_le (k+l)). lia. now apply EQ_pw. Qed.
Lemma OO_pwZ k c Z : O1 Z -> OO k (fun X => pw k c (Z X)).
Proof. intro H. destruct (O4 1 Z H) as [M [r [m0 [r0 Q]]]]. destruct (pw_borne k c) as [L [l0 HL]]. exists (L*M^k)%R,r. split. apply Rmult_le_pos; auto. now apply pow_le. split; auto. intros t X Ht B. eapply Rle_trans; [apply (HL (Z X) (M*t)%R)|]. apply Rmult_le_pos; lra. intros i Hi. pose proof (Q i Hi t X Ht B) as h. now rewrite pow_1 in h. rewrite Rpow_mult_distr. right; ring. Qed.
Definition doux (Ph:vec->vec) := exists M r, (0<=M)%R /\ (0<r)%R /\ forall t X, (0<=t<=r)%R -> bv X t -> bv (Ph X) (M*t).
Lemma OO_comp k f Ph : OO k f -> doux Ph -> OO k (fun X => f (Ph X)).
Proof. intros [M [r [m0 [r0 H]]]] [N [s [n0 [s0 K]]]]. exists (M*N^k)%R,(Rmin s (r/(N+1))). assert (P: (0<r/(N+1))%R) by (apply Rdiv_lt_0_compat; lra). split. apply Rmult_le_pos; auto. now apply pow_le. split. now apply Rmin_glb_lt. intros t X Ht B. pose proof (Rmin_l s (r/(N+1))). pose proof (Rmin_r s (r/(N+1))).
 replace (M*N^k*t^k)%R with (M*(N*t)^k)%R by (rewrite Rpow_mult_distr; ring). apply H. split. apply Rmult_le_pos; lra. apply Rle_trans with ((N+1)*(r/(N+1)))%R. apply Rmult_le_compat; lra. right. field. lra. apply K; auto. lra. Qed.
Lemma EQ_comp k f g Ph : EQ k f g -> doux Ph -> EQ k (fun X => f (Ph X)) (fun X => g (Ph X)). Proof. intros H D. exact (OO_comp k _ Ph H D). Qed.
(* changement de variables d'ordre k, qui respecte la conjugaison *)
Definition cjF (F:nat->list nat->C) := forall i w, (i<2)%nat -> F (2+i)%nat w = Cconj (F i (map sw w)).
Definition Ph (k:nat) (F:nat->list nat->C) (X:vec) : vec := rv (zz X 0%nat+pw k (F 0%nat) (zz X)) (zz X 1%nat+pw k (F 1%nat) (zz X)).
Lemma pw_cj k F X i : cjF F -> (i<2)%nat -> pw k (F (2+i)%nat) (zz X) = Cconj (pw k (F i) (zz X)).
Proof. intros H Hi. rewrite (pw_conj k (F i) (zz X) (fun j => zz X (sw j))) by (intros; now apply zz_sw). rewrite pw_sw. apply pw_ext'. intro w. now apply H. Qed.
Lemma zz_Ph k F X i : cjF F -> (i<4)%nat -> zz (Ph k F X) i = zz X i+pw k (F i) (zz X).
Proof. intros H Hi. unfold Ph. destruct (zz_rv (zz X 0%nat+pw k (F 0%nat) (zz X)) (zz X 1%nat+pw k (F 1%nat) (zz X))) as [E0 E1]. destruct i as [|[|[|[|i]]]]; try lia; auto.
 - rewrite (zz_conj (rv _ _) 0) by lia. rewrite E0,Cc_plus. rewrite <- (zz_conj X 0) by lia. now rewrite <- (pw_cj k F X 0) by (auto; lia). - rewrite (zz_conj (rv _ _) 1) by lia. rewrite E1,Cc_plus. rewrite <- (zz_conj X 1) by lia. now rewrite <- (pw_cj k F X 1) by (auto; lia). Qed.
Lemma doux_rv f g : OO 1 f -> OO 1 g -> doux (fun X => rv (f X) (g X)).
Proof. intros [M [r [m0 [r0 H]]]] [N [s [n0 [s0 K]]]]. exists (M+N)%R,(Rmin r s). split. lra. split. now apply Rmin_glb_lt. intros t X Ht B i. pose proof (Rmin_l r s). pose proof (Rmin_r r s). pose proof (H t X ltac:(lra) B) as h. pose proof (K t X ltac:(lra) B) as k0. rewrite pow_1 in h,k0. destruct (mod_fs (f X)) as [a1 a2]. destruct (mod_fs (g X)) as [b1 b2].
 pose proof (Cmod_ge_0 (f X)). pose proof (Cmod_ge_0 (g X)). rewrite Rmult_plus_distr_r. destruct i as [|[|[|[|i]]]]; cbn [rv]; try lra. rewrite Rabs_R0. lra. Qed.
Lemma doux_Ph k F : (1<=k)%nat -> doux (Ph k F).
Proof. intro L. apply doux_rv; (apply OO_plus; [apply OO_zz; lia|apply (OO_le k); [exact L|apply OO_pw]]). Qed.
Section Pas.
Variables (u:nat->C)(rho:nat->list nat->C)(k:nat)(c F G:nat->list nat->C)(P:vec->vec).
Hypotheses (k2:(2<=k)%nat)(cF:cjF F)(cG:cjF G).
Hypothesis HP : forall i, (i<4)%nat -> EQ (S k) (fun X => zz (P X) i) (fun X => u i*zz X i+pw 3 (rho i) (zz X)+pw k (c i) (zz X)).
Lemma cGm : cjF (fun i w => -G i w). Proof. intros i w Hi. rewrite cG by auto. apply injective_projections; cbn; ring. Qed.
Lemma zO1 : O1 zz. Proof. intros i Hi. now apply OO_zz. Qed.
Lemma zPh1 : O1 (fun X => zz (Ph k F X)). Proof. intros i Hi. apply (OO_ext' 1 (fun X => zz X i+pw k (F i) (zz X))). intro X. now rewrite zz_Ph. apply OO_plus. now apply OO_zz. apply (OO_le k). lia. apply OO_pw. Qed.
Lemma zPh2 i : (i<4)%nat -> EQ k (fun X => zz (Ph k F X) i) (fun X => zz X i).
Proof. intro Hi. apply EQ_sym. apply (EQ_ext k (fun X => zz X i) (fun X => zz X i+pw k (F i) (zz X))); auto. intro X. now rewrite zz_Ph. apply EQ_0. apply OO_pw. Qed.
Lemma mil i : (i<4)%nat -> EQ (S k) (fun X => zz (P (Ph k F X)) i) (fun X => u i*zz X i+pw 3 (rho i) (zz X)+pw k (fun w => c i w+u i*F i w) (zz X)).
Proof. intro Hi. eapply EQ_trans; [exact (EQ_comp (S k) _ _ (Ph k F) (HP i Hi) (doux_Ph k F ltac:(lia)))|]. cbv beta.
 apply EQ_trans with (fun X => u i*(zz X i+pw k (F i) (zz X))+pw 3 (rho i) (zz X)+pw k (c i) (zz X)).
 - apply EQ_plus; [apply EQ_plus|]. apply (EQ_ext (S k) (fun X => u i*zz (Ph k F X) i) (fun X => u i*zz (Ph k F X) i)); auto. intro X. now rewrite zz_Ph. apply EQ_refl.
   apply (EQ_pwk 3 k); try lia. exact zPh1. exact zO1. exact zPh2. apply (EQ_pwk k k); try lia. exact zPh1. exact zO1. exact zPh2.
 - apply (EQ_ext (S k) (fun X => u i*zz X i+pw 3 (rho i) (zz X)+(pw k (c i) (zz X)+u i*pw k (F i) (zz X))) (fun X => u i*zz X i+pw 3 (rho i) (zz X)+(pw k (c i) (zz X)+u i*pw k (F i) (zz X)))); [intro; ring| |apply EQ_refl]. intro X. rewrite pw_plus,pw_scal. reflexivity. Qed.
Theorem etape i : (i<4)%nat -> EQ (S k) (fun X => zz (Ph k (fun i w => -G i w) (P (Ph k F X))) i) (fun X => u i*zz X i+pw 3 (rho i) (zz X)+pw k (fun w => c i w+u i*F i w-uwc u w*G i w) (zz X)).
Proof. intro Hi. assert (M2: forall i, (i<4)%nat -> EQ 2 (fun X => zz (P (Ph k F X)) i) (fun X => u i*zz X i)).
 { intros j Hj. eapply EQ_trans; [apply (EQ_le (S k)); [lia|exact (mil j Hj)]|]. apply EQ_sym. apply (EQ_ext 2 (fun X => u j*zz X j) (fun X => u j*zz X j+(pw 3 (rho j) (zz X)+pw k (fun w => c j w+u j*F j w) (zz X)))); auto. intro; ring. apply EQ_0. apply OO_plus. apply (OO_le 3). lia. apply OO_pw. apply (OO_le k). lia. apply OO_pw. }
 assert (U1: O1 (fun X i => u i*zz X i)) by (intros j Hj; apply OO_scal; now apply OO_zz). assert (Y1: O1 (fun X => zz (P (Ph k F X)))) by (intros j Hj; apply (EQ_OO 1 _ (fun X => u j*zz X j)); [apply (EQ_le 2); [lia|now apply M2]|now apply U1]).
 apply (EQ_ext (S k) (fun X => zz (P (Ph k F X)) i+pw k (fun w => -G i w) (zz (P (Ph k F X)))) (fun X => (u i*zz X i+pw 3 (rho i) (zz X)+pw k (fun w => c i w+u i*F i w) (zz X))+pw k (fun w => -G i w) (fun i => u i*zz X i))).
 - intro X. rewrite zz_Ph; auto. exact cGm. - intro X. rewrite pw_rot. rewrite <- Cplus_assoc,<- pw_plus. f_equal. apply pw_ext'. intro w. ring.
 - apply EQ_plus. now apply mil. apply (EQ_pwk k 2 (S k) _ _ (fun X i => u i*zz X i)); auto; lia. Qed.
End Pas.
