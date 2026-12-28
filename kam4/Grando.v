(* Ordre de grandeur pres de 0, et taille des polynomes en mots. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Subst Subst2 Norm Mots. Import ListNotations. Open Scope R_scope.
Definition OO (k:nat) (f:vec->C) := exists M r, 0<=M /\ 0<r /\ forall t X, 0<=t<=r -> bv X t -> Cmod (f X)<=M*t^k.
Definition bz (Z:nat->C) (m:R) := forall i, (i<4)%nat -> Cmod (Z i)<=m.
Lemma C4 a b c d : Cmod (a+b+c+d)%C<=Cmod a+Cmod b+Cmod c+Cmod d.
Proof. eapply Rle_trans; [apply Cmod_triangle|]. apply Rplus_le_compat_r. eapply Rle_trans; [apply Cmod_triangle|]. apply Rplus_le_compat_r. apply Cmod_triangle. Qed.
Lemma pw_borne k : forall c, exists M, 0<=M /\ forall Z m, 0<=m -> bz Z m -> Cmod (pw k c Z)<=M*m^k.
Proof. induction k as [|k IH]; intro c. exists (Cmod (c [])). split. apply Cmod_ge_0. intros. cbn. lra.
 destruct (IH (fun w => c (0%nat::w))) as [M0 [m0 H0]]. destruct (IH (fun w => c (1%nat::w))) as [M1 [m1 H1]]. destruct (IH (fun w => c (2%nat::w))) as [M2 [m2 H2]]. destruct (IH (fun w => c (3%nat::w))) as [M3 [m3 H3]].
 exists (M0+M1+M2+M3). split. lra. intros Z m Hm B. cbn [pw]. rewrite S4_c. eapply Rle_trans; [apply C4|]. rewrite !Cmod_mult. pose proof (pow_le m k Hm) as mk.
 assert (Q: forall i Mi, (i<4)%nat -> 0<=Mi -> Cmod (pw k (fun w => c (i::w)) Z)<=Mi*m^k -> Cmod (Z i)*Cmod (pw k (fun w => c (i::w)) Z)<=Mi*(m*m^k)). { intros i Mi Hi Mp H. replace (Mi*(m*m^k)) with (m*(Mi*m^k)) by ring. apply Rmult_le_compat; auto; apply Cmod_ge_0. }
 pose proof (Q 0%nat M0 ltac:(lia) m0 (H0 Z m Hm B)). pose proof (Q 1%nat M1 ltac:(lia) m1 (H1 Z m Hm B)). pose proof (Q 2%nat M2 ltac:(lia) m2 (H2 Z m Hm B)). pose proof (Q 3%nat M3 ltac:(lia) m3 (H3 Z m Hm B)). cbn [pow]. lra. Qed.
Lemma pw_lip k : forall c, exists M, 0<=M /\ forall Z Z' m e, 0<=m -> 0<=e -> bz Z m -> bz Z' m -> (forall i, (i<4)%nat -> Cmod (Z i-Z' i)%C<=e) -> Cmod (pw (S k) c Z-pw (S k) c Z')%C<=M*(m^k*e).
Proof. induction k as [|k IH]; intro c.
 - exists (Cmod (c [0%nat])+Cmod (c [1%nat])+Cmod (c [2%nat])+Cmod (c [3%nat])). split. pose proof (Cmod_ge_0 (c [0%nat])). pose proof (Cmod_ge_0 (c [1%nat])). pose proof (Cmod_ge_0 (c [2%nat])). pose proof (Cmod_ge_0 (c [3%nat])). lra.
   intros Z Z' m e Hm He B B' D. cbn [pw pow]. rewrite !S4_c. match goal with |- Cmod ?x<=_ => replace x with ((Z 0%nat-Z' 0%nat)*c [0%nat]+(Z 1%nat-Z' 1%nat)*c [1%nat]+(Z 2%nat-Z' 2%nat)*c [2%nat]+(Z 3%nat-Z' 3%nat)*c [3%nat])%C by ring end.
   eapply Rle_trans; [apply C4|]. rewrite !Cmod_mult. assert (Q: forall i, (i<4)%nat -> Cmod (Z i-Z' i)%C*Cmod (c [i])<=e*Cmod (c [i])) by (intros; apply Rmult_le_compat_r; [apply Cmod_ge_0|auto]).
   pose proof (Q 0%nat ltac:(lia)). pose proof (Q 1%nat ltac:(lia)). pose proof (Q 2%nat ltac:(lia)). pose proof (Q 3%nat ltac:(lia)). lra.
 - assert (A: forall i, exists M, 0<=M /\ forall Z Z' m e, 0<=m -> 0<=e -> bz Z m -> bz Z' m -> (forall i, (i<4)%nat -> Cmod (Z i-Z' i)%C<=e) -> (i<4)%nat -> Cmod (Z i*pw (S k) (fun w => c (i::w)) Z-Z' i*pw (S k) (fun w => c (i::w)) Z')%C<=M*(m^S k*e)).
   { intro i. destruct (IH (fun w => c (i::w))) as [M1 [m1 H1]]. destruct (pw_borne (S k) (fun w => c (i::w))) as [M2 [m2 H2]]. exists (M1+M2). split. lra. intros Z Z' m e Hm He B B' D Hi. pose proof (pow_le m k Hm) as mk.
     set (p := pw (S k) (fun w => c (i::w)) Z). set (p' := pw (S k) (fun w => c (i::w)) Z'). replace (Z i*p-Z' i*p')%C with ((Z i-Z' i)*p+Z' i*(p-p'))%C by ring. eapply Rle_trans; [apply Cmod_triangle|]. rewrite !Cmod_mult.
     apply Rle_trans with (e*(M2*m^S k)+m*(M1*(m^k*e))). apply Rplus_le_compat; apply Rmult_le_compat; auto; try apply Cmod_ge_0. now apply H2. now apply H1. cbn [pow]. right; ring. }
   destruct (A 0%nat) as [M0 [m0 H0]]. destruct (A 1%nat) as [M1 [m1 H1]]. destruct (A 2%nat) as [M2 [m2 H2]]. destruct (A 3%nat) as [M3 [m3 H3]]. exists (M0+M1+M2+M3). split. lra. intros Z Z' m e Hm He B B' D.
   change (pw (S (S k)) c Z) with (S4c (fun i => Z i*pw (S k) (fun w => c (i::w)) Z)%C). change (pw (S (S k)) c Z') with (S4c (fun i => Z' i*pw (S k) (fun w => c (i::w)) Z')%C). rewrite !S4_c.
   pose proof (H0 Z Z' m e Hm He B B' D ltac:(lia)) as h0. pose proof (H1 Z Z' m e Hm He B B' D ltac:(lia)) as h1. pose proof (H2 Z Z' m e Hm He B B' D ltac:(lia)) as h2. pose proof (H3 Z Z' m e Hm He B B' D ltac:(lia)) as h3.
   match goal with |- Cmod (?a+?b+?c0+?d-(?a'+?b'+?c'+?d'))%C<=_ => replace (a+b+c0+d-(a'+b'+c'+d'))%C with ((a-a')+(b-b')+(c0-c')+(d-d'))%C by ring end. eapply Rle_trans; [apply C4|]. lra. Qed.
(* ---- ordre de grandeur ---- *)
Lemma OO_le k l f : (l<=k)%nat -> OO k f -> OO l f.
Proof. intros L [M [r [m0 [r0 H]]]]. exists M,(Rmin r 1). split; auto. split. apply Rmin_glb_lt; lra. intros t X Ht B. pose proof (Rmin_l r 1). pose proof (Rmin_r r 1). eapply Rle_trans; [apply (H t X); auto; lra|]. apply Rmult_le_compat_l; auto.
 replace k with (l+(k-l))%nat by lia. rewrite pow_add. rewrite <- (Rmult_1_r (t^l)) at 2. apply Rmult_le_compat_l. apply pow_le; lra. rewrite <- (pow1 (k-l)). apply pow_incr. lra. Qed.
Lemma OO_plus k f g : OO k f -> OO k g -> OO k (fun X => f X+g X)%C.
Proof. intros [M [r [m0 [r0 H]]]] [M' [r' [m0' [r0' H']]]]. exists (M+M'),(Rmin r r'). split. lra. split. now apply Rmin_glb_lt. intros t X Ht B. pose proof (Rmin_l r r'). pose proof (Rmin_r r r'). eapply Rle_trans; [apply Cmod_triangle|]. pose proof (H t X ltac:(lra) B). pose proof (H' t X ltac:(lra) B). lra. Qed.
Lemma OO_mult k l f g : OO k f -> OO l g -> OO (k+l) (fun X => f X*g X)%C.
Proof. intros [M [r [m0 [r0 H]]]] [M' [r' [m0' [r0' H']]]]. exists (M*M'),(Rmin r r'). split. now apply Rmult_le_pos. split. now apply Rmin_glb_lt. intros t X Ht B. pose proof (Rmin_l r r'). pose proof (Rmin_r r r'). rewrite Cmod_mult,pow_add. replace (M*M'*(t^k*t^l)) with (M*t^k*(M'*t^l)) by ring. apply Rmult_le_compat; try apply Cmod_ge_0. apply H; auto; lra. apply H'; auto; lra. Qed.
Lemma OO_ext k f g r1 : 0<r1 -> (forall X, bv X r1 -> f X = g X) -> OO k f -> OO k g.
Proof. intros p1 E [M [r [m0 [r0 H]]]]. exists M,(Rmin r r1). split; auto. split. now apply Rmin_glb_lt. intros t X Ht B. pose proof (Rmin_l r r1). pose proof (Rmin_r r r1). rewrite <- E. apply H; auto; lra. intro i. specialize (B i). lra. Qed.
Lemma OO_ext' k f g : (forall X, f X = g X) -> OO k f -> OO k g. Proof. intro E. apply (OO_ext k f g 1). lra. auto. Qed.
Lemma OO_cst c : OO 0 (fun _ => c). Proof. exists (Cmod c),1. split. apply Cmod_ge_0. split. lra. intros. cbn. lra. Qed.
Lemma OO_scal k c f : OO k f -> OO k (fun X => c*f X)%C. Proof. intro H. exact (OO_mult 0 k _ _ (OO_cst c) H). Qed.
Lemma OO_moins k f g : OO k f -> OO k g -> OO k (fun X => f X-g X)%C. Proof. intros H K. apply (OO_ext' k (fun X => f X+(-(1))*g X)%C). intro; ring. apply OO_plus; auto. now apply OO_scal. Qed.
Lemma OO_zero k : OO k (fun _ => 0%C). Proof. exists 0,1. split. lra. split. lra. intros. rewrite Cmod_0. lra. Qed.
(* ---- lettres complexes ---- *)
Definition zz (X:vec) : nat->C := fun i => match i with 0 => (X 0%nat,X 2%nat) | 1 => (X 1%nat,X 3%nat) | 2 => (X 0%nat,-X 2%nat) | _ => (X 1%nat,-X 3%nat) end%nat.
Definition rv (a b:C) : vec := fun i => match i with 0%nat => fst a | 1%nat => fst b | 2%nat => snd a | 3%nat => snd b | _ => 0 end.
Lemma zz_sw X i : (i<4)%nat -> zz X (sw i) = Cconj (zz X i). Proof. intro H. destruct i as [|[|[|[|i]]]]; try lia; unfold zz,sw,Cconj; cbn [fst snd]; rewrite ?Ropp_involutive; reflexivity. Qed.
Lemma zz_conj X i : (i<2)%nat -> zz X (2+i) = Cconj (zz X i). Proof. intro H. destruct i as [|[|i]]; try lia; reflexivity. Qed.
Lemma zz_rv a b : zz (rv a b) 0%nat = a /\ zz (rv a b) 1%nat = b. Proof. split; [destruct a|destruct b]; reflexivity. Qed.
Lemma mod2 (a b:R) : Cmod (a,b)<=Rabs a+Rabs b. Proof. unfold Cmod. cbn [fst snd]. apply Rsqr_incr_0_var. rewrite Rsqr_sqrt by nra. unfold Rsqr. pose proof (Rabs_pos a). pose proof (Rabs_pos b). pose proof (pow2_abs a). pose proof (pow2_abs b). nra. pose proof (Rabs_pos a). pose proof (Rabs_pos b). lra. Qed.
Lemma zz_b X t : bv X t -> bz (zz X) (2*t).
Proof. intros B i Hi. pose proof (B 0%nat). pose proof (B 1%nat). pose proof (B 2%nat). pose proof (B 3%nat). destruct i as [|[|[|[|i]]]]; try lia; unfold zz; (eapply Rle_trans; [apply mod2|]); rewrite ?Rabs_Ropp; lra. Qed.
Lemma mod_fs (a:C) : Rabs (fst a)<=Cmod a /\ Rabs (snd a)<=Cmod a. Proof. pose proof (Rmax_Cmod a) as Q. pose proof (Rmax_l (Rabs (fst a)) (Rabs (snd a))). pose proof (Rmax_r (Rabs (fst a)) (Rabs (snd a))). lra. Qed.
Lemma OO_zz i : (i<4)%nat -> OO 1 (fun X => zz X i). Proof. intro Hi. exists 2,1. split. lra. split. lra. intros t X Ht B. pose proof (zz_b X t B i Hi). cbn. lra. Qed.
Lemma OO_pw k c : OO k (fun X => pw k c (zz X)).
Proof. destruct (pw_borne k c) as [M [m0 H]]. exists (M*2^k),1. split. apply Rmult_le_pos; auto. apply pow_le; lra. split. lra. intros t X Ht B. eapply Rle_trans; [apply (H (zz X) (2*t)); [lra|now apply zz_b]|]. rewrite Rpow_mult_distr. right; ring. Qed.
