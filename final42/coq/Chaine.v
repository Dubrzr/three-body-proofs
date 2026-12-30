(* Une chaine infinie de contractions a un point fixe et un seul. *)
From Coq Require Import Reals ZArith Lra Lia Psatz. From Coquelicot Require Import Coquelicot.
Open Scope R_scope.
Definition pj (i:nat) (x xi:nat->R) := if Nat.ltb i 2 then x i else xi i.
Definition bx (ro:R) (x:nat->R) := forall i, (i<4)%nat -> Rabs (x i)<=ro.
Definition pres (M:R) (x y:nat->R) := forall i, (i<4)%nat -> Rabs (x i-y i)<=M.
Record contr (ro q:R) (N:nat->(nat->R)->(nat->R)->R) : Prop := Ctr {
 cb : forall i x xi, (i<4)%nat -> bx ro x -> bx ro xi -> Rabs (N i x xi)<=ro;
 cl : forall i x x' xi xi' M, (i<4)%nat -> bx ro x -> bx ro x' -> bx ro xi -> bx ro xi' -> pres M x x' -> pres M xi xi' -> Rabs (N i x xi-N i x' xi')<=q*M }.
Section Ch.
Variables (ro q:R) (N:Z->nat->(nat->R)->(nat->R)->R). Hypotheses (R0:0<=ro)(Q0:0<=q<1)(C:forall k, contr ro q (N k)).
Definition pas (X:Z->nat->R) (k:Z) (i:nat) := if Nat.ltb i 2 then N k i (X k) (X (k+1)%Z) else N (k-1)%Z i (X (k-1)%Z) (X k).
Definition bon_ (X:Z->nat->R) := forall k, bx ro (X k).
Definition fixe (X:Z->nat->R) := forall k i, (i<4)%nat -> N k i (X k) (X (k+1)%Z) = pj i (X k) (X (k+1)%Z).
Lemma pas_bon X : bon_ X -> bon_ (pas X).
Proof. intros B k i Hi. unfold pas. destruct (Nat.ltb i 2); now apply (cb _ _ _ (C _)). Qed.
Lemma pas_lip X Y M : bon_ X -> bon_ Y -> (forall k, pres M (X k) (Y k)) -> forall k, pres (q*M) (pas X k) (pas Y k).
Proof. intros A B H k i Hi. unfold pas. destruct (Nat.ltb i 2); now apply (cl _ _ _ (C _)). Qed.
Lemma pas_fixe X : (forall k i, (i<4)%nat -> pas X k i = X k i) <-> fixe X.
Proof. split; intros H k i Hi; unfold pj.
 - destruct (Nat.ltb i 2) eqn:E. pose proof (H k i Hi) as K. unfold pas in K. now rewrite E in K. pose proof (H (k+1)%Z i Hi) as K. unfold pas in K. rewrite E in K. now replace (k+1-1)%Z with k in K by lia.
 - unfold pas. pose proof (H k i Hi) as K1. pose proof (H (k-1)%Z i Hi) as K2. unfold pj in K1,K2. destruct (Nat.ltb i 2); auto. now replace (k-1+1)%Z with k in K2 by lia. Qed.
Fixpoint it (n:nat) : Z->nat->R := match n with O => fun _ _ => 0 | S n => pas (it n) end.
Lemma it_bon n : bon_ (it n). Proof. induction n. intros k i _. simpl. rewrite Rabs_R0. exact R0. now apply pas_bon. Qed.
Lemma it_dif n k : pres (q^n*ro) (it (S n) k) (it n k).
Proof. revert k. induction n; intro k. intros i Hi. cbn [it pow]. rewrite Rminus_0_r,Rmult_1_l. now apply (it_bon 1 k i Hi). change (it (S (S n))) with (pas (it (S n))). change (it (S n) k) with (pas (it n) k). replace (q^S n*ro) with (q*(q^n*ro)) by (cbn [pow]; ring). apply pas_lip; auto; apply it_bon. Qed.
Lemma it_dist n p k : pres (q^n*ro/(1-q)) (it (n+p) k) (it n k).
Proof. intros i Hi. assert (H: Rabs (it (n+p) k i-it n k i)<=q^n*ro*(1-q^p)/(1-q)).
 { induction p. rewrite Nat.add_0_r,Rminus_diag_eq,Rabs_R0 by reflexivity. cbn [pow]. right. field. lra.
   replace (n+S p)%nat with (S (n+p)) by lia. pose proof (it_dif (n+p) k i Hi) as D. replace (it (S (n+p)) k i-it n k i) with ((it (S (n+p)) k i-it (n+p)%nat k i)+(it (n+p)%nat k i-it n k i)) by ring. eapply Rle_trans. apply Rabs_triang. eapply Rle_trans. apply Rplus_le_compat; [exact D|exact IHp]. right. rewrite pow_add. cbn [pow]. field. lra. }
 eapply Rle_trans; [exact H|]. apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat. lra. rewrite <- (Rmult_1_r (q^n*ro)) at 2. apply Rmult_le_compat_l. apply Rmult_le_pos; auto. apply pow_le. lra. assert (0<=q^p) by (apply pow_le; lra). lra. Qed.
Definition lim (k:Z) (i:nat) := real (Lim_seq (fun n => it n k i)).
Lemma geo : is_lim_seq (fun n => q^n*ro/(1-q)) 0.
Proof. replace (Finite 0) with (Rbar_mult 0 (ro/(1-q))) by (simpl; f_equal; ring). apply is_lim_seq_ext with (fun n => q^n*(ro/(1-q))). intro n. unfold Rdiv. ring. apply is_lim_seq_scal_r. apply is_lim_seq_geom. rewrite Rabs_pos_eq; lra. Qed.
Lemma lim_ok k i : (i<4)%nat -> is_lim_seq (fun n => it n k i) (lim k i).
Proof. intro Hi. apply Lim_seq_correct'. apply ex_lim_seq_cauchy_corr. intro eps. pose proof geo as G. apply is_lim_seq_spec in G. destruct (G (pos_div_2 eps)) as [n0 G0]. exists n0. intros a b Ha Hb.
 assert (T: forall c, (n0<=c)%nat -> Rabs (it c k i-it n0 k i)<eps/2). { intros c Hc. replace c with (n0+(c-n0))%nat by lia. eapply Rle_lt_trans; [apply (it_dist n0 _ k i Hi)|]. specialize (G0 n0 ltac:(lia)). rewrite Rminus_0_r in G0. eapply Rle_lt_trans; [apply Rle_abs|exact G0]. }
 replace (it a k i-it b k i) with ((it a k i-it n0 k i)-(it b k i-it n0 k i)) by ring. eapply Rle_lt_trans. apply Rabs_triang. rewrite Rabs_Ropp. pose proof (T a Ha). pose proof (T b Hb). lra. Qed.
Lemma lim_proche n k : pres (q^n*ro/(1-q)) (lim k) (it n k).
Proof. intros i Hi. pose proof (lim_ok k i Hi) as L. apply Rnot_lt_le. intro H. set (d:=Rabs (lim k i-it n k i)-q^n*ro/(1-q)) in *. assert (D: 0<d) by (unfold d; lra). apply is_lim_seq_spec in L. destruct (L (mkposreal d D)) as [m L0]. cbn [pos] in L0. specialize (L0 (n+m)%nat ltac:(lia)). pose proof (it_dist n m k i Hi) as K.
 assert (Rabs (lim k i-it n k i)<=Rabs (it (n+m)%nat k i-lim k i)+Rabs (it (n+m)%nat k i-it n k i)). { replace (lim k i-it n k i) with (-(it (n+m)%nat k i-lim k i)+(it (n+m)%nat k i-it n k i)) by ring. eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp. lra. } unfold d in L0. lra. Qed.
Lemma lim_bon : bon_ lim.
Proof. intros k i Hi. apply Rnot_lt_le. intro H. pose proof geo as G. apply is_lim_seq_spec in G. assert (D: 0<Rabs (lim k i)-ro) by lra. destruct (G (mkposreal _ D)) as [n G0]. specialize (G0 n ltac:(lia)). cbn [pos] in G0. rewrite Rminus_0_r in G0. pose proof (lim_proche n k i Hi) as K. pose proof (it_bon n k i Hi) as B.
 assert (Rabs (lim k i)<=Rabs (lim k i-it n k i)+Rabs (it n k i)). { replace (lim k i) with ((lim k i-it n k i)+it n k i) at 1 by ring. apply Rabs_triang. } pose proof (Rle_abs (q^n*ro/(1-q))). lra. Qed.
Theorem chaine_existe : bon_ lim /\ fixe lim.
Proof. split; [exact lim_bon|]. apply pas_fixe. intros k i Hi. apply cond_eq. intros e He. pose proof geo as G. apply is_lim_seq_spec in G. assert (E2: 0<e/2) by lra. destruct (G (mkposreal _ E2)) as [n G0]. pose proof (G0 n ltac:(lia)) as G1. cbn [pos] in G1. rewrite Rminus_0_r in G1. pose proof (Rle_abs (q^n*ro/(1-q))) as A.
 pose proof (pas_lip lim (it n) _ lim_bon (it_bon n) (lim_proche n) k i Hi) as K1. pose proof (it_dif n k i Hi) as K2. change (pas (it n) k i) with (it (S n) k i) in K1. pose proof (lim_proche (S n) k i Hi) as K3. assert (K4: q^S n*ro/(1-q)<=q^n*ro/(1-q)). { unfold Rdiv. apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat. lra. apply Rmult_le_compat_r; auto. cbn [pow]. rewrite <- (Rmult_1_l (q^n)) at 2. apply Rmult_le_compat_r. apply pow_le. lra. lra. }
 assert (K5: q*(q^n*ro/(1-q))<=q^n*ro/(1-q)). { rewrite <- (Rmult_1_l (q^n*ro/(1-q))) at 2. apply Rmult_le_compat_r. apply Rmult_le_pos. apply Rmult_le_pos; auto. apply pow_le. lra. apply Rlt_le,Rinv_0_lt_compat. lra. lra. }
 replace (pas lim k i-lim k i) with ((pas lim k i-it (S n) k i)-(lim k i-it (S n) k i)) by ring. eapply Rle_lt_trans. apply Rabs_triang. rewrite Rabs_Ropp. lra. Qed.
(* deux points fixes suivis pendant n crans de part et d'autre sont proches a q^n pres ; donc un seul point fixe *)
Theorem chaine_unique X Y : bon_ X -> bon_ Y -> fixe X -> fixe Y -> forall k i, (i<4)%nat -> X k i = Y k i.
Proof. intros A B FX FY. assert (H: forall n k, pres (q^n*(2*ro)) (X k) (Y k)).
 { induction n; intros k i Hi. cbn [pow]. rewrite Rmult_1_l. eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp. pose proof (A k i Hi). pose proof (B k i Hi). lra.
   pose proof (pas_lip X Y _ A B IHn k i Hi) as K. rewrite (proj2 (pas_fixe X) FX k i Hi),(proj2 (pas_fixe Y) FY k i Hi) in K. cbn [pow]. now rewrite Rmult_assoc. }
 intros k i Hi. apply cond_eq. intros e He. assert (G: is_lim_seq (fun n => q^n*(2*ro)) 0). { replace (Finite 0) with (Rbar_mult 0 (2*ro)) by (simpl; f_equal; ring). apply is_lim_seq_scal_r. apply is_lim_seq_geom. rewrite Rabs_pos_eq; lra. }
 apply is_lim_seq_spec in G. destruct (G (mkposreal e He)) as [n G0]. specialize (G0 n ltac:(lia)). cbn [pos] in G0. rewrite Rminus_0_r in G0. pose proof (H n k i Hi). pose proof (Rle_abs (q^n*(2*ro))). lra. Qed.
End Ch.
