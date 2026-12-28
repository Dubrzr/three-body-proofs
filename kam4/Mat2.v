(* Petites matrices 8x8 : encadrements, normes, changement de repere. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Flot4. Import ListNotations. Open Scope R_scope.
Definition mat := nat -> nat -> R.
Definition ap (M:mat) (v:vec) : vec := fun i => som 8 (fun j => M i j*v j).
Definition BR (B:list (list BigZ.t)) : mat := fun i j => q (nz j (nl i B)).
Definition rowE (f:nat->R) (l:list bo) := Forall2 inb (map f (seq 0 8)) l.
Definition matE (M:mat) (A:list (list bo)) := length A = 8%nat /\ forall i, (i<8)%nat -> rowE (M i) (nl i A).
Lemma F2_len {A B} (R0:A->B->Prop) l l' : Forall2 R0 l l' -> length l = length l'. Proof. induction 1; simpl; auto. Qed.
Lemma rowE_len f l : rowE f l -> length l = 8%nat. Proof. intro H. apply F2_len in H. rewrite map_length,seq_length in H. auto. Qed.
Lemma F2_nth (f:nat->R) l : forall n0 n, Forall2 inb (map f (seq n0 n)) l -> forall j, (j<n)%nat -> inb (f (n0+j)%nat) (nth j l b0).
Proof. induction l as [|x l IH]; intros n0 [|n] H j Hj; try lia; cbn [seq map] in H; inversion H; subst. destruct j as [|j]. rewrite Nat.add_0_r. assumption. replace (n0+S j)%nat with (S n0+j)%nat by lia. apply (IH _ n); auto. lia. Qed.
Lemma F2_mk (f:nat->R) l : forall n0, (forall j, (j<length l)%nat -> inb (f (n0+j)%nat) (nth j l b0)) -> Forall2 inb (map f (seq n0 (length l))) l.
Proof. induction l as [|x l IH]; intros n0 H; cbn [length seq map]; constructor. pose proof (H 0%nat ltac:(simpl; lia)) as K. rewrite Nat.add_0_r in K. exact K. apply IH. intros j Hj. replace (S n0+j)%nat with (n0+S j)%nat by lia. apply (H (S j)). simpl. lia. Qed.
Lemma rowE_nth f l j : rowE f l -> (j<8)%nat -> inb (f j) (nb j l). Proof. intros H Hj. apply (F2_nth f l 0 8 H j Hj). Qed.
Lemma rowE_mk f l : length l = 8%nat -> (forall j, (j<8)%nat -> inb (f j) (nb j l)) -> rowE f l. Proof. intros L H. unfold rowE. rewrite <- L. apply F2_mk. rewrite L. exact H. Qed.
Lemma rowE_ext f g l : (forall j, (j<8)%nat -> f j = g j) -> rowE f l -> rowE g l. Proof. intros H K. apply rowE_mk. now apply rowE_len in K. intros j Hj. rewrite <- H by auto. now apply rowE_nth. Qed.
Lemma dot8 f g a b : rowE f a -> rowE g b -> inb (som 8 (fun j => f j*g j)) (dot P Sc a b).
Proof. intros H K. replace (som 8 (fun j => f j*g j)) with (Gen3.sp (map f (seq 0 8)) (map g (seq 0 8))). now apply b_dot. cbn. ring. Qed.
Lemma matE_nth M A i j : matE M A -> (i<8)%nat -> (j<8)%nat -> inb (M i j) (nb j (nl i A)). Proof. intros [_ H] Hi Hj. now apply rowE_nth; [apply H|]. Qed.
Lemma forme_ok {A} (M:list (list A)) : forme M = true -> length M = 8%nat /\ forall i, (i<8)%nat -> length (nl i M) = 8%nat.
Proof. unfold forme. rewrite andb_true_iff,forallb_forall. intros [H K]. apply Nat.eqb_eq in H. split; auto. intros i Hi. apply Nat.eqb_eq. apply K. apply nth_In. lia. Qed.
Lemma nl_map {A B} (f:list A->list B) M i : f [] = [] -> nl i (map f M) = f (nl i M). Proof. intro E. unfold nl. rewrite <- E at 1. apply map_nth. Qed.
Lemma nl_seq {A} (f:nat->list A) i : (i<8)%nat -> nl i (map f (seq 0 8)) = f i. Proof. intro H. cas i 8%nat; try lia; reflexivity. Qed.
Lemma nb_seq (f:nat->bo) i : (i<8)%nat -> nb i (map f (seq 0 8)) = f i. Proof. intro H. cas i 8%nat; try lia; reflexivity. Qed.
Lemma ex_row l : length l = 8%nat -> rowE (fun j => q (nz j l)) (map ex l).
Proof. intro L. apply rowE_mk. now rewrite map_length. intros j Hj. unfold nb. rewrite (nth_indep _ b0 (ex 0%bigZ)) by (rewrite map_length; lia). rewrite map_nth. apply ex_ok. Qed.
Lemma exm_ok B : forme B = true -> matE (BR B) (exm B).
Proof. intro F. apply forme_ok in F as [L K]. split. unfold exm. now rewrite map_length. intros i Hi. unfold exm. rewrite nl_map by reflexivity. apply ex_row. auto. Qed.
Lemma tr_ok M A : matE M A -> matE (fun i j => M j i) (tr b0 8 A).
Proof. intro H. split. unfold tr. now rewrite map_length,seq_length. intros i Hi. unfold tr. rewrite nl_seq by auto. apply rowE_mk. rewrite map_length. apply H. intros j Hj. unfold nb. pose (g := fun l => nth i l b0). change (inb (M j i) (nth j (map g A) b0)). rewrite (nth_indep _ b0 (g [])) by (rewrite map_length; destruct H; lia). rewrite map_nth. apply (matE_nth M A j i H Hj Hi). Qed.
Lemma mm_ok M A N Bt : matE M A -> matE N Bt -> matE (fun i k => som 8 (fun j => M i j*N k j)) (mm A Bt).
Proof. intros H K. split. unfold mm. rewrite map_length. apply H. intros i Hi. unfold mm. assert (L: length A = 8%nat) by apply H. unfold nl. pose (g := fun l => map (dot P Sc l) Bt). change (map (fun l => map (dot P Sc l) Bt) A) with (map g A). rewrite (nth_indep _ [] (g [])) by (rewrite map_length; lia). rewrite map_nth. unfold g. change (nth i A []) with (nl i A).
 apply rowE_mk. rewrite map_length. apply K. intros k Hk. unfold nb. rewrite (nth_indep _ b0 (dot P Sc (nl i A) [])) by (rewrite map_length; destruct K; lia). rewrite map_nth. change (nth k Bt []) with (nl k Bt). apply dot8. now apply H. now apply K. Qed.
Lemma moinsI_ok M A : matE M A -> matE (fun i j => M i j-(if Nat.eqb i j then 1 else 0)) (moinsI A).
Proof. intros [L H]. unfold moinsI. split. rewrite map2_len; rewrite seq_length; auto. intros i Hi. unfold nl. rewrite (map2_nth _ (seq 0 8) A 0%nat []) by (rewrite ?seq_length; auto). rewrite seq_nth by auto. rewrite Nat.add_0_l. change (nth i A []) with (nl i A). pose proof (H i Hi) as R. pose proof (rowE_len _ _ R) as Lr.
 apply rowE_mk. rewrite map2_len; rewrite seq_length; auto. intros j Hj. unfold nb. rewrite (map2_nth _ (seq 0 8) (nl i A) 0%nat b0) by (rewrite ?seq_length; auto). rewrite seq_nth by auto. rewrite Nat.add_0_l. destruct (Nat.eqb i j).
 apply b_moins. now apply rowE_nth. apply b_uno. rewrite Rminus_0_r. now apply rowE_nth. Qed.
Lemma nligne_ok l : forall (f:nat->R) n0 s x, Forall2 inb (map f (seq n0 (length l))) l -> x<=q s -> x+fold_right (fun j r => Rabs (f j)+r) 0 (seq n0 (length l))<=q (fold_left (fun s x => s+ma x)%bigZ l s).
Proof. induction l as [|y l IH]; intros f n0 s x H K; cbn [length seq map fold_right fold_left] in *. lra. inversion H; subst. rewrite <- Rplus_assoc. apply IH; auto. rewrite q_add. pose proof (ma_ok _ _ H3). lra. Qed.
Lemma ligne_ok f l : rowE f l -> som 8 (fun j => Rabs (f j))<=q (nligne l).
Proof. intro H. pose proof (rowE_len _ _ H) as L. pose proof (nligne_ok l f 0 0%bigZ 0) as Q. rewrite L in Q. specialize (Q H ltac:(rewrite q_0; lra)). unfold nligne. eapply Rle_trans; [|exact Q]. cbn. lra. Qed.
Lemma q_max a b : q a<=q (BigZ.max a b) /\ q b<=q (BigZ.max a b). Proof. split; apply q_le; rewrite BigZ.spec_max; lia. Qed.
Lemma fmax_ok {A} (g:A->BigZ.t) l : forall s, q s<=q (fold_left (fun s x => BigZ.max s (g x)) l s) /\ forall x, In x l -> q (g x)<=q (fold_left (fun s x => BigZ.max s (g x)) l s).
Proof. induction l as [|y l IH]; intro s; cbn [fold_left]. split. lra. intros x []. destruct (IH (BigZ.max s (g y))) as [I1 I2]. destruct (q_max s (g y)) as [m1 m2]. split. lra. intros x [<-|Hx]. lra. now apply I2. Qed.
Lemma norme_ok M A i : matE M A -> (i<8)%nat -> som 8 (fun j => Rabs (M i j))<=q (norme A).
Proof. intros H Hi. eapply Rle_trans. apply (ligne_ok (M i) (nl i A)). now apply H. unfold norme. apply (fmax_ok nligne A 0%bigZ). apply nth_In. destruct H; lia. Qed.
Lemma norme_pos M A : matE M A -> 0<=q (norme A). Proof. intro H. eapply Rle_trans; [|apply (norme_ok M A 0 H); lia]. apply som_pos. intros; apply Rabs_pos. Qed.
Lemma ap_b (M:mat) v m r i : 0<=m -> som 8 (fun j => Rabs (M i j))<=r -> (forall j, (j<8)%nat -> Rabs (v j)<=m) -> Rabs (ap M v i)<=r*m.
Proof. intros M0 H K. unfold ap. eapply Rle_trans; [apply som_abs|]. apply Rle_trans with (som 8 (fun j => m*Rabs (M i j))). apply som_le. intros j Hj. rewrite Rabs_mult,Rmult_comm. apply Rmult_le_compat_r. apply Rabs_pos. auto.
 replace (som 8 (fun j => m*Rabs (M i j))) with (som 8 (fun j => Rabs (M i j))*m) by (cbn [som]; ring). now apply Rmult_le_compat_r. Qed.
Definition mul8 (M N:mat) : mat := fun i k => som 8 (fun j => M i j*N j k).
Lemma ap_comp M N v i : ap M (ap N v) i = ap (mul8 M N) v i. Proof. unfold ap,mul8. cbn [som]. ring. Qed.
Lemma ap_plus M u v i : ap M (fun k => u k+v k) i = ap M u i+ap M v i. Proof. unfold ap. cbn [som]. ring. Qed.
Lemma ap_moins M u v i : ap M (fun k => u k-v k) i = ap M u i-ap M v i. Proof. unfold ap. cbn [som]. ring. Qed.
Lemma ap_ext M N u v i : (forall j, (j<8)%nat -> M i j = N i j) -> (forall j, (j<8)%nat -> u j = v j) -> ap M u i = ap N v i. Proof. intros H K. unfold ap. cbn [som]. rewrite !H,!K by lia. reflexivity. Qed.
Lemma ap_I v i : (i<8)%nat -> ap (fun i j => if Nat.eqb i j then 1 else 0) v i = v i. Proof. intro H. unfold ap. cas i 8%nat; try lia; cbn [som Nat.eqb]; ring. Qed.
Lemma ap_mI M v i : (i<8)%nat -> ap (fun i j => M i j-(if Nat.eqb i j then 1 else 0)) v i = ap M v i-v i. Proof. intro H. transitivity (ap M v i-ap (fun i j => if Nat.eqb i j then 1 else 0) v i). unfold ap. cbn [som]. ring. now rewrite ap_I. Qed.
Lemma q_mulu a b : q a*q b<=q (mulu a b).
Proof. unfold mulu. rewrite q_add. unfold q. rewrite BigZ.spec_shiftr,BigZ.spec_mul. change (zz 1%bigZ) with 1%Z. pose proof u1p as U. pose proof (succ_div (zz a*zz b) (zz P) P0) as K. fold (Num.un P) in K. rewrite mult_IZR in K. unfold Z.succ in K. rewrite plus_IZR in K.
 replace (IZR (zz a)/u1*(IZR (zz b)/u1)) with (IZR (zz a)*IZR (zz b)/u1/u1) by (field; lra). replace (IZR (Z.shiftr (zz a*zz b) (zz P))/u1+1/u1) with ((IZR (Z.shiftr (zz a*zz b) (zz P))+1)/u1) by (field; lra). apply Rmult_le_compat_r; auto. apply Rlt_le,Rinv_0_lt_compat; auto. Qed.
Lemma q_mule x y a b : 0<=x -> 0<=y -> x<=q a -> y<=q b -> x*y<=q (mulu a b). Proof. intros. eapply Rle_trans; [|apply q_mulu]. apply Rmult_le_compat; auto. Qed.
Lemma q_2 a : q (2*a)%bigZ = 2*q a. Proof. unfold q. rewrite BigZ.spec_mul,mult_IZR. change (zz 2%bigZ) with 2%Z. unfold Rdiv. ring. Qed.
Lemma q_leb a b : BigZ.leb a b = true -> q a<=q b. Proof. intro H. apply q_le. now apply leb_le. Qed.
(* le plus grand de huit nombres *)
Lemma max8 (d:vec) : exists N, (forall j, (j<8)%nat -> Rabs (d j)<=N) /\ exists j0, (j0<8)%nat /\ N = Rabs (d j0).
Proof. assert (G: forall n, exists N, (forall j, (j<S n)%nat -> Rabs (d j)<=N) /\ exists j0, (j0<S n)%nat /\ N = Rabs (d j0)).
 { induction n as [|n [N [H [j0 [Hj E]]]]]. exists (Rabs (d 0%nat)). split. intros j Hj. replace j with 0%nat by lia. lra. exists 0%nat. auto.
   destruct (Rle_dec (Rabs (d (S n))) N) as [L|L]. exists N. split. intros j Hjj. destruct (Nat.eq_dec j (S n)) as [->|]; auto. apply H. lia. exists j0. auto.
   exists (Rabs (d (S n))). split. intros j Hjj. destruct (Nat.eq_dec j (S n)) as [->|]. lra. pose proof (H j ltac:(lia)). lra. exists (S n). auto. }
 apply (G 7%nat). Qed.
