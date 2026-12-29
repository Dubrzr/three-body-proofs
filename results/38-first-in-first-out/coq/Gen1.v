(* Equations differentielles polynomiales donnees par un programme sans branchement ; suites de Taylor ; normes des queues. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Import ListNotations. Open Scope R_scope.
(* Une instruction ajoute un nombre en tete de l'environnement ; les indices comptent depuis la tete.
   Chaque case porte deux valeurs (deux mouvements a la fois) ; Mx prend la premiere valeur de i, My la seconde valeur de j. *)
Inductive op := Ad (i j:nat) | Su (i j:nat) | Mu (i j:nat) | Mx (i j:nat) | My (i j:nat) | Fa (c:Z) (i:nat).
Definition env (A:Type) := nat -> bool -> A.
Definition cs {A} (v:bool->A) (e:env A) : env A := fun i => match i with O => v | S i => e i end.
Section Sem.
Variable A:Type. Variables (ad su mu:A->A->A)(fa:Z->A->A).
Definition opA (o:op) (e:env A) : bool->A := fun s => match o with
 | Ad i j => ad (e i s) (e j s) | Su i j => su (e i s) (e j s) | Mu i j => mu (e i s) (e j s) | Mx i j => mu (e i false) (e j s) | My i j => mu (e i s) (e j true) | Fa c i => fa c (e i s) end.
Fixpoint ev (p:list op) (e:env A) : env A := match p with [] => e | o::p => ev p (cs (opA o e) e) end.
End Sem.
Definition facR c x := IZR c*x.
Definition evR := ev R Rplus Rminus Rmult facR.
Definition sad (f g:nat->R) k := f k+g k. Definition ssu (f g:nat->R) k := f k-g k. Definition sfa c (f:nat->R) k := IZR c*f k.
Definition evS := ev (nat->R) sad ssu PS_mult sfa.
Definition opS := opA (nat->R) sad ssu PS_mult sfa. Definition opR := opA R Rplus Rminus Rmult facR.
(* ---- causalite ---- *)
Lemma PSm_ext a a' b b' n : (forall k, (k<=n)%nat -> a k = a' k) -> (forall k, (k<=n)%nat -> b k = b' k) -> PS_mult a b n = PS_mult a' b' n.
Proof. intros H K. unfold PS_mult. apply sum_eq. intros i Hi. rewrite H,K; auto; lia. Qed.
Lemma evS_ext n p : forall e e', (forall i s k, (k<=n)%nat -> e i s k = e' i s k) -> forall i s k, (k<=n)%nat -> evS p e i s k = evS p e' i s k.
Proof. induction p as [|o p IH]; intros e e' H i s k Hk. - now apply H. - unfold evS. cbn [ev]. apply IH; auto. intros j t l Hl. destruct j as [|j]; [|now apply H]. cbn [cs]. destruct o; cbn [opA]; unfold sad,ssu,sfa; rewrite ?(H _ _ l Hl); auto.
 all: apply PSm_ext; intros; apply H; lia. Qed.
(* ---- la recurrence de Taylor ---- *)
Section Rec.
Variables (d:nat)(p:list op)(out:nat->nat)(h:R)(x0:env R).
Fixpoint JJ (n:nat) : env (nat->R) := match n with O => fun i s k => if Nat.eqb k 0 then x0 i s else 0
 | S n => fun i s k => if Nat.leb k n then JJ n i s k else if Nat.ltb i d then if Nat.eqb k (S n) then h*evS p (JJ n) (out i) s n/INR (S n) else 0 else 0 end.
Definition coef : env (nat->R) := fun i s k => JJ k i s k.
Lemma JJ_stab n : forall i s k, (k<=n)%nat -> JJ n i s k = coef i s k.
Proof. induction n; intros i s k H. - replace k with 0%nat by lia. reflexivity. - destruct (Nat.eq_dec k (S n)) as [->|N]. reflexivity. cbn [JJ]. replace (Nat.leb k n) with true by (symmetry; apply Nat.leb_le; lia). apply IHn; lia. Qed.
Lemma coef_0 i s : coef i s 0%nat = x0 i s. Proof. reflexivity. Qed.
Lemma coef_S i s n : (i<d)%nat -> coef i s (S n) = h*evS p coef (out i) s n/INR (S n).
Proof. intro H. unfold coef at 1. cbn [JJ]. replace (Nat.leb (S n) n) with false by (symmetry; apply Nat.leb_gt; lia). replace (Nat.ltb i d) with true by (symmetry; now apply Nat.ltb_lt). rewrite Nat.eqb_refl. do 2 f_equal. apply (evS_ext n); auto. intros. now apply JJ_stab. Qed.
End Rec.
(* ---- normes ---- *)
Definition Nf (f:nat->R) n := sum_f_R0 (fun k => Rabs (f k)) n.
Lemma sum_pos (f:nat->R) n : (forall k, (k<=n)%nat -> 0<=f k) -> 0<=sum_f_R0 f n.
Proof. intro H. induction n; simpl. apply H; lia. pose proof (H (S n) ltac:(lia)). assert (0<=sum_f_R0 f n) by (apply IHn; intros; apply H; lia). lra. Qed.
Lemma Nf_pos f n : 0<=Nf f n. Proof. apply sum_pos. intros. apply Rabs_pos. Qed.
Lemma Nf_mon f n m : (n<=m)%nat -> Nf f n<=Nf f m. Proof. induction 1. lra. unfold Nf in *. rewrite tech5. pose proof (Rabs_pos (f (S m))). lra. Qed.
Lemma Nf_terme f n : Rabs (f n)<=Nf f n. Proof. unfold Nf. destruct n. simpl. lra. rewrite tech5. pose proof (Nf_pos f n) as H. unfold Nf in H. lra. Qed.
Lemma Nf_le f g n : (forall k, (k<=n)%nat -> Rabs (f k)<=Rabs (g k)) -> Nf f n<=Nf g n. Proof. intro H. apply sum_Rle. auto. Qed.
Lemma Nf_ext f g n : (forall k, (k<=n)%nat -> f k = g k) -> Nf f n = Nf g n. Proof. intro H. unfold Nf. apply sum_eq. intros. rewrite H; auto. Qed.
Lemma Nf_plus a b n : Nf (fun k => a k+b k) n<=Nf a n+Nf b n. Proof. unfold Nf. rewrite <- plus_sum. apply sum_Rle. intros k _. apply Rabs_triang. Qed.
Lemma Nf_moins a b n : Nf (fun k => a k-b k) n<=Nf a n+Nf b n. Proof. unfold Nf. rewrite <- plus_sum. apply sum_Rle. intros k _. unfold Rminus. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. Qed.
Lemma Nf_scal c a n : Nf (fun k => c*a k) n = Rabs c*Nf a n. Proof. unfold Nf. rewrite scal_sum. apply sum_eq. intros. rewrite Rabs_mult. ring. Qed.
Lemma Nf_mult a b n : Nf (PS_mult a b) n <= Nf a n*Nf b n.
Proof. assert (T: forall k, Rabs (PS_mult a b k) <= sum_f_R0 (fun p => Rabs (a p)*Rabs (b (k-p)%nat)) k). { intro k. unfold PS_mult. eapply Rle_trans; [apply Rsum_abs|]. apply Req_le,sum_eq. intros i Hi. apply Rabs_mult. }
 destruct n as [|n]. - unfold Nf. simpl. specialize (T 0%nat). simpl in T. lra.
 - unfold Nf at 2 3. rewrite cauchy_finite by lia. match goal with |- _ <= ?X+?Y => assert (Y0: 0<=Y); [|assert (X0: Nf (PS_mult a b) (S n)<=X); [|lra]] end.
   + apply sum_pos. intros k _. apply sum_pos. intros l _. apply Rmult_le_pos; apply Rabs_pos.
   + unfold Nf. apply sum_Rle. intros k _. apply T. Qed.
Lemma sum_mon (w:nat->R) m n : (forall j, 0<=w j) -> (m<=n)%nat -> sum_f_R0 w m<=sum_f_R0 w n.
Proof. intros P H. induction H. lra. rewrite tech5. pose proof (P (S m0)). lra. Qed.
(* ---- tete et queue d'une suite, a l'ordre N ---- *)
Section Tete.
Variable N:nat.
Definition hd (f:nat->R) k := if Nat.leb k N then f k else 0. Definition tl (f:nat->R) k := if Nat.leb k N then 0 else f k.
Lemma hd_tl f k : f k = hd f k+tl f k. Proof. unfold hd,tl. destruct (Nat.leb k N); ring. Qed.
Lemma Nf_tl_le f M : Nf (tl f) M<=Nf f M. Proof. apply Nf_le. intros k _. unfold tl. destruct (Nat.leb k N). rewrite Rabs_R0. apply Rabs_pos. lra. Qed.
Lemma Nf_hd f M : Nf (hd f) M<=Nf f N.
Proof. destruct (Nat.le_gt_cases M N) as [H|H]. - rewrite (Nf_ext (hd f) f) by (intros k Hk; unfold hd; replace (Nat.leb k N) with true by (symmetry; apply Nat.leb_le; lia); auto). now apply Nf_mon.
 - assert (E: forall m, Nf (hd f) (N+m) = Nf f N). { induction m as [|m IH]. rewrite Nat.add_0_r. apply Nf_ext. intros k Hk. unfold hd. replace (Nat.leb k N) with true by (symmetry; apply Nat.leb_le; lia). auto. rewrite Nat.add_succ_r. unfold Nf in *. rewrite tech5,IH. unfold hd. replace (Nat.leb (S (N+m)) N) with false by (symmetry; apply Nat.leb_gt; lia). rewrite Rabs_R0. ring. }
   replace M with (N+(M-N))%nat by lia. rewrite E. lra. Qed.
Lemma Nf_tout f M : Nf f M<=Nf f N+Nf (tl f) M.
Proof. rewrite (Nf_ext f (fun k => hd f k+tl f k)) at 1 by (intros; apply hd_tl). eapply Rle_trans; [apply Nf_plus|]. pose proof (Nf_hd f M). lra. Qed.
Lemma PSm_plus_l a b c n : PS_mult (fun k => a k+b k) c n = PS_mult a c n+PS_mult b c n. Proof. unfold PS_mult. rewrite <- plus_sum. apply sum_eq. intros. ring. Qed.
Lemma PSm_plus_r a b c n : PS_mult c (fun k => a k+b k) n = PS_mult c a n+PS_mult c b n. Proof. unfold PS_mult. rewrite <- plus_sum. apply sum_eq. intros. ring. Qed.
Lemma prod_tl f g M : Nf (tl (PS_mult f g)) M<=Nf (tl (PS_mult (hd f) (hd g))) M+Nf (tl f) M*(Nf g N+Nf (tl g) M)+Nf f N*Nf (tl g) M.
Proof. assert (E: forall k, tl (PS_mult f g) k = (tl (PS_mult (hd f) (hd g)) k+tl (PS_mult (tl f) g) k)+tl (PS_mult (hd f) (tl g)) k).
 { intro k. unfold tl at 1 2 3 5. destruct (Nat.leb k N). ring. rewrite (PSm_ext f (fun k => hd f k+tl f k) g g) by (intros; try apply hd_tl; auto). rewrite PSm_plus_l. rewrite (PSm_ext (hd f) (hd f) g (fun k => hd g k+tl g k)) by (intros; try apply hd_tl; auto). rewrite PSm_plus_r. ring. }
 rewrite (Nf_ext _ _ M (fun k _ => E k)). eapply Rle_trans; [apply Nf_plus|]. eapply Rle_trans; [apply Rplus_le_compat_r,Nf_plus|].
 assert (A1: Nf (tl (PS_mult (tl f) g)) M<=Nf (tl f) M*(Nf g N+Nf (tl g) M)). { eapply Rle_trans; [apply Nf_tl_le|]. eapply Rle_trans; [apply Nf_mult|]. apply Rmult_le_compat_l. apply Nf_pos. apply Nf_tout. }
 assert (A2: Nf (tl (PS_mult (hd f) (tl g))) M<=Nf f N*Nf (tl g) M). { eapply Rle_trans; [apply Nf_tl_le|]. eapply Rle_trans; [apply Nf_mult|]. apply Rmult_le_compat_r. apply Nf_pos. apply Nf_hd. }
 lra. Qed.
(* le produit des deux tetes, au dela de l'ordre N : somme des |f i||g j| avec i+j>N *)
Lemma ech (u:nat->nat->R) m n : sum_f_R0 (fun i => sum_f_R0 (u i) n) m = sum_f_R0 (fun j => sum_f_R0 (fun i => u i j) m) n.
Proof. induction m as [|m IH]; simpl. - reflexivity. - rewrite IH,<- plus_sum. apply sum_eq. intros. reflexivity. Qed.
Lemma prol (a:nat->R) k M : (k<=M)%nat -> sum_f_R0 a k = sum_f_R0 (fun i => if Nat.leb i k then a i else 0) M.
Proof. intro H. replace M with (k+(M-k))%nat by lia. generalize (M-k)%nat as m. induction m as [|m IH]. - rewrite Nat.add_0_r. apply sum_eq. intros i Hi. now replace (Nat.leb i k) with true by (symmetry; now apply Nat.leb_le).
 - rewrite Nat.add_succ_r,tech5,<- IH. replace (Nat.leb (S (k+m)) k) with false by (symmetry; apply Nat.leb_gt; lia). ring. Qed.
Lemma decal (w:nat->R) i M : (forall j, 0<=w j) -> sum_f_R0 (fun k => if Nat.leb i k then w (k-i)%nat else 0) M<=sum_f_R0 w M.
Proof. intro P. assert (E: sum_f_R0 (fun k => if Nat.leb i k then w (k-i)%nat else 0) M = if Nat.leb i M then sum_f_R0 w (M-i) else 0).
 { induction M as [|M IH]. - simpl. destruct i; reflexivity. - rewrite tech5,IH. destruct (Nat.leb_spec i M) as [H|H]. + replace (Nat.leb i (S M)) with true by (symmetry; apply Nat.leb_le; lia). replace (S M-i)%nat with (S (M-i)) by lia. rewrite tech5. reflexivity.
   + destruct (Nat.leb_spec i (S M)) as [K|K]; [|ring]. replace (S M-i)%nat with 0%nat by lia. simpl. ring. }
 rewrite E. destruct (Nat.leb_spec i M) as [H|H]. - apply sum_mon; auto; lia. - apply sum_pos. auto. Qed.
Definition QQ (f g:nat->R) := sum_f_R0 (fun i => Rabs (f i)*sum_f_R0 (fun j => if Nat.ltb N (i+j) then Rabs (g j) else 0) N) N.
Lemma tete_tete f g M : Nf (tl (PS_mult (hd f) (hd g))) M<=QQ f g.
Proof. set (a := fun i => Rabs (hd f i)). set (b := fun j => Rabs (hd g j)).
 assert (Pa: forall i, 0<=a i) by (intro; apply Rabs_pos). assert (Pb: forall i, 0<=b i) by (intro; apply Rabs_pos).
 set (u := fun k i => if Nat.leb i k then if Nat.ltb N k then a i*b (k-i)%nat else 0 else 0).
 apply Rle_trans with (sum_f_R0 (fun k => sum_f_R0 (u k) M) M).
 { unfold Nf. apply sum_Rle. intros k Hk. unfold tl. destruct (Nat.leb_spec k N) as [H|H].
   - rewrite Rabs_R0. apply sum_pos. intros i _. unfold u. destruct (Nat.leb i k); [|lra]. destruct (Nat.ltb N k); [|lra]. apply Rmult_le_pos; auto.
   - unfold PS_mult. eapply Rle_trans; [apply Rsum_abs|]. rewrite (prol _ k M Hk). apply Req_le,sum_eq. intros i _. unfold u. destruct (Nat.leb i k); auto. replace (Nat.ltb N k) with true by (symmetry; now apply Nat.ltb_lt). rewrite Rabs_mult. reflexivity. }
 rewrite ech. apply Rle_trans with (sum_f_R0 (fun i => a i*sum_f_R0 (fun j => if Nat.ltb N (i+j) then b j else 0) M) M).
 { apply sum_Rle. intros i _. apply Rle_trans with (a i*sum_f_R0 (fun k => if Nat.leb i k then (fun j => if Nat.ltb N (i+j) then b j else 0) (k-i)%nat else 0) M).
   - rewrite scal_sum. apply Req_le,sum_eq. intros k _. unfold u. destruct (Nat.leb_spec i k) as [H|H]; [|ring]. replace (i+(k-i))%nat with k by lia. destruct (Nat.ltb N k); ring.
   - apply Rmult_le_compat_l; auto. apply (decal (fun j => if Nat.ltb N (i+j) then b j else 0)). intro j. destruct (Nat.ltb N (i+j)); auto; lra. }
 assert (Z: forall (w v:nat->R), (forall j, (j<=N)%nat -> w j = v j) -> (forall j, (N<j)%nat -> w j = 0) -> (forall j, 0<=w j) -> sum_f_R0 w M<=sum_f_R0 v N).
 { intros w v H1 H2 H3. rewrite <- (sum_eq w v N) by (intros; now apply H1). destruct (Nat.le_gt_cases M N) as [H|H].
   - now apply sum_mon.
   - replace M with (N+(M-N))%nat by lia. generalize (M-N)%nat as m. induction m as [|m IH]. rewrite Nat.add_0_r. lra. rewrite Nat.add_succ_r,tech5,(H2 (S (N+m))) by lia. lra. }
 unfold QQ. apply Rle_trans with (sum_f_R0 (fun i => a i*sum_f_R0 (fun j => if Nat.ltb N (i+j) then Rabs (g j) else 0) N) M).
 { apply sum_Rle. intros i _. apply Rmult_le_compat_l; auto. apply Z.
   - intros j Hj. unfold b,hd. now replace (Nat.leb j N) with true by (symmetry; now apply Nat.leb_le).
   - intros j Hj. unfold b,hd. replace (Nat.leb j N) with false by (symmetry; now apply Nat.leb_gt). rewrite Rabs_R0. destruct (Nat.ltb N (i+j)); auto.
   - intro j. destruct (Nat.ltb N (i+j)); auto; lra. }
 assert (P2: forall i, 0<=sum_f_R0 (fun j => if Nat.ltb N (i+j) then Rabs (g j) else 0) N) by (intro i; apply sum_pos; intros j _; destruct (Nat.ltb N (i+j)); [apply Rabs_pos|lra]).
 apply Z. - intros i Hi. unfold a,hd. now replace (Nat.leb i N) with true by (symmetry; now apply Nat.leb_le).
 - intros i Hi. unfold a,hd. replace (Nat.leb i N) with false by (symmetry; now apply Nat.leb_gt). rewrite Rabs_R0. ring.
 - intro i. apply Rmult_le_pos; auto. Qed.
End Tete.
