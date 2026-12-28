(* Une boucle fermee de vols, donnee par une liste finie de maillons qui s'emboitent, donne une solution definie pour tout temps, periodique a une rotation pres, dont on connait tous les alignements. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import SuiteM FlotM ArcM BoutsM SymM BalletM Code6M Depart6M Vol6M Appli6M Norm6M Forme6M Unic6M Vols6M Glob6M Point6M Real9M Miroir10M.
Import ListNotations. Open Scope R_scope.
Record lien := Li { lm:ms; lk:nat; lG:v4->v4; lD:v4->v4; lN:v4->v4->R->i5->R; lT:R->R }.
(* une position : les poids des corps 1, 2, 3 (noms locaux) et une carte *)
Definition crt := (ms*(v4->v4))%type.
Definition lg (a:lien) : crt := (lm a,lG a). Definition ld (a:lien) : crt := (pms (lk a) (lm a),lD a).
Definition rCm (x:crt) : crt := (rms (fst x),rC (snd x)). Definition mCm (x:crt) : crt := (fst x,mC (snd x)).
Lemma rms_pms' k mu : pms (rk k) (rms (pms k mu)) = rms mu. Proof. destruct k as [|[|[|[|k]]]]; reflexivity. Qed.
Definition bonl (tm:R) (a:lien) := maillon (lm a) tm (lk a) (lG a) (lD a) (lN a) (lT a).
(* un chemin de la carte c a la carte c' *)
Fixpoint chem (tm:R) (c:crt) (L:list lien) (c':crt) : Prop := match L with [] => c = c' | a::r => bonl tm a /\ lg a = c /\ chem tm (ld a) r c' end.
Lemma chem_app tm L1 : forall c c1 L2 c2, chem tm c L1 c1 -> chem tm c1 L2 c2 -> chem tm c (L1++L2) c2.
Proof. induction L1 as [|a r IH]; intros c c1 L2 c2 H1 H2; cbn [chem app] in *. now subst. destruct H1 as [a1 [a2 a3]]. split; auto. split; auto. now apply (IH _ c1). Qed.
(* renverse, miroir renverse, miroir *)
Definition rvl (a:lien) := Li (rms (pms (lk a) (lm a))) (rk (lk a)) (rC (lD a)) (rC (lG a)) (rN (lN a)) (lT a).
Definition mvl (a:lien) := Li (pms (lk a) (lm a)) (lk a) (mC (lD a)) (mC (lG a)) (rN (lN a)) (lT a).
Definition avl (a:lien) := rvl (mvl a).
Lemma lg_rvl a : lg (rvl a) = rCm (ld a). Proof. reflexivity. Qed. Lemma ld_rvl a : ld (rvl a) = rCm (lg a). Proof. unfold ld,lg,rCm; cbn [rvl lm lk lD fst snd]. now rewrite rms_pms'. Qed.
Lemma lg_mvl a : lg (mvl a) = mCm (ld a). Proof. reflexivity. Qed. Lemma ld_mvl a : ld (mvl a) = mCm (lg a). Proof. unfold ld,lg,mCm; cbn [mvl lm lk lD fst snd]. now rewrite pms_pms. Qed.
Lemma bonl_rvl tm a : bonl tm a -> bonl tm (rvl a). Proof. unfold bonl. cbn [rvl lm lk lG lD lN lT]. apply maillon_rev. Qed.
Lemma bonl_mvl tm a : bonl tm a -> bonl tm (mvl a). Proof. unfold bonl. cbn [mvl lm lk lG lD lN lT]. apply maillon_mir. Qed.
Lemma chem_rvl tm L : forall c c', chem tm c L c' -> chem tm (rCm c') (List.rev (map rvl L)) (rCm c).
Proof. induction L as [|a r IH]; intros c c' H; cbn [chem map List.rev] in *. now subst. destruct H as [a1 [a2 a3]]. apply (chem_app _ _ _ (rCm (ld a))). now apply IH. cbn [chem]. rewrite lg_rvl,ld_rvl. split. now apply bonl_rvl. split; congruence. Qed.
Lemma chem_mvl tm L : forall c c', chem tm c L c' -> chem tm (mCm c') (List.rev (map mvl L)) (mCm c).
Proof. induction L as [|a r IH]; intros c c' H; cbn [chem map List.rev] in *. now subst. destruct H as [a1 [a2 a3]]. apply (chem_app _ _ _ (mCm (ld a))). now apply IH. cbn [chem]. rewrite lg_mvl,ld_mvl. split. now apply bonl_mvl. split; congruence. Qed.
Lemma chem_avl tm L : forall c c', chem tm c L c' -> chem tm (rCm (mCm c)) (map avl L) (rCm (mCm c')).
Proof. induction L as [|a r IH]; intros c c' H; cbn [chem map] in *. now subst. destruct H as [a1 [a2 a3]]. split. unfold avl. now apply bonl_rvl,bonl_mvl. split. unfold avl. rewrite lg_rvl,ld_mvl. congruence. unfold avl at 1. rewrite ld_rvl,lg_mvl. now apply IH. Qed.
Lemma chem_nth tm a0 L : forall c c', chem tm c L c' -> forall i, (i<length L)%nat -> bonl tm (nth i L a0) /\ (i = 0%nat -> lg (nth i L a0) = c) /\ ((S i<length L)%nat -> ld (nth i L a0) = lg (nth (S i) L a0)) /\ (S i = length L -> ld (nth i L a0) = c').
Proof. induction L as [|a r IH]; intros c c' H i Hi; simpl in Hi. lia. destruct H as [a1 [a2 a3]]. destruct i as [|i].
 - cbn [nth]. split; auto. split; auto. split. + intro H. destruct r as [|b r]; simpl in H. lia. cbn [nth]. symmetry. apply a3. + intro H. destruct r; simpl in H; [|lia]. exact a3.
 - destruct (IH _ _ a3 i ltac:(lia)) as [b1 [b2 [b3 b4]]]. split; [exact b1|]. split; [lia|]. split; intro H; simpl in H; [apply b3; lia|apply b4; lia]. Qed.
(* lecture des lettres (memes fonctions que Blc6) *)
Fixpoint lets (s:et3) (l:list nat) : list nat := match l with [] => [] | k::r => tiers3 (pas6 s k)::lets (pas6 s k) r end.
Fixpoint fs (s:et3) (l:list nat) : et3 := match l with [] => s | k::r => fs (pas6 s k) r end.
Definition map3 (f:nat->nat) (s:et3) : et3 := let '(a,b,c) := s in (f a,f b,f c).
Lemma fs_app a : forall s b, fs s (a++b) = fs (fs s a) b. Proof. induction a; intros; simpl; auto. Qed.
Lemma lets_app a : forall s b, lets s (a++b) = lets s a++lets (fs s a) b. Proof. induction a as [|x a IH]; intros; simpl; auto. now rewrite IH. Qed.
Lemma lets_len l : forall s, length (lets s l) = length l. Proof. induction l; intro s; simpl; auto. Qed.
(* act ne depend que de la permutation : il suffit ici du cas de l'identite *)
Lemma tresse y : pm 2 (pm 1 (pm 2 y)) = pm 1 (pm 2 (pm 1 y)). Proof. et; unfold pm,ng; ring. Qed.
Lemma pm3 y : pm 3 y = pm 1 (pm 2 (pm 1 y)). Proof. et; unfold pm,ng; ring. Qed.
Definition canon (s:et3) : list nat := match s with
 | (1,2,3)%nat => [] | (3,2,1)%nat => [1%nat] | (1,3,2)%nat => [2%nat] | (2,3,1)%nat => [2;1]%nat | (3,1,2)%nat => [1;2]%nat | _ => [1;2;1]%nat end.
Definition six (s:et3) := In s [(1,2,3);(3,2,1);(1,3,2);(2,3,1);(3,1,2);(2,1,3)]%nat.
Lemma im3_cons k r : im3 (k::r) = map3 (tau k) (im3 r). Proof. reflexivity. Qed.
Lemma act_canon ks : tous2 ks -> six (im3 ks) /\ forall y, act ks y = act (canon (im3 ks)) y.
Proof. induction ks as [|k r IH]; intro H. split. left; reflexivity. reflexivity. destruct (IH ltac:(intros x Hx; apply H; now right)) as [I1 I2]. rewrite im3_cons. cbn [act]. assert (Hk: lt2 k) by (apply H; now left). clear IH H.
 destruct (im3 r) as [[a b] c]. unfold six in I1. simpl in I1. destruct Hk as [->|[->| ->]]; repeat (destruct I1 as [I1|I1]; [injection I1 as <- <- <-; split; [unfold six; simpl; auto 10|]; intro y; rewrite I2; cbn [map3 tau canon act]; rewrite ?pm3; rewrite ?pm_pm; try reflexivity;
   try (rewrite <- tresse; rewrite ?pm_pm; reflexivity); try (rewrite tresse; rewrite ?pm_pm; reflexivity); try (rewrite <- (tresse (pm 1 y)); rewrite ?pm_pm; reflexivity); try (rewrite <- (tresse (pm 2 y)); rewrite ?pm_pm; reflexivity); try (rewrite <- !tresse; rewrite ?pm_pm; reflexivity)|]); destruct I1. Qed.
Lemma im3_fs ks : tous2 ks -> im3 ks = fs (1,2,3)%nat ks.
Proof. induction ks as [|k r IH] using rev_ind; intro H; auto. rewrite im3_S by (apply H; apply in_or_app; right; now left). rewrite fs_app,<- IH by (intros x Hx; apply H; apply in_or_app; now left). reflexivity. Qed.
Lemma act_id ks y : tous2 ks -> fs (1,2,3)%nat ks = (1,2,3)%nat -> act ks y = y.
Proof. intros H E. destruct (act_canon ks H) as [_ A]. rewrite A,im3_fs,E by auto. reflexivity. Qed.
(* angle d'une rotation *)
Lemma angle c s : c^2+s^2 = 1 -> exists a, cos a = c /\ sin a = s.
Proof. intro E. assert (C: -1<=c<=1) by (pose proof (pow2_ge_0 s); split; nra). destruct (Rle_dec 0 s) as [H|H].
 - exists (acos c). split. now apply cos_acos. rewrite sin_acos by auto. replace (1-c²) with (s²) by (unfold Rsqr; lra). now apply sqrt_Rsqr.
 - exists (-acos c). split. rewrite cos_neg. now apply cos_acos. rewrite sin_neg,sin_acos by auto. replace (1-c²) with ((-s)²) by (unfold Rsqr; lra). rewrite sqrt_Rsqr by lra. ring. Qed.
