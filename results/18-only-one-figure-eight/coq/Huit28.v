(* Le huit entier, partie 2 : la solution se prolonge a tous les temps, avec toutes ses symetries. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Mono ProgH Huit3 Huit5 Huit11 Huit13 Huit14 Huit16 Huit22 Huit23 Huit27. Import ListNotations. Open Scope R_scope.
Notation vec := (nat->R).
Lemma la_cst f A B : solF f A B -> forall s t, A<s<B -> A<t<B -> f s 11%nat = f t 11%nat.
Proof. intros S s t Hs Ht. apply (cste (fun t => f t 11%nat) A B); try assumption. intros u Hu. eapply dval. apply (S u Hu 11%nat). lia. reflexivity. Qed.
Section G.
Variables (z:R->vec)(a B T0 al be la p:R).
Hypotheses (N1:al*al+la*(be*be) = 1)(Sz:solF z a B)(a0:a<0)(t0:0<T0)(tB:T0<B)(Z0:eg12 (z 0) (depv p la))(ZT:eg12 (CC al be la (z T0)) (z T0)).
Notation CC := (CC al be la). Notation LL := (LL al be la). Notation RR_ := (RR_ al be la).
Definition W := 2*T0.
Lemma x0A : eg12 (AA (z 0)) (z 0). Proof. intros i Hi. unfold AA. cas i 12%nat; try lia; rewrite !(Z0 _) by lia; unfold depv; cbn [nth]; ring. Qed.
Lemma zla t : a<t<B -> z t 11%nat = la. Proof. intro Ht. rewrite (la_cst z a B Sz t 0 Ht ltac:(lra)). rewrite (Z0 11%nat ltac:(lia)). reflexivity. Qed.
Definition Z1 := rec2 z (fun t => CC (z (W-t))) T0.
Lemma Z1_sol : solF Z1 a (W-a).
Proof. unfold Z1. apply (recol _ _ a B (W-B) (W-a) T0 Sz (sol_CC al be la N1 z a B W Sz zla)); unfold W; try lra. replace (2*T0-T0) with T0 by ring. now apply eg_sym. Qed.
Lemma Z1_0 : eg12 (Z1 0) (z 0). Proof. unfold Z1,rec2. destruct (Rle_dec 0 T0); [|lra]. intros i Hi. reflexivity. Qed.
Lemma Z1_z t : 0<=t<=T0 -> eg12 (Z1 t) (z t). Proof. intro Ht. unfold Z1,rec2. destruct (Rle_dec t T0); [|lra]. intros i Hi. reflexivity. Qed.
Lemma Z1_W : eg12 (Z1 W) (LL (z 0)).
Proof. unfold Z1,rec2,W. destruct (Rle_dec (2*T0) T0); [lra|]. replace (2*T0-2*T0) with 0 by ring. unfold Huit27.LL. apply CC_ext. apply eg_sym. exact x0A. Qed.
Fixpoint GG (n:nat) : R->vec := match n with O => Z1 | S n => rec2 Z1 (fun t => LL (GG n (t-W))) W end.
Fixpoint itL (n:nat) (x:vec) : vec := match n with O => x | S n => LL (itL n x) end.
Lemma W0 : 0<W. Proof. unfold W. lra. Qed.
Lemma GG_ok n : solF (GG n) a (INR n*W+W-a) /\ eg12 (GG n 0) (z 0) /\ eg12 (GG n (INR n*W+W)) (itL (S n) (z 0)) /\ forall t, 0<=t<=T0 -> eg12 (GG n t) (z t).
Proof. pose proof W0 as w0. induction n as [|n [IH1 [IH2 [IH3 IH4]]]].
 - cbn [GG INR itL]. replace (0*W+W) with W by ring. split; [exact Z1_sol|split; [exact Z1_0|split; [exact Z1_W|exact Z1_z]]].
 - pose proof (pos_INR n) as np. assert (nw: 0<=INR n*W) by (apply Rmult_le_pos; lra). cbn [GG]. rewrite S_INR. split; [|split; [|split]].
   + replace ((INR n+1)*W+W-a) with (INR n*W+W-a+W) by ring. assert (El: forall t, a<t<INR n*W+W-a -> GG n t 11%nat = la). { intros t Ht. rewrite (la_cst _ _ _ IH1 t 0 Ht ltac:(lra)). rewrite (IH2 11%nat ltac:(lia)). apply zla. lra. }
     apply (recol _ _ a (W-a) (a+W) (INR n*W+W-a+W) W Z1_sol (sol_LL al be la N1 _ _ _ W IH1 El)); try lra. apply (eg_tr _ _ _ Z1_W). replace (W-W) with 0 by ring. apply LL_ext. now apply eg_sym.
   + unfold rec2. destruct (Rle_dec 0 W); [exact Z1_0|lra].
   + unfold rec2. destruct (Rle_dec ((INR n+1)*W+W) W); [exfalso; lra|]. replace ((INR n+1)*W+W-W) with (INR n*W+W) by ring. cbn [itL]. apply LL_ext. exact IH3.
   + intros t Ht. unfold rec2. destruct (Rle_dec t W); [now apply Z1_z|unfold W in *; lra]. Qed.
Lemma L6 : eg12 (itL 6 (z 0)) (z 0).
Proof. cbn [itL]. apply (eg_tr _ (LL (LL (LL (RR_ (z 0)))))). apply LL_ext,LL_ext,LL_ext. now apply L3. apply (eg_tr _ (RR_ (RR_ (z 0)))). now apply L3. now apply R2. Qed.
Theorem global : exists F, (forall A B, solF F A B) /\ (forall t, 0<=t<=T0 -> eg12 (F t) (z t)) /\ (forall t, eg12 (F (-t)) (AA (F t))) /\ (forall t, eg12 (F (t+W)) (LL (F t))).
Proof. pose proof W0 as w0. destruct (GG_ok 5) as [S5 [G0 [G6 Gz]]]. replace (INR 5*W+W) with (6*W) in S5,G6 by (cbn [INR]; ring). set (f := fun (t:R) (i:nat) (_:bool) => GG 5 t i).
 assert (Sf: sol 12 p_h (oo o_h) f (-(-a)) (6*W+(-a))). { rewrite Ropp_involutive. replace (6*W+-a) with (6*W-a) by ring. exact (solF_h _ _ _ S5). }
 assert (Hc: eqn 12 (f (6*W)) (f 0)). { intros i s Hi. unfold f. rewrite (G6 i Hi),(G0 i Hi). now apply L6. }
 assert (T6: 0<6*W) by lra. assert (ma: 0 < -a) by lra.
 set (F := fun t i => Qg (6*W) f t i false).
 assert (SF: forall A B, solF F A B). { intros A B'. apply solh_F. intros t Ht i s Hi. pose proof (sol_Qg 12 p_h (oo o_h) OPh OOh (6*W) (-a) f T6 ma Sf Hc A B' t Ht i false Hi) as Q. rewrite champ_h in Q by auto. rewrite champ_h by auto. exact Q. }
 assert (Ff: forall t, 0<=t<=6*W -> eg12 (F t) (GG 5 t)). { intros t Ht i Hi. exact (Qg_f 12 (6*W) f T6 Hc t Ht i false Hi). }
 assert (F0: eg12 (F 0) (z 0)) by (apply (eg_tr _ _ _ (Ff 0 ltac:(lra))); exact G0).
 assert (Fz: forall t, 0<=t<=T0 -> eg12 (F t) (z t)) by (intros t Ht; apply (eg_tr _ _ _ (Ff t ltac:(unfold W; lra))); now apply Gz).
 (* unicite sur toute la droite *)
 assert (UN: forall f g, (forall A B, solF f A B) -> (forall A B, solF g A B) -> eg12 (f 0) (g 0) -> forall t, eg12 (f t) (g t)). { intros u v Hu Hv E t. pose proof (Rabs_pos t) as Rp. pose proof (Rle_abs t). pose proof (Rle_abs (-t)) as Rn. rewrite Rabs_Ropp in Rn. exact (uniF u v (-(Rabs t+1)) (Rabs t+1) 0 (Hu _ _) (Hv _ _) ltac:(lra) E t ltac:(lra)). }
 assert (Fl: forall t, F t 11%nat = la). { intro t. pose proof (Rabs_pos t) as Rp. pose proof (Rle_abs t). pose proof (Rle_abs (-t)) as Rn. rewrite Rabs_Ropp in Rn. rewrite (la_cst F _ _ (SF (-(Rabs t+1)) (Rabs t+1)) t 0 ltac:(lra) ltac:(lra)). rewrite (F0 11%nat ltac:(lia)). apply zla. lra. }
 exists F. split; [exact SF|split; [exact Fz|split]].
 - intro t. assert (Q: forall t, eg12 (AA (F (0-t))) (F t)). { apply UN; [|exact SF|]. intros A B'. pose proof (sol_AA F (0-B') (0-A) 0 (SF _ _)) as Q. apply (solF_inc _ _ _ A B') in Q; [exact Q|lra|lra]. replace (0-0) with 0 by ring. apply (eg_tr _ (AA (z 0))). now apply AA_ext. apply (eg_tr _ (z 0)). exact x0A. now apply eg_sym. }
   apply (eg_tr _ (AA (AA (F (-t))))). apply eg_sym,AA2. apply AA_ext. pose proof (Q t) as q. replace (0-t) with (-t) in q by ring. exact q.
 - intro t. assert (Q: forall t, eg12 (F (t+W)) (LL (F t))); [|exact (Q t)]. apply (UN (fun t => F (t+W)) (fun t => LL (F t))).
   + intros A B'. pose proof (solF_dec F (A+W) (B'+W) (-W) (SF _ _)) as Q. intros u Hu i Hi. pose proof (Q u ltac:(lra) i Hi) as q. cbv beta in q. replace (u--W) with (u+W) in q by ring. apply (is_derive_ext (fun t => F (t--W) i)). intro v. now replace (v--W) with (v+W) by ring. exact q.
   + intros A B'. pose proof (sol_LL al be la N1 F A B' 0 (SF _ _) (fun t _ => Fl t)) as Q. intros u Hu i Hi. pose proof (Q u ltac:(lra) i Hi) as q. cbv beta in q. rewrite Rminus_0_r in q. apply (is_derive_ext (fun t => LL (F (t-0)) i)). intro v. now rewrite Rminus_0_r. exact q.
   + rewrite Rplus_0_l. apply (eg_tr _ (GG 5 W)). apply Ff. lra. apply (eg_tr _ (LL (z 0))). 2: apply LL_ext; now apply eg_sym. cbn [GG]. unfold rec2 at 1. destruct (Rle_dec W W); [exact Z1_W|lra]. Qed.
End G.
