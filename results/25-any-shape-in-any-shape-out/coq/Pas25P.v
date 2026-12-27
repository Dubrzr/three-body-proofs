(* Le calcul suit un mouvement donne : un pas, une chaine de pas, la lecture d'un signe. La masse du troisieme corps est un des trois parametres. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 ProgD ModRing Pol3 Pol3P Pol3Q Pas25. Import ListNotations. Open Scope R_scope.
Definition HH (h:BigZ.t) := iz h/IZR (2^48). Definition sig := 31/32. Definition TT h := sig*HH h.
Notation os := (fun i => nth i o_mas 0%nat).
Lemma HH0 h : (0<zz h)%Z -> 0<HH h. Proof. intro H. unfold HH. apply Rmult_lt_0_compat. now apply IZR_lt. apply Rinv_0_lt_compat,IZR_lt. lia. Qed.
Lemma TT0 h : (0<zz h)%Z -> 0<TT h /\ TT h<HH h. Proof. intro H. pose proof (HH0 h H). unfold TT,sig. lra. Qed.
Lemma P0 : (0<=zz P)%Z. Proof. vm_compute. discriminate. Qed. Lemma P40 : (40<=zz P)%Z. Proof. vm_compute. discriminate. Qed.
Lemma PnP : nn Pn = zz P. Proof. reflexivity. Qed.
Lemma ok_is : okpb 7 p_mas = true /\ length o_mas = 7%nat /\ forallb (fun o => Nat.ltb o (length p_mas+7)) o_mas = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma op_is : okp 7 p_mas. Proof. apply okpb_ok,ok_is. Qed.
Lemma oo_is i : (i<7)%nat -> (os i<length p_mas+7)%nat. Proof. intro Hi. destruct ok_is as [_ [Lo Oo]]. rewrite forallb_forall in Oo. apply Nat.ltb_lt,Oo,nth_In. lia. Qed.
Lemma toN_ok c : (0<=zz c)%Z -> nn (BigZ.to_N c) = zz c. Proof. intro H. destruct c as [n|n]; cbn [BigZ.to_N]. reflexivity. change (zz (BigZ.Neg n)) with (-nn n)%Z in *. pose proof (nnp n). lia. Qed.
Definition vec := nat -> R.
Definition solK (f:R->vec) A B := sol 7 p_mas os (fun t i _ => f t i) A B.
Definition relk (x:vec) := 0<x 0%nat /\ x 4%nat = /sqrt (x 0%nat*x 0%nat) /\ x 5%nat = /sqrt (x 0%nat*x 0%nat+x 2%nat*x 2%nat).
Lemma c7 (Q:nat->Prop) : Q 0%nat -> Q 1%nat -> Q 2%nat -> Q 3%nat -> Q 4%nat -> Q 5%nat -> Q 6%nat -> forall i, (i<7)%nat -> Q i.
Proof. intros. do 7 (destruct i as [|i]; [assumption|]). lia. Qed.
Section ABC.
Variables a b c : R. Hypotheses (Ha:Rabs a<=1)(Hb:Rabs b<=1)(Hc:Rabs c<=1). Variable L:nat.
Notation inm := (in3 P a b c). Notation u1 := (Num.un P).
Definition dansX (x:vec) (X:list m3) := length X = 7%nat /\ forall i, (i<7)%nat -> inm (x i) (nth i X z3).
Theorem runm_ok N K h X V (x0:env R) : (0<zz h)%Z -> length X = 7%nat -> (forall i s, (i<7)%nat -> inm (x0 i s) (nth i X z3)) -> runm L N K h X = Some V ->
 bde 7 (coef 7 p_mas os (HH h) x0) /\ length V = 7%nat /\ forall i s, (i<7)%nat -> inm (Y 7 p_mas os (HH h) x0 sig i s) (nth i V z3).
Proof. intros Hh LX HX. unfold runm. match goal with |- context[moteur ?T ?U ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 ?a13 ?a14 ?a15 ?a16 ?a17 ?a18] => destruct (moteur T U a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18) as [[V0 t]|] eqn:E end; [|discriminate].
 intro H. injection H as <-. assert (A0: (0<=zz h)%Z) by lia. assert (B0: (0<=zz 48%bigZ)%Z) by (vm_compute; discriminate).
 pose proof (moteur_ok m3 BigN.t ad3 su3 fa3 (tdot3 P L) (nx3 h 48) no3 z3 BigN.add (umu Pn) ufa 0%bigN (unx (BigZ.to_N h) 48%bigN) BigN.leb inm (vu P) (HH h)
  (Rlt_le _ _ (HH0 h Hh)) (m_ad P a b c) (m_su P a b c) (m_fa P a b c) (m_dot P L P0 a b c Ha Hb Hc) (m_nx P a b c Ha Hb Hc h 48%bigZ A0 B0) (m_no P P0 a b c Ha Hb Hc) (v_0 P) (v_ad P) (v_pos P P40) (v_mu P Pn P40 PnP) (v_fa P) (v_nx P P40 h 48%bigZ (BigZ.to_N h) 48%bigN B0 (toN_ok h A0) eq_refl) (v_le P P40)
  N p_mas o_mas 7 x0 op_is (proj1 (proj2 ok_is)) oo_is K X V0 t LX HX E) as [M1 [M2 [M3 [M4 M5]]]].
 split; [exact M5|]. split. rewrite map2_len; lia. intros i s Hi. rewrite (map2_nth _ V0 t (n0 m3) 0%bigN) by lia. destruct (M1 i s Hi) as [F1 F2]. rewrite F2.
 apply (m_val P P0 a b c Ha Hb Hc 31%bigZ 5%bigZ ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate) (coef 7 p_mas os (HH h) x0 i s) N). exact F1.
 replace (sg 31%bigZ 5%bigZ) with sig by (unfold sg,sig; change (zz 31%bigZ) with 31%Z; change (2^zz 5%bigZ)%Z with 32%Z; reflexivity). unfold Y. apply reste. apply M5; auto. intro M. apply M4; auto. unfold sig. rewrite Rabs_right; lra. Qed.
Lemma refait_ok X X' x : dansX x X -> relk x -> refait L X = Some X' -> dansX x X'.
Proof. intros [LX H] [R0 [R1 R2]]. unfold refait. cbv zeta. unfold g3. pose proof (H 0%nat ltac:(lia)) as H0. pose proof (H 2%nat ltac:(lia)) as H2. pose proof (m_mul P L P0 a b c Ha Hb Hc _ _ _ _ H0 H0) as Q. pose proof (m_ad P a b c _ _ _ _ Q (m_mul P L P0 a b c Ha Hb Hc _ _ _ _ H2 H2)) as Q2.
 destruct (isq3 P L 6 (mul3 P L (nth 0 X z3) (nth 0 X z3))) as [u|] eqn:Eu; [|discriminate]. destruct (isq3 P L 6 (ad3 (mul3 P L (nth 0 X z3) (nth 0 X z3)) (mul3 P L (nth 2 X z3) (nth 2 X z3)))) as [k|] eqn:Ek; [|discriminate]. intro Z. injection Z as <-.
 assert (P1: 0<x 0%nat*x 0%nat) by now apply Rmult_lt_0_compat. assert (P2: 0<x 0%nat*x 0%nat+x 2%nat*x 2%nat) by nra. split. reflexivity. apply c7; cbn [nth]; auto; try (apply H; lia).
 rewrite R1. exact (m_isq P L P0 a b c Ha Hb Hc 6 _ _ _ Q P1 Eu). rewrite R2. exact (m_isq P L P0 a b c Ha Hb Hc 6 _ _ _ Q2 P2 Ek). Qed.
Theorem pas_ok N K X h X' f A B t0 : solK f A B -> (forall t, A<t<B -> relk (f t)) -> A<t0 -> pas L N K X h = Some X' -> t0+TT h<B -> dansX (f t0) X -> 0<TT h /\ dansX (f (t0+TT h)) X'.
Proof. intros S Rk A0 E B0 D. unfold pas in E. destruct (BigZ.ltb 0 h)%bigZ eqn:C1; [|discriminate]. rewrite BigZ.spec_ltb in C1. apply Z.ltb_lt in C1.
 destruct (TT0 h C1) as [T1 T2]. split; auto. pose proof (HH0 h C1) as H0. destruct (refait L X) as [X1|] eqn:E1; [|discriminate]. destruct (refait_ok X X1 (f t0) D (Rk t0 ltac:(lra)) E1) as [L1 I1].
 set (x0 := fun (i:nat) (_:bool) => f t0 i). destruct (runm_ok N K h X1 X' x0 C1 L1 (fun i s Hi => I1 i Hi) E) as [Bc [L2 I2]]. split; auto. intros i Hi. specialize (I2 i false Hi).
 replace (f (t0+TT h) i) with (Y 7 p_mas os (HH h) x0 sig i false); auto. set (z := fun t => Y 7 p_mas os (HH h) x0 ((t-t0)/HH h)).
 assert (Sz: sol 7 p_mas os z (t0-HH h) (t0+HH h)). { pose proof (sol_Y 7 p_mas os op_is oo_is (HH h) x0 Bc H0) as Q. apply (sol_dec 7 p_mas os _ _ _ t0) in Q. replace (-HH h+t0) with (t0-HH h) in Q by ring. replace (HH h+t0) with (t0+HH h) in Q by ring. exact Q. }
 set (A' := Rmax A (t0-HH h)). set (B' := Rmin B (t0+HH h)). assert (M: A<=A' /\ t0-HH h<=A' /\ A'<t0 /\ B'<=B /\ B'<=t0+HH h /\ t0+TT h<B'). { unfold A',B'. repeat split; try apply Rmax_l; try apply Rmax_r; try apply Rmin_l; try apply Rmin_r. apply Rmax_lub_lt; lra. apply Rmin_glb_lt; lra. }
 assert (T0: A'<t0<B') by lra. assert (S1: sol 7 p_mas os z A' B') by (apply (sol_inc 7 p_mas os z (t0-HH h) (t0+HH h)); [lra|lra|exact Sz]). assert (S2: sol 7 p_mas os (fun t i _ => f t i) A' B') by (apply (sol_inc 7 p_mas os _ A B); [lra|lra|exact S]).
 pose proof (unicite 7 p_mas os op_is oo_is z (fun t i _ => f t i) A' B' t0 S1 S2 T0) as U.
 assert (Z0: eqn 7 (z t0) ((fun t i _ => f t i) t0)). { intros j s Hj. unfold z. replace ((t0-t0)/HH h) with 0 by (unfold Rdiv; ring). now rewrite Y0. }
 specialize (U Z0 (t0+TT h) ltac:(lra) i false Hi). cbv beta in U. rewrite <- U. unfold z. f_equal. unfold TT. field. lra. Qed.
Fixpoint duree (l:list BigZ.t) : R := match l with [] => 0 | h::l => TT h+duree l end.
Theorem chaine_ok N K l : forall X X' f A B t0, solK f A B -> (forall t, A<t<B -> relk (f t)) -> A<t0 -> chaine L N K l X = Some X' -> t0+duree l<B -> (forall h, In h l -> 0<TT h) -> dansX (f t0) X -> dansX (f (t0+duree l)) X'.
Proof. induction l as [|h l IH]; intros X X' f A B t0 S Rk A0 E B0 Pl D; cbn [chaine duree] in *. injection E as <-. now rewrite Rplus_0_r. destruct (pas L N K X h) as [X1|] eqn:E1; [|discriminate].
 assert (G: 0<=duree l). { assert (forall m, (forall q, In q m -> 0<TT q) -> 0<=duree m) as G. { induction m as [|r m Im]; intro H; cbn [duree]. lra. pose proof (H r (or_introl eq_refl)). specialize (Im (fun q Hq => H q (or_intror Hq))). lra. } apply G. intros q Hq. apply Pl. now right. }
 destruct (pas_ok N K X h X1 f A B t0 S Rk A0 E1 ltac:(lra) D) as [T1 D1]. rewrite <- Rplus_assoc. apply (IH X1 X' f A B); auto. lra. lra. intros r Hr. apply Pl. now right. Qed.
(* lecture *)
Lemma haut1 l : ModRing.er1 b l<=2*iz (nth 0 l 0%bigZ)+iz (tot (N1 l)).
Proof. destruct l as [|d l]; cbn [nth ModRing.er1]. change (iz 0%bigZ) with 0. change (iz (tot (N1 []))) with 0. lra. change (N1 (d::l)) with (BigZ.abs d::N1 l). rewrite tot_c,iabs. pose proof (mb b _ _ Hb (b1 b Hb l)) as M. apply Rabs_le_between in M. pose proof (Rle_abs (-iz d)) as Q. rewrite Rabs_Ropp in Q. lra. Qed.
Lemma alg1 (x y z:R) : 2*x+y+z = 2*x+(y+(0+z)). Proof. ring. Qed.
Lemma haut2 l : ModRing.er2 a b l<=2*iz (nth 0 (nth 0 l []) 0%bigZ)+iz (tot (N2 l)).
Proof. destruct l as [|r l]; cbn [nth ModRing.er2 N2]. change (iz 0%bigZ) with 0. change (iz (tot [])) with 0. lra. rewrite tot_a,tot_c,iz0. pose proof (mb a _ _ Ha (b2 a b Ha Hb l)) as M. apply Rabs_le_between in M. eapply Rle_trans; [apply Rplus_le_compat; [exact (haut1 r)|exact (proj2 M)]|]. right. apply alg1. Qed.
Lemma haut3 m : n3 m = N3 (c3 m) -> er3 a b c (c3 m)<=2*iz (c0_ m)+iz (tot (n3 m)).
Proof. intros ->. unfold c0_. destruct (c3 m) as [|r l]; cbn [nth Pol3P.er3 N3]. change (iz 0%bigZ) with 0. change (iz (tot [])) with 0. lra. rewrite tot_a,tot_c,iz0. pose proof (mb c _ _ Hc (b3 a b c Ha Hb Hc l)) as M. apply Rabs_le_between in M. eapply Rle_trans; [apply Rplus_le_compat; [exact (haut2 r)|exact (proj2 M)]|]. right. apply alg1. Qed.
Lemma neg_ok x X : inm x X -> negatif X = true -> x<0.
Proof. intros [H1 H2] F. unfold negatif in F. rewrite BigZ.spec_ltb in F. apply Z.ltb_lt,IZR_lt in F. rewrite !iza,izm in F. change (iz 2%bigZ) with 2 in F. change (IZR (zz 0%bigZ)) with 0 in F. pose proof (haut3 _ H2) as Q. apply Rabs_le_between in H1. pose proof (u10 P P0) as U.
 assert (x*u1<0) by lra. apply Rnot_le_lt. intro G. assert (0<=x*u1) by (apply Rmult_le_pos; lra). lra. Qed.
End ABC.
