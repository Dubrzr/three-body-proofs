(* Le calcul suit un mouvement donne : un pas, puis une chaine de pas. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog6 ModCode PasCode2 ModRing ModRing2 ModPas. Import ListNotations. Open Scope R_scope.
Definition vec := nat -> R.
Definition solK (f:R->vec) A B := sol 8 p_iso os (fun t i _ => f t i) A B.
Definition ray (x:vec) := 4+x 0%nat*x 5%nat+x 1%nat*x 6%nat.
Definition relk (x:vec) := 0<ray x*ray x+x 2%nat*x 2%nat /\ x 4%nat = /sqrt (ray x*ray x+x 2%nat*x 2%nat).
Section AB.
Variables a b : R. Hypotheses (Ha:Rabs a<=1)(Hb:Rabs b<=1). Variable L:nat.
Notation u1 := (Num.un P). Notation er2 := (er2 a b).
Definition in0 (x:R) (m:mo) := Rabs (x*u1-er2 (pc m))<=iz (pe m).
Definition dansX (x:vec) (X:list mo) := length X = 8%nat /\ forall i, (i<8)%nat -> in0 (x i) (nth i X m0).
Lemma in_in0 w x m : inm P w a b x m -> in0 x m. Proof. now intros [H _]. Qed.
Lemma ren_in w x m : (0<=zz w)%Z -> in0 x m -> inm P w a b x (ren w m). Proof. intros Hw H. now apply m_mk. Qed.
Lemma cas8 (Q:nat->Prop) : Q 0%nat -> Q 1%nat -> Q 2%nat -> Q 3%nat -> Q 4%nat -> Q 5%nat -> Q 6%nat -> Q 7%nat -> forall i, (i<8)%nat -> Q i.
Proof. intros. do 8 (destruct i as [|i]; [assumption|]). lia. Qed.
Lemma refait_ok w X X' x : (0<=zz w)%Z -> dansX x X -> relk x -> refait L w X = Some X' -> length X' = 8%nat /\ forall i, (i<8)%nat -> inm P w a b (x i) (nth i X' m0).
Proof. intros Hw [LX H] [R0 R1]. unfold refait. cbv zeta. set (Y := map (ren w) X). assert (HY: forall i, (i<8)%nat -> inm P w a b (x i) (gx i Y)).
 { intros i Hi. unfold gx,Y. rewrite (nth_indep _ m0 (ren w m0)) by (rewrite map_length; lia). rewrite map_nth. apply ren_in; auto. }
 assert (Q: inm P w a b (iz quatre/u1) (cste w quatre)) by (apply m_cst; auto). replace (iz quatre/u1) with 4 in Q.
 2: { unfold quatre. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2,mult_IZR by exact P0. change (iz 4%bigZ) with 4. pose proof (u10 P P0). unfold Num.un in *. field. lra. }
 assert (Rr: inm P w a b (ray x) (rayon L w Y)). { unfold ray,rayon. rewrite Rplus_assoc. apply m_ad; auto. apply m_ad; auto; apply m_mul; auto using P0; apply HY; lia. }
 destruct (misq P w L 6 _) as [k|] eqn:E; [|discriminate]. intro Z. injection Z as <-. split; [reflexivity|]. assert (K: inm P w a b (x 4%nat) k). { rewrite R1. eapply (m_isq a b Ha Hb L w Hw); [|exact R0|exact E]. apply m_ad; auto; apply m_mul; auto using P0; apply HY; lia. }
 apply cas8; cbn [nth]; try exact K; apply HY; lia. Qed.
Theorem pas_ok N K X q X' f A B t0 : solK f A B -> (forall t, A<t<B -> relk (f t)) -> A<t0 -> pas L N K X q = Some X' -> t0+TT (fst q)<B -> dansX (f t0) X -> 0<TT (fst q) /\ dansX (f (t0+TT (fst q))) X'.
Proof. intros S Rk A0 E B0 D. unfold pas in E. destruct (BigZ.ltb 0 (fst q) && BigZ.leb 0 (snd q))%bigZ eqn:C; [|discriminate]. apply andb_true_iff in C as [C1 C2]. rewrite BigZ.spec_ltb in C1. apply Z.ltb_lt in C1. rewrite BigZ.spec_leb in C2. apply Z.leb_le in C2. change (0<zz (fst q))%Z in C1. change (0<=zz (snd q))%Z in C2.
 set (h := fst q) in *. set (w := snd q) in *. destruct (TT0 h C1) as [T1 T2]. split; auto. pose proof (HH0 h C1) as H0. destruct (refait L w X) as [X1|] eqn:E1; [|discriminate]. destruct (refait_ok w X X1 (f t0) C2 D (Rk t0 ltac:(lra)) E1) as [L1 I1].
 set (x0 := fun (i:nat) (_:bool) => f t0 i). destruct (runm_ok a b Ha Hb L w C2 N K h X1 X' x0 C1 L1 (fun i s Hi => I1 i Hi) E) as [Bc [L2 I2]]. split; auto. intros i Hi. apply (in_in0 w). specialize (I2 i false Hi).
 replace (f (t0+TT h) i) with (Y 8 p_iso os (HH h) x0 sig i false); auto. set (z := fun t => Y 8 p_iso os (HH h) x0 ((t-t0)/HH h)).
 assert (Sz: sol 8 p_iso os z (t0-HH h) (t0+HH h)). { pose proof (sol_Y 8 p_iso os op_is oo_is (HH h) x0 Bc H0) as Q. apply (sol_dec 8 p_iso os _ _ _ t0) in Q. replace (-HH h+t0) with (t0-HH h) in Q by ring. replace (HH h+t0) with (t0+HH h) in Q by ring. exact Q. }
 set (A' := Rmax A (t0-HH h)). set (B' := Rmin B (t0+HH h)). assert (M: A<=A' /\ t0-HH h<=A' /\ A'<t0 /\ B'<=B /\ B'<=t0+HH h /\ t0+TT h<B'). { unfold A',B'. repeat split; try apply Rmax_l; try apply Rmax_r; try apply Rmin_l; try apply Rmin_r. apply Rmax_lub_lt; lra. apply Rmin_glb_lt; lra. }
 assert (T0: A'<t0<B') by lra. assert (S1: sol 8 p_iso os z A' B') by (apply (sol_inc 8 p_iso os z (t0-HH h) (t0+HH h)); [lra|lra|exact Sz]). assert (S2: sol 8 p_iso os (fun t i _ => f t i) A' B') by (apply (sol_inc 8 p_iso os _ A B); [lra|lra|exact S]).
 pose proof (unicite 8 p_iso os op_is oo_is z (fun t i _ => f t i) A' B' t0 S1 S2 T0) as U.
 assert (Z0: eqn 8 (z t0) ((fun t i _ => f t i) t0)). { intros j s Hj. unfold z. replace ((t0-t0)/HH h) with 0 by (unfold Rdiv; ring). now rewrite Y0. }
 specialize (U Z0 (t0+TT h) ltac:(lra) i false Hi). cbv beta in U. rewrite <- U. unfold z. f_equal. unfold TT. field. lra. Qed.
Fixpoint duree (l:list (BigZ.t*BigZ.t)) : R := match l with [] => 0 | q::l => TT (fst q)+duree l end.
Theorem chaine_ok N K l : forall X X' f A B t0, solK f A B -> (forall t, A<t<B -> relk (f t)) -> A<t0 -> chaine L N K l X = Some X' -> t0+duree l<B -> (forall q, In q l -> 0<TT (fst q)) -> dansX (f t0) X -> dansX (f (t0+duree l)) X'.
Proof. induction l as [|q l IH]; intros X X' f A B t0 S Rk A0 E B0 Pl D; cbn [chaine duree] in *. injection E as <-. now rewrite Rplus_0_r. destruct (pas L N K X q) as [X1|] eqn:E1; [|discriminate].
 assert (G: 0<=duree l). { assert (forall m, (forall q, In q m -> 0<TT (fst q)) -> 0<=duree m) as G. { induction m as [|r m Im]; intro H; cbn [duree]. lra. pose proof (H r (or_introl eq_refl)). specialize (Im (fun q Hq => H q (or_intror Hq))). lra. } apply G. intros r Hr. apply Pl. now right. }
 destruct (pas_ok N K X q X1 f A B t0 S Rk A0 E1 ltac:(lra) D) as [T1 D1]. rewrite <- Rplus_assoc. apply (IH X1 X' f A B); auto. lra. lra. intros r Hr. apply Pl. now right. Qed.
(* encadrements *)
Definition c00 (l:list(list BigZ.t)) : BigZ.t := nth 0 (nth 0 l []) 0%bigZ.
Lemma er_b l : iz (c00 l)+Rabs (iz (c00 l))-iz (n1 l)<=er2 l<=iz (n1 l)+iz (c00 l)-Rabs (iz (c00 l)).
Proof. unfold c00. destruct l as [|r l]. cbn [nth ModRing.er2]. change (iz 0%bigZ) with 0. change (iz (n1 [])) with 0. rewrite Rabs_R0. lra. cbn [nth]. change (n1 (r::l)) with (nr1 r+n1 l)%bigZ. rewrite BigZ.spec_add,plus_IZR. cbn [ModRing.er2].
 pose proof (n1_ok a b Ha Hb l) as [N _]. pose proof (mb a _ _ Ha N) as N'. apply Rabs_le_between in N'. destruct r as [|c r]. cbn [nth ModRing.er1]. change (iz 0%bigZ) with 0. change (iz (nr1 [])) with 0. rewrite Rabs_R0. lra.
 cbn [nth ModRing.er1]. change (nr1 (c::r)) with (BigZ.abs c+nr1 r)%bigZ. rewrite BigZ.spec_add,plus_IZR,BigZ.spec_abs,abs_IZR. pose proof (nr1_ok b Hb r) as [M _]. pose proof (mb b _ _ Hb M) as M'. apply Rabs_le_between in M'. lra. Qed.
Lemma min_ok x m : in0 x m -> iz (minm m)/u1<=x<=iz (maxm m)/u1.
Proof. intro H. unfold in0 in H. apply Rabs_le_between in H. pose proof (er_b (pc m)) as K. pose proof (u10 P P0) as U.
 assert (E1: iz (minm m) = iz (c00 (pc m))+Rabs (iz (c00 (pc m)))-iz (n1 (pc m))-iz (pe m)) by (unfold minm; cbv zeta; now rewrite !BigZ.spec_sub,!BigZ.spec_add,!BigZ.spec_abs,!minus_IZR,!plus_IZR,!abs_IZR).
 assert (E2: iz (maxm m) = iz (n1 (pc m))+iz (c00 (pc m))-Rabs (iz (c00 (pc m)))+iz (pe m)) by (unfold maxm; cbv zeta; now rewrite !BigZ.spec_add,!BigZ.spec_sub,!BigZ.spec_add,!BigZ.spec_abs,!plus_IZR,!minus_IZR,!plus_IZR,!abs_IZR).
 rewrite E1,E2. clear E1 E2. set (e := er2 (pc m)) in *. set (q := iz (c00 (pc m))) in *. set (n := iz (n1 (pc m))) in *. set (d := iz (pe m)) in *. set (v := u1) in *. clearbody e q n d v. split; apply Rmult_le_reg_r with v; auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l,Rmult_1_r by (apply Rgt_not_eq; exact U); lra. Qed.
End AB.
