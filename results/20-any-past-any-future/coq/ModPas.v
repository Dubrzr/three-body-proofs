(* Un pas du calcul sur les modeles : justesse. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog6 ModCode PasCode2 ModRing ModRing2. Import ListNotations. Open Scope R_scope.
Definition HH (h:BigZ.t) := iz h/IZR (2^48). Definition sig := 31/32. Definition TT h := sig*HH h.
Definition oo (outs:list nat) := fun i => nth i outs 0%nat. Notation os := (oo o_iso).
Lemma HH0 h : (0<zz h)%Z -> 0<HH h. Proof. intro H. unfold HH. apply Rmult_lt_0_compat. now apply IZR_lt. apply Rinv_0_lt_compat,IZR_lt. lia. Qed.
Lemma TT0 h : (0<zz h)%Z -> 0<TT h /\ TT h<HH h. Proof. intro H. pose proof (HH0 h H). unfold TT,sig. lra. Qed.
Lemma P0 : (0<=zz P)%Z. Proof. vm_compute. discriminate. Qed. Lemma P40 : (40<=zz P)%Z. Proof. vm_compute. discriminate. Qed.
Lemma PnP : nn Pn = zz P. Proof. reflexivity. Qed.
Lemma ok_is : okpb 8 p_iso = true /\ length o_iso = 8%nat /\ forallb (fun o => Nat.ltb o (length p_iso+8)) o_iso = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma op_is : okp 8 p_iso. Proof. apply okpb_ok,ok_is. Qed.
Lemma oo_is i : (i<8)%nat -> (os i<length p_iso+8)%nat. Proof. intro Hi. destruct ok_is as [_ [Lo Oo]]. rewrite forallb_forall in Oo. apply Nat.ltb_lt,Oo,nth_In. lia. Qed.
Lemma toN_ok c : (0<=zz c)%Z -> nn (BigZ.to_N c) = zz c. Proof. intro H. destruct c as [n|n]; cbn [BigZ.to_N]. reflexivity. change (zz (BigZ.Neg n)) with (-nn n)%Z in *. pose proof (nnp n). lia. Qed.
Section AB.
Variables a b : R. Hypotheses (Ha:Rabs a<=1)(Hb:Rabs b<=1). Variable L:nat.
Section W.
Variable w:BigZ.t. Hypothesis Hw : (0<=zz w)%Z. Notation inm := (inm P w a b). Notation u1 := (Num.un P). Notation er2 := (er2 a b).
Theorem runm_ok N K h X V (x0:env R) : (0<zz h)%Z -> length X = 8%nat -> (forall i s, (i<8)%nat -> inm (x0 i s) (nth i X m0)) -> runm L w N K h X = Some V ->
 bde 8 (coef 8 p_iso os (HH h) x0) /\ length V = 8%nat /\ forall i s, (i<8)%nat -> inm (Y 8 p_iso os (HH h) x0 sig i s) (nth i V m0).
Proof. intros Hh LX HX. unfold runm. match goal with |- context[moteur ?T ?U ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 ?a13 ?a14 ?a15 ?a16 ?a17 ?a18] => destruct (moteur T U a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18) as [[V0 t]|] eqn:E end; [|discriminate].
 intro H. injection H as <-. assert (A0: (0<=zz h)%Z) by lia. assert (B0: (0<=zz 48%bigZ)%Z) by (vm_compute; discriminate).
 pose proof (moteur_ok mo BigN.t (mad w) (msu w) (mfa w) (mdot P w L) (mnx w h 48) mno m0 BigN.add (umu Pn) ufa 0%bigN (unx (BigZ.to_N h) 48%bigN) BigN.leb inm (vu P) (HH h)
  (Rlt_le _ _ (HH0 h Hh)) (m_ad P w Hw a b Ha Hb) (m_su P w Hw a b Ha Hb) (m_fa P w Hw a b Ha Hb) (m_dot P w L P0 Hw a b Ha Hb) (m_nx P w Hw a b Ha Hb h 48%bigZ A0 B0) (m_no P w P0 a b) (v_0 P) (v_ad P) (v_pos P P40) (v_mu P Pn P40 PnP) (v_fa P) (v_nx P P40 h 48%bigZ (BigZ.to_N h) 48%bigN B0 (toN_ok h A0) eq_refl) (v_le P P40)
  N p_iso o_iso 8 x0 op_is (proj1 (proj2 ok_is)) oo_is K X V0 t LX HX E) as [M1 [M2 [M3 [M4 M5]]]].
 split; [exact M5|]. split. rewrite map2_len; lia. intros i s Hi. rewrite (map2_nth _ V0 t (n0 mo) 0%bigN) by lia. destruct (M1 i s Hi) as [F1 F2]. rewrite F2.
 apply (m_val P w P0 Hw a b Ha Hb 31%bigZ 5%bigZ ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate) (coef 8 p_iso os (HH h) x0 i s) N). exact F1.
 replace (sg 31%bigZ 5%bigZ) with sig by (unfold sg,sig; change (zz 31%bigZ) with 31%Z; change (2^zz 5%bigZ)%Z with 32%Z; reflexivity). unfold Y. apply reste. apply M5; auto. intro M. apply M4; auto. unfold sig. rewrite Rabs_right; lra. Qed.
(* constantes, copies *)
Lemma m_cst c : inm (iz c/u1) (cste w c). Proof. apply m_mk; auto. cbn [ModRing.er2 ModRing.er1]. pose proof (u10 P P0) as U. replace (iz c/u1*u1-(iz c+b*0+a*0)) with 0 by (field; lra). rewrite Rabs_R0. apply Rle_refl. Qed.
Lemma m_un : inm 1 (cste w (Un P)). Proof. pose proof (m_cst (Un P)) as H. replace (iz (Un P)/u1) with 1 in H. exact H. unfold Un. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2 by exact P0. change (zz 1%bigZ) with 1%Z. rewrite Z.mul_1_l. unfold Num.un. field. apply Rgt_not_eq,(u10 P P0). Qed.
Lemma m_ren w' x m : ModRing.inm P w' a b x m -> inm x (ren w m). Proof. intros [H _]. apply m_mk; auto. Qed.
Definition propre (m:mo) := pe m = 0%bigZ /\ Rabs (er2 (pc m))<=iz (pn m) /\ W2 w (pc m)<=iz (pw m).
Lemma propre_in m : propre m -> inm (er2 (pc m)/u1) m. Proof. intros [E [H K]]. pose proof (u10 P P0) as U. split; auto. rewrite E. replace (er2 (pc m)/u1*u1-er2 (pc m)) with 0 by (field; lra). rewrite Rabs_R0. apply Rle_refl. Qed.
Lemma propre_mk c : propre (sans (mkm w c 0%bigZ)). Proof. split; [reflexivity|]. split; cbn [sans mkm pc pn pw]. apply n1_ok; auto. rewrite nw_ok by auto. lra. Qed.
Lemma propre_sans m : (exists c e, m = mkm w c e) -> propre (sans m). Proof. intros [c [e ->]]. apply (propre_mk c). Qed.
Lemma propre_newt n q : propre (newt P w L n q). Proof. unfold newt. cbv zeta. apply propre_sans. unfold mad. eauto. Qed.
Lemma propre_iter it n c : propre (Nat.iter it (newt P w L n) (cste w c)). Proof. destruct it as [|it]. apply (propre_mk [[c]]). apply propre_newt. Qed.
Lemma bas l : 2*iz (nth 0 (nth 0 l []) 0%bigZ)-iz (n1 l)<=er2 l.
Proof. destruct l as [|r l]. cbn [nth ModRing.er2]. change (iz 0%bigZ) with 0. change (iz (n1 [])) with 0. lra. cbn [nth]. change (n1 (r::l)) with (nr1 r+n1 l)%bigZ. rewrite BigZ.spec_add,plus_IZR. cbn [ModRing.er2].
 pose proof (n1_ok a b Ha Hb l) as [N _]. pose proof (mb a _ _ Ha N) as N'. apply Rabs_le_between in N'. destruct r as [|c r]. cbn [nth ModRing.er1]. change (iz 0%bigZ) with 0. change (iz (nr1 [])) with 0. lra.
 cbn [nth ModRing.er1]. change (nr1 (c::r)) with (BigZ.abs c+nr1 r)%bigZ. rewrite BigZ.spec_add,plus_IZR,BigZ.spec_abs,abs_IZR. pose proof (nr1_ok b Hb r) as [M _]. pose proof (mb b _ _ Hb M) as M'. apply Rabs_le_between in M'. pose proof (Rle_abs (iz c)). lra. Qed.
Lemma rac_inv y q : 0<y -> 0<q -> Rabs (1-q*q*y)<=1/2 -> Rabs (/sqrt y-q)<=q*Rabs (1-q*q*y).
Proof. intros Y0 Q0 H. set (d := 1-q*q*y) in *. pose proof (sqrt_lt_R0 y Y0) as S0. pose proof (sqrt_sqrt y (Rlt_le _ _ Y0)) as SS. set (s := sqrt y) in *. assert (T0: 0</s) by now apply Rinv_0_lt_compat. set (t := /s) in *. assert (T2: t*t*y = 1). { unfold t. rewrite <- SS. field. lra. }
 assert (E: q*q = t*t*(1-d)). { apply Rmult_eq_reg_r with y; [|lra]. replace (t*t*(1-d)*y) with ((t*t*y)*(1-d)) by ring. rewrite T2. unfold d. ring. } assert (D: -(1/2)<=d<=1/2) by (apply Rabs_le_between; auto).
 assert (Q1: t/2<=q) by (apply Rnot_lt_le; intro N; assert (q*q<t/2*(t/2)) by nra; nra). assert (F: (t-q)*(t+q) = t*t*d) by (replace ((t-q)*(t+q)) with (t*t-q*q) by ring; rewrite E; ring).
 apply Rmult_le_reg_r with (t+q). lra. replace (Rabs (t-q)*(t+q)) with (Rabs ((t-q)*(t+q))) by (rewrite Rabs_mult,(Rabs_right (t+q)) by lra; ring). rewrite F,Rabs_mult,(Rabs_right (t*t)) by nra. pose proof (Rabs_pos d). assert (t*t<=q*(t+q)) by nra. replace (q*Rabs d*(t+q)) with (q*(t+q)*Rabs d) by ring. now apply Rmult_le_compat_r. Qed.
Theorem m_isq it n y q : inm y n -> 0<y -> misq P w L it n = Some q -> inm (/sqrt y) q.
Proof. intros H Y0. unfold misq. cbv zeta. destruct (BigZ.ltb 0 (nth 0 (nth 0 (pc n) []) 0))%bigZ; [|discriminate]. match goal with |- context[Nat.iter it ?f ?z] => set (Q := Nat.iter it f z) end. set (r := msu w (cste w (Un P)) (mmul P w L (mmul P w L Q Q) n)). set (E := (pn r+pe r)%bigZ).
 destruct (BigZ.leb (2*E) (Un P) && BigZ.ltb 0 (2*nth 0 (nth 0 (pc Q) []) 0-n1 (pc Q)))%bigZ eqn:C; [|discriminate]. intro Z. injection Z as <-. apply andb_true_iff in C as [C1 C2].
 rewrite BigZ.spec_leb in C1. apply Z.leb_le,IZR_le in C1. rewrite BigZ.spec_ltb in C2. apply Z.ltb_lt,IZR_lt in C2. pose proof (u10 P P0) as U.
 assert (Pq: propre Q) by apply propre_iter. set (x := er2 (pc Q)/u1). pose proof (propre_in Q Pq) as Hx. fold x in Hx. pose proof (m_su P w Hw a b Ha Hb _ _ _ _ m_un (m_mul P w L P0 Hw a b Ha Hb _ _ _ _ (m_mul P w L P0 Hw a b Ha Hb _ _ _ _ Hx Hx)  H)) as Rr. fold r in Rr.
 assert (B: Rabs (1-x*x*y)*u1<=iz E). { destruct Rr as [R1 [R2 _]]. unfold E. rewrite BigZ.spec_add,plus_IZR. replace (Rabs (1-x*x*y)*u1) with (Rabs ((1-x*x*y)*u1)) by (rewrite Rabs_mult,(Rabs_right u1) by lra; ring). replace ((1-x*x*y)*u1) with (((1-x*x*y)*u1-er2 (pc r))+er2 (pc r)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
 assert (Eu: iz (Un P) = u1). { unfold Un. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2 by exact P0. change (zz 1%bigZ) with 1%Z. rewrite Z.mul_1_l. reflexivity. } rewrite Eu,BigZ.spec_mul,mult_IZR in C1. change (iz 2%bigZ) with 2 in C1.
 rewrite BigZ.spec_sub,BigZ.spec_mul,minus_IZR,mult_IZR in C2. change (iz 2%bigZ) with 2 in C2. change (iz 0%bigZ) with 0 in C2. pose proof (bas (pc Q)) as B0. assert (X0: 0<x) by (unfold x; apply Rmult_lt_0_compat; [exact (Rlt_le_trans _ _ _ C2 B0)|apply Rinv_0_lt_compat; exact U]).
 assert (D: Rabs (1-x*x*y)<=1/2). { apply Rmult_le_reg_r with u1; auto. lra. } pose proof (rac_inv y x Y0 X0 D) as K. destruct Pq as [Q1 [Q2 Q3]]. split; [|split; auto]. cbn [pc pe].
 replace (/sqrt y*u1-er2 (pc Q)) with ((/sqrt y-x)*u1) by (unfold x; assert (sqrt y<>0) by (apply Rgt_not_eq,sqrt_lt_R0; auto); assert (u1<>0) by lra; field; auto). rewrite Rabs_mult,(Rabs_right u1) by lra. pose proof (sh2 P (pn Q*E)%bigZ P0) as V. fold u1 in V. rewrite BigZ.spec_mul,mult_IZR in V. eapply Rle_trans; [|exact V].
 apply Rle_trans with (x*Rabs (1-x*x*y)*u1). apply Rmult_le_compat_r; lra. replace (x*Rabs (1-x*x*y)*u1) with (/u1*((x*u1)*(Rabs (1-x*x*y)*u1))) by (field; lra). apply Rmult_le_compat_l. apply Rlt_le,Rinv_0_lt_compat; auto. apply Rmult_le_compat; auto. apply Rmult_le_pos; lra. apply Rmult_le_pos; [apply Rabs_pos|lra].
 replace (x*u1) with (er2 (pc Q)) by (unfold x; field; lra). eapply Rle_trans; [apply Rle_abs|exact Q2]. Qed.
End W.
End AB.
