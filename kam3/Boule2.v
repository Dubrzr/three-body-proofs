(* Justesse des operations sur les boules et du lancement du moteur. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2. Import ListNotations. Open Scope R_scope.
Lemma HS : (zz Sc = zz P-24)%Z. Proof. reflexivity. Qed.
Lemma HP : (40 <= zz P)%Z. Proof. vm_compute. discriminate. Qed.
Lemma HN : nn Pn = zz P. Proof. reflexivity. Qed.
Lemma P0 : (0<=zz P)%Z. Proof. vm_compute. discriminate. Qed.
Lemma some_inj {A} (a b:A) : Some a = Some b -> a = b. Proof. congruence. Qed.
Global Opaque P Sc Pn.
Notation inb := (Num.inb P Sc). Notation u1 := (Num.un P). Notation u1p := (Gen4.u1p P HP).
Definition q (z:BigZ.t) := IZR (zz z)/u1.
Lemma q_u z : q z*u1 = IZR (zz z). Proof. unfold q. pose proof u1p. field. lra. Qed.
Lemma toN_ok a : (0<=zz a)%Z -> nn (BigZ.to_N a) = zz a.
Proof. intro H. destruct a as [n|n]; cbn [BigZ.to_N]. reflexivity. change (zz (BigZ.Neg n)) with (-nn n)%Z in *. pose proof (nnp n). lia. Qed.
Lemma mk_r x m e : Rabs (x-q m)<=q e -> inb x (mk Sc m e).
Proof. intro H. apply mk_ok; [exact HS|exact HP|]. pose proof u1p as U. replace (x*u1-IZR (zz m)) with ((x-q m)*u1) by (unfold q; field; lra). rewrite Rabs_mult,(Rabs_right u1) by lra. rewrite <- q_u. apply Rmult_le_compat_r; lra. Qed.
Lemma inb_r x b : inb x b -> Rabs (x-q (bm b))<=q (be b).
Proof. intros [H _]. pose proof u1p as U. unfold q. apply Rmult_le_reg_r with u1; auto. unfold Rdiv at 2. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. replace (Rabs (x-IZR (zz (bm b))/u1)*u1) with (Rabs (x*u1-IZR (zz (bm b)))); auto. rewrite <- (Rabs_right u1) at 3 by lra. rewrite <- Rabs_mult. f_equal. field. lra. Qed.
Lemma be_pos x b : inb x b -> 0<=q (be b). Proof. intro H. eapply Rle_trans; [apply Rabs_pos|apply (inb_r _ _ H)]. Qed.
Lemma q_add a b : q (a+b)%bigZ = q a+q b. Proof. unfold q. rewrite BigZ.spec_add,plus_IZR. unfold Rdiv. ring. Qed.
Lemma q_abs a : q (BigZ.abs a) = Rabs (q a). Proof. unfold q,Rdiv. rewrite BigZ.spec_abs,abs_IZR,Rabs_mult. f_equal. rewrite Rabs_right. auto. apply Rle_ge,Rlt_le,Rinv_0_lt_compat,u1p. Qed.
Lemma q_0 : q 0%bigZ = 0. Proof. unfold q. change (zz 0%bigZ) with 0%Z. unfold Rdiv. ring. Qed.
Lemma q_le a b : (zz a<=zz b)%Z -> q a<=q b. Proof. intro H. unfold q. apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat,u1p. now apply IZR_le. Qed.
Lemma q_lt0 a : BigZ.ltb 0 a = true -> 0<q a /\ (0<zz a)%Z. Proof. rewrite BigZ.spec_ltb. change (zz 0%bigZ) with 0%Z. intro H. apply Z.ltb_lt in H. split; auto. unfold q. apply Rmult_lt_0_compat. now apply IZR_lt. apply Rinv_0_lt_compat,u1p. Qed.
Lemma ma_ok x b : inb x b -> Rabs x<=q (ma b).
Proof. intro H. apply inb_r in H. unfold ma. rewrite q_add,q_abs. replace x with ((x-q (bm b))+q (bm b)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma ex_ok m : inb (q m) (ex m). Proof. unfold ex. apply mk_r. rewrite q_0. replace (q m-q m) with 0 by ring. rewrite Rabs_R0. lra. Qed.
Lemma b_plus x y a b : inb x a -> inb y b -> inb (x+y) (plus Sc a b). Proof. apply i_ad; [exact HS|exact HP]. Qed.
Lemma b_moins x y a b : inb x a -> inb y b -> inb (x-y) (moins Sc a b). Proof. apply i_su; [exact HS|exact HP]. Qed.
Lemma b_mul x y a b : inb x a -> inb y b -> inb (x*y) (mul P Sc a b). Proof. apply mul_ok; [exact HS|exact HP]. Qed.
Lemma b_opp x a : inb x a -> inb (-x) (opp a). Proof. apply opp_ok. Qed.
Lemma b_dot l l' a b : Forall2 inb l a -> Forall2 inb l' b -> inb (Gen3.sp l l') (dot P Sc a b). Proof. apply i_dot; [exact HS|exact HP]. Qed.
Lemma shlP z : IZR (zz (BigZ.shiftl z P)) = IZR (zz z)*u1. Proof. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2,mult_IZR by exact P0. reflexivity. Qed.
Lemma q_div m l : (0<zz l)%Z -> q m/q l<=q (BigZ.shiftl m P/l+1)%bigZ.
Proof. intro L. pose proof u1p as U. assert (L0: 0<IZR (zz l)) by now apply IZR_lt. unfold q. rewrite BigZ.spec_add,BigZ.spec_div. change (zz 1%bigZ) with 1%Z. pose proof (div_bas (zz (BigZ.shiftl m P)) (zz l) L) as [_ K]. rewrite shlP in K. rewrite plus_IZR.
 replace (IZR (zz m)/u1/(IZR (zz l)/u1)) with (IZR (zz m)*u1/IZR (zz l)/u1) by (field; lra). apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat; auto. lra. Qed.
Lemma b_div x y a b c : inb x a -> inb y b -> divb a b = Some c -> inb (x/y) c /\ 0<y.
Proof. intros Ha Hb. unfold divb. cbv zeta. destruct (BigZ.ltb 0 (bm b-be b)%bigZ) eqn:E; [|discriminate]. intro H. apply some_inj in H. subst c. apply q_lt0 in E as [E L]. set (lo := (bm b-be b)%bigZ) in *. set (cc := (BigZ.shiftl (bm a) P/bm b)%bigZ).
 assert (Y0: q lo<=y). { apply inb_r in Hb. apply Rabs_le_between in Hb. unfold lo,q in *. rewrite BigZ.spec_sub,minus_IZR. unfold Rdiv in *. lra. } assert (y0: 0<y) by lra. split; [|exact y0].
 pose proof (b_moins _ _ _ _ Ha (b_mul _ _ _ _ (ex_ok cc) Hb)) as R. set (r := moins Sc a (mul P Sc (ex cc) b)) in *. apply mk_r. eapply Rle_trans; [|apply q_div; exact L]. replace (x/y-q cc) with ((x-q cc*y)*/y) by (field; lra).
 rewrite Rabs_mult,(Rabs_right (/y)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). apply Rmult_le_compat; try apply Rabs_pos. apply Rlt_le,Rinv_0_lt_compat; auto. apply (ma_ok _ _ R). apply Rinv_le_contravar; auto. Qed.
Lemma b_rac x a c : 0<=x -> inb x a -> racb a = Some c -> inb (sqrt x) c.
Proof. intros X0 Ha. unfold racb. cbv zeta. set (c0 := BigZ.sqrt (BigZ.shiftl (bm a) P)). destruct (BigZ.ltb 0 c0) eqn:E; [|discriminate]. intro H. apply some_inj in H. subst c. apply q_lt0 in E as [E L].
 pose proof (b_moins _ _ _ _ Ha (b_mul _ _ _ _ (ex_ok c0) (ex_ok c0))) as R. set (r := moins Sc a (mul P Sc (ex c0) (ex c0))) in *. apply mk_r. eapply Rle_trans; [|apply q_div; exact L]. pose proof (sqrt_pos x) as S0. pose proof (sqrt_sqrt x X0) as SS.
 replace (sqrt x-q c0) with ((x-q c0*q c0)*/(sqrt x+q c0)) by (rewrite <- SS at 1; field; lra). rewrite Rabs_mult,(Rabs_right (/(sqrt x+q c0))) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). apply Rmult_le_compat; try apply Rabs_pos. apply Rlt_le,Rinv_0_lt_compat; lra. apply (ma_ok _ _ R). apply Rinv_le_contravar; lra. Qed.
Lemma q_Un : q Un = 1. Proof. unfold q,Un. rewrite shlP. change (zz 1%bigZ) with 1%Z. pose proof u1p. field. lra. Qed.
Lemma b_uno : inb 1 uno. Proof. rewrite <- q_Un. apply ex_ok. Qed.
Lemma b_zero : inb 0 b0. Proof. apply i_0. Qed.
Lemma b_invr x y a b c : inb x a -> inb y b -> invr a b = Some c -> inb (/sqrt (x*x+y*y)) c /\ 0<x*x+y*y.
Proof. intros Ha Hb. unfold invr. destruct (racb _) as [r|] eqn:E; [|discriminate]. intro H. assert (N0: 0<=x*x+y*y) by nra. pose proof (b_rac _ _ _ N0 (b_plus _ _ _ _ (b_mul _ _ _ _ Ha Ha) (b_mul _ _ _ _ Hb Hb)) E) as R. destruct (b_div _ _ _ _ _ b_uno R H) as [D S0]. split. replace (/sqrt (x*x+y*y)) with (1/sqrt (x*x+y*y)) by (unfold Rdiv; ring). exact D.
 destruct (Rle_lt_or_eq_dec _ _ N0) as [L|L]; auto. rewrite <- L,sqrt_0 in S0. lra. Qed.
(* lancement *)
Definition HH (a:BigZ.t) := IZR (zz a)/IZR (2^48).
Definition sig := 31/32.
Definition oo (outs:list nat) := fun i => nth i outs 0%nat.
Lemma HH0 a : (0<zz a)%Z -> 0<HH a. Proof. intro H. unfold HH. apply Rmult_lt_0_compat. now apply IZR_lt. apply Rinv_0_lt_compat,IZR_lt. lia. Qed.
Theorem runb_ok p outs d N K a X V (x0:env R) : okpb d p = true -> length outs = d -> forallb (fun o => Nat.ltb o (length p+d)) outs = true -> (0<zz a)%Z -> length X = d -> (forall i s, (i<d)%nat -> inb (x0 i s) (nth i X b0)) ->
 runb p outs N K a 48 X = Some V -> let Y := Y d p (oo outs) (HH a) x0 in bde d (coef d p (oo outs) (HH a) x0) /\ length V = d /\ forall i s, (i<d)%nat -> inb (Y sig i s) (nth i V b0).
Proof. intros Op Lo Oo Ha LX HX. unfold runb. match goal with |- context[moteur ?T ?U ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 ?a13 ?a14 ?a15 ?a16 ?a17 ?a18] => destruct (moteur T U a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18) as [[V0 w]|] eqn:E end; [|discriminate].
 intro H. apply some_inj in H. subst V. apply okpb_ok in Op. assert (Oo': forall i, (i<d)%nat -> (nth i outs 0%nat<length p+d)%nat). { intros i Hi. rewrite forallb_forall in Oo. apply Nat.ltb_lt,Oo,nth_In. lia. }
 assert (A0: (0<=zz a)%Z) by lia. assert (B0: (0<=zz 48%bigZ)%Z) by (vm_compute; discriminate).
 pose proof (moteur_ok bo BigN.t (plus Sc) (moins Sc) (fab Sc) (dot P Sc) (nxb Sc a 48) nor b0 BigN.add (umu Pn) ufa 0%bigN (unx (BigZ.to_N a) (BigZ.to_N 48)) BigN.leb inb (vu P) (HH a)
  (Rlt_le _ _ (HH0 a Ha)) (i_ad P Sc HS HP) (i_su P Sc HS HP) (i_fa P Sc HS HP) (i_dot P Sc HS HP) (i_nx P Sc HS HP a 48%bigZ A0 B0) (i_no P Sc HP) (v_0 P) (v_ad P) (v_pos P HP) (v_mu P Pn HP HN) (v_fa P) (v_nx P HP a 48%bigZ (BigZ.to_N a) (BigZ.to_N 48) B0 (toN_ok a A0) (toN_ok 48%bigZ B0)) (v_le P HP)
  N p outs d x0 Op Lo Oo' K X V0 w LX HX E) as [M1 [M2 [M3 [M4 M5]]]].
 split; [exact M5|]. split. rewrite map2_len; lia. intros i s Hi. rewrite (map2_nth _ V0 w (n0 bo) 0%bigN) by lia. destruct (M1 i s Hi) as [F1 F2]. rewrite F2.
 apply (valb_ok P Sc HS HP 31%bigZ 5%bigZ ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate) (coef d p (oo outs) (HH a) x0 i s) N). exact F1.
 replace (sg 31%bigZ 5%bigZ) with sig by (unfold sg,sig; change (zz 31%bigZ) with 31%Z; change (2^zz 5%bigZ)%Z with 32%Z; reflexivity). unfold Y. apply reste. apply M5; auto. intro M. apply M4; auto. unfold sig. rewrite Rabs_right; lra. Qed.
