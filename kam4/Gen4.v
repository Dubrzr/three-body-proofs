(* L'algebre des boules a entiers exacts pour le moteur generique. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3. Import ListNotations. Open Scope R_scope.
Notation nn := BigN.to_Z.
Section B.
Variables P Sc : BigZ.t. Variable Pn : BigN.t.
Section Code. Local Open Scope bigZ_scope.
Definition moins x y := mk Sc (bm x-bm y) (be x+be y).
Definition fab (c:Z) x := let c := BigZ.of_Z c in mk Sc (c*bm x) (BigZ.abs c*be x).
Definition nor (x:bo) : BigN.t := BigZ.to_N (BigZ.abs (bm x)+be x).
Definition b0 := Bo 0 0 0.
Definition nxb (a b1:BigZ.t) (n:nat) x := lin Sc a b1 1 x (BigZ.of_Z (Z.of_nat (S n))).
Definition hst (sn sb:BigZ.t) (acc c:bo) := mk Sc (BigZ.shiftr (bm acc*sn) sb+bm c) (BigZ.shiftr (be acc*sn) sb+2+be c).
Fixpoint horb (sn sb:BigZ.t) (l:list bo) (acc:bo) := match l with c::l => horb sn sb l (hst sn sb acc c) | [] => acc end.
Definition valb (sn sb:BigZ.t) (l:list bo) (w:BigN.t) := let r := horb sn sb l b0 in mk Sc (bm r) (be r+BigZ.Pos w).
End Code.
Section CodeN. Local Open Scope bigN_scope.
Definition umu a b := BigN.succ (BigN.shiftr (a*b) Pn).
Definition ufa (c:Z) a := BigN.of_N (Z.abs_N c)*a.
Definition unx (a b1:BigN.t) (n:nat) x := BigN.succ (x*a/(BigN.shiftl (BigN.of_N (N.of_nat (S n))) b1)).
End CodeN.
Hypothesis HS : (zz Sc = zz P-24)%Z. Hypothesis HP : (40 <= zz P)%Z. Hypothesis HN : nn Pn = zz P.
Notation inb := (inb P Sc). Notation u1 := (Num.un P).
Definition vu (z:BigN.t) := IZR (nn z)/u1.
Lemma u1p : 0<u1. Proof. now apply un0. Qed.
Lemma nnp z : (0<=nn z)%Z. Proof. apply BigN.spec_pos. Qed.
Lemma v_pos a : 0<=vu a. Proof. unfold vu. apply Rmult_le_pos. apply IZR_le,nnp. apply Rlt_le,Rinv_0_lt_compat,u1p. Qed.
Lemma v_0 : vu 0%bigN = 0. Proof. unfold vu. change (nn 0%bigN) with 0%Z. unfold Rdiv. ring. Qed.
Lemma v_ad a b : vu a+vu b<=vu (BigN.add a b). Proof. unfold vu. rewrite BigN.spec_add,plus_IZR. unfold Rdiv. lra. Qed.
Lemma v_le a b : BigN.leb a b = true -> vu a<=vu b. Proof. rewrite BigN.spec_leb. intro H. apply Z.leb_le in H. unfold vu. apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat,u1p. now apply IZR_le. Qed.
Lemma v_mu a b : vu a*vu b<=vu (umu a b).
Proof. unfold vu,umu. rewrite BigN.spec_succ,BigN.spec_shiftr,BigN.spec_mul,HN. pose proof (succ_div (nn a*nn b) (zz P) ltac:(lia)) as K. fold (Num.un P) in K. rewrite mult_IZR in K. pose proof u1p as U. change (Z.succ ?x) with (x+1)%Z in *. unfold Z.succ in K.
 replace (IZR (nn a)/u1*(IZR (nn b)/u1)) with (IZR (nn a)*IZR (nn b)/u1/u1) by (field; lra). apply Rmult_le_compat_r; auto. apply Rlt_le,Rinv_0_lt_compat; auto. Qed.
Lemma v_fa c a : Rabs (IZR c)*vu a<=vu (ufa c a).
Proof. unfold vu,ufa. rewrite BigN.spec_mul,BigN.spec_of_N,N2Z.inj_abs_N,mult_IZR,abs_IZR. unfold Rdiv. rewrite Rmult_assoc. lra. Qed.
Lemma i_ad x y a b : inb x a -> inb y b -> inb (x+y) (plus Sc a b). Proof. apply plus_ok; auto. Qed.
Lemma i_su x y a b : inb x a -> inb y b -> inb (x-y) (moins a b).
Proof. intros [H _] [K _]. unfold moins. apply mk_ok; auto. rewrite BigZ.spec_sub,BigZ.spec_add,minus_IZR,plus_IZR. replace ((x-y)*u1-(IZR (zz (bm a))-IZR (zz (bm b)))) with ((x*u1-IZR (zz (bm a)))-(y*u1-IZR (zz (bm b)))) by ring. unfold Rminus at 1. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. Qed.
Lemma i_fa c x a : inb x a -> inb (IZR c*x) (fab c a).
Proof. intros [H _]. unfold fab. apply mk_ok; auto. rewrite !BigZ.spec_mul,BigZ.spec_abs,BigZ.spec_of_Z,!mult_IZR,abs_IZR. replace (IZR c*x*u1-IZR c*IZR (zz (bm a))) with (IZR c*(x*u1-IZR (zz (bm a)))) by ring. rewrite Rabs_mult. apply Rmult_le_compat_l; auto using Rabs_pos. Qed.
Lemma i_dot l l' a b : Forall2 inb l a -> Forall2 inb l' b -> inb (Gen3.sp l l') (dot P Sc a b).
Proof. intros H K. replace (Gen3.sp l l') with (Num.sp l l'). now apply dot_ok. clear. revert l'. induction l as [|x l IH]; intros [|y l']; simpl; auto; now rewrite IH. Qed.
Lemma i_0 : inb 0 b0. Proof. split; cbn [bm be ba b0]. change (zz 0%bigZ) with 0%Z. replace (0*u1-0) with 0 by ring. rewrite Rabs_R0. lra. change (zz 0%bigZ) with 0%Z. simpl Z.abs. lra. Qed.
Lemma i_no x a : inb x a -> Rabs x<=vu (nor a).
Proof. intros [H _]. pose proof u1p as U. unfold vu,nor. set (z := (BigZ.abs (bm a)+be a)%bigZ). assert (E0: 0<=IZR (zz (be a))) by (eapply Rle_trans; [apply Rabs_pos|exact H]).
 assert (E: IZR (nn (BigZ.to_N z)) = IZR (zz z)). { f_equal. assert (Z0: (0<=zz z)%Z). { unfold z. rewrite BigZ.spec_add,BigZ.spec_abs. apply le_IZR in E0. lia. } clearbody z. destruct z as [n|n]; cbn [BigZ.to_N]. reflexivity. change (zz (BigZ.Neg n)) with (-nn n)%Z in *. pose proof (nnp n). lia. }
 rewrite E. apply Rmult_le_reg_r with u1; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. unfold z. rewrite BigZ.spec_add,BigZ.spec_abs,plus_IZR,abs_IZR.
 assert (A: Rabs x*u1 = Rabs (x*u1)) by (rewrite Rabs_mult,(Rabs_right u1) by lra; ring). rewrite A. set (m := IZR (zz (bm a))) in *. replace (x*u1) with ((x*u1-m)+m) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
(* pas de temps h = a/2^b *)
Section Pas.
Variables a b1 : BigZ.t. Variables an bn : BigN.t.
Hypotheses (Ha:(0<=zz a)%Z)(Hb:(0<=zz b1)%Z)(Han:nn an = zz a)(Hbn:nn bn = zz b1).
Definition hh := IZR (zz a)/IZR (2^zz b1).
Lemma hh0 : 0<=hh. Proof. unfold hh. apply Rmult_le_pos. now apply IZR_le. apply Rlt_le,Rinv_0_lt_compat,IZR_lt,Z.pow_pos_nonneg; lia. Qed.
Lemma zS n : IZR (Z.of_nat (S n)) = INR (S n). Proof. now rewrite <- INR_IZR_INZ. Qed.
Lemma i_nx n x c : inb x c -> inb (hh*x/INR (S n)) (nxb a b1 n c).
Proof. intro H. unfold nxb,hh. rewrite <- zS. replace (IZR (zz a)/IZR (2^zz b1)*x/IZR (Z.of_nat (S n))) with (IZR (zz a)/IZR (2^zz b1)*(IZR (zz 1%bigZ)*x)/IZR (zz (BigZ.of_Z (Z.of_nat (S n))))). apply lin_ok; auto. rewrite BigZ.spec_of_Z. lia.
 rewrite BigZ.spec_of_Z. change (zz 1%bigZ) with 1%Z. unfold Rdiv. ring. Qed.
Lemma v_nx n c : hh*vu c/INR (S n)<=vu (unx an bn n c).
Proof. pose proof u1p as U. unfold vu,unx,hh. rewrite BigN.spec_succ,BigN.spec_div,BigN.spec_mul,BigN.spec_shiftl,BigN.spec_of_N,Han,Hbn,Z.shiftl_mul_pow2 by auto. rewrite nat_N_Z,<- zS.
 assert (D: (0<Z.of_nat (S n)*2^zz b1)%Z) by (apply Z.mul_pos_pos; [lia|apply Z.pow_pos_nonneg; lia]). pose proof (div_bas (nn c*zz a) _ D) as [_ K]. rewrite !mult_IZR in K. unfold Z.succ. rewrite plus_IZR.
 assert (I1: 0<IZR (Z.of_nat (S n))) by (apply IZR_lt; lia). assert (I2: 0<IZR (2^zz b1)) by (apply IZR_lt,Z.pow_pos_nonneg; lia).
 replace (IZR (zz a)/IZR (2^zz b1)*(IZR (nn c)/u1)/IZR (Z.of_nat (S n))) with (IZR (nn c)*IZR (zz a)/(IZR (Z.of_nat (S n))*IZR (2^zz b1))/u1) by (field; repeat split; lra). apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat; auto. lra. Qed.
End Pas.
(* valeur en s = sn/2^sb *)
Section Val.
Variables sn sb : BigZ.t. Hypotheses (Hs:(0<=zz sn)%Z)(Hsb:(0<=zz sb)%Z).
Definition sg := IZR (zz sn)/IZR (2^zz sb).
Lemma hst_ok x y a c : inb x a -> inb y c -> inb (x*sg+y) (hst sn sb a c).
Proof. intros [H _] [K _]. unfold hst. apply mk_ok; auto. rewrite !BigZ.spec_add,!BigZ.spec_shiftr,!BigZ.spec_mul,!plus_IZR. change (zz 2%bigZ) with 2%Z. rewrite !Z.shiftr_div_pow2 by auto. set (D := (2^zz sb)%Z). assert (D0: (0<D)%Z) by (apply Z.pow_pos_nonneg; lia).
 assert (Q: Rabs (x*sg*u1-IZR (zz (bm a)*zz sn/D))<=IZR (zz (be a)*zz sn/D+2)). { apply quot; auto. unfold sg. fold D. assert (0<IZR D) by now apply IZR_lt. rewrite !mult_IZR. replace (x*(IZR (zz sn)/IZR D)*u1*IZR D-IZR (zz (bm a))*IZR (zz sn)) with ((x*u1-IZR (zz (bm a)))*IZR (zz sn)) by (field; lra). rewrite Rabs_mult,(Rabs_right (IZR (zz sn))) by (apply Rle_ge; now apply IZR_le). apply Rmult_le_compat_r; auto. now apply IZR_le. }
 rewrite plus_IZR in Q. replace ((x*sg+y)*u1-(IZR (zz (bm a)*zz sn/D)+IZR (zz (bm c)))) with ((x*sg*u1-IZR (zz (bm a)*zz sn/D))+(y*u1-IZR (zz (bm c)))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Fixpoint horR (l:list R) (x:R) := match l with c::l => horR l (x*sg+c) | [] => x end.
Lemma horb_ok l : forall a x y, Forall2 inb l a -> inb x y -> inb (horR l x) (horb sn sb a y).
Proof. induction l as [|c l IH]; intros a x y H K; inversion H; subst; simpl; auto. apply IH; auto. now apply hst_ok. Qed.
Lemma horR_app l l' x : horR (l++l') x = horR l' (horR l x). Proof. revert x. induction l; intro; simpl; auto. Qed.
Lemma horR_som f n : horR (rev (map f (seq 0 (S n)))) 0 = sum_f_R0 (fun k => f k*sg^k) n.
Proof. assert (G: forall n x, horR (rev (map f (seq 0 (S n)))) x = x*sg^S n+sum_f_R0 (fun k => f k*sg^k) n).
 { clear n. induction n as [|n IH]; intro x. simpl. ring. rewrite seq_S,map_app,rev_app_distr. change (horR (rev (map f (seq 0 (S n)))) (x*sg+f (S n)) = x*sg^S (S n)+sum_f_R0 (fun k => f k*sg^k) (S n)). rewrite IH,tech5. simpl. ring. }
 rewrite G. ring. Qed.
Lemma valb_ok f n l w y : Forall2 inb (map f (seq 0 (S n))) l -> Rabs (y-sum_f_R0 (fun k => f k*sg^k) n)<=vu w -> inb y (valb sn sb (rev l) w).
Proof. intros H K. unfold valb. apply F2_rev in H. pose proof (horb_ok _ _ 0 b0 H i_0) as Q. rewrite horR_som in Q. destruct Q as [Q _]. apply mk_ok; auto. rewrite BigZ.spec_add,plus_IZR. pose proof u1p as U. set (r := horb sn sb (rev l) b0) in *. set (v := sum_f_R0 (fun k => f k*sg^k) n) in *.
 replace (y*u1-IZR (zz (bm r))) with ((v*u1-IZR (zz (bm r)))+(y-v)*u1) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. rewrite Rabs_mult,(Rabs_right u1) by lra. change (zz (BigZ.Pos w)) with (nn w). unfold vu in K. apply Rmult_le_compat_r with (r := u1) in K; [|lra]. unfold Rdiv in K. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in K by lra. exact K. Qed.
End Val.
End B.
