(* L'iteration de Newton : convergence plus que geometrique, et le tore invariant a la limite. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List ClassicalChoice. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat PasA PasB PasC. Import ListNotations. Open Scope R_scope.
Lemma lim_b {P:Type} {b:(P->R)->R->Prop} (A:calg b) (f:nat->P->R) (m:nat->R) M : (forall n, b (fun p => f (S n) p-f n p) (m n)) -> ser m M -> exists g:P->R, (forall p, is_lim_seq (fun n => f n p) (g p)) /\ b (fun p => g p-f 0%nat p) M.
Proof. intros H HM. assert (X: forall p, ser (fun n => f (S n) p-f n p) (Series (fun n => f (S n) p-f n p))). { intro p. destruct (ser_ex (fun n => f (S n) p-f n p) m M) as [v [Hv _]]; auto. intro n. apply (ca_abs _ A _ _ p (H n)). unfold ser in *. now rewrite (is_series_unique _ _ Hv). }
 exists (fun p => f 0%nat p+Series (fun n => f (S n) p-f n p)). split.
 - intro p. specialize (X p). set (v := Series (fun n => f (S n) p-f n p)) in *. unfold ser,is_series in X. change (is_lim_seq (sum_n (fun n => f (S n) p-f n p)) v) in X. apply is_lim_seq_incr_1. apply (is_lim_seq_ext (fun n => f 0%nat p+sum_n (fun n => f (S n) p-f n p) n)). { induction n as [|n IH]. rewrite sum_O. ring. rewrite sum_Sn. unfold plus; simpl. rewrite <- Rplus_assoc,IH. ring. } apply (is_lim_seq_plus' (fun _ => f 0%nat p)); auto. apply is_lim_seq_const.
 - apply (b_eq A (fun p => Series (fun n => f (S n) p-f n p))). intro p. ring. now apply (ca_ser _ A (fun n p => f (S n) p-f n p) m). Qed.
Lemma mop Y s x k m j : 0<=Y -> 0<=s -> 0<=x -> 0<=mo Y s x k m j. Proof. intros. unfold mo. apply Rmult_le_pos; [apply Rmult_le_pos|]; now apply pow_le. Qed.
Lemma mo_01 Y s x k : mo Y s x k 0 1 = Y^k*x. Proof. unfold mo. rewrite pow_O,pow_1. ring. Qed.
Lemma mo_11 Y s x k : mo Y s x k 1 1 = s*(Y^k*x). Proof. unfold mo. rewrite !pow_1. ring. Qed.
Lemma mo_02 Y s x k : mo Y s x k 0 2 = Y^k*(x*x). Proof. unfold mo. rewrite pow_O. cbn [pow]. ring. Qed.
Section I.
Context {L:Type} {cb:(L->R)->R->Prop}. Hypothesis C : calg cb.
Variables (om:L->R*R)(Gm:R)(tau:nat)(s:R).
Hypotheses (Ht:(1<=tau)%nat)(G0:0<=Gm)(HsD:forall k l, k<>(0,0)%Z -> sin (ph k (om l)/2)<>0)(Hc:forall k, k<>(0,0)%Z -> cb (ct om k) (Gm*nf k^tau)).
Hypotheses (Hs:0<s<=1).
Notation bd := (@bd L cb).
Variables (Ps:nat->nat->list mot)(rho a e:R)(W:nat->R).
Hypotheses (HW:forall j, ser (fun n => wps rho (Ps j n)) (W j))(e0:0<e)(ap:0<=a)(ar:a+2*e<=rho).
Variables (r0 Y0 B0 a0 x0:R)(S0:stt L).
Hypotheses (Hr0:0<r0<=1)(Y4:4<=Y0)(YB:0<=B0/\B0+1<=Y0)(Yr:20/r0<=Y0)(YK:(1+Gm)*(s*s)*(INR (fact tau)*(20/r0)^tau)<=Y0)(C1:forall j, /e*W j<=Y0)(C2:forall j, 2*(/e*/e)*W j<=Y0*s).
Definition z0 := (Y0*2^tau)^87*x0.
Hypotheses (Hx0:0<=x0)(Hz:z0<=1/2)(Ha0:0<=a0)(Haa:a0+2*(s*z0)<=a)(Hze:s*z0<=e)(G:good (cb:=cb) Ps om s r0 B0 a0 x0 S0).
Definition dn (n:nat) := r0/20*/2^n. Definition rn (n:nat) := r0*(1/2+/2*/2^n). Definition Yn (n:nat) := Y0*(2^tau)^n.
Fixpoint xn (n:nat) : R := match n with O => x0 | Datatypes.S n => mo (Yn n) s (xn n) 87 0 2 end.
Fixpoint Bn (n:nat) : R := match n with O => B0 | Datatypes.S n => Bn n+mo (Yn n) s (xn n) 45 0 1 end.
Fixpoint an (n:nat) : R := match n with O => a0 | Datatypes.S n => an n+mo (Yn n) s (xn n) 12 1 1 end.
Definition zn (n:nat) := Yn (Datatypes.S n)^87*xn n.
Lemma p2 n : 0</2^n<=1. Proof. assert (1<=2^n) by (apply pow_R1_Rle; lra). split. apply Rinv_0_lt_compat. lra. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. Qed.
Lemma L2 : 2<=2^tau. Proof. rewrite <- (pow_1 2) at 1. apply Rle_pow. lra. exact Ht. Qed.
Lemma Yn_S n : Yn (Datatypes.S n) = Yn n*2^tau. Proof. unfold Yn. cbn [pow]. ring. Qed.
Lemma Yn_ge n : Y0*2^n<=Yn n. Proof. unfold Yn. apply Rmult_le_compat_l. lra. apply pow_incr. pose proof L2. lra. Qed.
Lemma Yn0 n : Y0<=Yn n. Proof. pose proof (Yn_ge n). assert (1<=2^n) by (apply pow_R1_Rle; lra). assert (Y0*1<=Y0*2^n) by (apply Rmult_le_compat_l; lra). lra. Qed.
Lemma xn0 n : 0<=xn n. Proof. induction n as [|n IH]; cbn [xn]; auto. pose proof (Yn0 n). apply mop; lra. Qed.
Lemma zn_S n : zn (Datatypes.S n) = zn n*zn n.
Proof. unfold zn. cbn [xn]. rewrite mo_02,(Yn_S (Datatypes.S n)),(Yn_S n). set (y := Yn n). set (l := 2^tau). set (x := xn n). rewrite !Rpow_mult_distr. set (u := y^87). set (v := l^87). ring. Qed.
Lemma zn_b n : 0<=zn n<=z0*/2^n.
Proof. assert (z00: zn 0 = z0) by (unfold zn,z0,Yn; cbn [xn pow]; now rewrite Rmult_1_r). induction n as [|n IH]. rewrite z00. cbn. rewrite Rinv_1,Rmult_1_r. split; [|lra]. rewrite <- z00. unfold zn. apply Rmult_le_pos. apply pow_le. pose proof (Yn0 1). lra. apply xn0.
 rewrite zn_S. split. now apply Rmult_le_pos. destruct IH as [h1 h2]. pose proof (p2 n) as Q. assert (zn n<=1/2). { apply Rle_trans with (z0*/2^n); auto. assert (0<=z0). { apply Rmult_le_reg_r with (/2^n). lra. lra. } apply Rle_trans with (z0*1). apply Rmult_le_compat_l; lra. lra. }
 apply Rle_trans with (z0*/2^n*(1/2)). apply Rmult_le_compat; lra. cbn [pow]. rewrite Rinv_mult. lra. Qed.
Lemma Ypw n k : (k<=87)%nat -> Yn n^k<=Yn (Datatypes.S n)^87.
Proof. intro Hk. pose proof (Yn0 n). pose proof L2. apply Rle_trans with (Yn n^87). apply Rle_pow; [lra|exact Hk]. apply pow_incr. rewrite Yn_S. split. lra. rewrite <- (Rmult_1_r (Yn n)) at 1. apply Rmult_le_compat_l; lra. Qed.
Lemma mo45 n : 0<=mo (Yn n) s (xn n) 45 0 1<=zn n.
Proof. pose proof (Yn0 n). pose proof (xn0 n). split. apply mop; lra. rewrite mo_01. unfold zn. apply Rmult_le_compat_r; auto. apply Ypw. lia. Qed.
Lemma mo12 n : 0<=mo (Yn n) s (xn n) 12 1 1<=s*zn n.
Proof. pose proof (Yn0 n). pose proof (xn0 n). split. apply mop; lra. rewrite mo_11. apply Rmult_le_compat_l. lra. unfold zn. apply Rmult_le_compat_r; auto. apply Ypw. lia. Qed.
Lemma z00 : 0<=z0. Proof. unfold z0. apply Rmult_le_pos; auto. apply pow_le. pose proof L2. apply Rmult_le_pos; lra. Qed.
Lemma Bn_b n : B0<=Bn n<=B0+2*z0*(1-/2^n).
Proof. induction n as [|n IH]; cbn [Bn]. cbn. rewrite Rinv_1. lra. pose proof (mo45 n). pose proof (zn_b n). cbn [pow]. rewrite Rinv_mult. replace (2*z0*(1-/2*/2^n)) with (2*z0*(1-/2^n)+z0*/2^n) by (field; apply pow_nonzero; lra). lra. Qed.
Lemma an_b n : a0<=an n<=a0+2*(s*z0)*(1-/2^n).
Proof. induction n as [|n IH]; cbn [an]. cbn. rewrite Rinv_1. lra. pose proof (mo12 n) as Q1. pose proof (zn_b n) as Q2. assert (Q3: s*zn n<=s*(z0*/2^n)) by (apply Rmult_le_compat_l; lra). cbn [pow]. rewrite Rinv_mult. replace (2*(s*z0)*(1-/2*/2^n)) with (2*(s*z0)*(1-/2^n)+s*(z0*/2^n)) by (field; apply pow_nonzero; lra). lra. Qed.
Lemma dn0 n : 0<dn n<=1. Proof. unfold dn. pose proof (p2 n). assert (0<r0/20<=1) by lra. split. apply Rmult_lt_0_compat; lra. rewrite <- (Rmult_1_l 1). apply Rmult_le_compat; lra. Qed.
Lemma dn5 n : 5*dn n<=rn n. Proof. unfold dn,rn. pose proof (p2 n). assert (r0*/2^n<=r0*1) by (apply Rmult_le_compat_l; lra). assert (0<=r0*/2^n) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma rnS n : rn (Datatypes.S n) = rn n-5*dn n. Proof. unfold dn,rn. cbn [pow]. rewrite Rinv_mult. field. apply pow_nonzero. lra. Qed.
Lemma idn n : /dn n = 20/r0*2^n. Proof. unfold dn. field. split; [lra|apply pow_nonzero; lra]. Qed.
Lemma dnY n : /dn n<=Yn n. Proof. rewrite idn. eapply Rle_trans; [|apply Yn_ge]. apply Rmult_le_compat_r. apply pow_le. lra. exact Yr. Qed.
Lemma KdY n : Kd Gm tau (dn n)*(s*s)<=Yn n.
Proof. unfold Kd,Yn. replace (/dn n^tau) with ((20/r0)^tau*(2^tau)^n). 2:{ rewrite <- pow_inv,idn,Rpow_mult_distr. f_equal. rewrite <- !pow_mult. f_equal. lia. } replace ((1+Gm)*(INR (fact tau)*((20/r0)^tau*(2^tau)^n))*(s*s)) with ((1+Gm)*(s*s)*(INR (fact tau)*(20/r0)^tau)*(2^tau)^n) by ring. apply Rmult_le_compat_r; auto. apply pow_le. pose proof L2. lra. Qed.
Lemma xn1 n : xn n<=1.
Proof. pose proof (zn_b n) as [_ Q1]. pose proof (p2 n) as Q2. pose proof z00 as Q3. assert (Q4: zn n<=1). { apply Rle_trans with (z0*/2^n); auto. rewrite <- (Rmult_1_r 1). apply Rmult_le_compat; lra. } eapply Rle_trans; [|exact Q4]. unfold zn. rewrite <- (Rmult_1_l (xn n)) at 1. apply Rmult_le_compat_r. apply xn0. apply pow_R1_Rle. pose proof (Yn0 (Datatypes.S n)). lra. Qed.
Lemma rn0 n : r0/2<=rn n<=r0. Proof. unfold rn. pose proof (p2 n). assert (r0*/2^n<=r0*1) by (apply Rmult_le_compat_l; lra). assert (0<=r0*/2^n) by (apply Rmult_le_pos; lra). lra. Qed.
(* un pas, au rang n *)
Definition bon (n:nat) (S:stt L) := good (cb:=cb) Ps om s (rn n) (Bn n) (an n) (xn n) S.
Lemma etape n S : bon n S -> exists S', bon (Datatypes.S n) S' /\ forall i, (i<4)%nat -> bd (r0/2) (fun p => K0 S' i p-K0 S i p) (s*zn n) /\ bd (r0/2) (fun p => K1 S' i p-K1 S i p) (s*zn n).
Proof. intro H. pose proof (Yn0 n) as y0. pose proof (xn0 n) as x0'. pose proof (xn1 n) as x1. pose proof (dn0 n) as [dd0 dd1]. pose proof (Bn_b n) as [b1 b2]. pose proof (an_b n) as [a1 a2]. pose proof (an_b (Datatypes.S n)) as [_ a3]. cbn [an] in a3. pose proof (p2 n) as Q2. pose proof (p2 (Datatypes.S n)) as Q2'. pose proof z00 as z1. pose proof (mo12 n) as [m1 m2]. pose proof (zn_b n) as [w1 w2].
 assert (sz: 0<=s*z0) by (apply Rmult_le_pos; lra). assert (u1: 2*z0*(1-/2^n)<=1). { apply Rle_trans with (2*z0*1). apply Rmult_le_compat_l; lra. lra. } assert (u2: 2*(s*z0)*(1-/2^Datatypes.S n)<=2*(s*z0)). { rewrite <- (Rmult_1_r (2*(s*z0))) at 2. apply Rmult_le_compat_l; lra. }
 assert (u3: s*zn n<=s*z0). { apply Rmult_le_compat_l. lra. apply Rle_trans with (z0*/2^n); auto. rewrite <- (Rmult_1_r z0) at 2. apply Rmult_le_compat_l; lra. }
 destruct (pas C om Gm tau (Yn n) s (xn n) Ht G0 HsD Hc ltac:(lra) Hs ltac:(lra) Ps rho a e W HW e0 ap ar) with (r := rn n) (d := dn n) (B := Bn n) (a0 := an n) (S := S) as [S' [H1 H2]]; auto; try lra.
 - intro j. eapply Rle_trans; [apply C2|]. apply Rmult_le_compat_r; lra.
 - apply dn5. - apply dnY. - apply KdY.
 - exists S'. split. unfold bon. rewrite rnS. exact H1. intros i Hi. destruct (H2 i Hi) as [h1 h2]. assert (R5: 0<=r0/2<=rn n-5*dn n) by (rewrite <- rnS; pose proof (rn0 (Datatypes.S n)); lra).
   split; (eapply (b_le_ (cb:=cb)); [exact m2|]); now apply (bd_r C (rn n-5*dn n)). Qed.
Theorem suite : exists Sn:nat->stt L, Sn 0%nat = S0 /\ forall n, bon n (Sn n) /\ forall i, (i<4)%nat -> bd (r0/2) (fun p => K0 (Sn (Datatypes.S n)) i p-K0 (Sn n) i p) (s*zn n) /\ bd (r0/2) (fun p => K1 (Sn (Datatypes.S n)) i p-K1 (Sn n) i p) (s*zn n).
Proof. assert (X: forall nS:nat*stt L, exists S', bon (fst nS) (snd nS) -> bon (Datatypes.S (fst nS)) S' /\ forall i, (i<4)%nat -> bd (r0/2) (fun p => K0 S' i p-K0 (snd nS) i p) (s*zn (fst nS)) /\ bd (r0/2) (fun p => K1 S' i p-K1 (snd nS) i p) (s*zn (fst nS))).
 { intros [n S]. cbn [fst snd]. destruct (classic (bon n S)) as [H|H]. destruct (etape n S H) as [S' HS']. now exists S'. exists S. intro K. contradiction. }
 apply choice in X as [f Hf]. set (Sn := fix Sn (n:nat) : stt L := match n with O => S0 | Datatypes.S n => f (n,Sn n) end). assert (B: forall n, bon n (Sn n)). { induction n as [|n IH]. cbn [Sn]. unfold bon. replace (rn 0) with r0 by (unfold rn; cbn; field). exact G. cbn [Sn]. apply (Hf (n,Sn n)). exact IH. }
 exists Sn. split; auto. intro n. split; auto. apply (Hf (n,Sn n)). apply B. Qed.
End I.
