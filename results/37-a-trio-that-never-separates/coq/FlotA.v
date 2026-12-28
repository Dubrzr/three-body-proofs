(* Un champ polynomial depend analytiquement du depart : d'abord pour un temps court, puis le long d'un mouvement connu. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool ClassicalChoice. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5. Require Import Serie Alg Subst Subst2 An Germ. Import ListNotations. Open Scope R_scope.
Definition wk (k:nat) := /(INR (S k)*INR (S k)).
Lemma Sk k : 1<=INR (S k). Proof. rewrite S_INR. pose proof (pos_INR k). lra. Qed.
Lemma wk0 k : 0<wk k. Proof. unfold wk. pose proof (Sk k). apply Rinv_0_lt_compat,Rmult_lt_0_compat; lra. Qed.
Lemma wk_ser : exists S0, ser wk S0 /\ S0<=2.
Proof. set (a := fun k => /INR (S k)-/INR (S (S k))). assert (T: forall n, sum_f_R0 a n = 1-/INR (S (S n))). { induction n as [|n IH]. unfold a. cbn [sum_f_R0]. cbn [INR]. field. cbn [sum_f_R0]. rewrite IH. unfold a. ring. }
 assert (HA: ser a 1). { apply ser_eps. intros e He. destruct (INR_unbounded (/e)) as [N HN]. exists N. intros n Hn. rewrite T. replace (1-/INR (S (S n))-1) with (-/INR (S (S n))) by ring. rewrite Rabs_Ropp. pose proof (Sk (S n)) as S1. rewrite Rabs_right by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). apply Rinv_lt_cancel; auto. rewrite Rinv_inv. apply Rlt_le_trans with (INR N); auto. apply le_INR. lia. }
 destruct (ser_ex wk (fun k => 2*a k) (2*1)) as [s [s1 s2]]. { intro k. rewrite Rabs_right by (apply Rle_ge,Rlt_le,wk0). unfold wk,a. rewrite (S_INR (S k)). pose proof (Sk k) as q. set (x := INR (S k)) in *. replace (2*(/x-/(x+1))) with (2/(x*(x+1))) by (field; lra). apply Rmult_le_reg_r with (x*x*(x+1)). apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat|]; lra. replace (/(x*x)*(x*x*(x+1))) with (x+1) by (field; lra). replace (2/(x*(x+1))*(x*x*(x+1))) with (2*x) by (field; lra). lra. } now apply ser_scal. exists s. split; auto. pose proof (Rle_abs s). lra. Qed.
Lemma wk_conv n : sum_f_R0 (fun i => wk i*wk (n-i)%nat) n<=16*wk n.
Proof. (* l'un des deux indices depasse n/2 *) assert (Q: forall i, (i<=n)%nat -> wk i*wk (n-i)%nat<=4*wk n*(wk i+wk (n-i)%nat)). { intros i Hi. unfold wk. pose proof (Sk i) as a. pose proof (Sk (n-i)) as b. assert (E: INR (S n) = INR (S i)+INR (S (n-i))-1) by (rewrite !S_INR,minus_INR by auto; ring). set (x := INR (S i)) in *. set (y := INR (S (n-i))) in *. rewrite E. assert (xy: 1<=x*y) by nra.
   apply Rmult_le_reg_r with (x*x*(y*y)*((x+y-1)*(x+y-1))). repeat apply Rmult_lt_0_compat; lra. replace (/(x*x)*/(y*y)*(x*x*(y*y)*((x+y-1)*(x+y-1)))) with ((x+y-1)*(x+y-1)) by (field; lra). replace (4*/((x+y-1)*(x+y-1))*(/(x*x)+/(y*y))*(x*x*(y*y)*((x+y-1)*(x+y-1)))) with (4*(x*x+y*y)) by (field; lra). nra. }
 eapply Rle_trans; [apply sum_Rle; exact Q|]. rewrite (sum_eq _ (fun i => (wk i+wk (n-i)%nat)*(4*wk n))) by (intros; ring). rewrite <- scal_sum,plus_sum. destruct wk_ser as [s [s1 s2]].
 assert (H1: sum_f_R0 wk n<=2) by (eapply Rle_trans; [apply (ser_maj wk s n); auto; intro; apply Rlt_le,wk0|exact s2]). assert (H2: sum_f_R0 (fun i => wk (n-i)%nat) n = sum_f_R0 wk n). { symmetry. rewrite (sum_f_R0_triangle_aux n) || idtac. clear. assert (G: forall (f:nat->R) n, sum_f_R0 (fun i => f (n-i)%nat) n = sum_f_R0 f n). { intros f m. induction m as [|m IH]. reflexivity. rewrite decomp_sum by lia. cbn [pred]. replace (S m-0)%nat with (S m) by lia. rewrite (sum_eq _ (fun i => f (m-i)%nat)) by (intros; f_equal; lia). rewrite IH. cbn [sum_f_R0]. ring. } now rewrite G. }
 rewrite H2. pose proof (wk0 n). replace (16*wk n) with (4*wk n*4) by ring. apply Rmult_le_compat_l; lra. Qed.
(* bornes le long d'un programme *)
Definition mo1 (o:op) (M:R) := 2*M+match o with Fa c _ => Rabs (IZR c)*M | _ => 0 end+16*(M*M).
Fixpoint mjp (p:list op) (M:R) := match p with [] => M | o::p => mjp p (mo1 o M) end.
Lemma mo1_ge o M : 0<=M -> M<=mo1 o M. Proof. intro H. unfold mo1. assert (0<=match o with Fa c _ => Rabs (IZR c)*M | _ => 0 end) by (destruct o; try lra; apply Rmult_le_pos; auto; apply Rabs_pos). assert (0<=M*M) by now apply Rmult_le_pos. lra. Qed.
Lemma mjp_ge p : forall M, 0<=M -> M<=mjp p M. Proof. induction p as [|o p IH]; intros M H; cbn [mjp]. lra. pose proof (mo1_ge o M H). apply Rle_trans with (mo1 o M); auto. apply IH. lra. Qed.
Section C.
Context {Pt:Type} {b:(Pt->R)->R->Prop}. Hypothesis A : calg b.
Definition bw (n K:nat) (e:Pt->env (nat->R)) (M:R) := forall i s k, (i<n)%nat -> (k<=K)%nat -> b (fun q => e q i s k) (M*wk k).
Lemma b_som (f:nat->Pt->R) (m:nat->R) n : (forall i, (i<=n)%nat -> b (f i) (m i)) -> b (fun q => sum_f_R0 (fun i => f i q) n) (sum_f_R0 m n).
Proof. induction n as [|n IH]; intro H; cbn [sum_f_R0]. apply (b_eq A (f 0%nat)). auto. now apply H. apply (ca_add _ A (fun q => sum_f_R0 (fun i => f i q) n) (f (S n))). apply IH. intros. apply H. lia. now apply H. Qed.
Lemma b_conv (f g:Pt->nat->R) M n : 0<=M -> (forall k, (k<=n)%nat -> b (fun q => f q k) (M*wk k)) -> (forall k, (k<=n)%nat -> b (fun q => g q k) (M*wk k)) -> b (fun q => PS_mult (f q) (g q) n) (16*(M*M)*wk n).
Proof. intros M0 H K. unfold PS_mult. apply (b_le A _ (sum_f_R0 (fun i => M*wk i*(M*wk (n-i)%nat)) n)). { rewrite (sum_eq _ (fun i => wk i*wk (n-i)%nat*(M*M))) by (intros; ring). rewrite <- scal_sum. pose proof (wk_conv n). assert (0<=M*M) by now apply Rmult_le_pos. replace (16*(M*M)*wk n) with (M*M*(16*wk n)) by ring. now apply Rmult_le_compat_l. }
 apply (b_som (fun i q => f q i*g q (n-i)%nat) (fun i => M*wk i*(M*wk (n-i)%nat))). intros i Hi. apply (ca_mul _ A (fun q => f q i) (fun q => g q (n-i)%nat)). now apply H. apply K. lia. Qed.
Lemma bw_op n K e M o : 0<=M -> okop n o -> bw n K e M -> forall s k, (k<=K)%nat -> b (fun q => opS o (e q) s k) (mo1 o M*wk k).
Proof. intros M0 O H s k Hk. pose proof (wk0 k) as w0. assert (MM: 0<=M*M) by now apply Rmult_le_pos. assert (E: forall X Y, X<=Y -> X*wk k<=Y*wk k) by (intros; apply Rmult_le_compat_r; lra). unfold opS.
 destruct o as [i j|i j|i j|i j|i j|c i]; cbn [opA okop] in *; unfold mo1.
 - apply (b_le A _ (M*wk k+M*wk k)). replace (M*wk k+M*wk k) with (2*M*wk k) by ring. apply E. lra. apply (ca_add _ A (fun q => e q i s k) (fun q => e q j s k)); apply H; tauto.
 - apply (b_le A _ (M*wk k+M*wk k)). replace (M*wk k+M*wk k) with (2*M*wk k) by ring. apply E. lra. apply (b_sub A (fun q => e q i s k) (fun q => e q j s k)); apply H; tauto.
 - apply (b_le A _ (16*(M*M)*wk k)). apply E. lra. apply (b_conv (fun q => e q i s) (fun q => e q j s)); auto; intros; apply H; try tauto; lia.
 - apply (b_le A _ (16*(M*M)*wk k)). apply E. lra. apply (b_conv (fun q => e q i false) (fun q => e q j s)); auto; intros; apply H; try tauto; lia.
 - apply (b_le A _ (16*(M*M)*wk k)). apply E. lra. apply (b_conv (fun q => e q i s) (fun q => e q j true)); auto; intros; apply H; try tauto; lia.
 - apply (b_le A _ (Rabs (IZR c)*(M*wk k))). rewrite <- Rmult_assoc. apply E. lra. apply (b_scal A (IZR c) (fun q => e q i s k)). now apply H. Qed.
Lemma bw_ev p : forall n K e M, 0<=M -> okp n p -> bw n K e M -> bw (length p+n) K (fun q => evS p (e q)) (mjp p M).
Proof. induction p as [|o p IH]; intros n K e M M0 O H; cbn [mjp length]. exact H. destruct O as [O1 O2]. pose proof (mo1_ge o M M0) as G. replace (S (length p)+n)%nat with (length p+S n)%nat by lia.
 apply (IH (S n) K (fun q => cs (opS o (e q)) (e q)) (mo1 o M)); auto. lra. intros [|i] s k Hi Hk; cbn [cs]. now apply (bw_op n K). apply (b_le A _ (M*wk k)). apply Rmult_le_compat_r. apply Rlt_le,wk0. exact G. apply H; auto. lia. Qed.
End C.
Definition pasA (p:list op) (M:R) := M/(4*(mjp p M+1)).
Section Loc.
Variables (d:nat)(p:list op)(out:nat->nat)(M:R). Hypotheses (Op:okp d p)(Oo:forall i, (i<d)%nat -> (out i<length p+d)%nat)(M1:1<=M).
Notation h := (pasA p M).
Lemma mjp1 : M<=mjp p M. Proof. apply mjp_ge. lra. Qed.
Lemma pasA0 : 0<h. Proof. unfold pasA. pose proof mjp1. apply Rdiv_lt_0_compat; lra. Qed.
Context {Pt:Type} {b:(Pt->R)->R->Prop}. Hypothesis A : calg b.
Variable x0 : Pt -> env R. Hypothesis Hx : forall i s, (i<d)%nat -> b (fun q => x0 q i s) M.
Notation c q := (coef d p out h (x0 q)).
Lemma coef_b n : @bw Pt b d n (fun q => c q) M.
Proof. pose proof mjp1 as m1. pose proof pasA0 as h0. induction n as [|n IH]; intros i s k Hi Hk.
 - replace k with 0%nat by lia. unfold wk. cbn [INR]. replace (M*/(1*1)) with M by field. apply (b_eq A (fun q => x0 q i s)). intro q. symmetry. apply coef_0. now apply Hx.
 - destruct (Nat.eq_dec k (S n)) as [->|N]; [|apply IH; auto; lia]. apply (b_eq A (fun q => h/INR (S n)*evS p (c q) (out i) s n)). { intro q. rewrite coef_S by auto. unfold Rdiv. ring. }
   pose proof (bw_ev A p d n (fun q => c q) M ltac:(lra) Op IH (out i) s n (Oo i Hi) (le_n n)) as Q. pose proof (b_scal A (h/INR (S n)) _ _ Q) as Q2. eapply (b_le A); [|exact Q2]. pose proof (Sk n) as s1. rewrite Rabs_right by (apply Rle_ge,Rlt_le,Rdiv_lt_0_compat; lra).
   unfold wk. rewrite (S_INR (S n)). set (x := INR (S n)) in *. assert (H4: h*mjp p M<=M/4). { unfold pasA. apply Rmult_le_reg_r with (4*(mjp p M+1)). lra. replace (M/(4*(mjp p M+1))*mjp p M*(4*(mjp p M+1))) with (M*mjp p M) by (field; lra). replace (M/4*(4*(mjp p M+1))) with (M*(mjp p M+1)) by field. nra. }
   apply Rmult_le_reg_r with (x*(x*x)*((x+1)*(x+1))). repeat apply Rmult_lt_0_compat; lra. replace (h/x*(mjp p M*/(x*x))*(x*(x*x)*((x+1)*(x+1)))) with (h*mjp p M*((x+1)*(x+1))) by (field; lra). replace (M*/((x+1)*(x+1))*(x*(x*x)*((x+1)*(x+1)))) with (M*(x*(x*x))) by (field; lra).
   assert (X4: (x+1)*(x+1)<=4*(x*(x*x))) by nra. apply Rle_trans with (M/4*(4*(x*(x*x)))); [|right; field]. apply Rmult_le_compat; auto; try lra; nra. Qed.
Lemma coef_bd q : bde d (c q).
Proof. intros i s Hi. destruct wk_ser as [S0 [s1 s2]]. exists (M*S0). intro N. unfold Nf. apply Rle_trans with (sum_f_R0 (fun k => M*wk k) N). apply sum_Rle. intros k Hk. exact (ca_abs _ A _ _ q (coef_b N i s k Hi Hk)). apply (ser_maj (fun k => M*wk k)). intro k. pose proof (wk0 k). apply Rmult_le_pos; lra. now apply ser_scal. Qed.
Theorem flot_loc : exists z:Pt->R->env R, (forall q, sol d p out (z q) (-h) h) /\ (forall q, eqn d (z q 0) (x0 q)) /\ forall t i s, -h<t<h -> (i<d)%nat -> b (fun q => z q t i s) (2*M).
Proof. pose proof pasA0 as h0. exists (fun q t => Y d p out h (x0 q) (t/h)). split; [|split].
 - intro q. apply sol_Y; auto. apply coef_bd.
 - intros q i s Hi. replace (0/h) with 0 by (unfold Rdiv; ring). apply Y0.
 - intros t i s Ht Hi. destruct wk_ser as [S0 [s1 s2]]. assert (Hu: Rabs (t/h)<1). { unfold Rdiv. rewrite Rabs_mult,Rabs_inv,(Rabs_right h) by lra. apply Rmult_lt_reg_r with h; auto. rewrite Rmult_assoc,Rinv_l,Rmult_1_r,Rmult_1_l by lra. apply Rabs_def1; lra. }
   apply (b_le A _ (M*S0)). apply Rle_trans with (M*2); [apply Rmult_le_compat_l; lra|lra]. apply (ca_ser _ A (fun k q => c q i s k*(t/h)^k) (fun k => M*wk k)).
   + intro k. apply (b_le A _ (M*wk k*Rabs ((t/h)^k))). rewrite <- (Rmult_1_r (M*wk k)) at 2. apply Rmult_le_compat_l. pose proof (wk0 k). apply Rmult_le_pos; lra. rewrite <- RPow_abs. rewrite <- (pow1 k). apply pow_incr. split. apply Rabs_pos. lra. apply (ca_mul _ A (fun q => c q i s k) (fun _ => (t/h)^k)). apply (coef_b k i s k Hi (le_n k)). apply (ca_cst _ A).
   + now apply ser_scal.
   + intro q. unfold Y,PSeries,ser. apply Series_correct. apply (ex_series_ext (fun k => scal (pow_n (t/h) k) (c q i s k))). intro k. rewrite pow_n_pow. unfold scal; simpl. unfold mult; simpl. ring. apply (bd_cv (c q i s) (t/h)); auto. now apply coef_bd. Qed.
End Loc.
