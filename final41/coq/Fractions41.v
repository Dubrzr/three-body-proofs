(* Resultat XLI. 1/(2 sin(y/2)) et sa derivee comme sommes alternees sur les images du cercle. Preuve elementaire par dedoublement de l'angle. *)
From Coq Require Import Reals Lra Lia Psatz Ratan AltSeries. From Coquelicot Require Import Coquelicot. Require Import Expo41 Ecarts41 Images41. Open Scope R_scope.
Definition ff y := /(2*sin (y/2)).
Definition fd y := -(cos (y/2)/(4*sin (y/2)^2)).
Definition g x := /(sin x)^2.
Lemma tcos t : 0<=t<=PI/2 -> t*cos t<=sin t.
Proof. intros [[H|<-] L]; [|rewrite sin_0; lra]. pose proof PI_RGT_0. destruct (MVT_gen (fun t=>sin t-t*cos t) 0 t (fun t=>t*sin t)) as [c [Hc E]]. intros u _. auto_derive. auto. ring. intros u _. apply derivable_continuous_pt. exists (u*sin u). apply is_derive_Reals. auto_derive. auto. ring.
 rewrite Rmin_left, Rmax_right in Hc by lra. rewrite sin_0 in E. assert (0<=sin c) by (apply sin_ge_0; lra). assert (0<=c*sin c*(t-0)) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). lra. Qed.
Lemma g_borne t : 0<t<=PI/2 -> /t^2<=g t<=/t^2+1.
Proof. intros H. pose proof PI_RGT_0. pose proof (sin_lt_x t ltac:(lra)) as a. pose proof (sin_gt_0 t ltac:(lra) ltac:(lra)) as b. pose proof (tcos t ltac:(lra)) as c. pose proof (cos_ge_0 t ltac:(lra) ltac:(lra)) as e. pose proof (sin2_cos2 t) as q. unfold Rsqr in q. unfold g. set (S0:=sin t) in *. set (C0:=cos t) in *.
 split. apply Rinv_le_contravar. apply pow_lt; auto. apply pow_incr. lra.
 assert (K: t^2<=S0^2*(1+t^2)). { assert ((t*C0)*(t*C0)<=S0*S0) by (apply Rmult_le_compat; try lra; apply Rmult_le_pos; lra). assert (E: t^2 = (t*C0)*(t*C0)+t^2*(S0*S0)) by (transitivity (t^2*(S0*S0+C0*C0)); [rewrite q|]; ring). rewrite E at 1. replace (S0^2*(1+t^2)) with (S0*S0+t^2*(S0*S0)) by ring. lra. }
 apply Rmult_le_reg_r with (S0^2*t^2). apply Rmult_lt_0_compat; apply pow_lt; lra. replace (/S0^2*(S0^2*t^2)) with (t^2) by (field; lra). replace ((/t^2+1)*(S0^2*t^2)) with (S0^2*(1+t^2)) by (field; lra). exact K. Qed.
Lemma g_double t : 0<t<PI/2 -> g (2*t) = /4*(g t+g (PI/2-t)).
Proof. intros H. pose proof PI_RGT_0. pose proof (sin_gt_0 t ltac:(lra) ltac:(lra)) as b. pose proof (cos_gt_0 t ltac:(lra) ltac:(lra)) as e. pose proof (sin2_cos2 t) as q. unfold Rsqr in q. unfold g. rewrite sin_shift, sin_2a. set (S0:=sin t) in *. set (C0:=cos t) in *.
 replace (/4*(/S0^2+/C0^2)) with ((S0*S0+C0*C0)*/(4*S0^2*C0^2)) by (field; lra). rewrite q. field. lra. Qed.
Lemma som_plage a n p : som a (n+p) = som a n+som (fun k=>a (n+k)%nat) p.
Proof. induction p as [|p IH]. rewrite Nat.add_0_r. simpl. ring. rewrite Nat.add_succ_r. simpl. rewrite IH. ring. Qed.
Lemma som_dec a n : som a (S n) = a O+som (fun k=>a (S k)) n.
Proof. induction n as [|n IH]. simpl. ring. change (som a (S (S n))) with (som a (S n)+a (S n)). rewrite IH. simpl. ring. Qed.
Lemma som_rev a n : som a n = som (fun k=>a (n-1-k)%nat) n.
Proof. induction n as [|n IH]. reflexivity. rewrite (som_dec (fun k=>a (S n-1-k)%nat)). cbn [som]. rewrite IH, Rplus_comm. f_equal. f_equal; lia. apply som_ext. intros k Hk. f_equal. lia. Qed.
Definition TA N x (k:nat) := (x+INR k*PI)/(2*INR N).
Definition TB N x (k:nat) := ((INR k+1)*PI-x)/(2*INR N).
Lemma T_bornes N x k : 0<x<PI -> (k<N)%nat -> 0<TA N x k<=PI/2 /\ 0<TB N x k<=PI/2.
Proof. intros H L. pose proof (pos_INR k). assert (n1: INR k+1<=INR N) by (rewrite <-S_INR; apply le_INR; lia). assert (n0: 0<INR N) by lra. assert (kp: 0<=INR k*PI) by (apply Rmult_le_pos; lra). assert (kq: (INR k+1)*PI<=INR N*PI) by (apply Rmult_le_compat_r; lra).
 unfold TA, TB. repeat split; try (apply Rdiv_lt_0_compat; lra); apply Rmult_le_reg_r with (2*INR N); try lra. replace ((x+INR k*PI)/(2*INR N)*(2*INR N)) with (x+INR k*PI) by (field; lra). lra. replace (((INR k+1)*PI-x)/(2*INR N)*(2*INR N)) with ((INR k+1)*PI-x) by (field; lra). lra. Qed.
Lemma dedouble x N : 0<x<PI -> (0<N)%nat -> som (fun k=>g (TA N x k)+g (TB N x k)) N = /4*som (fun k=>g (TA (2*N) x k)+g (TB (2*N) x k)) (2*N).
Proof. intros Hx HN. set (h:=fun k=>g (TA (2*N) x k)+g (TB (2*N) x k)). assert (n0: 0<INR N) by (apply lt_0_INR; lia).
 replace (som h (2*N)) with (som (fun k=>h k+h (2*N-1-k)%nat) N).
 2:{ assert (Z: som h (2*N) = som h N+som (fun k=>h (N+k)%nat) N) by (rewrite <-som_plage; f_equal; lia). rewrite som_plus, Z. f_equal. rewrite (som_rev (fun k=>h (N+k)%nat)). apply som_ext. intros k Hk. f_equal. lia. }
 rewrite <-som_scal. apply som_ext. intros k Hk. unfold h. destruct (T_bornes N x k Hx Hk) as [[a1 a2] [b1 b2]]. assert (n2: INR (2*N) = 2*INR N) by (rewrite mult_INR; simpl; ring).
 assert (r: INR (2*N-1-k) = 2*INR N-1-INR k) by (rewrite !minus_INR, n2 by lia; simpl; ring).
 assert (e1: TA N x k = 2*TA (2*N) x k) by (unfold TA; rewrite n2; field; lra). assert (e2: TB N x k = 2*TB (2*N) x k) by (unfold TB; rewrite n2; field; lra).
 assert (e3: TB (2*N) x (2*N-1-k) = PI/2-TA (2*N) x k) by (unfold TA, TB; rewrite r, n2; field; lra). assert (e4: TA (2*N) x (2*N-1-k) = PI/2-TB (2*N) x k) by (unfold TA, TB; rewrite r, n2; field; lra).
 rewrite e3, e4. pose proof PI_RGT_0. rewrite e1, e2, !g_double by lra. ring. Qed.
Lemma g_somme x m : 0<x<PI -> g x = /(4*INR (2^m)^2)*som (fun k=>g (TA (2^m) x k)+g (TB (2^m) x k)) (2^m).
Proof. intro Hx. induction m as [|m IH]. simpl. unfold TA, TB. simpl. replace x with (2*(x/2)) at 1 by field. rewrite g_double by lra. replace ((x+0*PI)/(2*1)) with (x/2) by field. replace (((0+1)*PI-x)/(2*1)) with (PI/2-x/2) by field. field.
 rewrite IH. assert (p: (0<2^m)%nat) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia). rewrite (dedouble x (2^m) Hx p). replace (2^S m)%nat with (2*2^m)%nat by (simpl; lia). assert (n0: 0<INR (2^m)) by (apply lt_0_INR; lia). replace (INR (2*2^m)) with (2*INR (2^m)) by (rewrite mult_INR; simpl; ring). field. lra. Qed.
Definition SS N x := som (fun k=>/(x+INR k*PI)^2+/((INR k+1)*PI-x)^2) N.
Lemma g_approx x m : 0<x<PI -> 0<=g x-SS (2^m) x<=/(2*INR (2^m)).
Proof. intro Hx. set (N:=(2^m)%nat). assert (p: (0<N)%nat) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia). assert (n0: 0<INR N) by (apply lt_0_INR; lia).
 rewrite (g_somme x m Hx). fold N. assert (n2: 0</(4*INR N^2)) by (apply Rinv_0_lt_compat; apply Rmult_lt_0_compat; [lra|apply pow_lt; auto]).
 assert (E: SS N x = /(4*INR N^2)*som (fun k=>/(TA N x k)^2+/(TB N x k)^2) N).
 { unfold SS. rewrite <-som_scal. apply som_ext. intros k Hk. destruct (T_bornes N x k Hx Hk) as [[a1 _] [b1 _]]. unfold TA, TB in *.
   assert (0<x+INR k*PI) by (apply Rmult_lt_reg_r with (/(2*INR N)); [apply Rinv_0_lt_compat; lra|]; rewrite Rmult_0_l; exact a1). assert (0<(INR k+1)*PI-x) by (apply Rmult_lt_reg_r with (/(2*INR N)); [apply Rinv_0_lt_compat; lra|]; rewrite Rmult_0_l; exact b1). field. repeat split; lra. }
 rewrite E, <-Rmult_minus_distr_l. set (S1:=som _ N). set (S2:=som (fun k=>/(TA N x k)^2+/(TB N x k)^2) N).
 assert (B: 0<=S1-S2<=2*INR N). { assert (A1: S2<=S1). { apply som_le. intros k Hk. destruct (T_bornes N x k Hx Hk) as [a b]. pose proof (g_borne _ a). pose proof (g_borne _ b). lra. }
   assert (A2: S1<=som (fun k=>(/(TA N x k)^2+/(TB N x k)^2)+2) N). { apply som_le. intros k Hk. destruct (T_bornes N x k Hx Hk) as [a b]. pose proof (g_borne _ a). pose proof (g_borne _ b). lra. } rewrite som_plus in A2. fold S2 in A2.
   assert (A3: forall n, som (fun _=>2) n = 2*INR n) by (induction n as [|n IH]; [simpl; ring|rewrite S_INR; simpl; rewrite IH; ring]). rewrite A3 in A2. lra. }
 split. apply Rmult_le_pos; lra. apply Rle_trans with (/(4*INR N^2)*(2*INR N)). apply Rmult_le_compat_l; lra. right. field. lra. Qed.
Lemma som_pairs a N : som a (2*N) = som (fun k=>a (2*k)%nat+a (S (2*k))) N.
Proof. induction N as [|N IH]. reflexivity. replace (2*S N)%nat with (S (S (2*N))) by lia. cbn [som]. rewrite IH. ring. Qed.
Lemma mu_pair k : (-1)^(2*k) = 1. Proof. rewrite pow_mult. replace ((-1)^2) with 1 by ring. apply pow1. Qed.
Lemma gM_pair N y : 0<y<2*PI -> gM (2*N) y = /16*(SS N (y/4+PI/2)-SS N (y/4)).
Proof. intro Hy. unfold gM. rewrite som_pairs. unfold SS. replace (/16*(som (fun k=>/(y/4+PI/2+INR k*PI)^2+/((INR k+1)*PI-(y/4+PI/2))^2) N-som (fun k=>/(y/4+INR k*PI)^2+/((INR k+1)*PI-y/4)^2) N)) with (/16*som (fun k=>/(y/4+PI/2+INR k*PI)^2+/((INR k+1)*PI-(y/4+PI/2))^2) N+(-/16)*som (fun k=>/(y/4+INR k*PI)^2+/((INR k+1)*PI-y/4)^2) N) by ring.
 rewrite <-!som_scal, <-som_plus. apply som_ext. intros k _. cbv beta. rewrite <-(tech_pow_Rmult (-1) (2*k)), !mu_pair. unfold uk, vk. rewrite S_INR, mult_INR. replace (INR 2) with 2 by (simpl; ring). pose proof PI_RGT_0. pose proof (pos_INR k). assert (0<=INR k*PI) by (apply Rmult_le_pos; lra). field. repeat split; lra. Qed.
Lemma fd_g y : 0<y<2*PI -> fd y = /16*(g (y/4+PI/2)-g (y/4)).
Proof. intro Hy. pose proof PI_RGT_0. unfold fd, g. replace (y/2) with (2*(y/4)) by field. set (z:=y/4). assert (Hz: 0<z<PI/2) by (unfold z; lra). replace (z+PI/2) with (PI/2+z) by ring. rewrite <-cos_sin, sin_2a, cos_2a. pose proof (sin_gt_0 z ltac:(lra) ltac:(lra)). pose proof (cos_gt_0 z ltac:(lra) ltac:(lra)). field. lra. Qed.
Lemma gM_approx m y : 0<y<2*PI -> Rabs (gM (S (2*2^m)) y-fd y)<=2/INR (2^m).
Proof. intro Hy. pose proof PI_RGT_0 as pi0. pose proof PI2_3_2 as pi1. unfold PI2 in pi1. set (N:=(2^m)%nat). assert (p: (0<N)%nat) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia). assert (n1: 1<=INR N) by (change 1 with (INR 1); apply le_INR; lia).
 change (gM (S (2*N)) y) with (gM (2*N) y+(-1)^(2*N)*(-(/(uk y (2*N))^2)+/(vk y (2*N))^2)). rewrite mu_pair, gM_pair, fd_g by auto.
 pose proof (g_approx (y/4) m ltac:(lra)) as A. pose proof (g_approx (y/4+PI/2) m ltac:(lra)) as B. fold N in A, B.
 assert (I2: /(2*INR N)<=/INR N) by (apply Rinv_le_contravar; lra). assert (Np: 0</INR N) by (apply Rinv_0_lt_compat; lra).
 assert (U: 0</(uk y (2*N))^2<=/INR N /\ 0</(vk y (2*N))^2<=/INR N).
 { assert (u1: INR N<=uk y (2*N)). { unfold uk. rewrite mult_INR. replace (INR 2) with 2 by (simpl; ring). assert (1*INR N<=(4*PI)*INR N) by (apply Rmult_le_compat_r; lra). lra. } assert (v1: INR N<=vk y (2*N)). { unfold vk. rewrite mult_INR. replace (INR 2) with 2 by (simpl; ring). assert (1*INR N<=(4*PI)*INR N) by (apply Rmult_le_compat_r; lra). lra. }
   assert (K: forall z, INR N<=z -> 0</z^2<=/INR N). { intros z Hz. split. apply Rinv_0_lt_compat. apply pow_lt. lra. apply Rinv_le_contravar. lra. replace (z^2) with (z*z) by ring. apply Rle_trans with (z*1). lra. apply Rmult_le_compat_l; lra. } split; now apply K. }
 unfold Rdiv. apply Rabs_le. lra. Qed.
Lemma der_fM M y : 0<y<2*PI -> is_derive (fM M) y (gM M y).
Proof. intro Hy. unfold fM, gM. apply (der_som (fun k y=>(-1)^k*(/uk y k+/vk y k)) (fun k y=>(-1)^k*(-(/(uk y k)^2)+/(vk y k)^2))). intros k _. pose proof (ukp y k ltac:(lra)) as U. pose proof (vkp y k ltac:(lra)) as V. unfold uk, vk in *. auto_derive. lra. field. lra. Qed.
Lemma der_ff y : 0<y<2*PI -> is_derive ff y (fd y).
Proof. intro Hy. unfold ff, fd. pose proof (sin_gt_0 (y/2) ltac:(lra) ltac:(lra)) as s. auto_derive. lra. replace (y*/2) with (y/2) by reflexivity. field. lra. Qed.
Lemma fM_pi N : (0<N)%nat -> 0<=fM (S (2*N)) PI-ff PI<=/INR N.
Proof. intro HN. pose proof PI_RGT_0 as pi0. pose proof PI2_3_2 as pi1. unfold PI2 in pi1. assert (n1: 1<=INR N) by (change 1 with (INR 1); apply le_INR; lia).
 assert (F: ff PI = /2) by (unfold ff; rewrite sin_PI2; f_equal; ring).
 assert (E: forall n, fM (S n) PI = 2/PI*sum_f_R0 (tg_alt PI_tg) n).
 { assert (T: forall k, (-1)^k*(/uk PI k+/vk PI k) = 2/PI*tg_alt PI_tg k). { intro k. unfold uk, vk, tg_alt, PI_tg. rewrite plus_INR, mult_INR. pose proof (pos_INR k). assert (0<=INR k*PI) by (apply Rmult_le_pos; lra). simpl (INR 2). simpl (INR 1). field. repeat split; lra. }
   intro n. induction n as [|n IH]. unfold fM. cbn [som sum_f_R0]. rewrite T. ring. change (fM (S (S n)) PI) with (fM (S n) PI+(-1)^(S n)*(/uk PI (S n)+/vk PI (S n))). rewrite IH, T. cbn [sum_f_R0]. ring. }
 rewrite E, F. pose proof (PI_ineq N) as [a b]. cbn [sum_f_R0] in a. set (S0:=sum_f_R0 (tg_alt PI_tg) (2*N)) in *. assert (c: tg_alt PI_tg (S (2*N)) = -/INR (2*S (2*N)+1)) by (unfold tg_alt, PI_tg; rewrite <-tech_pow_Rmult, mu_pair; ring). rewrite c in a.
 assert (h: /INR (2*S (2*N)+1)<=/INR N) by (apply Rinv_le_contravar; [lra|apply le_INR; lia]). assert (q: 2/PI*(PI/4) = /2) by (field; lra). assert (q0: 0<2/PI<=1). { split. apply Rdiv_lt_0_compat; lra. apply Rmult_le_reg_r with PI. auto. replace (2/PI*PI) with 2 by (field; lra). lra. }
 rewrite <-q, <-Rmult_minus_distr_l. split. apply Rmult_le_pos; lra. apply Rle_trans with (1*(S0-PI/4)). apply Rmult_le_compat_r; lra. lra. Qed.
Lemma fM_approx m y : 0<y<2*PI -> Rabs (fM (S (2*2^m)) y-ff y)<=9/INR (2^m).
Proof. intro Hy. pose proof PI_RGT_0 as pi0. pose proof PI_4 as pi4. set (N:=(2^m)%nat). assert (p: (0<N)%nat) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia). assert (n1: 1<=INR N) by (change 1 with (INR 1); apply le_INR; lia). assert (Np: 0</INR N) by (apply Rinv_0_lt_compat; lra).
 pose proof (fM_pi N p) as A. set (M:=S (2*N)) in *. set (D:=fun y=>fM M y-ff y). assert (Hd: forall u, 0<u<2*PI -> is_derive D u (gM M u-fd u)) by (intros u Hu; unfold D; apply (is_derive_minus (V:=R_NormedModule) (fM M) ff); [now apply der_fM|now apply der_ff]).
 destruct (MVT_gen D PI y (fun u=>gM M u-fd u)) as [c [Hc E]].
 intros u Hu. apply Hd. destruct (Rle_dec PI y); [rewrite Rmin_left, Rmax_right in Hu by lra|rewrite Rmin_right, Rmax_left in Hu by lra]; lra.
 intros u Hu. apply derivable_continuous_pt. exists (gM M u-fd u). apply is_derive_Reals, Hd. destruct (Rle_dec PI y); [rewrite Rmin_left, Rmax_right in Hu by lra|rewrite Rmin_right, Rmax_left in Hu by lra]; lra.
 assert (c2: 0<c<2*PI) by (destruct (Rle_dec PI y); [rewrite Rmin_left, Rmax_right in Hc by lra|rewrite Rmin_right, Rmax_left in Hc by lra]; lra). pose proof (gM_approx m c c2) as B. fold N M in B.
 assert (K: Rabs (D y-D PI)<=2/INR N*4). { rewrite E, Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos. exact B. apply Rabs_le. lra. }
 change (Rabs (D y)<=9/INR N). replace (D y) with ((D y-D PI)+D PI) by ring. eapply Rle_trans. apply Rabs_triang. assert (Rabs (D PI)<=/INR N) by (unfold D; rewrite Rabs_pos_eq; lra). unfold Rdiv in *. lra. Qed.
Theorem images : forall e, 0<e -> exists i, forall y, 0<y<2*PI -> Rabs (gM (S (2*i)) y-fd y)<=e /\ Rabs (fM (S (2*i)) y-ff y)<=e.
Proof. intros e He. destruct (archimed_cor1 (e/9) ltac:(lra)) as [n [Hn n0]]. exists (2^n)%nat. intros y Hy.
 assert (L: (n<=2^n)%nat) by (apply Nat.lt_le_incl, Nat.pow_gt_lin_r; lia). assert (nn: 0<INR n) by (apply lt_0_INR; lia). assert (I: /INR (2^n)<=/INR n) by (apply Rinv_le_contravar; [auto|now apply le_INR]).
 pose proof (gM_approx n y Hy). pose proof (fM_approx n y Hy). unfold Rdiv in *. lra. Qed.
