(* Du temps du calcul au vrai temps. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Outils Topo1 Phy Loin Orb. Open Scope R_scope.
Section Cl.
Variable x : vec. Hypothesis I : Inv x. Hypothesis X7 : x 7%nat = 0.
Lemma T_0 : cT x 0 = 0. Proof. unfold cT. rewrite (mv_0 x I 7%nat) by lia. exact X7. Qed.
Lemma T_mon a b : a<=b -> 2/5*(b-a)<=cT x b-cT x a<=160*(b-a).
Proof. intro ab. split.
 - assert (Q: cT x a-2/5*a<=cT x b-2/5*b); [|lra]. apply (croit (fun t => cT x t-2/5*t) (fun t => 4*cr x t-2/5)); auto. intros t _. pose proof (DcT x I t) as D1. dv. ring. intros t _. destruct (Bn_ x I t) as [_ [Rb _]]. lra.
 - assert (Q: 160*a-cT x a<=160*b-cT x b); [|lra]. apply (croit (fun t => 160*t-cT x t) (fun t => 160-4*cr x t)); auto. intros t _. pose proof (DcT x I t) as D1. dv. ring. intros t _. destruct (Bn_ x I t) as [_ [Rb _]]. lra. Qed.
Lemma cTc a b : ctn (cT x) a b. Proof. intros t _. apply (ex_derive_continuous (cT x)). eexists. now apply DcT. Qed.
Lemma T_sur t : exists E, cT x E = t.
Proof. pose proof T_0 as Z. destruct (Rle_dec 0 t) as [P|P].
 - pose proof (T_mon 0 (5/2*t) ltac:(lra)). destruct (ivt (cT x) 0 (5/2*t) t ltac:(lra) (cTc _ _)) as [E [_ Q]]. left. lra. now exists E.
 - pose proof (T_mon (5/2*t) 0 ltac:(lra)). destruct (ivt (cT x) (5/2*t) 0 t ltac:(lra) (cTc _ _)) as [E [_ Q]]. left. lra. now exists E. Qed.
Lemma T_inj a b : cT x a = cT x b -> a = b. Proof. intro E. destruct (Rle_dec a b). pose proof (T_mon a b ltac:(lra)). lra. pose proof (T_mon b a ltac:(lra)). lra. Qed.
Definition ec t := iota (fun E => cT x E = t).
Lemma ec_ok t : cT x (ec t) = t. Proof. apply (iota_correct (V:=R_CompleteNormedModule) (fun E => cT x E = t)). destruct (T_sur t) as [E Q]. exists E. split; auto. intros E' Q'. apply T_inj. now rewrite Q,Q'. Qed.
Lemma ec_T E : ec (cT x E) = E. Proof. apply T_inj. apply ec_ok. Qed.
Lemma ec_mon a b : a<=b -> (b-a)/160<=ec b-ec a<=5/2*(b-a).
Proof. intro ab. destruct (Rle_dec (ec a) (ec b)) as [L|L]. pose proof (T_mon _ _ L) as Q. rewrite !ec_ok in Q. lra. pose proof (T_mon (ec b) (ec a) ltac:(lra)) as Q. rewrite !ec_ok in Q. assert (a = b) by lra. subst b. lra. Qed.
Lemma ec_0 : ec 0 = 0. Proof. rewrite <- T_0 at 1. apply ec_T. Qed.
Lemma ec_d t : is_derive ec t (/(4*cr x (ec t))).
Proof. set (E0 := ec t). set (L := 4*cr x E0). assert (L0: 2/5<=L) by (destruct (Bn_ x I E0) as [_ [Rb _]]; unfold L; lra). apply is_derive_Reals. intros eps He. pose proof (DcT x I E0) as D. apply is_derive_Reals in D. fold L in D.
 destruct (D (eps*L*(2/5)) ltac:(apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra|lra])) as [d Hd]. assert (d0: 0<2/5*d) by (pose proof (cond_pos d); lra). exists (mkposreal _ d0). intros h Hh Hh2. simpl in Hh2. set (k := ec (t+h)-E0).
 assert (Kk: cT x (E0+k)-cT x E0 = h). { assert (Ek: E0+k = ec (t+h)) by (unfold k; lra). rewrite Ek. unfold E0. rewrite (ec_ok (t+h)),(ec_ok t). lra. }
 assert (Kb: Rabs k<=5/2*Rabs h). { unfold k,E0. destruct (Rle_dec 0 h). pose proof (ec_mon t (t+h) ltac:(lra)). rewrite !Rabs_right by lra. lra. pose proof (ec_mon (t+h) t ltac:(lra)). rewrite !Rabs_left1 by lra. lra. }
 assert (K0: k<>0) by (intro E; rewrite E in Kk; rewrite Rplus_0_r in Kk; apply Hh; lra). specialize (Hd k K0 ltac:(lra)). rewrite Kk in Hd. change (Rabs (k/h-/L)<eps).
 replace (k/h-/L) with ((h/k-L)*(-(k/(h*L)))) by (field; repeat split; lra). rewrite Rabs_mult,Rabs_Ropp. assert (h0: 0<Rabs h) by now apply Rabs_pos_lt. unfold Rdiv at 2. rewrite Rabs_mult,Rabs_inv,Rabs_mult,(Rabs_right L) by lra.
 apply Rlt_le_trans with (eps*L*(2/5)*(Rabs k*/(Rabs h*L))). apply Rmult_lt_compat_r; auto. apply Rmult_lt_0_compat. now apply Rabs_pos_lt. apply Rinv_0_lt_compat,Rmult_lt_0_compat; lra.
 replace (eps*L*(2/5)*(Rabs k*/(Rabs h*L))) with (eps*(2/5*Rabs k*/Rabs h)) by (field; split; lra). rewrite <- (Rmult_1_r eps) at 2. apply Rmult_le_compat_l. lra. apply Rmult_le_reg_r with (Rabs h); auto. rewrite Rmult_assoc,Rinv_l by lra. lra. Qed.
Lemma dt_ (g dg:R->R) t : (forall E, is_derive g E (dg E)) -> is_derive (fun t => g (ec t)) t (dg (ec t)/(4*cr x (ec t))).
Proof. intro D. evar_last. apply (is_derive_comp g ec t _ _ (D (ec t)) (ec_d t)). unfold scal; simpl; unfold mult; simpl. field. destruct (Iv_ x I (ec t)) as [_ [r0 _]]. lra. Qed.
End Cl.
