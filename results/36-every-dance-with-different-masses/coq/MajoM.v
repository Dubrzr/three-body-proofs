(* Justesse des controles de majorants. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num SuiteM FlotM CodeM JetsM PenteM.
Import ListNotations. Open Scope R_scope.
Lemma le5_ok x y : le5 x y = true -> forall c, (zz (x c)<=zz (y c))%Z.
Proof. unfold le5. rewrite !andb_true_iff. intros [[[[h1 h2] h3] h4] h5] c. apply leb_le. destruct c; auto. Qed.
Lemma le15_ok x y : le15 x y = true -> forall p c, (zz (x p c)<=zz (y p c))%Z.
Proof. unfold le15. rewrite !andb_true_iff. intros [[h1 h2] h3] p c. destruct p; now apply le5_ok. Qed.
Section Ok.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc).
Variable mu:ms. Variable cz:pa->pa->BigZ.t. Hypothesis Hcz : presque mu cz.
Variables a b : BigZ.t. Hypotheses (a0:(0<=zz a)%Z)(b0:(0<=zz b)%Z).
Notation hr := (hr a b).
Lemma hr0 : 0<=hr. Proof. unfold JetsM.hr. apply Rmult_le_pos. now apply IZR_le. apply Rlt_le,Rinv_0_lt_compat,IZR_lt,Z.pow_pos_nonneg; lia. Qed.
Lemma vq0 z : (0<=zz z)%Z -> 0<=vq z. Proof. intro H. apply Rmult_le_pos. now apply IZR_le. apply Rlt_le,Rinv_0_lt_compat,q0. Qed.
Lemma hs2_ok p (w:pa->BigZ.t) (f:pa->R) : (forall q, 0<=f q) -> (forall q, f q<=vq (w q)) -> sg (fun q => Rabs (cr mu p q)*f q)/2<=vq (hs2 cz p w).
Proof. intros H0 H. pose proof q0 as Q. unfold hs2. rewrite vq_add. unfold vq at 1 2. rewrite !BigZ.spec_succ,!BigZ.spec_shiftr,!BigZ.spec_add,!BigZ.spec_mul,!BigZ.spec_abs. change (zz 1%bigZ) with 1%Z. change (zz ME) with 90%Z.
 match goal with |- _ <= IZR (Z.shiftr ?x 1+1)/_+IZR (Z.shiftr ?y 90+1)/_ => pose proof (succ_div x 1 ltac:(lia)) as K; pose proof (succ_div y 90 ltac:(lia)) as K'; set (n := x) in *; set (n' := y) in * end. change (2^1)%Z with 2%Z in K.
 assert (Qi0: 0</IZR (2^40)) by (apply Rinv_0_lt_compat; auto). apply Rle_trans with (IZR n/2/IZR (2^40)+IZR n'/IZR (2^90)/IZR (2^40)). 2: apply Rplus_le_compat; (apply Rmult_le_compat_r; [lra|assumption]).
 unfold n,n'. rewrite !plus_IZR,!mult_IZR,!abs_IZR. unfold sg. unfold vq in H. set (e := /IZR (2^90)). assert (e0: 0<e) by (apply Rinv_0_lt_compat,IZR_lt; reflexivity).
 assert (C: forall q, Rabs (cr mu p q)*f q<=Rabs (IZR (zz (cz p q)))*(IZR (zz (w q))/IZR (2^40))+e*(IZR (zz (w q))/IZR (2^40))).
 { intro q. pose proof (Hcz p q) as h. pose proof (H q) as h1. pose proof (H0 q) as h0. fold e in h. assert (Rabs (cr mu p q)<=Rabs (IZR (zz (cz p q)))+e). { replace (cr mu p q) with (IZR (zz (cz p q))+(cr mu p q-IZR (zz (cz p q)))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
   rewrite <- Rmult_plus_distr_r. apply Rmult_le_compat; auto. apply Rabs_pos. }
 pose proof (C A3) as h1. pose proof (C A2) as h2. pose proof (C A1) as h3. assert (P0: forall q, 0<=IZR (zz (w q))/IZR (2^40)) by (intro q; eapply Rle_trans; [apply H0|apply H]). pose proof (P0 A3) as p3. pose proof (P0 A2) as p2'. pose proof (P0 A1) as p1.
 unfold Rdiv in *. fold e. set (Qi := /IZR (2^40)) in *. set (X3 := IZR (zz (w A3))) in *. set (X2 := IZR (zz (w A2))) in *. set (X1 := IZR (zz (w A1))) in *.
 assert (0<=e*(X3*Qi)) by (apply Rmult_le_pos; lra). assert (0<=e*(X2*Qi)) by (apply Rmult_le_pos; lra). assert (0<=e*(X1*Qi)) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma hk_le x z : x<=vq z -> 8*hr*x<=vq (hk a b z).
Proof. intro H. eapply Rle_trans; [|apply hk_ok; auto]. apply Rmult_le_compat_l; auto. pose proof hr0 as K. unfold JetsM.hr in K. lra. Qed.
Section V.
Variables B Z:mz. Hypothesis Zp : forall p c, 0<=vq (Z p c).
Notation M := (fun p c => vq (Z p c)).
Lemma cub_le p : vq (Z p CG)^3<=vq (mq (mq (Z p CG) (Z p CG)) (Z p CG)).
Proof. replace (vq (Z p CG)^3) with (vq (Z p CG)*vq (Z p CG)*vq (Z p CG)) by ring. apply mq_le; auto; try lra. apply Rmult_le_pos; auto. apply mq_ok. Qed.
Lemma rhs_ok y p : (forall p c, Rabs (y p c)<=vq (B p c)) ->
 Rabs (y p CX)+8*hr*M p CU<=vq (rhs cz a b B Z p CX) /\ Rabs (y p CY)+8*hr*M p CV<=vq (rhs cz a b B Z p CY) /\
 Rabs (y p CU)+8*hr*(sg (fun q => Rabs (cr mu p q)*(M q CX*M q CG^3))/2)<=vq (rhs cz a b B Z p CU) /\ Rabs (y p CV)+8*hr*(sg (fun q => Rabs (cr mu p q)*(M q CY*M q CG^3))/2)<=vq (rhs cz a b B Z p CV) /\
 Rabs (y p CG)+8*hr*((M p CX*M p CU+M p CY*M p CV)*M p CG^3)<=vq (rhs cz a b B Z p CG).
Proof. intro H. unfold rhs. cbv zeta. rewrite !tab_ok,!vq_add.
 assert (X: forall c q, vq (Z q c)*vq (Z q CG)^3<=vq (mq (Z q c) (mq (mq (Z q CG) (Z q CG)) (Z q CG)))). { intros c q. apply mq_le; auto; try lra. apply pow_le; auto. apply cub_le. }
 repeat split; apply Rplus_le_compat; auto; apply hk_le.
 - lra. - lra.
 - apply (hs2_ok p _ (fun q => vq (Z q CX)*vq (Z q CG)^3)). intro q. apply Rmult_le_pos; [auto|apply pow_le; auto]. intro q. rewrite tab3_ok,tab3_ok. apply X.
 - apply (hs2_ok p _ (fun q => vq (Z q CY)*vq (Z q CG)^3)). intro q. apply Rmult_le_pos; [auto|apply pow_le; auto]. intro q. rewrite tab3_ok,tab3_ok. apply X.
 - rewrite tab3_ok. assert (0<=vq (Z p CX)*vq (Z p CU)) by (apply Rmult_le_pos; auto). assert (0<=vq (Z p CY)*vq (Z p CV)) by (apply Rmult_le_pos; auto). apply mq_le. lra. apply pow_le; auto. rewrite vq_add. apply Rplus_le_compat; apply mq_ok. apply cub_le. Qed.
End V.
Lemma bas_ok x B : inb x B -> vq (bas P B)<=x.
Proof. intros [H _]. pose proof q0 as Q. pose proof (un0 P HP) as U. unfold vq,bas. rewrite BigZ.spec_shiftr,!BigZ.spec_sub. change (zz 40%bigZ) with 40%Z. rewrite sr by lia.
 pose proof (div_bas (zz (bm B)-zz (be B)) (2^(zz P-40)) ltac:(apply Z.pow_pos_nonneg; lia)) as [K _]. assert (W: 0<IZR (2^(zz P-40))) by (apply IZR_lt,Z.pow_pos_nonneg; lia).
 assert (Eun: un P = IZR (2^(zz P-40))*IZR (2^40)). { unfold un. rewrite <- mult_IZR,<- Z.pow_add_r by lia. do 2 f_equal; lia. }
 rewrite minus_IZR in K. apply Rabs_le_between in H. rewrite Eun in H. apply Rmult_le_reg_r with (IZR (2^40)); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. eapply Rle_trans; [exact K|].
 apply Rmult_le_reg_r with (IZR (2^(zz P-40))); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. lra. Qed.
Theorem okM_ok y st Z : (forall p c, inb (y p c) (st p c)) -> okM P cz a b st (hauts P st) Z = true -> majo mu hr y (fun p c => vq (Z p c)) /\ (forall p, vq (Z p CG)<=2*y p CG).
Proof. intros H. unfold okM. cbv zeta. rewrite !andb_true_iff. intros [[h1 h2] [[h3 h4] h5]]. pose proof (le15_ok _ _ h2) as Z0. cbv beta in Z0. assert (Zp: forall p c, 0<=vq (Z p c)) by (intros; apply vq0,Z0).
 assert (HB: forall p c, Rabs (y p c)<=vq (hauts P st p c)). { intros. unfold hauts. rewrite tab_ok. eapply haut_ok; eauto. }
 pose proof (le15_ok _ _ h1) as L. pose proof (fun p => rhs_ok (hauts P st) Z Zp y p HB) as R.
 split. - split; [exact Zp|]. repeat split; intro p; destruct (R p) as [r1 [r2 [r3 [r4 r5]]]]; (eapply Rle_trans; [eassumption|apply vq_mon,L]).
 - assert (T: forall p, BigZ.leb (Z p CG) (2*bas P (st p CG))%bigZ = true -> vq (Z p CG)<=2*y p CG).
   { intros p Hp. apply leb_le in Hp. apply vq_mon in Hp. eapply Rle_trans; [exact Hp|]. pose proof (bas_ok _ _ (H p CG)) as K. unfold vq in *. rewrite BigZ.spec_mul. change (zz 2%bigZ) with 2%Z. rewrite mult_IZR. unfold Rdiv in *. rewrite Rmult_assoc. lra. }
   intros [| |]; auto. Qed.
Section D.
Variables Z B W:mz. Hypotheses (Zp:forall p c, 0<=vq (Z p c))(Wp:forall p c, 0<=vq (W p c)).
Notation M := (fun p c => vq (Z p c)). Notation V := (fun p c => vq (W p c)).
Lemma mul3 z : 3*vq z = vq (3*z)%bigZ. Proof. unfold vq. rewrite BigZ.spec_mul. change (zz 3%bigZ) with 3%Z. rewrite mult_IZR. unfold Rdiv. ring. Qed.
Lemma wC_le p : wC M V p<=vq (3*mq (mq (Z p CG) (Z p CG)) (W p CG))%bigZ.
Proof. unfold wC. rewrite <- mul3. apply Rmult_le_compat_l. lra. replace (vq (Z p CG)^2) with (vq (Z p CG)*vq (Z p CG)) by ring. apply mq_le; auto; try lra. apply Rmult_le_pos; auto. apply mq_ok. Qed.
Lemma wC_0 p : 0<=wC M V p. Proof. unfold wC. apply Rmult_le_pos. lra. apply Rmult_le_pos; auto. apply pow_le; auto. Qed.
Lemma wA_0 p c : 0<=wA M V p c. Proof. unfold wA. apply Rplus_le_le_0_compat; apply Rmult_le_pos; auto. apply wC_0. apply pow_le; auto. Qed.
Lemma wA_le p c : wA M V p c<=vq (mq (Z p c) (3*mq (mq (Z p CG) (Z p CG)) (W p CG))+mq (mq (mq (Z p CG) (Z p CG)) (Z p CG)) (W p c))%bigZ.
Proof. unfold wA. rewrite vq_add. apply Rplus_le_compat; apply mq_le; auto; try lra. apply wC_0. apply wC_le. apply pow_le; auto. apply cub_le; auto. Qed.
Lemma wP_le p : wP M V p<=vq (mq (Z p CX) (W p CU)+mq (Z p CU) (W p CX)+(mq (Z p CY) (W p CV)+mq (Z p CV) (W p CY)))%bigZ.
Proof. unfold wP. rewrite !vq_add. repeat apply Rplus_le_compat; apply mq_ok. Qed.
Lemma wD_le p : wD M V p<=vq (mq (mq (Z p CX) (Z p CU)+mq (Z p CY) (Z p CV)) (3*mq (mq (Z p CG) (Z p CG)) (W p CG))+mq (mq (mq (Z p CG) (Z p CG)) (Z p CG)) (mq (Z p CX) (W p CU)+mq (Z p CU) (W p CX)+(mq (Z p CY) (W p CV)+mq (Z p CV) (W p CY))))%bigZ.
Proof. unfold wD. rewrite vq_add. apply Rplus_le_compat; apply mq_le.
 - apply Rplus_le_le_0_compat; apply Rmult_le_pos; auto. - apply wC_0. - rewrite vq_add. apply Rplus_le_compat; apply mq_ok. - apply wC_le.
 - apply pow_le; auto. - unfold wP. repeat apply Rplus_le_le_0_compat; apply Rmult_le_pos; auto. - apply cub_le; auto. - apply wP_le. Qed.
Lemma rhsD_ok d p : (forall p c, Rabs (d p c)<=vq (B p c)) ->
 Rabs (d p CX)+8*hr*V p CU<=vq (rhsD cz a b Z B W p CX) /\ Rabs (d p CY)+8*hr*V p CV<=vq (rhsD cz a b Z B W p CY) /\
 Rabs (d p CU)+8*hr*(sg (fun q => Rabs (cr mu p q)*wA M V q CX)/2)<=vq (rhsD cz a b Z B W p CU) /\ Rabs (d p CV)+8*hr*(sg (fun q => Rabs (cr mu p q)*wA M V q CY)/2)<=vq (rhsD cz a b Z B W p CV) /\
 Rabs (d p CG)+8*hr*wD M V p<=vq (rhsD cz a b Z B W p CG).
Proof. intro H. unfold rhsD. cbv zeta. rewrite !tab_ok,!(vq_add (B p _)).
 repeat split; apply Rplus_le_compat; auto; apply hk_le.
 - lra. - lra.
 - apply (hs2_ok p _ (fun q => wA M V q CX)). intro q. apply wA_0. intro q. rewrite !tab3_ok. apply wA_le.
 - apply (hs2_ok p _ (fun q => wA M V q CY)). intro q. apply wA_0. intro q. rewrite !tab3_ok. apply wA_le.
 - rewrite !tab3_ok. apply wD_le. Qed.
End D.
Theorem okD_ok d D Z W : (forall p c, inb (d p c) (D p c)) -> (forall p c, 0<=vq (Z p c)) -> okD cz a b Z (hauts P D) W = true -> majoD mu hr d (fun p c => vq (Z p c)) (fun p c => vq (W p c)).
Proof. intros H Zp. unfold okD. rewrite andb_true_iff. intros [h1 h2]. pose proof (le15_ok _ _ h2) as Z0. cbv beta in Z0. assert (Wp: forall p c, 0<=vq (W p c)) by (intros; apply vq0,Z0).
 assert (HB: forall p c, Rabs (d p c)<=vq (hauts P D p c)). { intros. unfold hauts. rewrite tab_ok. eapply haut_ok; eauto. }
 pose proof (le15_ok _ _ h1) as L. pose proof (fun p => rhsD_ok Z (hauts P D) W Zp Wp d p HB) as R.
 split; [exact Wp|]. repeat split; intro p; destruct (R p) as [r1 [r2 [r3 [r4 r5]]]]; (eapply Rle_trans; [eassumption|apply vq_mon,L]). Qed.
End Ok.
