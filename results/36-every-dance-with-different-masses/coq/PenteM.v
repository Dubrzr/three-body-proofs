(* Pentes : quotients de differences entre deux solutions, par une recurrence lineaire. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import SuiteM FlotM.
Open Scope R_scope.
Lemma PSm_lin a b1 b2 d1 d2 n : PS_mult a (fun k => b1 k*d1+b2 k*d2) n = PS_mult a b1 n*d1+PS_mult a b2 n*d2.
Proof. unfold PS_mult. rewrite (Rmult_comm (sum_f_R0 _ _) d1),(Rmult_comm (sum_f_R0 (fun k => a k*b2 (n-k)%nat) n) d2),!scal_sum,<- plus_sum. apply sum_eq. intros. ring. Qed.
Lemma sum_rev f n : sum_f_R0 f n = sum_f_R0 (fun k => f (n-k)%nat) n.
Proof. revert f. induction n as [|n IH]; intro f. reflexivity. rewrite tech5,(decomp_sum (fun k => f (S n-k)%nat)) by lia. simpl pred. rewrite IH,Rplus_comm. f_equal. Qed.
Lemma PS_mult_comm a b n : PS_mult a b n = PS_mult b a n.
Proof. unfold PS_mult. rewrite sum_rev. apply sum_eq. intros k Hk. replace (n-(n-k))%nat with k by lia. ring. Qed.
(* a*b - a'*b' = a*(b-b') + b'*(a-a') *)
Lemma bil a a' b b' a1 a2 c1 c2 d1 d2 n : (forall k, (k<=n)%nat -> a k-a' k = a1 k*d1+a2 k*d2) -> (forall k, (k<=n)%nat -> b k-b' k = c1 k*d1+c2 k*d2) ->
 PS_mult a b n-PS_mult a' b' n = (PS_mult a c1 n+PS_mult b' a1 n)*d1+(PS_mult a c2 n+PS_mult b' a2 n)*d2.
Proof. intros Ha Hb. assert (E1: PS_mult a (fun k => b k-b' k) n = PS_mult a (fun k => c1 k*d1+c2 k*d2) n) by (apply PSm_ext; auto).
 assert (E2: PS_mult b' (fun k => a k-a' k) n = PS_mult b' (fun k => a1 k*d1+a2 k*d2) n) by (apply PSm_ext; auto). rewrite PSm_lin in E1,E2.
 assert (E3: PS_mult a (fun k => b k-b' k) n = PS_mult a b n-PS_mult a b' n). { unfold PS_mult. rewrite <- minus_sum. apply sum_eq. intros. ring. }
 assert (E4: PS_mult b' (fun k => a k-a' k) n = PS_mult b' a n-PS_mult b' a' n). { unfold PS_mult. rewrite <- minus_sum. apply sum_eq. intros. ring. }
 rewrite (PS_mult_comm b' a),(PS_mult_comm b' a') in E4. rewrite E3 in E1. rewrite E4 in E2. lra. Qed.
Section Pente.
Variables (mu:ms) (h:R).
(* F, F' : suites des deux solutions ; K : pentes *)
Section Def.
Variables F F':pa->co->nat->R.
Definition g2 (G:pa->co->nat->R) p := PS_mult (G p CG) (G p CG).
Definition D2 (K:pa->co->nat->R) p := fun n => PS_mult (F p CG) (K p CG) n+PS_mult (F' p CG) (K p CG) n.
Definition DC K p := fun n => PS_mult (F p CG) (D2 K p) n+PS_mult (g2 F' p) (K p CG) n.
Definition DP (K:pa->co->nat->R) p := fun n => (PS_mult (F p CX) (K p CU) n+PS_mult (F' p CU) (K p CX) n)+(PS_mult (F p CY) (K p CV) n+PS_mult (F' p CV) (K p CY) n).
Definition DA K q c := fun n => PS_mult (F q c) (DC K q) n+PS_mult (cub (F' q CG)) (K q c) n.
Definition DD K p := fun n => PS_mult (pr F p) (DC K p) n+PS_mult (cub (F' p CG)) (DP K p) n.
Definition dnxt (K:pa->co->nat->R) (n:nat) (p:pa) (c:co) : R := match c with
 | CX => h*K p CU n | CY => h*K p CV n
 | CU => h*(sg (fun q => cr mu p q*DA K q CX n)/2) | CV => h*(sg (fun q => cr mu p q*DA K q CY n)/2)
 | CG => -h*DD K p n end/INR (S n).
Lemma dnxt_ext K L n p c : (forall p c k, (k<=n)%nat -> K p c k = L p c k) -> dnxt K n p c = dnxt L n p c.
Proof. intro H. assert (E2: forall q k, (k<=n)%nat -> D2 K q k = D2 L q k). { intros. unfold D2. f_equal; apply PSm_ext; intros; first [reflexivity|apply H; lia]. }
 assert (E3: forall q k, (k<=n)%nat -> DC K q k = DC L q k). { intros. unfold DC. f_equal; apply PSm_ext; intros; first [reflexivity|apply E2; lia|apply H; lia]. }
 assert (E4: forall q k, (k<=n)%nat -> DP K q k = DP L q k). { intros. unfold DP. f_equal; f_equal; apply PSm_ext; intros; first [reflexivity|apply H; lia]. }
 assert (E5: forall q c, DA K q c n = DA L q c n). { intros. unfold DA. f_equal; apply PSm_ext; intros; first [reflexivity|apply E3; lia|apply H; lia]. }
 assert (E6: DD K p n = DD L p n). { unfold DD. f_equal; apply PSm_ext; intros; first [reflexivity|apply E3; lia|apply E4; lia]. }
 unfold dnxt,sg. destruct c; rewrite ?E5,?E6,?H by lia; reflexivity. Qed.
Variable d:etat.
Fixpoint KK (n:nat) : pa->co->nat->R := match n with O => fun p c _ => d p c | S n => fun p c k => if Nat.leb k n then KK n p c k else dnxt (KK n) n p c end.
Definition dcoef p c n := KK n p c n.
Lemma KK_stab n : forall p c k, (k<=n)%nat -> KK n p c k = dcoef p c k.
Proof. induction n; intros p c k H. - replace k with 0%nat by lia. reflexivity. - destruct (Nat.eq_dec k (S n)) as [->|N]. reflexivity. simpl. replace (Nat.leb k n) with true by (symmetry; apply Nat.leb_le; lia). apply IHn; lia. Qed.
Lemma dcoef_0 p c : dcoef p c 0%nat = d p c. Proof. reflexivity. Qed.
Lemma dcoef_S p c n : dcoef p c (S n) = dnxt dcoef n p c.
Proof. unfold dcoef at 1. cbn [KK]. replace (Nat.leb (S n) n) with false by (symmetry; apply Nat.leb_gt; lia). apply dnxt_ext. intros. now apply KK_stab. Qed.
End Def.
(* la difference des coefficients est la combinaison des pentes *)
Section Lin.
Variables y y' d1 d2:etat. Variables t1 t2:R. Hypothesis H0 : forall p c, y p c-y' p c = d1 p c*t1+d2 p c*t2.
Notation F := (coef mu h y). Notation F' := (coef mu h y'). Notation K1 := (dcoef F F' d1). Notation K2 := (dcoef F F' d2).
Theorem pentes n : forall p c, F p c n-F' p c n = K1 p c n*t1+K2 p c n*t2.
Proof. induction n as [n IH] using lt_wf_ind. destruct n as [|n]. - intros. rewrite !coef_0,!dcoef_0. apply H0.
 - assert (I: forall p c k, (k<=n)%nat -> F p c k-F' p c k = K1 p c k*t1+K2 p c k*t2) by (intros; apply IH; lia).
   assert (E2: forall p k, (k<=n)%nat -> g2 F p k-g2 F' p k = D2 F F' K1 p k*t1+D2 F F' K2 p k*t2). { intros p k Hk. unfold g2,D2. apply bil; intros; apply I; lia. }
   assert (E3: forall p k, (k<=n)%nat -> cub (F p CG) k-cub (F' p CG) k = DC F F' K1 p k*t1+DC F F' K2 p k*t2). { intros p k Hk. unfold cub,DC. apply (bil (F p CG) (F' p CG) (g2 F p) (g2 F' p)); intros; [apply I|apply E2]; lia. }
   assert (E4: forall p k, (k<=n)%nat -> pr F p k-pr F' p k = DP F F' K1 p k*t1+DP F F' K2 p k*t2).
   { intros p k Hk. unfold pr,DP. pose proof (bil (F p CX) (F' p CX) (F p CU) (F' p CU) (K1 p CX) (K2 p CX) (K1 p CU) (K2 p CU) t1 t2 k ltac:(intros; apply I; lia) ltac:(intros; apply I; lia)).
     pose proof (bil (F p CY) (F' p CY) (F p CV) (F' p CV) (K1 p CY) (K2 p CY) (K1 p CV) (K2 p CV) t1 t2 k ltac:(intros; apply I; lia) ltac:(intros; apply I; lia)). lra. }
   assert (E5: forall q c, AX F q c n-AX F' q c n = DA F F' K1 q c n*t1+DA F F' K2 q c n*t2). { intros. unfold AX,DA. apply bil; intros; [apply I|apply E3]; lia. }
   assert (E6: forall p, DG F p n-DG F' p n = DD F F' K1 p n*t1+DD F F' K2 p n*t2). { intros. unfold DG,DD. apply bil; intros; [apply E4|apply E3]; lia. }
   assert (N0: INR (S n)<>0) by (apply not_0_INR; lia).
   intros p c. rewrite !coef_S,!dcoef_S. unfold nxt,dnxt,sg. destruct c.
   + apply Rmult_eq_reg_r with (INR (S n)); auto. replace (F p CU n) with (F' p CU n+(K1 p CU n*t1+K2 p CU n*t2)) by (rewrite <- I by lia; ring). field; auto.
   + apply Rmult_eq_reg_r with (INR (S n)); auto. replace (F p CV n) with (F' p CV n+(K1 p CV n*t1+K2 p CV n*t2)) by (rewrite <- I by lia; ring). field; auto.
   + assert (T: forall q, AX F q CX n = AX F' q CX n+(DA F F' K1 q CX n*t1+DA F F' K2 q CX n*t2)) by (intro; rewrite <- E5; ring). rewrite !T. field; auto.
   + assert (T: forall q, AX F q CY n = AX F' q CY n+(DA F F' K1 q CY n*t1+DA F F' K2 q CY n*t2)) by (intro; rewrite <- E5; ring). rewrite !T. field; auto.
   + replace (DG F p n) with (DG F' p n+(DD F F' K1 p n*t1+DD F F' K2 p n*t2)) by (rewrite <- E6; ring). field; auto. Qed.
End Lin.
(* majorants des pentes *)
Section Maj.
Hypothesis h0 : 0<=h.
Variables y y' d M W:etat.
Notation F := (coef mu h y). Notation F' := (coef mu h y'). Notation K := (dcoef F F' d).
Hypotheses (HM: majo mu h y M)(HM': majo mu h y' M).
Definition wC q := 3*(M q CG^2*W q CG).
Definition wP q := (M q CX*W q CU+M q CU*W q CX)+(M q CY*W q CV+M q CV*W q CY).
Definition wA q c := M q c*wC q+M q CG^3*W q c.
Definition wD q := (M q CX*M q CU+M q CY*M q CV)*wC q+M q CG^3*wP q.
Definition majoD := (forall p c, 0<=W p c) /\ (forall p, Rabs (d p CX)+8*h*W p CU<=W p CX) /\ (forall p, Rabs (d p CY)+8*h*W p CV<=W p CY) /\
 (forall p, Rabs (d p CU)+8*h*(sg (fun q => Rabs (cr mu p q)*wA q CX)/2)<=W p CU) /\ (forall p, Rabs (d p CV)+8*h*(sg (fun q => Rabs (cr mu p q)*wA q CY)/2)<=W p CV) /\
 (forall p, Rabs (d p CG)+8*h*wD p<=W p CG).
Hypothesis HW : majoD.
Lemma M0 p c : 0<=M p c. Proof. apply HM. Qed.
Lemma W0 p c : 0<=W p c. Proof. apply HW. Qed.
Lemma wA0 q c : 0<=wA q c.
Proof. unfold wA,wC. pose proof (M0 q c). pose proof (M0 q CG). pose proof (W0 q CG). pose proof (W0 q c). assert (0<=M q CG^2) by (apply pow_le; auto). assert (0<=M q CG^3) by (apply pow_le; auto).
 assert (0<=M q CG^2*W q CG) by (apply Rmult_le_pos; auto). assert (0<=M q c*(3*(M q CG^2*W q CG))) by (apply Rmult_le_pos; lra). assert (0<=M q CG^3*W q c) by (apply Rmult_le_pos; auto). lra. Qed.
Lemma wD0 q : 0<=wD q.
Proof. unfold wD,wC,wP. pose proof (M0 q CX). pose proof (M0 q CY). pose proof (M0 q CU). pose proof (M0 q CV). pose proof (M0 q CG). pose proof (W0 q CX). pose proof (W0 q CY). pose proof (W0 q CU). pose proof (W0 q CV). pose proof (W0 q CG).
 assert (0<=M q CG^2) by (apply pow_le; auto). assert (0<=M q CG^3) by (apply pow_le; auto). assert (Z1: 0<=3*(M q CG^2*W q CG)) by (apply Rmult_le_pos; [lra|apply Rmult_le_pos; auto]).
 assert (Z2: 0<=M q CX*M q CU+M q CY*M q CV) by (apply Rplus_le_le_0_compat; apply Rmult_le_pos; auto). assert (Z3: 0<=(M q CX*W q CU+M q CU*W q CX)+(M q CY*W q CV+M q CV*W q CY)) by (repeat apply Rplus_le_le_0_compat; apply Rmult_le_pos; auto).
 apply Rplus_le_le_0_compat; apply Rmult_le_pos; auto. Qed.
Theorem majoreD : forall n p c, Nf (K p c) n<=W p c.
Proof. destruct HW as [P0 [HX [HY [HU [HV HG]]]]]. pose proof (majore mu h y h0 M HM) as B. pose proof (majore mu h y' h0 M HM') as B'.
 assert (K0: forall x, 0<=x -> 0<=8*h*x) by (intros; apply Rmult_le_pos; lra).
 assert (S0: forall p c, 0<=sg (fun q => Rabs (cr mu p q)*wA q c)/2). { intros p c. unfold sg. assert (T: forall q, 0<=Rabs (cr mu p q)*wA q c) by (intro; apply Rmult_le_pos; [apply Rabs_pos|apply wA0]). pose proof (T A3). pose proof (T A2). pose proof (T A1). lra. }
 induction n as [|n IH].
 - intros p c. unfold Nf. simpl. rewrite Rmult_1_r,dcoef_0.
   destruct c; [specialize (HX p); specialize (K0 _ (P0 p CU))|specialize (HY p); specialize (K0 _ (P0 p CV))|specialize (HU p); specialize (K0 _ (S0 p CX))|specialize (HV p); specialize (K0 _ (S0 p CY))|specialize (HG p); specialize (K0 _ (wD0 p))]; lra.
 - assert (b2: forall q, Nf (D2 F F' K q) n<=2*(M q CG*W q CG)). { intro q. unfold D2. eapply Rle_trans. apply Nf_plus. replace (2*(M q CG*W q CG)) with (M q CG*W q CG+M q CG*W q CG) by ring. apply Rplus_le_compat; apply Nf_prod; auto. }
   assert (b3: forall q, Nf (DC F F' K q) n<=wC q). { intro q. unfold DC,wC. eapply Rle_trans. apply Nf_plus. replace (3*(M q CG^2*W q CG)) with (M q CG*(2*(M q CG*W q CG))+(M q CG*M q CG)*W q CG) by ring. apply Rplus_le_compat; apply Nf_prod; auto. unfold g2. now apply Nf_prod. }
   assert (b4: forall q, Nf (DP F F' K q) n<=wP q). { intro q. unfold DP,wP. eapply Rle_trans. apply Nf_plus. apply Rplus_le_compat; (eapply Rle_trans; [apply Nf_plus|]); apply Rplus_le_compat; apply Nf_prod; auto. }
   assert (b5: forall q c, Nf (DA F F' K q c) n<=wA q c). { intros q c. unfold DA,wA. eapply Rle_trans. apply Nf_plus. apply Rplus_le_compat; apply Nf_prod; auto. now apply cub_maj. }
   assert (b6: forall q, Nf (DD F F' K q) n<=wD q). { intro q. unfold DD,wD. eapply Rle_trans. apply Nf_plus. apply Rplus_le_compat; apply Nf_prod; auto. unfold pr. eapply Rle_trans. apply Nf_plus. apply Rplus_le_compat; apply Nf_prod; auto. now apply cub_maj. }
   assert (Sm: forall p c, Nf (fun k => sg (fun q => cr mu p q*DA F F' K q c k)/2) n<=sg (fun q => Rabs (cr mu p q)*wA q c)/2).
   { intros p c. assert (T: forall q, Nf (fun k => cr mu p q*DA F F' K q c k) n<=Rabs (cr mu p q)*wA q c). { intro q. rewrite Nf_scal. apply Rmult_le_compat_l. apply Rabs_pos. auto. }
     rewrite (Nf_ext _ (fun k => /2*(cr mu p A3*DA F F' K A3 c k+cr mu p A2*DA F F' K A2 c k+cr mu p A1*DA F F' K A1 c k))) by (intros; unfold sg; field). rewrite Nf_scal,(Rabs_right (/2)) by lra. unfold sg.
     pose proof (T A3) as t1. pose proof (T A2) as t2. pose proof (T A1) as t3. pose proof (Nf_plus (fun k => cr mu p A3*DA F F' K A3 c k+cr mu p A2*DA F F' K A2 c k) (fun k => cr mu p A1*DA F F' K A1 c k) n) as u1. pose proof (Nf_plus (fun k => cr mu p A3*DA F F' K A3 c k) (fun k => cr mu p A2*DA F F' K A2 c k) n) as u2. cbv beta in *. lra. }
   assert (KL: forall (f g:nat->R) a b, (forall k, f (S k) = h*g k/INR (S k)) -> Nf g n<=b -> Rabs (f 0%nat)+8*h*b<=a -> Nf f (S n)<=a).
   { intros f g a b E1 E2 E3. eapply Rle_trans. apply (pas_nxt f g h n h0 E1). assert (8*(h*Nf g n)<=8*h*b). { rewrite <- Rmult_assoc. apply Rmult_le_compat_l; auto. lra. } lra. }
   intros p c. destruct c.
   + apply (KL _ (K p CU) _ (W p CU)); [intro; rewrite dcoef_S; reflexivity|apply IH|exact (HX p)].
   + apply (KL _ (K p CV) _ (W p CV)); [intro; rewrite dcoef_S; reflexivity|apply IH|exact (HY p)].
   + apply (KL _ (fun k => sg (fun q => cr mu p q*DA F F' K q CX k)/2) _ (sg (fun q => Rabs (cr mu p q)*wA q CX)/2)); [intro; rewrite dcoef_S; reflexivity|apply Sm|exact (HU p)].
   + apply (KL _ (fun k => sg (fun q => cr mu p q*DA F F' K q CY k)/2) _ (sg (fun q => Rabs (cr mu p q)*wA q CY)/2)); [intro; rewrite dcoef_S; reflexivity|apply Sm|exact (HV p)].
   + apply (KL _ (fun k => -1*DD F F' K p k) _ (wD p)); [| |exact (HG p)]. * intro. rewrite dcoef_S. unfold dnxt. f_equal. ring.
     * rewrite Nf_scal,Rabs_left by lra. replace (- -1) with 1 by ring. rewrite Rmult_1_l. apply b6. Qed.
End Maj.
End Pente.
