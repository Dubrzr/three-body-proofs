(* (d'apres Suite.v du resultat X) Suites de Taylor exactes du mouvement relatif de trois corps, de poids quelconques ; majoration, convergence, equation differentielle. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Open Scope R_scope.
Inductive pa := A3|A2|A1.   (* paires : 13 (q1-q3), 12 (q2-q1), 23 (q2-q3) *)
Inductive co := CX|CY|CU|CV|CG.  (* ecart x,y ; vitesse u,v ; g = 1/distance *)
Definition etat := pa -> co -> R.
Definition sg (f:pa->R) := f A3+f A2+f A1.
(* les poids des corps 1, 2, 3 *)
Record ms := Poids { m1:R; m2:R; m3:R }.
Definition tot (mu:ms) := m1 mu+m2 mu+m3 mu.
(* des poids strictement positifs *)
Definition pos_ms (mu:ms) := 0<m1 mu /\ 0<m2 mu /\ 0<m3 mu.
(* ---- normes ponderees de suites ---- *)
Definition Nf (f:nat->R) n := sum_f_R0 (fun k => Rabs (f k)*8^k) n.
Lemma p8 k : 0<8^k. Proof. apply pow_lt; lra. Qed.
Lemma sum_pos (f:nat->R) n : (forall k, (k<=n)%nat -> 0<=f k) -> 0<=sum_f_R0 f n.
Proof. intro H. induction n; simpl. apply H; lia. pose proof (H (S n) ltac:(lia)). assert (0<=sum_f_R0 f n) by (apply IHn; intros; apply H; lia). lra. Qed.
Lemma Nf_pos f n : 0<=Nf f n. Proof. apply sum_pos. intros. apply Rmult_le_pos. apply Rabs_pos. apply Rlt_le,p8. Qed.
Lemma Nf_mon f n m : (n<=m)%nat -> Nf f n<=Nf f m.
Proof. induction 1. lra. unfold Nf in *. rewrite tech5. pose proof (Rabs_pos (f (S m))). pose proof (p8 (S m)). assert (0<=Rabs (f (S m))*8^S m) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma Nf_terme f n : Rabs (f n)*8^n<=Nf f n.
Proof. unfold Nf. destruct n. simpl. lra. rewrite tech5. pose proof (Nf_pos f n) as H. unfold Nf in H. lra. Qed.
Lemma Nf_ext f g n : (forall k, (k<=n)%nat -> f k = g k) -> Nf f n = Nf g n.
Proof. intro H. unfold Nf. apply sum_eq. intros. rewrite H; auto. Qed.
Lemma Nf_mult a b n : Nf (PS_mult a b) n <= Nf a n*Nf b n.
Proof. assert (T: forall k, Rabs (PS_mult a b k)*8^k <= sum_f_R0 (fun p => (Rabs (a p)*8^p)*(Rabs (b (k-p)%nat)*8^(k-p))) k).
 { intro k. unfold PS_mult. eapply Rle_trans. apply Rmult_le_compat_r. apply Rlt_le,p8. apply Rsum_abs. rewrite Rmult_comm,scal_sum. apply Req_le,sum_eq. intros i Hi. rewrite Rabs_mult. replace k with (i+(k-i))%nat at 2 by lia. rewrite pow_add. ring. }
 destruct n as [|n]. - unfold Nf. simpl. specialize (T 0%nat). simpl in T. lra.
 - unfold Nf at 2 3. rewrite cauchy_finite by lia. match goal with |- _ <= ?X+?Y => assert (Y0: 0<=Y); [|assert (X0: Nf (PS_mult a b) (S n)<=X); [|lra]] end.
   + apply sum_pos. intros k _. apply sum_pos. intros l _. apply Rmult_le_pos; apply Rmult_le_pos; try apply Rabs_pos; apply Rlt_le,p8.
   + unfold Nf. apply sum_Rle. intros k _. apply T. Qed.
Lemma Nf_S f g n B : (forall k, (k<=n)%nat -> Rabs (f (S k))<=B*Rabs (g k)) -> Nf f (S n)<=Rabs (f 0%nat)+8*(B*Nf g n).
Proof. intro H. unfold Nf at 1. rewrite decomp_sum by lia. simpl pred. rewrite pow_O,Rmult_1_r. apply Rplus_le_compat_l. unfold Nf. rewrite <- Rmult_assoc,(scal_sum _ _ (8*B)). apply sum_Rle. intros k Hk. simpl. pose proof (H k Hk). pose proof (p8 k).
 assert (Rabs (f (S k))*8^k<=B*Rabs (g k)*8^k) by (apply Rmult_le_compat_r; lra). lra. Qed.
Lemma Nf_plus a b n : Nf (fun k => a k+b k) n<=Nf a n+Nf b n.
Proof. unfold Nf. rewrite <- plus_sum. apply sum_Rle. intros k _. rewrite <- Rmult_plus_distr_r. apply Rmult_le_compat_r. apply Rlt_le,p8. apply Rabs_triang. Qed.
Lemma Nf_scal c a n : Nf (fun k => c*a k) n = Rabs c*Nf a n.
Proof. unfold Nf. rewrite scal_sum. apply sum_eq. intros. rewrite Rabs_mult. ring. Qed.
Lemma Nf_prod a b n A B : Nf a n<=A -> Nf b n<=B -> Nf (PS_mult a b) n<=A*B.
Proof. intros. eapply Rle_trans. apply Nf_mult. apply Rmult_le_compat; auto; apply Nf_pos. Qed.
Lemma PSm_ext a a' b b' n : (forall k, (k<=n)%nat -> a k = a' k) -> (forall k, (k<=n)%nat -> b k = b' k) -> PS_mult a b n = PS_mult a' b' n.
Proof. intros H K. unfold PS_mult. apply sum_eq. intros i Hi. rewrite H,K; auto; lia. Qed.
(* ---- la recurrence ---- *)
Section Rec.
Variable mu:ms.
(* 2 M_ij : acceleration relative de la paire p due a la paire q *)
Definition cr (p q:pa) : R := match p,q with
 | A3,A3 => -2*(m1 mu+m3 mu) | A3,A2 => 2*m2 mu | A3,A1 => -2*m2 mu | A2,A3 => 2*m3 mu | A2,A2 => -2*(m1 mu+m2 mu) | A2,A1 => -2*m3 mu | A1,A3 => -2*m1 mu | A1,A2 => -2*m1 mu | A1,A1 => -2*(m2 mu+m3 mu) end.
Definition cub (g:nat->R) := PS_mult g (PS_mult g g).
Definition pr (F:pa->co->nat->R) p := fun n => PS_mult (F p CX) (F p CU) n+PS_mult (F p CY) (F p CV) n.
Definition AX (F:pa->co->nat->R) q c := PS_mult (F q c) (cub (F q CG)).
Definition DG (F:pa->co->nat->R) p := PS_mult (pr F p) (cub (F p CG)).
Variable h:R.
Definition nxt (F:pa->co->nat->R) (n:nat) (p:pa) (c:co) : R := match c with
 | CX => h*F p CU n | CY => h*F p CV n
 | CU => h*(sg (fun q => cr p q*AX F q CX n)/2) | CV => h*(sg (fun q => cr p q*AX F q CY n)/2)
 | CG => -h*DG F p n end/INR (S n).
Lemma nxt_ext F G n p c : (forall p c k, (k<=n)%nat -> F p c k = G p c k) -> nxt F n p c = nxt G n p c.
Proof. intro H. assert (C: forall q k, (k<=n)%nat -> cub (F q CG) k = cub (G q CG) k). { intros. unfold cub. apply PSm_ext; intros. apply H; lia. apply PSm_ext; intros; apply H; lia. }
 assert (A: forall q c, AX F q c n = AX G q c n). { intros. unfold AX. apply PSm_ext; intros. apply H; auto. now apply C. }
 assert (D: DG F p n = DG G p n). { unfold DG. apply PSm_ext; intros. unfold pr. f_equal; apply PSm_ext; intros; apply H; lia. now apply C. }
 unfold nxt,sg. destruct c; rewrite ?A,?D,?H by lia; reflexivity. Qed.
Variable y:etat.
Fixpoint JJ (n:nat) : pa->co->nat->R := match n with O => fun p c _ => y p c | S n => fun p c k => if Nat.leb k n then JJ n p c k else nxt (JJ n) n p c end.
Definition coef p c n := JJ n p c n.
Lemma JJ_stab n : forall p c k, (k<=n)%nat -> JJ n p c k = coef p c k.
Proof. induction n; intros p c k H. - replace k with 0%nat by lia. reflexivity. - destruct (Nat.eq_dec k (S n)) as [->|N]. reflexivity. simpl. replace (Nat.leb k n) with true by (symmetry; apply Nat.leb_le; lia). apply IHn; lia. Qed.
Lemma coef_0 p c : coef p c 0%nat = y p c. Proof. reflexivity. Qed.
Lemma coef_S p c n : coef p c (S n) = nxt coef n p c.
Proof. unfold coef at 1. cbn [JJ]. replace (Nat.leb (S n) n) with false by (symmetry; apply Nat.leb_gt; lia). apply nxt_ext. intros. now apply JJ_stab. Qed.
(* ---- majorants ---- *)
Hypothesis h0 : 0<=h.
Variable M:etat.
Definition majo := (forall p c, 0<=M p c) /\ (forall p, Rabs (y p CX)+8*h*M p CU<=M p CX) /\ (forall p, Rabs (y p CY)+8*h*M p CV<=M p CY) /\
 (forall p, Rabs (y p CU)+8*h*(sg (fun q => Rabs (cr p q)*(M q CX*M q CG^3))/2)<=M p CU) /\ (forall p, Rabs (y p CV)+8*h*(sg (fun q => Rabs (cr p q)*(M q CY*M q CG^3))/2)<=M p CV) /\
 (forall p, Rabs (y p CG)+8*h*((M p CX*M p CU+M p CY*M p CV)*M p CG^3)<=M p CG).
Hypothesis HM : majo.
Lemma inv1 k : 0</INR (S k)<=1. Proof. pose proof (lt_0_INR (S k) ltac:(lia)). split. now apply Rinv_0_lt_compat. rewrite <- Rinv_1. apply Rinv_le_contravar. lra. rewrite S_INR. pose proof (pos_INR k). lra. Qed.
Lemma pas_nxt (f g:nat->R) (B:R) n : 0<=B -> (forall k, f (S k) = B*g k/INR (S k)) -> Nf f (S n)<=Rabs (f 0%nat)+8*(B*Nf g n).
Proof. intros HB H. apply Nf_S. intros k _. rewrite H. unfold Rdiv. rewrite !Rabs_mult,(Rabs_right B) by lra. pose proof (inv1 k) as [I1 I2]. rewrite (Rabs_right (/INR (S k))) by lra. pose proof (Rabs_pos (g k)). assert (0<=B*Rabs (g k)) by (apply Rmult_le_pos; auto). rewrite <- (Rmult_1_r (B*Rabs (g k))) at 2. apply Rmult_le_compat_l; auto. Qed.
Lemma cub_maj g n G : Nf g n<=G -> Nf (cub g) n<=G^3.
Proof. intro H. unfold cub. replace (G^3) with (G*(G*G)) by ring. apply Nf_prod; auto. now apply Nf_prod. Qed.
Theorem majore : forall n p c, Nf (coef p c) n<=M p c.
Proof. destruct HM as [P0 [HX [HY [HU [HV HG]]]]]. induction n as [|n IH].
 - intros p c. unfold Nf. simpl. rewrite Rmult_1_r,coef_0.
   assert (S0: forall p c, 0<=sg (fun q => Rabs (cr p q)*(M q c*M q CG^3))/2). { intros p' c'. unfold sg. assert (T: forall q, 0<=Rabs (cr p' q)*(M q c'*M q CG^3)) by (intro; apply Rmult_le_pos; [apply Rabs_pos|apply Rmult_le_pos; [apply P0|apply pow_le,P0]]). pose proof (T A3). pose proof (T A2). pose proof (T A1). lra. }
   assert (K: forall x, 0<=x -> 0<=8*h*x) by (intros; apply Rmult_le_pos; lra).
   destruct c; [specialize (HX p); specialize (K _ (P0 p CU))|specialize (HY p); specialize (K _ (P0 p CV))|specialize (HU p); specialize (K _ (S0 p CX))|specialize (HV p); specialize (K _ (S0 p CY))|specialize (HG p)]; try lra.
   assert (0<=(M p CX*M p CU+M p CY*M p CV)*M p CG^3). { apply Rmult_le_pos. pose proof (Rmult_le_pos _ _ (P0 p CX) (P0 p CU)). pose proof (Rmult_le_pos _ _ (P0 p CY) (P0 p CV)). lra. apply pow_le,P0. } specialize (K _ H). lra.
 - assert (Sm: forall p c, Nf (fun k => sg (fun q => cr p q*AX coef q c k)/2) n<=sg (fun q => Rabs (cr p q)*(M q c*M q CG^3))/2).
   { intros p c. assert (T: forall q, Nf (fun k => cr p q*AX coef q c k) n<=Rabs (cr p q)*(M q c*M q CG^3)). { intro q. rewrite Nf_scal. apply Rmult_le_compat_l. apply Rabs_pos. unfold AX. apply Nf_prod; auto. now apply cub_maj. }
     rewrite (Nf_ext _ (fun k => /2*(cr p A3*AX coef A3 c k+cr p A2*AX coef A2 c k+cr p A1*AX coef A1 c k))) by (intros; unfold sg; field). rewrite Nf_scal,(Rabs_right (/2)) by lra. unfold sg.
     pose proof (T A3) as t1. pose proof (T A2) as t2. pose proof (T A1) as t3. pose proof (Nf_plus (fun k => cr p A3*AX coef A3 c k+cr p A2*AX coef A2 c k) (fun k => cr p A1*AX coef A1 c k) n) as u1. pose proof (Nf_plus (fun k => cr p A3*AX coef A3 c k) (fun k => cr p A2*AX coef A2 c k) n) as u2. cbv beta in *. lra. }
   assert (K: forall (f g:nat->R) a b, (forall k, f (S k) = h*g k/INR (S k)) -> Nf g n<=b -> Rabs (f 0%nat)+8*h*b<=a -> Nf f (S n)<=a).
   { intros f g a b E1 E2 E3. eapply Rle_trans. apply (pas_nxt f g h n h0 E1). assert (8*(h*Nf g n)<=8*h*b). { rewrite <- Rmult_assoc. apply Rmult_le_compat_l; auto. lra. } lra. }
   intros p c. destruct c.
   + apply (K _ (coef p CU) _ (M p CU)); [intro; rewrite coef_S; reflexivity|apply IH|exact (HX p)].
   + apply (K _ (coef p CV) _ (M p CV)); [intro; rewrite coef_S; reflexivity|apply IH|exact (HY p)].
   + apply (K _ (fun k => sg (fun q => cr p q*AX coef q CX k)/2) _ (sg (fun q => Rabs (cr p q)*(M q CX*M q CG^3))/2)); [intro; rewrite coef_S; reflexivity|apply Sm|exact (HU p)].
   + apply (K _ (fun k => sg (fun q => cr p q*AX coef q CY k)/2) _ (sg (fun q => Rabs (cr p q)*(M q CY*M q CG^3))/2)); [intro; rewrite coef_S; reflexivity|apply Sm|exact (HV p)].
   + apply (K _ (fun k => -1*DG coef p k) _ ((M p CX*M p CU+M p CY*M p CV)*M p CG^3)); [| |exact (HG p)].
     * intro. rewrite coef_S. unfold nxt. f_equal. ring.
     * rewrite Nf_scal,Rabs_left by lra. replace (- -1) with 1 by ring. rewrite Rmult_1_l. unfold DG. apply Nf_prod. unfold pr. eapply Rle_trans. apply Nf_plus. apply Rplus_le_compat; apply Nf_prod; apply IH. apply cub_maj,IH. Qed.
End Rec.
