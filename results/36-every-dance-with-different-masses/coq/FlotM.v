(* Les suites de Taylor donnent une vraie solution de l'equation du mouvement relatif, avec un reste majore. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import SuiteM.
Open Scope R_scope.
Lemma UD (f:R->R) (x l:R) : is_derive f x l -> Derive (fun y => f y) x = l.
Proof. intro H. exact (is_derive_unique f x l H). Qed.
Definition borne (f:nat->R) B := forall n, Nf f n<=B.
Lemma rayon f B : borne f B -> forall s, Rabs s<8 -> Rbar_lt (Rabs s) (CV_radius f).
Proof. intros H s Hs. destruct (CV_radius_bounded f) as [U _]. apply Rbar_lt_le_trans with (Finite 8). exact Hs. apply U. exists B. intro n. rewrite Rabs_mult,(Rabs_right (8^n)) by (apply Rle_ge,Rlt_le,p8). eapply Rle_trans; [apply Nf_terme|apply H]. Qed.
Lemma b_prod a b A B : borne a A -> borne b B -> borne (PS_mult a b) (A*B). Proof. intros H K n. now apply Nf_prod. Qed.
Lemma b_plus a b A B : borne a A -> borne b B -> borne (fun k => a k+b k) (A+B). Proof. intros H K n. eapply Rle_trans. apply Nf_plus. apply Rplus_le_compat; auto. Qed.
Lemma b_scal c a A : borne a A -> borne (fun k => c*a k) (Rabs c*A). Proof. intros H n. rewrite Nf_scal. apply Rmult_le_compat_l. apply Rabs_pos. auto. Qed.
Lemma b_cub g G : borne g G -> borne (cub g) (G*(G*G)). Proof. intro H. unfold cub. apply b_prod; auto. now apply b_prod. Qed.
Lemma ps_m a b A B s : borne a A -> borne b B -> Rabs s<8 -> PSeries (PS_mult a b) s = PSeries a s*PSeries b s.
Proof. intros H K S. apply PSeries_mult; eapply rayon; eauto. Qed.
Lemma ps_p a b A B s : borne a A -> borne b B -> Rabs s<8 -> PSeries (fun k => a k+b k) s = PSeries a s+PSeries b s.
Proof. intros H K S. rewrite <- PSeries_plus by (apply CV_radius_inside; eapply rayon; eauto). apply PSeries_ext. reflexivity. Qed.
Lemma ps_s c a s : PSeries (fun k => c*a k) s = c*PSeries a s. Proof. rewrite <- PSeries_scal. apply PSeries_ext. reflexivity. Qed.
Lemma ps_c g G s : borne g G -> Rabs s<8 -> PSeries (cub g) s = PSeries g s^3.
Proof. intros H S. unfold cub. rewrite (ps_m _ _ G (G*G)); auto. rewrite (ps_m _ _ G G); auto. ring. now apply b_prod. Qed.
(* reste d'ordre N *)
Lemma lim_borne (u:nat->R) (l c K:R) N : is_lim_seq u (Finite l) -> (forall m, (N<=m)%nat -> Rabs (u m-c)<=K) -> Rabs (l-c)<=K.
Proof. intros L H. apply Rnot_lt_le. intro A. apply is_lim_seq_spec in L. destruct (L (mkposreal (Rabs (l-c)-K) ltac:(lra))) as [m0 Hm]. simpl in Hm. specialize (Hm (Nat.max m0 N) (Nat.le_max_l _ _)). specialize (H (Nat.max m0 N) (Nat.le_max_r _ _)).
 set (k := Nat.max m0 N) in *. assert (T: Rabs (l-c)<=Rabs (u k-c)+Rabs (u k-l)). { replace (l-c) with ((u k-c)+-(u k-l)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. } lra. Qed.
Lemma reste_fin f B s N : borne f B -> Rabs s<8 -> Rabs (PSeries f s-sum_f_R0 (fun k => f k*s^k) N)<=(Rabs s/8)^(S N)*(B-Nf f N).
Proof. intros H S. assert (r0: 0<=Rabs s/8<1) by (pose proof (Rabs_pos s); lra).
 assert (E: ex_series (fun k => f k*s^k)). { apply ex_pseries_R. apply CV_radius_inside. eapply rayon; eauto. } apply Series_correct in E.
 apply (lim_borne (sum_f_R0 (fun k => f k*s^k)) (PSeries f s) _ _ N).
 - unfold PSeries. eapply is_lim_seq_ext; [|exact E]. intro n. apply sum_n_Reals.
 - assert (T: forall m, Rabs (sum_f_R0 (fun k => f k*s^k) (N+m)-sum_f_R0 (fun k => f k*s^k) N)<=(Rabs s/8)^Datatypes.S N*(Nf f (N+m)-Nf f N)).
   { induction m as [|m IH]. rewrite Nat.add_0_r. unfold Rminus. rewrite !Rplus_opp_r,Rabs_R0. lra. rewrite Nat.add_succ_r. rewrite tech5. unfold Nf in *. rewrite tech5.
     set (u := sum_f_R0 (fun k => f k*s^k) (N+m)) in *. set (v := sum_f_R0 (fun k => Rabs (f k)*8^k) (N+m)) in *. set (w := sum_f_R0 (fun k => f k*s^k) N) in *. set (z := sum_f_R0 (fun k => Rabs (f k)*8^k) N) in *.
     assert (X: Rabs (f (Datatypes.S (N+m))*s^Datatypes.S (N+m))<=(Rabs s/8)^Datatypes.S N*(Rabs (f (Datatypes.S (N+m)))*8^Datatypes.S (N+m))).
     { rewrite Rabs_mult,<- RPow_abs. replace (Rabs s^Datatypes.S (N+m)) with ((Rabs s/8)^Datatypes.S (N+m)*8^Datatypes.S (N+m)) by (rewrite <- Rpow_mult_distr; f_equal; field).
       replace (Rabs (f (Datatypes.S (N+m)))*((Rabs s/8)^Datatypes.S (N+m)*8^Datatypes.S (N+m))) with ((Rabs s/8)^Datatypes.S (N+m)*(Rabs (f (Datatypes.S (N+m)))*8^Datatypes.S (N+m))) by ring.
       apply Rmult_le_compat_r. apply Rmult_le_pos; [apply Rabs_pos|apply Rlt_le,p8]. replace (Datatypes.S (N+m)) with (Datatypes.S N+m)%nat by lia. rewrite pow_add. rewrite <- (Rmult_1_r ((Rabs s/8)^Datatypes.S N)) at 2. apply Rmult_le_compat_l. apply pow_le; lra.
       rewrite <- (pow1 m). apply pow_incr. lra. }
     replace (u+f (Datatypes.S (N+m))*s^Datatypes.S (N+m)-w) with ((u-w)+f (Datatypes.S (N+m))*s^Datatypes.S (N+m)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rmult_minus_distr_l in *. rewrite Rmult_plus_distr_l. lra. }
   intros m Hm. replace m with (N+(m-N))%nat by lia. eapply Rle_trans; [apply T|]. apply Rmult_le_compat_l. apply pow_le; lra. pose proof (H (N+(m-N))%nat). lra. Qed.
Lemma reste f B s N : borne f B -> Rabs s<8 -> Rabs (PSeries f s-sum_f_R0 (fun k => f k*s^k) N)<=(Rabs s/8)^(S N)*B.
Proof. intros H S. eapply Rle_trans. now apply reste_fin with (B:=B). apply Rmult_le_compat_l. apply pow_le. pose proof (Rabs_pos s). lra. pose proof (Nf_pos f N). lra. Qed.
Section Ana.
Variables (mu:ms) (h:R). Variables y M:etat. Hypotheses (h0:0<=h)(HM: majo mu h y M).
Notation F := (coef mu h y).
Definition yy p c s := PSeries (coef mu h y p c) s.
Lemma bF p c : borne (F p c) (M p c). Proof. intro n. now apply majore. Qed.
Definition champ (z:etat) : etat := fun p c => match c with CX => z p CU | CY => z p CV
 | CU => sg (fun q => cr mu p q*(z q CX*z q CG^3))/2 | CV => sg (fun q => cr mu p q*(z q CY*z q CG^3))/2
 | CG => -((z p CX*z p CU+z p CY*z p CV)*z p CG^3) end.
Lemma pd (f:nat->R) s l : (forall n, PS_derive f n = l n) -> PSeries (PS_derive f) s = PSeries l s. Proof. intro H. now apply PSeries_ext. Qed.
Theorem ode s : Rabs s<8 -> forall p c, is_derive (yy p c) s (h*champ (fun p c => yy p c s) p c).
Proof. intros S p c. assert (K: forall g:nat->R, (forall n, F p c (Datatypes.S n) = h*g n/INR (Datatypes.S n)) -> is_derive (yy p c) s (h*PSeries g s)).
 { intros g H. unfold yy. replace (h*PSeries g s) with (PSeries (PS_derive (F p c)) s). apply is_derive_PSeries. eapply rayon; eauto. apply bF.
   rewrite <- ps_s. apply PSeries_ext. intro n. unfold PS_derive. rewrite H. field. apply not_0_INR. lia. }
 assert (A: forall q d, PSeries (AX F q d) s = yy q d s*yy q CG s^3). { intros. unfold AX. rewrite (ps_m _ _ (M q d) (M q CG*(M q CG*M q CG))); auto. rewrite (ps_c _ (M q CG)); auto. apply bF. apply bF. apply b_cub,bF. }
 assert (B: forall q d, borne (AX F q d) (M q d*(M q CG*(M q CG*M q CG)))). { intros. apply b_prod. apply bF. apply b_cub,bF. }
 assert (L: forall d, PSeries (fun k => sg (fun q => cr mu p q*AX F q d k)/2) s = sg (fun q => cr mu p q*(yy q d s*yy q CG s^3))/2).
 { intro d. rewrite (PSeries_ext _ (fun k => /2*((cr mu p A3*AX F A3 d k+cr mu p A2*AX F A2 d k)+cr mu p A1*AX F A1 d k))) by (intro; unfold sg; field). rewrite ps_s.
   erewrite ps_p; [|apply b_plus; apply b_scal; apply B|apply b_scal; apply B|auto]. erewrite ps_p; [|apply b_scal; apply B|apply b_scal; apply B|auto]. rewrite !ps_s,!A. unfold sg. field. }
 destruct c; unfold champ.
 - apply (K (F p CU)). intro. rewrite coef_S. reflexivity.
 - apply (K (F p CV)). intro. rewrite coef_S. reflexivity.
 - rewrite <- L. apply (K (fun k => sg (fun q => cr mu p q*AX F q CX k)/2)). intro. rewrite coef_S. reflexivity.
 - rewrite <- L. apply (K (fun k => sg (fun q => cr mu p q*AX F q CY k)/2)). intro. rewrite coef_S. reflexivity.
 - replace (-((yy p CX s*yy p CU s+yy p CY s*yy p CV s)*yy p CG s^3)) with (PSeries (fun k => -1*DG F p k) s).
   apply K. intro. rewrite coef_S. unfold nxt. f_equal. ring.
   rewrite ps_s. unfold DG. assert (Bp: borne (pr F p) (M p CX*M p CU+M p CY*M p CV)) by (unfold pr; apply b_plus; apply b_prod; apply bF).
   rewrite (ps_m _ _ _ _ s Bp (b_cub _ _ (bF p CG)) S). rewrite (ps_c _ (M p CG)); auto; [|apply bF]. unfold pr. erewrite ps_p; [|apply b_prod; apply bF|apply b_prod; apply bF|auto]. erewrite !ps_m by (try apply bF; auto). unfold yy. ring. Qed.
(* g reste l'inverse de la distance *)
Definition bon (z:etat) := (forall p, 0<z p CG /\ z p CG^2*(z p CX^2+z p CY^2) = 1) /\ z A1 CX = z A3 CX+z A2 CX /\ z A1 CY = z A3 CY+z A2 CY /\ z A1 CU = z A3 CU+z A2 CU /\ z A1 CV = z A3 CV+z A2 CV.
Hypothesis By : bon y. Hypothesis Hg : forall p, M p CG<=2*y p CG.
Lemma yy0 p c : yy p c 0 = y p c. Proof. unfold yy. rewrite PSeries_0. apply coef_0. Qed.
Lemma ecart p c s : Rabs s<8 -> Rabs (yy p c s-y p c)<=Rabs s/8*M p c.
Proof. intro S. pose proof (reste (F p c) (M p c) s 0 (bF p c) S) as R. simpl in R. rewrite !Rmult_1_r in R. exact R. Qed.
Lemma ecart_fin p c s : Rabs s<8 -> Rabs (yy p c s-y p c)<=Rabs s/8*(M p c-Rabs (y p c)).
Proof. intro S. pose proof (reste_fin (F p c) (M p c) s 0 (bF p c) S) as R. unfold Nf in R. simpl in R. rewrite !Rmult_1_r in R. exact R. Qed.
Lemma g_pos p s : Rabs s<=2 -> 0<yy p CG s.
Proof. intro S. pose proof (ecart p CG s ltac:(lra)) as E. pose proof (proj1 (proj1 By p)) as G. pose proof (Hg p). apply Rabs_le_between in E. pose proof (Rabs_pos s). assert (Rabs s/8*M p CG<=/4*(2*y p CG)). { apply Rmult_le_compat; try lra. destruct HM as [P0 _]. apply P0. } lra. Qed.
Lemma g_rel p s : Rabs s<=2 -> yy p CG s^2*(yy p CX s^2+yy p CY s^2) = 1.
Proof. intro S. set (f := fun s => /(yy p CG s)^2-(yy p CX s^2+yy p CY s^2)).
 assert (D: forall x, Rabs x<=2 -> is_derive f x 0).
 { intros x Hx. pose proof (g_pos p x Hx) as G. pose proof (ode x ltac:(lra) p CG) as d1. pose proof (ode x ltac:(lra) p CX) as d2. pose proof (ode x ltac:(lra) p CY) as d3. unfold champ in d1,d2,d3. unfold f.
   set (a := yy p CG) in *. set (b := yy p CX) in *. set (c := yy p CY) in *. set (u := yy p CU x) in *. set (v := yy p CV x) in *. cbv beta in d1.
   assert (e1: is_derive (fun x => a x) x (h*-((b x*u+c x*v)*a x^3))) by exact d1. assert (e2: is_derive (fun x => b x) x (h*u)) by exact d2. assert (e3: is_derive (fun x => c x) x (h*v)) by exact d3.
   auto_derive. { repeat split; try (eexists; eassumption). apply Rgt_not_eq. nra. }
   rewrite (UD _ _ _ d1),(UD _ _ _ d2),(UD _ _ _ d3). field. lra. }
 assert (Z: f s = f 0). { destruct (MVT_gen f 0 s (fun _ => 0)) as [c [_ E]].
   - intros x Hx. apply D. unfold Rmin,Rmax in Hx. destruct (Rle_dec 0 s); apply Rabs_le_between; apply Rabs_le_between in S; lra.
   - intros x Hx. apply continuity_pt_filterlim. apply (ex_derive_continuous (V:=R_NormedModule)). exists 0. apply D. unfold Rmin,Rmax in Hx. destruct (Rle_dec 0 s); apply Rabs_le_between; apply Rabs_le_between in S; lra. - lra. }
 unfold f in Z. rewrite !yy0 in Z. pose proof (g_pos p s S) as G. destruct (proj1 By p) as [G0 R0]. assert (I0: /(y p CG)^2 = y p CX^2+y p CY^2). { apply Rmult_eq_reg_l with (y p CG^2). rewrite Rinv_r,R0; auto. apply Rgt_not_eq; nra. apply Rgt_not_eq; nra. }
 assert (I: /(yy p CG s)^2 = yy p CX s^2+yy p CY s^2) by lra. rewrite <- I. apply Rinv_r. apply Rgt_not_eq; nra. Qed.
(* la relation u+w = z se conserve *)
Lemma som_coef n : forall c, c<>CG -> F A1 c n = F A3 c n+F A2 c n.
Proof. induction n as [|n IH]; intros c Hc. - rewrite !coef_0. destruct By as [_ [E1 [E2 [E3 E4]]]]. destruct c; auto. congruence.
 - rewrite !coef_S. unfold nxt,sg,cr. destruct c; try congruence. rewrite IH by congruence. field. apply not_0_INR; lia. rewrite IH by congruence. field. apply not_0_INR; lia. all: field; apply not_0_INR; lia. Qed.
Lemma som_yy s c : Rabs s<8 -> c<>CG -> yy A1 c s = yy A3 c s+yy A2 c s.
Proof. intros S Hc. unfold yy. erewrite <- ps_p; [|apply bF|apply bF|auto]. apply PSeries_ext. intro n. now apply som_coef. Qed.
Theorem reste_bon s : Rabs s<=2 -> bon (fun p c => yy p c s).
Proof. intro S. split. intro p. split. now apply g_pos. now apply g_rel. repeat split; apply som_yy; try congruence; lra. Qed.
End Ana.
