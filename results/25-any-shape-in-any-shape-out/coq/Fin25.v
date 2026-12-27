(* La vitesse finale du troisieme corps : existence, continuite ; le mouvement a l'envers et le mouvement dans un miroir. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Mouv Asy. Open Scope R_scope.
Lemma dsh (g:R->R) s t l : is_derive g (s+t) l -> is_derive (fun t => g (s+t)) t l.
Proof. intro D. evar_last. apply (is_derive_comp g (fun t => s+t) t l 1 D). auto_derive; auto. unfold scal; simpl; unfold mult; simpl. ring. Qed.
Lemma dmc (g:R->R) c t l : is_derive g t l -> is_derive (fun t => g t-c) t l. Proof. intro D. dv. ring. Qed.
Section E.
Variables e mm : R. Hypotheses (He : 1/2<e<=1) (Hmm : 0<mm).
Notation Inv := (Mouv.Inv e mm). Notation eta := (eta e). Notation Cq := (Cq e mm).
Let I_ x t (J:Inv x) := mv_I e mm He Hmm x t J.
Definition om (x:vec) := real (Lim_seq (fun n => mv x (INR n) 3%nat)).
Lemma tard x eps : Inv x -> 0<eps -> exists T, 0<=T /\ 4*eta<=g1 x T /\ Cq/sqrt (g_ x T)<=eps.
Proof. intros J E. pose proof (eta0 e He) as e0. pose proof (Cq0 e mm He Hmm) as C0. destruct (sa0 e He) as [a0 a2]. set (a := sqrt (2*eta)) in *. set (T1 := Rabs (g1 x 0)/(4*eta)). assert (H1: 0<=T1) by (unfold T1; apply Rmult_le_pos; [apply Rabs_pos|apply Rlt_le,Rinv_0_lt_compat; lra]).
 assert (G1: 0<=g1 x T1). { pose proof (g1_c e mm He Hmm x 0 T1 J H1) as H. replace (4*eta*(T1-0)) with (Rabs (g1 x 0)) in H by (unfold T1; field; lra). pose proof (Rle_abs (-g1 x 0)) as N. rewrite Rabs_Ropp in N. lra. }
 set (d := Cq/(eps*a)+1). assert (d0: 1<=d). { unfold d. assert (0<Cq/(eps*a)) by (apply Rmult_lt_0_compat; [auto|apply Rinv_0_lt_compat,Rmult_lt_0_compat; auto]). lra. } exists (T1+d). split. lra. split. { pose proof (g1_c e mm He Hmm x T1 (T1+d) J ltac:(lra)) as H. assert (4*eta*1<=4*eta*(T1+d-T1)) by (apply Rmult_le_compat_l; lra). lra. }
 pose proof (g_c e mm He Hmm x T1 (T1+d) J G1 ltac:(lra)) as H. pose proof (g0 e mm He Hmm x T1 J) as P. destruct (sg e mm He Hmm x (T1+d) J) as [s0 s2]. set (s := sqrt (g_ x (T1+d))) in *.
 assert (Q: a*d<=s). { apply Rnot_lt_le. intro N. assert (s*s<a*d*(a*d)) by (apply Rmult_le_0_lt_compat; lra). replace (a*d*(a*d)) with (a*a*d^2) in * by ring. rewrite a2,s2 in *. replace (T1+d-T1) with d in H by ring. lra. }
 apply Rmult_le_reg_r with s; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. apply Rle_trans with (eps*(a*d)). unfold d. replace (eps*(a*(Cq/(eps*a)+1))) with (Cq+eps*a) by (field; lra). assert (0<eps*a) by now apply Rmult_lt_0_compat. lra. apply Rmult_le_compat_l; lra. Qed.
Lemma apres x T eps t : Inv x -> 0<=g1 x T -> Cq/sqrt (g_ x T)<=eps -> T<=t -> Rabs (mv x t 3%nat-mv x T 3%nat)<=eps.
Proof. intros J H K Ht. eapply Rle_trans; [|exact K]. now apply (queue e mm He Hmm). Qed.
Lemma ab3 a b c d1 d2 : Rabs (a-b)<=d1 -> Rabs (b-c)<=d2 -> Rabs (a-c)<=d1+d2. Proof. intros H K. replace (a-c) with ((a-b)+(b-c)) by ring. eapply Rle_trans. apply Rabs_triang. lra. Qed.
Theorem om_lim x : Inv x -> forall eps, 0<eps -> exists T, 0<=T /\ forall t, T<=t -> Rabs (mv x t 3%nat-om x)<=eps.
Proof. intros J. assert (X: ex_finite_lim_seq (fun n => mv x (INR n) 3%nat)).
 { apply ex_lim_seq_cauchy_corr. intros [eps E]. destruct (tard x (eps/3) J ltac:(lra)) as [T [T0 [G H]]]. pose proof (eta0 e He). destruct (nfloor_ex T T0) as [N [_ HN]]. exists (S N). intros n m Hn Hm. simpl. assert (An: T<=INR n) by (apply le_INR in Hn; rewrite S_INR in Hn; lra). assert (Am: T<=INR m) by (apply le_INR in Hm; rewrite S_INR in Hm; lra).
   pose proof (apres x T (eps/3) (INR n) J ltac:(lra) H An) as P. pose proof (apres x T (eps/3) (INR m) J ltac:(lra) H Am) as Q. rewrite Rabs_minus_sym in Q. pose proof (ab3 _ _ _ _ _ P Q). lra. }
 apply Lim_seq_correct' in X. fold (om x) in X. intros eps E. destruct (tard x (eps/3) J ltac:(lra)) as [T [T0 [G H]]]. pose proof (eta0 e He). exists T. split; auto. intros t Ht. apply is_lim_seq_spec in X. destruct (X (mkposreal (eps/3) ltac:(lra))) as [N HN]. simpl in HN. destruct (nfloor_ex T T0) as [M [_ HM]]. set (n := Nat.max N (S M)). specialize (HN n ltac:(unfold n; lia)).
 assert (An: T<=INR n). { assert (S M<=n)%nat by (unfold n; lia). apply le_INR in H1. rewrite S_INR in H1. lra. } pose proof (apres x T (eps/3) (INR n) J ltac:(lra) H An) as P. rewrite Rabs_minus_sym in P. pose proof (apres x T (eps/3) t J ltac:(lra) H Ht) as Q. pose proof (ab3 _ _ _ _ _ Q P) as R. pose proof (ab3 _ _ _ _ _ R (Rlt_le _ _ HN)). lra. Qed.
Theorem om_q x s : Inv x -> 0<=g1 x s -> Rabs (om x-mv x s 3%nat)<=Cq/sqrt (g_ x s).
Proof. intros J G. apply Rnot_lt_le. intro N. set (d := Rabs (om x-mv x s 3%nat)-Cq/sqrt (g_ x s)). assert (d0: 0<d) by (unfold d; lra). destruct (om_lim x J (d/2) ltac:(lra)) as [T [T0 HT]]. set (t := Rmax s T). specialize (HT t (Rmax_r s T)). rewrite Rabs_minus_sym in HT. pose proof (queue e mm He Hmm x s t J G (Rmax_l s T)) as Q. pose proof (ab3 _ _ _ _ _ HT Q). unfold d in *. lra. Qed.
Lemma om_u x l : Inv x -> (forall eps, 0<eps -> exists T, forall t, T<=t -> Rabs (mv x t 3%nat-l)<=eps) -> om x = l.
Proof. intros J H. destruct (Req_dec (om x) l) as [|N]; auto. exfalso. assert (d0: 0<Rabs (om x-l)) by (apply Rabs_pos_lt; lra). destruct (H (Rabs (om x-l)/3) ltac:(lra)) as [T1 H1]. destruct (om_lim x J (Rabs (om x-l)/3) ltac:(lra)) as [T2 [_ H2]]. set (t := Rmax T1 T2). specialize (H1 t (Rmax_l _ _)). specialize (H2 t (Rmax_r _ _)). rewrite Rabs_minus_sym in H2. pose proof (ab3 _ _ _ _ _ H2 H1). lra. Qed.
(* deux copies du meme mouvement *)
Lemma colle x f : Inv x -> (forall t i, (i<8)%nat -> is_derive (fun t => f t i) t (df (f t) i)) -> (forall i, (i<8)%nat -> f 0 i = x i) -> forall t i, (i<8)%nat -> mv x t i = f t i.
Proof. intros J D F0 t i Hi. set (A := Rabs t+1). assert (HA: -A<t<A) by (unfold A; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra). apply (mv_u e mm He Hmm x f (-A) A J); auto. apply svp_2. intros s _ j Hj. now apply D. lra. Qed.
Lemma mv_mv x s t i : Inv x -> (i<8)%nat -> mv (mv x s) t i = mv x (s+t) i.
Proof. intros J Hi. apply (colle (mv x s) (fun t i => mv x (s+t) i)); auto. intros y j Hj. apply (dsh (fun t => mv x t j) s y). now apply (mv_d e mm He Hmm). intros j Hj. now rewrite Rplus_0_r. Qed.
Lemma om_mv x s : Inv x -> om (mv x s) = om x.
Proof. intro J. apply om_u. now apply I_. intros eps E. destruct (om_lim x J eps E) as [T [_ H]]. exists (T-s). intros t Ht. rewrite mv_mv by (auto; lia). apply H. lra. Qed.
(* le film a l'envers *)
Definition rev (x:vec) : vec := fun i => match i with 1%nat|3%nat|7%nat => -x i | _ => x i end.
(* le film dans un miroir horizontal *)
Definition mir (x:vec) : vec := fun i => match i with 2%nat|3%nat => -x i | _ => x i end.
(* on oublie l'angle *)
Definition sans (x:vec) : vec := fun i => match i with 7%nat => 0 | _ => x i end.
Lemma rev_I x : Inv x -> Inv (rev x). Proof. intros [H1 [H2 [H3 [H4 [H5 H6]]]]]. unfold Mouv.Inv,nrj in *. cbn [rev] in *. repeat (split; auto). rewrite <- H6. field. Qed.
Lemma mir_I x : Inv x -> Inv (mir x). Proof. intros [H1 [H2 [H3 [H4 [H5 H6]]]]]. unfold Mouv.Inv,nrj in *. cbn [mir] in *. repeat (split; auto). rewrite <- H4. ring. rewrite <- H6. field. Qed.
Lemma sans_I x : Inv x -> Inv (sans x). Proof. intros [H1 [H2 [H3 [H4 [H5 H6]]]]]. unfold Mouv.Inv,nrj in *. cbn [sans] in *. repeat (split; auto). Qed.
Lemma dnn (g:R->R) t l : is_derive g (-t) l -> is_derive (fun t => g (-t)) t (-l).
Proof. intro D. evar_last. apply (is_derive_comp g (fun t => -t) t l (-1) D). auto_derive; auto. unfold scal; simpl; unfold mult; simpl. ring. Qed.
Lemma dno (g:R->R) t l : is_derive g t l -> is_derive (fun t => -g t) t (-l). Proof. intro D. apply (is_derive_opp g t l D). Qed.
Theorem rev_mv x t i : Inv x -> (i<8)%nat -> mv (rev x) t i = rev (mv x (-t)) i.
Proof. intros J Hi. apply (colle (rev x) (fun t => rev (mv x (-t)))); auto. now apply rev_I.
 - intros s j Hj. pose proof (fun j H => dnn (fun t => mv x t j) s _ (mv_d e mm He Hmm x (-s) j J H)) as D. revert j Hj. apply c8.
   + evar_last. exact (D 0%nat ltac:(lia)). cbn [df rev]. ring. + evar_last. exact (dno _ _ _ (D 1%nat ltac:(lia))). cbn [df rev]. ring. + evar_last. exact (D 2%nat ltac:(lia)). cbn [df rev]. ring. + evar_last. exact (dno _ _ _ (D 3%nat ltac:(lia))). cbn [df rev]. ring.
   + evar_last. exact (D 4%nat ltac:(lia)). cbn [df rev]. ring. + evar_last. exact (D 5%nat ltac:(lia)). cbn [df rev]. ring. + evar_last. exact (D 6%nat ltac:(lia)). cbn [df rev]. ring. + evar_last. exact (dno _ _ _ (D 7%nat ltac:(lia))). cbn [df rev]. ring.
 - intros j Hj. rewrite Ropp_0. pose proof (mv_0 e mm He Hmm x J) as M. revert j Hj. apply c8; cbn [rev]; rewrite M by lia; auto. Qed.
Theorem mir_mv x t i : Inv x -> (i<8)%nat -> mv (mir x) t i = mir (mv x t) i.
Proof. intros J Hi. apply (colle (mir x) (fun t => mir (mv x t))); auto. now apply mir_I.
 - intros s j Hj. pose proof (fun j H => mv_d e mm He Hmm x s j J H) as D. revert j Hj. apply c8.
   + evar_last. exact (D 0%nat ltac:(lia)). cbn [df mir]. ring. + evar_last. exact (D 1%nat ltac:(lia)). cbn [df mir]. ring. + evar_last. exact (dno _ _ _ (D 2%nat ltac:(lia))). cbn [df mir]. ring. + evar_last. exact (dno _ _ _ (D 3%nat ltac:(lia))). cbn [df mir]. ring.
   + evar_last. exact (D 4%nat ltac:(lia)). cbn [df mir]. ring. + evar_last. exact (D 5%nat ltac:(lia)). cbn [df mir]. ring. + evar_last. exact (D 6%nat ltac:(lia)). cbn [df mir]. ring. + evar_last. exact (D 7%nat ltac:(lia)). cbn [df mir]. ring.
 - intros j Hj. pose proof (mv_0 e mm He Hmm x J) as M. revert j Hj. apply c8; cbn [mir]; rewrite M by lia; auto. Qed.
Theorem sans_mv x t i : Inv x -> (i<7)%nat -> mv (sans x) t i = mv x t i.
Proof. intros J Hi. set (f := fun t => fun i => match i with 7%nat => mv x t 7%nat-x 7%nat | _ => mv x t i end). rewrite (colle (sans x) f (sans_I x J)); try lia. do 7 (destruct i as [|i]; [reflexivity|]). lia.
 - intros s j Hj. pose proof (fun j H => mv_d e mm He Hmm x s j J H) as D. revert j Hj. apply c8.
   + exact (D 0%nat ltac:(lia)).
   + exact (D 1%nat ltac:(lia)).
   + exact (D 2%nat ltac:(lia)).
   + exact (D 3%nat ltac:(lia)).
   + exact (D 4%nat ltac:(lia)).
   + exact (D 5%nat ltac:(lia)).
   + exact (D 6%nat ltac:(lia)).
   + evar_last. exact (dmc _ (x 7%nat) _ _ (D 7%nat ltac:(lia))). reflexivity.
 - intros j Hj. pose proof (mv_0 e mm He Hmm x J) as M. revert j Hj. unfold f. apply c8; cbn [sans]; rewrite ?M by lia; auto. apply Rplus_opp_r. Qed.
Lemma om_e x y : Inv x -> Inv y -> (forall t, mv x t 3%nat = mv y t 3%nat) -> om x = om y.
Proof. intros J K H. apply om_u; auto. intros eps E. destruct (om_lim y K eps E) as [T [_ Q]]. exists T. intros t Ht. rewrite H. now apply Q. Qed.
(* la vitesse dans le passe lointain *)
Definition om_ (x:vec) := -om (rev x).
Lemma om_mir x : Inv x -> om (mir x) = -om x /\ om_ (mir x) = -om_ x.
Proof. intro J. assert (A: forall x, Inv x -> om (mir x) = -om x). { intros y Jy. apply om_u. now apply mir_I. intros eps E. destruct (om_lim y Jy eps E) as [T [_ H]]. exists T. intros t Ht. rewrite mir_mv by (auto; lia). cbn [mir]. specialize (H t Ht). rewrite <- Rabs_Ropp. replace (-(-mv y t 3%nat- -om y)) with (mv y t 3%nat-om y) by ring. exact H. }
 split. now apply A. unfold om_. f_equal. rewrite <- (A (rev x)) by now apply rev_I. apply om_e. now apply rev_I,mir_I. now apply mir_I,rev_I. intro t. rewrite rev_mv by (try lia; now apply mir_I). rewrite mir_mv by (try lia; now apply rev_I). cbn [rev mir]. rewrite mir_mv,rev_mv by (auto; lia). reflexivity. Qed.
Lemma rev_rev x : Inv x -> om (rev (rev x)) = om x.
Proof. intro J. apply om_e. now apply rev_I,rev_I. auto. intro t. rewrite rev_mv by (try lia; now apply rev_I). cbn [rev]. rewrite rev_mv by (auto; lia). cbn [rev]. rewrite !Ropp_involutive. reflexivity. Qed.
Lemma om_rev x : Inv x -> om (rev x) = -om_ x /\ om_ (rev x) = -om x.
Proof. intro J. unfold om_. rewrite rev_rev by auto. split; ring. Qed.
Lemma om_sans x : Inv x -> om (sans x) = om x /\ om_ (sans x) = om_ x.
Proof. intro J. split. apply om_e; auto using sans_I. intro t. now rewrite sans_mv by (auto; lia). unfold om_. f_equal. apply om_e; auto using rev_I,sans_I. intro t. rewrite rev_mv by (try lia; now apply sans_I). rewrite rev_mv by (auto; lia). cbn [rev]. now rewrite sans_mv by (auto; lia). Qed.
End E.
