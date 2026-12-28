(* Germes analytiques en 0 : fonctions de plusieurs variables donnees par une serie entiere absolument convergente.
   A rayon fixe elles forment une algebre normee ; en rapetissant le rayon, la norme tend vers |f 0|. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List ClassicalChoice. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Subst Subst2. Import ListNotations. Open Scope R_scope.
Definition dom (r:R) := {X:vec | bv X r}.
Definition bp (r:R) (F:dom r->R) (m:R) := exists s W, ser (fun n => wps r (s n)) W /\ W<=m /\ forall p, F p = val s (proj1_sig p).
Lemma valS s r W X : 0<=r -> ser (fun n => wps r (s n)) W -> bv X r -> ser (fun n => pl (fun w => mon w X) (s n)) (val s X) /\ Rabs (val s X)<=W.
Proof. intros r0 H B. pose proof (Vser (bsup_ok unit) s r W H (fun i _ => X i) r (bvs X r B) ltac:(lra)) as [A1 A2]. split. exact (A1 tt). destruct A2 as [_ A2]. exact (A2 tt). Qed.
Lemma pl_app g l l' : pl g (l++l') = pl g l+pl g l'. Proof. unfold pl. induction l as [|t l IH]; cbn [app fold_right]. ring. rewrite IH. ring. Qed.
Lemma wps_app r l l' : wps r (l++l') = wps r l+wps r l'. Proof. unfold wps. induction l as [|t l IH]; cbn [app fold_right]. ring. rewrite IH. ring. Qed.
Lemma mon_app w w' X : mon (w++w') X = mon w X*mon w' X. Proof. induction w as [|i w IH]; cbn [app mon]. ring. rewrite IH. ring. Qed.
Definition prm (a:mot) (l:list mot) : list mot := map (fun b => (fst a*fst b,snd a++snd b)) l.
Definition prl (l l':list mot) : list mot := flat_map (fun a => prm a l') l.
Lemma prm_pl X a l : pl (fun w => mon w X) (prm a l) = fst a*mon (snd a) X*pl (fun w => mon w X) l. Proof. unfold pl,prm. induction l as [|t l IH]; cbn [map fold_right]. ring. rewrite IH. cbn [fst snd]. rewrite mon_app. ring. Qed.
Lemma prl_pl X l l' : pl (fun w => mon w X) (prl l l') = pl (fun w => mon w X) l*pl (fun w => mon w X) l'. Proof. unfold prl. induction l as [|t l IH]; cbn [flat_map]. unfold pl; cbn; ring. rewrite pl_app,prm_pl,IH. unfold pl at 4. cbn [fold_right]. fold (pl (fun w => mon w X) l). ring. Qed.
Lemma prm_wps r a l : wps r (prm a l) = Rabs (fst a)*r^length (snd a)*wps r l. Proof. unfold wps,prm. induction l as [|t l IH]; cbn [map fold_right]. ring. rewrite IH. cbn [fst snd]. rewrite app_length,pow_add,Rabs_mult. ring. Qed.
Lemma prl_wps r l l' : wps r (prl l l') = wps r l*wps r l'. Proof. unfold prl. induction l as [|t l IH]; cbn [flat_map]. unfold wps; cbn; ring. rewrite wps_app,prm_wps,IH. unfold wps at 4. cbn [fold_right]. fold (wps r l). ring. Qed.
Fixpoint cat (f:nat->list mot) n := match n with O => f O | S k => cat f k++f (S k) end.
Lemma cat_pl g f n : pl g (cat f n) = sum_f_R0 (fun j => pl g (f j)) n. Proof. induction n as [|n IH]; cbn [cat sum_f_R0]. auto. now rewrite pl_app,IH. Qed.
Lemma cat_wps r f n : wps r (cat f n) = sum_f_R0 (fun j => wps r (f j)) n. Proof. induction n as [|n IH]; cbn [cat sum_f_R0]. auto. now rewrite wps_app,IH. Qed.
Section R0.
Variable r : R. Hypothesis r0 : 0<=r.
Lemma pl_wps X l : bv X r -> Rabs (pl (fun w => mon w X) l)<=wps r l.
Proof. intro B. pose proof (pl_b (bsup_ok unit) r (fun w _ => mon w X) 1 l) as Q. destruct Q as [_ Q]. { intro w. rewrite Rmult_1_l. exact (mb (bsup_ok unit) (fun i _ => X i) r (bvs X r B) w). } specialize (Q tt). lra. Qed.
Lemma bp_dbl (S:nat->nat->list mot) (U:dom r->nat->R) F (V:nat->R) W : (forall p j, ser (fun i => pl (fun w => mon w (proj1_sig p)) (S j i)) (U p j)) -> (forall j, ser (fun i => wps r (S j i)) (V j)) -> ser V W -> (forall p, ser (U p) (F p)) -> bp r F W.
Proof. intros H1 H2 H3 H4. assert (HW: ser (fun n => wps r (cat (fun j => S j (n-j)%nat) n)) W). { apply (ser_ext (diag (fun j i => wps r (S j i)))). intro n. now rewrite cat_wps. apply (diag_pos _ V); auto. intros j i. now apply wps0. }
 exists (fun n => cat (fun j => S j (n-j)%nat) n),W. split; auto. split. lra. intros [X B]. cbn [proj1_sig].
 destruct (diag_abs (fun j i => pl (fun w => mon w X) (S j i)) (fun j i => wps r (S j i)) (U (exist _ X B)) V W) as [s [s1 s2]]; auto. intros j i. now apply pl_wps. exact (H1 (exist _ X B)).
 rewrite (ser_uni _ _ _ (H4 (exist _ X B)) s1). apply (ser_uni (diag (fun j i => pl (fun w => mon w X) (S j i)))); auto. eapply ser_ext; [|apply (valS _ r W X r0 HW B)]. intro n. cbv beta. now rewrite cat_pl. Qed.
Theorem bp_calg : calg (bp r).
Proof. split.
 - intros F M [X B] [s [W [HW [E H]]]]. rewrite H. cbn [proj1_sig]. eapply Rle_trans; [|exact E]. now apply (valS s r W X r0 HW B).
 - intros F M [s [W [HW [E H]]]]. eapply Rle_trans; [|exact E]. apply (ser_pos (fun n => wps r (s n))); auto. intro n. now apply wps0.
 - intros F G M N E L [s [W [HW [E' H]]]]. exists s,W. split; auto. split. lra. intro p. now rewrite <- E.
 - intro c. exists (fun n => match n with O => [(c,[])] | _ => [] end),(Rabs c). split; [|split].
   + match goal with |- ser ?f _ => apply (ser_val f (f 0%nat)); [apply (ser_un f); reflexivity|] end. unfold wps. cbn. ring.
   + lra.
   + intros [X B]. cbn [proj1_sig]. symmetry. unfold val. apply is_series_unique. match goal with |- is_series ?f _ => apply (ser_val f (f 0%nat)); [apply (ser_un f); reflexivity|] end. unfold pl. cbn. ring.
 - intros F G M N [s [W [HW [E H]]]] [s' [W' [HW' [E' H']]]]. exists (fun n => s n++s' n),(W+W'). assert (Q: ser (fun n => wps r (s n++s' n)) (W+W')). { apply (ser_ext (fun n => wps r (s n)+wps r (s' n))). intro n. now rewrite wps_app. now apply ser_plus. } split; auto. split. lra.
   intros [X B]. rewrite H,H'. cbn [proj1_sig]. apply (ser_uni (fun n => pl (fun w => mon w X) (s n++s' n))); [|now apply (valS _ r (W+W'))]. apply (ser_ext (fun n => pl (fun w => mon w X) (s n)+pl (fun w => mon w X) (s' n))). intro n. now rewrite pl_app. apply ser_plus. now apply (valS s r W). now apply (valS s' r W').
 - intros F G M N [s [W [HW [E H]]]] [s' [W' [HW' [E' H']]]]. assert (W0: 0<=W) by (eapply ser_pos; [|exact HW]; intro; now apply wps0). assert (W0': 0<=W') by (eapply ser_pos; [|exact HW']; intro; now apply wps0).
   assert (Z: bp r (fun p => F p*G p) (W*W')). { apply (bp_dbl (fun j i => prl (s j) (s' i)) (fun p j => G p*pl (fun w => mon w (proj1_sig p)) (s j)) _ (fun j => W'*wps r (s j)) (W*W')).
     - intros [X B] j. cbn [proj1_sig]. apply (ser_ext (fun i => pl (fun w => mon w X) (s j)*pl (fun w => mon w X) (s' i))). intro i. now rewrite prl_pl. rewrite Rmult_comm. apply ser_scal. rewrite H'. now apply (valS s' r W').
     - intro j. apply (ser_ext (fun i => wps r (s j)*wps r (s' i))). intro i. now rewrite prl_wps. rewrite Rmult_comm. now apply ser_scal.
     - rewrite Rmult_comm. now apply ser_scal.
     - intros [X B]. cbn [proj1_sig]. rewrite Rmult_comm. apply ser_scal. rewrite H. now apply (valS s r W). }
   destruct Z as [t [Z [Z1 [Z2 Z3]]]]. exists t,Z. split; auto. split; auto. eapply Rle_trans; [exact Z2|]. now apply Rmult_le_compat.
 - intros f m g M H S0 G. assert (X: forall j, exists s:nat->list mot, exists W, ser (fun n => wps r (s n)) W /\ W<=m j /\ forall p, f j p = val s (proj1_sig p)) by (intro j; apply H). apply choice in X as [S HS]. apply choice in HS as [V HV].
   assert (V0: forall j, 0<=V j). { intro j. apply (ser_pos (fun n => wps r (S j n))). intro n. now apply wps0. apply HV. }
   destruct (ser_ex V m M) as [Z [HZ BZ]]; auto. intro j. rewrite Rabs_right by (apply Rle_ge,V0). apply HV.
   assert (Q: bp r g Z). { apply (bp_dbl S (fun p j => f j p) _ V Z); auto. intros [X B] j. rewrite (proj2 (proj2 (HV j))). cbn [proj1_sig]. apply (valS (S j) r (V j)); auto. apply HV. intro j. apply HV. }
   destruct Q as [t [Z' [Z1 [Z2 Z3]]]]. exists t,Z'. split; auto. split; auto. pose proof (Rle_abs Z). lra. Qed.
End R0.
