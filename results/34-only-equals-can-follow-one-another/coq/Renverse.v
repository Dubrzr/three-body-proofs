(* Resultat XXXIV. Outils sur les fonctions periodiques d'une variable : une relation m1 f(t) + m2 f(t+a) + m3 f(t+b) = 0 reste vraie quand on change le sens du temps. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Definition per (T:R) (f:R->R) := forall t, f (t+T) = f t.
Definition cont (f:R->R) := forall t, continuous f t.
Lemma cont_ex f a b : cont f -> ex_RInt f a b.
Proof. intro H. apply (ex_RInt_continuous (V:=R_CompleteNormedModule)). intros; apply H. Qed.
Lemma cont_shift f s : cont f -> cont (fun t => f (t+s)).
Proof. intros H t. apply (continuous_comp (fun t => t+s) f); [|apply H]. apply (continuous_plus (V:=R_NormedModule)). apply continuous_id. apply continuous_const. Qed.
Lemma cont_mult f g : cont f -> cont g -> cont (fun t => f t*g t).
Proof. intros H K t. apply (continuous_mult (K:=R_AbsRing) f g); auto. Qed.
Lemma cont_plus f g : cont f -> cont g -> cont (fun t => f t+g t).
Proof. intros H K t. apply (continuous_plus (V:=R_NormedModule) f g); auto. Qed.
Lemma cont_minus f g : cont f -> cont g -> cont (fun t => f t-g t).
Proof. intros H K t. apply (continuous_minus (V:=R_NormedModule) f g); auto. Qed.
Lemma cont_cst c : cont (fun _ => c). Proof. intro t. apply continuous_const. Qed.
Lemma cont_scal c f : cont f -> cont (fun t => c*f t). Proof. intro H. apply cont_mult; auto. apply cont_cst. Qed.
Lemma cont_ext f g : (forall t, f t = g t) -> cont f -> cont g.
Proof. intros E H t. apply (continuous_ext f g); auto. Qed.
Lemma cont_der f df : (forall t, is_derive f t (df t)) -> cont f.
Proof. intros H t. apply (ex_derive_continuous (V:=R_NormedModule)). exists (df t). apply H. Qed.
Lemma cst_der f : (forall t, is_derive f t 0) -> forall s t, f s = f t.
Proof. intros H s t. destruct (Rtotal_order s t) as [K|[K|K]]; [|now subst|symmetry]; (apply (eq_is_derive (V:=R_NormedModule)); [intros; apply H|exact K]). Qed.
Section Per.
Variable T:R. Hypothesis HT : 0<T.
Definition mo (f:R->R) := RInt f 0 T.
Definition pri (f:R->R) (x:R) := RInt f 0 x.
Lemma pri_der f : cont f -> forall x, is_derive (pri f) x (f x).
Proof. intros H x. apply (is_derive_RInt (V:=R_NormedModule) f (pri f) 0 x). exists (mkposreal 1 Rlt_0_1). intros y _. apply (RInt_correct (V:=R_CompleteNormedModule)). now apply cont_ex. apply H. Qed.
Lemma pri_0 f : pri f 0 = 0. Proof. unfold pri. apply (RInt_point (V:=R_CompleteNormedModule)). Qed.
Lemma mo_shift f s : cont f -> per T f -> mo (fun t => f (t+s)) = mo f.
Proof. intros H P. assert (A: mo (fun t => f (t+s)) = pri f (T+s)-pri f (0+s)).
 { unfold mo. apply (is_RInt_unique (V:=R_CompleteNormedModule)). apply (is_RInt_derive (V:=R_CompleteNormedModule) (fun t => pri f (t+s))).
  - intros x _. evar_last. apply (is_derive_comp (K:=R_AbsRing) (V:=R_NormedModule) (pri f) (fun t => t+s)). apply pri_der; auto. auto_derive; auto. match goal with |- _ = f (?x+s) => change (1*f (x+s) = f (x+s)) end. ring.
  - intros x _. now apply cont_shift. }
 rewrite A. assert (B: forall x y, pri f (T+x)-pri f x = pri f (T+y)-pri f y).
 { intros x y. apply (cst_der (fun x => pri f (T+x)-pri f x)). intro t. evar_last. apply (is_derive_minus (V:=R_NormedModule) (fun x => pri f (T+x)) (pri f)).
  apply (is_derive_comp (K:=R_AbsRing) (V:=R_NormedModule) (pri f) (fun t => T+t)). apply pri_der; auto. auto_derive; auto. apply pri_der; auto.
  change (1*f (T+t)+-f t = 0). rewrite (Rplus_comm T t),P. ring. }
 replace (0+s) with s by ring. rewrite (B s 0),pri_0,Rplus_0_r. change (mo f) with (pri f T). apply Rminus_0_r. Qed.
Lemma mo_ext f g : (forall t, f t = g t) -> mo f = mo g.
Proof. intro E. apply (RInt_ext (V:=R_CompleteNormedModule)). intros; apply E. Qed.
Lemma mo_lin3 a b c f g h : cont f -> cont g -> cont h -> mo (fun t => a*f t+b*g t+c*h t) = a*mo f+b*mo g+c*mo h.
Proof. intros F G H. unfold mo. apply (is_RInt_unique (V:=R_CompleteNormedModule)).
 apply (is_RInt_plus (V:=R_NormedModule) (fun t => a*f t+b*g t) (fun t => c*h t)). apply (is_RInt_plus (V:=R_NormedModule) (fun t => a*f t) (fun t => b*g t)).
 all: apply (is_RInt_scal (V:=R_NormedModule)); apply (RInt_correct (V:=R_CompleteNormedModule)); now apply cont_ex. Qed.
Lemma mo_0 : mo (fun _ => 0) = 0.
Proof. unfold mo. rewrite (RInt_const (V:=R_CompleteNormedModule)). unfold scal; simpl; unfold mult; simpl. ring. Qed.
(* une fonction continue, periodique, positive et de moyenne nulle est nulle *)
Lemma mo_nul g : cont g -> per T g -> (forall t, 0<=g t) -> mo g = 0 -> forall t, g t = 0.
Proof. intros C P H M t0. set (f := fun t => g (t+(t0-T/2))). assert (Cf: cont f) by now apply cont_shift.
 assert (Mf: mo f = 0) by (unfold f; now rewrite mo_shift).
 assert (I: forall x y, x<=y -> pri f x<=pri f y).
 { intros x y L. destruct (Rle_lt_or_eq_dec _ _ L) as [L'|L']; [|subst; lra]. destruct (MVT_gen (pri f) x y f) as [z [_ Z]]. intros; now apply pri_der. intros z _. apply continuity_pt_filterlim. apply (cont_der (pri f) f). intro; now apply pri_der. pose proof (H (z+(t0-T/2))). fold (f z) in H0. nra. }
 assert (Z: forall x, 0<=x<=T -> pri f x = 0). { intros x [a b]. pose proof (I _ _ a). pose proof (I _ _ b). rewrite pri_0 in *. unfold mo in Mf. fold (pri f T) in Mf. lra. }
 assert (D: is_derive (pri f) (T/2) 0). { apply (is_derive_ext_loc (V:=R_NormedModule) (fun _ => 0)). exists (mkposreal (T/2) ltac:(lra)). intros y B. symmetry. apply Z. unfold ball in B; simpl in B. unfold AbsRing_ball,abs,minus,plus,opp in B; simpl in B. apply Rabs_def2 in B. lra. apply (is_derive_const (V:=R_NormedModule)). }
 pose proof (is_derive_unique _ _ _ D) as U1. pose proof (is_derive_unique _ _ _ (pri_der f Cf (T/2))) as U2. rewrite U1 in U2. unfold f in U2. replace (T/2+(t0-T/2)) with t0 in U2 by ring. now symmetry. Qed.
Section Rel.
Variables (m1 m2 m3 a b:R) (f:R->R). Hypotheses (Cf:cont f) (Pf:per T f).
Hypothesis R0 : forall t, m1*f t+m2*f (t+a)+m3*f (t+b) = 0.
Lemma per_shift s : per T (fun t => f (t+s)). Proof. intro t. replace (t+T+s) with (t+s+T) by ring. apply Pf. Qed.
Theorem renverse : forall t, m1*f t+m2*f (t-a)+m3*f (t-b) = 0.
Proof. set (u := fun t => m1*f t+m2*f (t-a)+m3*f (t-b)).
 assert (Ca: cont (fun t => f (t-a))) by exact (cont_shift f (-a) Cf). assert (Cb: cont (fun t => f (t-b))) by exact (cont_shift f (-b) Cf).
 assert (Cu: cont u). { unfold u. apply cont_plus. apply cont_plus. all: now apply cont_scal. }
 assert (Pu: per T u). { intro t. unfold u. rewrite (Pf t). replace (t+T-a) with (t-a+T) by ring. replace (t+T-b) with (t-b+T) by ring. now rewrite !Pf. }
 assert (E: mo (fun t => u t*u t) = 0).
 { rewrite (mo_ext _ (fun t => m1*(f t*u t)+m2*(f (t-a)*u t)+m3*(f (t-b)*u t))) by (intro t; unfold u at 1; ring).
  rewrite mo_lin3 by (apply cont_mult; auto).
  rewrite <- (mo_shift (fun t => f (t-a)*u t) a) ; [|now apply cont_mult|intro t; rewrite Pu; replace (t+T-a) with (t-a+T) by ring; now rewrite Pf].
  rewrite <- (mo_shift (fun t => f (t-b)*u t) b) ; [|now apply cont_mult|intro t; rewrite Pu; replace (t+T-b) with (t-b+T) by ring; now rewrite Pf].
  rewrite <- mo_lin3; [|now apply cont_mult|apply cont_mult; [exact (cont_shift _ a Ca)|now apply cont_shift]|apply cont_mult; [exact (cont_shift _ b Cb)|now apply cont_shift]].
  rewrite <- mo_0. apply mo_ext. intro t. unfold u. replace (t+a-a) with t by ring. replace (t+b-b) with t by ring.
  pose proof (R0 t) as r1. pose proof (R0 (t-a)) as r2. pose proof (R0 (t-b)) as r3. replace (t-a+a) with t in r2 by ring. replace (t-b+b) with t in r3 by ring. replace (t-a+b) with (t+b-a) in r2 by ring. replace (t-b+a) with (t+a-b) in r3 by ring.
  transitivity (f t*(m1*(m1*f t+m2*f (t+a)+m3*f (t+b))+m2*(m1*f (t-a)+m2*f t+m3*f (t+b-a))+m3*(m1*f (t-b)+m2*f (t+a-b)+m3*f t))); [ring|]. rewrite r1,r2,r3. ring. }
 intro t. pose proof (mo_nul (fun t => u t*u t) (cont_mult _ _ Cu Cu) ltac:(intro s; now rewrite Pu) ltac:(intro s; apply Rle_0_sqr) E t) as Z. cbv beta in Z. apply Rmult_integral in Z. unfold u in Z. tauto. Qed.
(* la suite f(t+na) verifie une recurrence d'ordre deux dont le coefficient ne depend que des masses *)
Lemma rec_a : forall t, m1*m2*(f (t+a)+f (t-a)) = (m3^2-m1^2-m2^2)*f t.
Proof. intro t. pose proof (R0 (t-b)) as r3. replace (t-b+b) with t in r3 by ring. replace (t-b+a) with (t+a-b) in r3 by ring.
 pose proof (renverse t) as s1. pose proof (renverse (t+a)) as s2. replace (t+a-a) with t in s2 by ring.
 assert (A: m3*f (t-b) = -(m1*f t+m2*f (t-a))) by lra. assert (B: m3*f (t+a-b) = -(m1*f (t+a)+m2*f t)) by lra.
 assert (C: m1*(m3*f (t-b))+m2*(m3*f (t+a-b))+m3^2*f t = 0) by (transitivity (m3*(m1*f (t-b)+m2*f (t+a-b)+m3*f t)); [ring|rewrite r3; ring]). rewrite A,B in C. lra. Qed.
End Rel.
(* si le coefficient vaut 2, decaler le temps ne change rien *)
Lemma rec_2 f a : cont f -> per T f -> (forall t, f (t+a)+f (t-a) = 2*f t) -> forall t, f (t+a) = f t.
Proof. intros C P H t.
 assert (Ca: cont (fun t => f (t+a))) by now apply cont_shift. assert (Cb: cont (fun t => f (t-a))) by exact (cont_shift f (-a) C).
 assert (E: mo (fun t => (f (t+a)-f t)*(f (t+a)-f t)) = 0).
 { rewrite (mo_ext _ (fun t => 1*(f (t+a)*f (t+a))+1*(f t*f t)+(-2)*(f (t+a)*f t))) by (intro; ring). rewrite mo_lin3 by now apply cont_mult.
  rewrite (mo_shift (fun t => f t*f t) a) ; [|now apply cont_mult|intro s; now rewrite P].
  assert (K: mo (fun t => f (t+a)*f t) = mo (fun t => f (t-a)*f t)). { rewrite <- (mo_shift (fun t => f (t-a)*f t) a); [|now apply cont_mult|intro s; rewrite P; replace (s+T-a) with (s-a+T) by ring; now rewrite P]. apply mo_ext. intro s. replace (s+a-a) with s by ring. ring. }
  assert (L: 1*mo (fun t => f (t+a)*f t)+1*mo (fun t => f (t-a)*f t)+(-2)*mo (fun t => f t*f t) = 0). { rewrite <- mo_lin3 by now apply cont_mult. rewrite <- mo_0. apply mo_ext. intro s. transitivity (f s*(f (s+a)+f (s-a)-2*f s)); [ring|]. rewrite H. ring. }
  lra. }
 pose proof (mo_nul (fun t => (f (t+a)-f t)*(f (t+a)-f t)) (cont_mult _ _ (cont_minus _ _ Ca C) (cont_minus _ _ Ca C)) ltac:(intro s; rewrite P; replace (s+T+a) with (s+a+T) by ring; now rewrite P) ltac:(intro s; apply Rle_0_sqr) E t) as Z. cbv beta in Z. apply Rmult_integral in Z. lra. Qed.
End Per.
