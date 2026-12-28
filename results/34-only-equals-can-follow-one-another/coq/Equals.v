(* RESULT XXXIV. The proofs of the three statements of Follow.v. The work is done in Suivre.v. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Renverse. Require Suivre Follow. Import Follow. Open Scope R_scope.
Module S := Suivre.
Definition ax (c:S.axis) : axis := match c with S.Ax => Ax | S.Ay => Ay | S.Az => Az end.
Definition xa (c:axis) : S.axis := match c with Ax => S.Ax | Ay => S.Ay | Az => S.Az end.
Lemma axa c : ax (xa c) = c. Proof. now destruct c. Qed.
Lemma b1 : body 1. Proof. now left. Qed. Lemma b2 : body 2. Proof. now right; left. Qed. Lemma b3 : body 3. Proof. now right; right. Qed.
Lemma apart_sym q i j t : apart q i j t = apart q j i t. Proof. unfold apart,distance. f_equal. ring. Qed.
Section P.
Variables (law:R->R) (m:nat->R) (q:motion) (road:axis->R->R) (T:R) (ahead:nat->R).
Hypotheses (Lp:forall r, 0<r -> 0<law r)(Li:forall r s, 0<r -> 0<s -> law r = law s -> r = s).
Hypotheses (Mp:masses_positive m)(At:attracted law m q)(Nc:no_collision q)(Ro:same_road q road T ahead).
Let m1 := m 1%nat. Let m2 := m 2%nat. Let m3 := m 3%nat. Let a := ahead 2%nat-ahead 1%nat. Let b := ahead 3%nat-ahead 1%nat.
Let f (c:S.axis) t := pos q 1%nat (ax c) t. Let p (c:S.axis) t := vel q 1%nat (ax c) t.
Lemma HT : 0<T. Proof. apply Ro. Qed.
Lemma Pf c t : f c (t+T) = f c t. Proof. destruct Ro as [_ [P R]]. unfold f. rewrite !R by apply b1. replace (t+T+ahead 1%nat) with (t+ahead 1%nat+T) by ring. apply P. Qed.
Lemma f2 c t : pos q 2%nat (ax c) t = f c (t+a). Proof. destruct Ro as [_ [P R]]. unfold f. rewrite !R by (apply b1 || apply b2). f_equal. unfold a. ring. Qed.
Lemma f3 c t : pos q 3%nat (ax c) t = f c (t+b). Proof. destruct Ro as [_ [P R]]. unfold f. rewrite !R by (apply b1 || apply b3). f_equal. unfold b. ring. Qed.
Lemma Df c t : is_derive (f c) t (p c t). Proof. apply (At 1%nat (ax c) t b1). Qed.
Lemma p2 c t : vel q 2%nat (ax c) t = p c (t+a).
Proof. apply (S.der_u (pos q 2%nat (ax c)) t). apply (At 2%nat (ax c) t b2). apply (is_derive_ext (fun t => f c (t+a))). intro s. symmetry. apply f2. apply S.der_shift,Df. Qed.
Lemma p3 c t : vel q 3%nat (ax c) t = p c (t+b).
Proof. apply (S.der_u (pos q 3%nat (ax c)) t). apply (At 3%nat (ax c) t b3). apply (is_derive_ext (fun t => f c (t+b))). intro s. symmetry. apply f3. apply S.der_shift,Df. Qed.
(* centre de masse *)
Let Sm c t := m1*f c t+m2*f c (t+a)+m3*f c (t+b).
Let ce c := Sm c 0/(m1+m2+m3).
Let g c t := f c t-ce c.
Lemma Dg c t : is_derive (g c) t (p c t).
Proof. unfold g. evar_last. apply (is_derive_minus (V:=R_NormedModule) (f c) (fun _ => ce c)). apply Df. apply (is_derive_const (V:=R_NormedModule)). change (p c t+-0 = p c t). ring. Qed.
Lemma ap12 t : apart q 1 2 t = S.D g t (t+a). Proof. unfold apart,distance,S.D,S.sm,place. f_equal. rewrite <- (axa Ax),<- (axa Ay),<- (axa Az),!f2. unfold g,f. simpl. ring. Qed.
Lemma ap13 t : apart q 1 3 t = S.D g t (t+b). Proof. unfold apart,distance,S.D,S.sm,place. f_equal. rewrite <- (axa Ax),<- (axa Ay),<- (axa Az),!f3. unfold g,f. simpl. ring. Qed.
Lemma ap23 t : apart q 2 3 t = S.D g (t+a) (t+b). Proof. unfold apart,distance,S.D,S.sm,place. f_equal. rewrite <- (axa Ax),<- (axa Ay),<- (axa Az),!f2,!f3. unfold g,f. simpl. ring. Qed.
Lemma F1 c t : is_derive (p c) t (S.G1 law m2 m3 a b g c t).
Proof. destruct (At 1%nat (ax c) t b1) as [_ H]. evar_last. exact H. simpl next. unfold pull,S.G1,S.s12,S.s13. rewrite <- ap12,<- ap13,f2,f3. fold (f c t). unfold g,m2,m3. ring. Qed.
Lemma F2 c t : is_derive (p c) (t+a) (S.G2 law m1 m3 a b g c t).
Proof. destruct (At 2%nat (ax c) t b2) as [_ H]. assert (K: is_derive (fun t => p c (t+a)) t (S.G2 law m1 m3 a b g c t)). { apply (is_derive_ext (vel q 2%nat (ax c))). intro s. apply p2. evar_last. exact H. simpl next. unfold pull,S.G2,S.s12,S.s23. rewrite (apart_sym q 2 1),<- ap12,<- ap23,f2,f3. fold (f c t). unfold g,m1,m3. ring. }
 apply (is_derive_ext (fun s => p c (s-a+a))). intro s. f_equal. ring. apply (S.der_shift (fun s => p c (s+a)) (-a) (t+a)). replace (t+a+-a) with t by ring. exact K. Qed.
Lemma F3 c t : is_derive (p c) (t+b) (S.G3 law m1 m2 a b g c t).
Proof. destruct (At 3%nat (ax c) t b3) as [_ H]. assert (K: is_derive (fun t => p c (t+b)) t (S.G3 law m1 m2 a b g c t)). { apply (is_derive_ext (vel q 3%nat (ax c))). intro s. apply p3. evar_last. exact H. simpl next. unfold pull,S.G3,S.s13,S.s23. rewrite (apart_sym q 3 1),(apart_sym q 3 2),<- ap13,<- ap23,f2,f3. fold (f c t). unfold g,m1,m2. ring. }
 apply (is_derive_ext (fun s => p c (s-b+b))). intro s. f_equal. ring. apply (S.der_shift (fun s => p c (s+b)) (-b) (t+b)). replace (t+b+-b) with t by ring. exact K. Qed.
Lemma mp : 0<m1 /\ 0<m2 /\ 0<m3. Proof. unfold m1,m2,m3. repeat split; apply Mp; [apply b1|apply b2|apply b3]. Qed.
Lemma P0 c t : m1*g c t+m2*g c (t+a)+m3*g c (t+b) = 0.
Proof. pose proof mp as [h1 [h2 h3]]. set (dS := fun t => m1*p c t+m2*p c (t+a)+m3*p c (t+b)).
 assert (D1: forall t, is_derive (Sm c) t (dS t)). { intro s. unfold Sm,dS. apply S.der_lin3. apply Df. apply S.der_shift,Df. apply S.der_shift,Df. }
 assert (D2: forall s t, dS s = dS t). { apply cst_der. intro s. unfold dS. evar_last. apply S.der_lin3. apply F1. apply S.der_shift,F2. apply S.der_shift,F3. unfold S.G1,S.G2,S.G3. ring. }
 assert (L: forall t, Sm c t = Sm c 0+dS 0*t). { intro s. assert (E: Sm c s-dS 0*s = Sm c 0-dS 0*0). { apply (cst_der (fun s => Sm c s-dS 0*s)). intro r. evar_last. apply (is_derive_minus (V:=R_NormedModule) (Sm c) (fun s => dS 0*s)). apply D1. apply (is_derive_scal (fun s => s)). apply (is_derive_id (K:=R_AbsRing)). change (dS r+-(dS 0*1) = 0). rewrite (D2 r 0). ring. } lra. }
 assert (K: dS 0 = 0). { pose proof (L T) as E. unfold Sm in E at 1. replace (T+a) with (0+a+T) in E by ring. replace (T+b) with (0+b+T) in E by ring. replace (f c T) with (f c (0+T)) in E by (f_equal; ring). rewrite !Pf in E. fold (Sm c 0) in E. pose proof HT. assert (F: dS 0*T = 0) by lra. apply Rmult_integral in F. destruct F; lra. }
 pose proof (L t) as E. rewrite K in E. unfold g. transitivity (Sm c t-(m1+m2+m3)*ce c). unfold Sm. ring. unfold ce. rewrite E. field. lra. Qed.
Theorem conclusion : equal_masses m /\ evenly_spaced q.
Proof. pose proof mp as [h1 [h2 h3]].
 assert (Pg: forall c, per T (g c)) by (intros c t; unfold g; now rewrite Pf).
 assert (C12: forall t, 0<S.D g t (t+a)) by (intro t; rewrite <- ap12; apply (Nc 1%nat t b1)). assert (C13: forall t, 0<S.D g t (t+b)) by (intro t; rewrite <- ap13,apart_sym; apply (Nc 3%nat t b3)). assert (C23: forall t, 0<S.D g (t+a) (t+b)) by (intro t; rewrite <- ap23; apply (Nc 2%nat t b2)).
 split. exact (S.masses_egales law Lp Li m1 m2 m3 T a b g p h1 h2 h3 HT Pg C12 C13 C23 Dg F1 F2 F3 P0).
 exists a. intros c t. pose proof (S.un_tiers law Lp Li m1 m2 m3 T a b g p h1 h2 h3 HT Pg C12 C13 C23 Dg F1 F2 F3 P0 (xa c) t) as [A B]. unfold g in A,B. pose proof (f2 (xa c) t) as E2. pose proof (f3 (xa c) t) as E3. unfold f in *. rewrite axa in *. repeat split; [exact E2|rewrite E3; lra|lra]. Qed.
End P.
Theorem every_attraction : for_every_attraction.
Proof. intros law Lp Li m q road T ahead Mp At Nc Ro. exact (conclusion law m q road T ahead Lp Li Mp At Nc Ro). Qed.
Lemma newton_pos r : 0<r -> 0<newton r. Proof. intro H. unfold newton. apply Rdiv_lt_0_compat. lra. now apply pow_lt. Qed.
Lemma newton_inj r s : 0<r -> 0<s -> newton r = newton s -> r = s.
Proof. intros Hr Hs E. unfold newton in E. assert (F: r^3 = s^3). { apply (f_equal Rinv) in E. unfold Rdiv in E. rewrite !Rmult_1_l,!Rinv_inv in E. exact E. }
 assert (G: (r-s)*(r^2+r*s+s^2) = 0) by (transitivity (r^3-s^3); [ring|lra]). apply Rmult_integral in G. destruct G as [G|G]; [lra|]. pose proof (pow_lt r 2 Hr). pose proof (pow_lt s 2 Hs). pose proof (Rmult_lt_0_compat _ _ Hr Hs). lra. Qed.
Theorem only_equals : only_equals_follow_one_another.
Proof. intros m q road T ahead. apply every_attraction. exact newton_pos. exact newton_inj. Qed.
