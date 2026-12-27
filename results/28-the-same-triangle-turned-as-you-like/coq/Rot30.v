(* Tourner et agrandir un point releve ; primitives sur un segment ; un concurrent dont on majore seulement le cout. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30. Open Scope R_scope.
Notation vec := (nat->R).
Definition rot (a:R) (z:vec) : vec := fun i => match i with
 | 0%nat => cos a*z 0%nat-sin a*z 1%nat | 1%nat => sin a*z 0%nat+cos a*z 1%nat | 2%nat => cos a*z 2%nat-sin a*z 3%nat | 3%nat => sin a*z 2%nat+cos a*z 3%nat
 | 4%nat => cos (a/2)*z 4%nat-sin (a/2)*z 5%nat | 5%nat => sin (a/2)*z 4%nat+cos (a/2)*z 5%nat | 6%nat => cos (a/2)*z 6%nat-sin (a/2)*z 7%nat | 7%nat => sin (a/2)*z 6%nat+cos (a/2)*z 7%nat
 | 8%nat => cos (a/2)*z 8%nat-sin (a/2)*z 9%nat | 9%nat => sin (a/2)*z 8%nat+cos (a/2)*z 9%nat | _ => 0 end.
Definition ech (s:R) (z:vec) : vec := fun i => match i with 0%nat|1%nat|2%nat|3%nat => s*z i | _ => sqrt s*z i end.
Lemma i10_ (Q:nat->Prop) : Q 0%nat -> Q 1%nat -> Q 2%nat -> Q 3%nat -> Q 4%nat -> Q 5%nat -> Q 6%nat -> Q 7%nat -> Q 8%nat -> Q 9%nat -> forall i, (i<10)%nat -> Q i. Proof. intros. do 10 (destruct i as [|i]; [assumption|]). lia. Qed.
Lemma cs1 a : cos a*cos a+sin a*sin a = 1. Proof. pose proof (sin2_cos2 a) as H. unfold Rsqr in H. lra. Qed.
Lemma cs_demi a : cos a = cos (a/2)*cos (a/2)-sin (a/2)*sin (a/2) /\ sin a = 2*sin (a/2)*cos (a/2). Proof. assert (E: a = 2*(a/2)) by field. split. rewrite E at 1. rewrite cos_2a. ring. rewrite E at 1. rewrite sin_2a. ring. Qed.
Lemma rot_s e a z : s1 e (rot a z) = cos a*s1 e z-sin a*s2 e z /\ s2 e (rot a z) = sin a*s1 e z+cos a*s2 e z. Proof. destruct e as [|[|e]]; cbn [s1 s2 rot]; split; ring. Qed.
Lemma rot_l e a z : (e<3)%nat -> l1 e (rot a z) = cos (a/2)*l1 e z-sin (a/2)*l2 e z /\ l2 e (rot a z) = sin (a/2)*l1 e z+cos (a/2)*l2 e z. Proof. revert e. apply t3; split; reflexivity. Qed.
Lemma rot_n e a z : ns e (rot a z) = ns e z. Proof. unfold ns,nr. destruct (rot_s e a z) as [-> ->]. f_equal. pose proof (cs1 a). replace ((cos a*s1 e z-sin a*s2 e z)^2+(sin a*s1 e z+cos a*s2 e z)^2) with ((cos a*cos a+sin a*sin a)*(s1 e z^2+s2 e z^2)) by ring. rewrite H. ring. Qed.
Lemma rot_rel a z : rel z -> rel (rot a z).
Proof. intros R e He. destruct (R e He) as [R1 [R2 R3]]. rewrite rot_n. destruct (rot_s e a z) as [-> ->]. destruct (rot_l e a z He) as [-> ->]. rewrite <- R1,<- R2. destruct (cs_demi a) as [-> ->]. pose proof (cs1 (a/2)) as C. split; [|split; auto]; ring. Qed.
Lemma ech_s e s z : s1 e (ech s z) = s*s1 e z /\ s2 e (ech s z) = s*s2 e z. Proof. destruct e as [|[|e]]; cbn [s1 s2 ech]; split; ring. Qed.
Lemma ech_l e s z : (e<3)%nat -> l1 e (ech s z) = sqrt s*l1 e z /\ l2 e (ech s z) = sqrt s*l2 e z. Proof. revert e. apply t3; split; reflexivity. Qed.
Lemma ech_n e s z : 0<=s -> ns e (ech s z) = s*ns e z. Proof. intro H. unfold ns,nr. destruct (ech_s e s z) as [-> ->]. replace ((s*s1 e z)^2+(s*s2 e z)^2) with (s^2*(s1 e z^2+s2 e z^2)) by ring. rewrite sqrt_mult_alt by apply pow2_ge_0. now rewrite sqrt_pow2. Qed.
Lemma ech_rel s z : 0<s -> rel z -> rel (ech s z).
Proof. intros s0 R e He. destruct (R e He) as [R1 [R2 R3]]. rewrite ech_n by lra. destruct (ech_s e s z) as [-> ->]. destruct (ech_l e s z He) as [-> ->]. rewrite <- R1,<- R2. pose proof (sqrt_sqrt s ltac:(lra)) as Q. split; [|split]. replace ((sqrt s*l1 e z)^2-(sqrt s*l2 e z)^2) with ((sqrt s*sqrt s)*(l1 e z^2-l2 e z^2)) by ring. now rewrite Q. replace (2*(sqrt s*l1 e z)*(sqrt s*l2 e z)) with ((sqrt s*sqrt s)*(2*l1 e z*l2 e z)) by ring. now rewrite Q. now apply Rmult_lt_0_compat. Qed.
Lemma rot_ech a s z : ext10 (rot a (ech s z)) (ech s (rot a z)). Proof. intros i Hi. revert i Hi. apply i10_; cbn [rot ech]; ring. Qed.
Lemma rot_0 z : ext10 (rot 0 z) z. Proof. intros i Hi. revert i Hi. apply i10_; cbn [rot]; replace (0/2) with 0 by field; rewrite cos_0,sin_0; ring. Qed.
Lemma ech_1 z : ext10 (ech 1 z) z. Proof. intros i Hi. revert i Hi. apply i10_; cbn [ech]; rewrite ?sqrt_1; ring. Qed.
Lemma rot_rot a b z : ext10 (rot a (rot b z)) (rot (a+b) z). Proof. intros i Hi. revert i Hi. apply i10_; cbn [rot]; replace ((a+b)/2) with (a/2+b/2) by field; rewrite ?cos_plus,?sin_plus; ring. Qed.
Lemma rot_ext a z z' : ext10 z z' -> ext10 (rot a z) (rot a z'). Proof. intros H i Hi. revert i Hi. apply i10_; cbn [rot]; rewrite !H by lia; reflexivity. Qed.
Lemma ech_ext a z z' : ext10 z z' -> ext10 (ech a z) (ech a z'). Proof. intros H i Hi. revert i Hi. apply i10_; cbn [ech]; rewrite !H by lia; reflexivity. Qed.
Lemma rot_inv a z : ext10 (rot (-a) (rot a z)) z. Proof. intros i Hi. rewrite (rot_rot (-a) a z i Hi). replace (-a+a) with 0 by ring. now apply rot_0. Qed.
(* primitive sur un segment *)
Lemma primL (g:R->R) L : 0<L -> (forall t, 0<=t<=L -> continuous g t) -> exists G, forall t, 0<=t<=L -> is_derive G t (g t).
Proof. intros L0 C. set (cl := fun t => -Rmin (-Rmin t L) 0). assert (B: forall t, 0<=cl t<=L). { intro t. unfold cl,Rmin. destruct (Rle_dec t L); destruct (Rle_dec _ _); lra. } assert (I: forall t, 0<=t<=L -> cl t = t). { intros t Ht. unfold cl,Rmin. destruct (Rle_dec t L); destruct (Rle_dec _ _); lra. }
 assert (Cc: forall t, continuous cl t). { intro t. unfold cl. apply (continuous_opp (V:=R_NormedModule)). apply Outil26.cmin. apply (continuous_opp (V:=R_NormedModule)). apply Outil26.cmin. apply continuous_id. apply continuous_const. apply continuous_const. }
 assert (Ch: forall t, continuous (fun t => g (cl t)) t). { intro t. apply (continuous_comp cl g t). apply Cc. apply C. apply B. }
 exists (fun t => RInt (fun t => g (cl t)) 0 t). intros t Ht. replace (g t) with (g (cl t)) by now rewrite I. apply (is_derive_RInt (fun t => g (cl t)) (fun t => RInt (fun t => g (cl t)) 0 t) 0 t).
 - apply filter_forall. intro s. apply (RInt_correct (V:=R_CompleteNormedModule)). apply (ex_RInt_continuous (V:=R_CompleteNormedModule)). intros z _. apply Ch. - apply Ch. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation atteint := (atteint m1 m2 m3).
Lemma cKq (v:R->vec) t : (forall i, (i<4)%nat -> continuous (fun t => v t i) t) -> continuous (fun t => Kq (v t)) t.
Proof. intro H. assert (Cm: forall f g:R->R, continuous f t -> continuous g t -> continuous (fun t => f t*g t) t) by (intros; now apply (continuous_mult (K:=R_AbsRing))). assert (Cp: forall f g:R->R, continuous f t -> continuous g t -> continuous (fun t => f t+g t) t) by (intros; now apply (continuous_plus (V:=R_NormedModule))). assert (Cd: forall f g:R->R, continuous f t -> continuous g t -> continuous (fun t => f t-g t) t) by (intros; now apply (continuous_minus (V:=R_NormedModule))).
 assert (S_: forall e, continuous (fun t => s1 e (v t)) t /\ continuous (fun t => s2 e (v t)) t) by (intro e; destruct e as [|[|e]]; cbn [s1 s2]; split; auto; try (apply H; lia); apply Cd; apply H; lia).
 assert (Q: forall e, continuous (fun t => mu e*(s1 e (v t)^2+s2 e (v t)^2)) t). { intro e. destruct (S_ e) as [A B]. apply Cm. apply continuous_const. apply (continuous_ext (fun t => s1 e (v t)*s1 e (v t)+s2 e (v t)*s2 e (v t))). intro; eqR; ring. apply Cp; now apply Cm. }
 unfold Base30.Kq,tr. apply (continuous_ext (fun t => (mu 0*(s1 0 (v t)^2+s2 0 (v t)^2)+mu 1*(s1 1 (v t)^2+s2 1 (v t)^2)+mu 2*(s1 2 (v t)^2+s2 2 (v t)^2))*/(2*Ms))). intro; reflexivity. apply Cm; [|apply continuous_const]. apply Cp; [apply Cp|]; apply Q. Qed.
Lemma cW dl (p p':R->vec) t : (forall i, (i<4)%nat -> is_derive (fun t => p t i) t (p' t i)) -> rel (p t) -> continuous (fun t => W dl (p t)) t.
Proof. intros H R. eapply cont_d. apply (dW_ m1 m2 m3 dl p (p' t) t H). now apply rel_n. Qed.
Theorem atteint_maj dl h L (p p':R->vec) (lam G G':R->R) : 0<=dl -> 0<=h -> 0<L -> (forall u, 0<=u<=L -> forall i, (i<4)%nat -> is_derive (fun u => p u i) u (p' u i)) -> (forall u, 0<=u<=L -> forall i, (i<4)%nat -> continuous (fun u => p' u i) u) -> (forall u, 0<=u<=L -> forall i, (i<10)%nat -> continuous (fun u => p u i) u) -> (forall u, 0<=u<=L -> rel (p u)) ->
 (forall u, 0<=u<=L -> 0<lam u) -> (forall u, 0<=u<=L -> continuous lam u) -> (forall u, 0<=u<=L -> is_derive G u (G' u)) -> (forall u, 0<=u<=L -> Kq (p' u)/lam u+lam u*(W dl (p u)+h)<=G' u) -> atteint dl h (p 0) (p L) (G L-G 0).
Proof. intros H0 Hh HL Dp Cp' Cp Rp Lp Lc DG HG. destruct (primL lam L HL Lc) as [t Dt]. destruct (primL (fun u => Kq (p' u)/lam u+lam u*(W dl (p u)+h)) L HL) as [S DS].
 - intros u Hu. apply (continuous_plus (V:=R_NormedModule)). apply (continuous_mult (K:=R_AbsRing) (fun u => Kq (p' u)) (fun u => /lam u)). apply cKq. intros; now apply Cp'. apply (continuous_comp lam Rinv). now apply Lc. pose proof (Lp u Hu). eapply cont_d. auto_derive. lra. reflexivity. apply (continuous_mult (K:=R_AbsRing)). now apply Lc. apply (continuous_plus (V:=R_NormedModule)). apply (cW dl p p'). now apply Dp. now apply Rp. apply continuous_const.
 - apply (atteint_le _ _ _ dl h _ _ (S L-S 0)). 2: now apply (atteint_lisse m1 m2 m3 M1 M2 M3 dl h L p p' lam t S).
   assert (Q: (S L-G L)-(S 0-G 0)<=0*(L-0)); [|lra]. apply (Outil26.acc (fun u => S u-G u) (fun u => (Kq (p' u)/lam u+lam u*(W dl (p u)+h))-G' u)). lra. intros u Hu. apply (is_derive_minus (V:=R_NormedModule)). now apply DS. now apply DG. intros u Hu. specialize (HG u Hu). lra. Qed.
Lemma Kq_rot a z : Kq (rot a z) = Kq z.
Proof. unfold Base30.Kq,tr. destruct (rot_s 0 a z) as [-> ->]. destruct (rot_s 1 a z) as [-> ->]. destruct (rot_s 2 a z) as [-> ->]. assert (Q: forall x y, (cos a*x-sin a*y)^2+(sin a*x+cos a*y)^2 = x^2+y^2). { intros x y. pose proof (cs1 a). replace ((cos a*x-sin a*y)^2+(sin a*x+cos a*y)^2) with ((cos a*cos a+sin a*sin a)*(x^2+y^2)) by ring. rewrite H. ring. } now rewrite !Q. Qed.
Lemma W_rot dl a z : W dl (rot a z) = W dl z. Proof. unfold Base30.W,tr. now rewrite !rot_n. Qed.
Lemma Kq_ech s z : Kq (ech s z) = s^2*Kq z. Proof. pose proof (Ms0 m1 m2 m3 M1 M2 M3). unfold Base30.Kq,tr. destruct (ech_s 0 s z) as [-> ->]. destruct (ech_s 1 s z) as [-> ->]. destruct (ech_s 2 s z) as [-> ->]. field. lra. Qed.
(* le chemin qui tourne *)
Definition Jx (z:vec) : vec := fun i => match i with 0%nat => -z 1%nat | 1%nat => z 0%nat | 2%nat => -z 3%nat | _ => z 2%nat end.
Definition tourne a nu (z v:vec) : vec := fun i => match i with
 | 0%nat => cos a*(v 0%nat-nu*z 1%nat)-sin a*(v 1%nat+nu*z 0%nat) | 1%nat => sin a*(v 0%nat-nu*z 1%nat)+cos a*(v 1%nat+nu*z 0%nat)
 | 2%nat => cos a*(v 2%nat-nu*z 3%nat)-sin a*(v 3%nat+nu*z 2%nat) | _ => sin a*(v 2%nat-nu*z 3%nat)+cos a*(v 3%nat+nu*z 2%nat) end.
Lemma tourne_d (ch:R->R) nu (f:R->vec) (v:vec) t : is_derive ch t nu -> (forall i, (i<4)%nat -> is_derive (fun t => f t i) t (v i)) -> forall i, (i<4)%nat -> is_derive (fun t => rot (ch t) (f t) i) t (tourne (ch t) nu (f t) v i).
Proof. intros Dc Df. assert (Cc: is_derive (fun t => cos (ch t)) t (-(nu*sin (ch t)))). { evar_last. apply (is_derive_comp cos ch). apply is_derive_Reals. apply derivable_pt_lim_cos. exact Dc. unfold scal; simpl; unfold mult; simpl. eqR. ring. } assert (Sc: is_derive (fun t => sin (ch t)) t (nu*cos (ch t))). { evar_last. apply (is_derive_comp sin ch). apply is_derive_Reals. apply derivable_pt_lim_sin. exact Dc. unfold scal; simpl; unfold mult; simpl. eqR. ring. }
 assert (Pm: forall (g k:R->R) g' k', is_derive g t g' -> is_derive k t k' -> is_derive (fun t => g t*k t) t (g'*k t+g t*k')) by (intros; apply (is_derive_mult g k); auto; intros; apply Rmult_comm).
 pose proof (Df 0%nat ltac:(lia)) as d0. pose proof (Df 1%nat ltac:(lia)) as d1. pose proof (Df 2%nat ltac:(lia)) as d2. pose proof (Df 3%nat ltac:(lia)) as d3.
 apply q4; cbn [rot tourne].
 - evar_last. apply (is_derive_minus (fun t => cos (ch t)*f t 0%nat) (fun t => sin (ch t)*f t 1%nat)). exact (Pm _ _ _ _ Cc d0). exact (Pm _ _ _ _ Sc d1). unfold minus,plus,opp; simpl. eqR. ring.
 - evar_last. apply (is_derive_plus (fun t => sin (ch t)*f t 0%nat) (fun t => cos (ch t)*f t 1%nat)). exact (Pm _ _ _ _ Sc d0). exact (Pm _ _ _ _ Cc d1). unfold plus; simpl. eqR. ring.
 - evar_last. apply (is_derive_minus (fun t => cos (ch t)*f t 2%nat) (fun t => sin (ch t)*f t 3%nat)). exact (Pm _ _ _ _ Cc d2). exact (Pm _ _ _ _ Sc d3). unfold minus,plus,opp; simpl. eqR. ring.
 - evar_last. apply (is_derive_plus (fun t => sin (ch t)*f t 2%nat) (fun t => cos (ch t)*f t 3%nat)). exact (Pm _ _ _ _ Sc d2). exact (Pm _ _ _ _ Cc d3). unfold plus; simpl. eqR. ring. Qed.
Lemma crm (c s_ x y:R->R) t : continuous c t -> continuous s_ t -> continuous x t -> continuous y t -> continuous (fun t => c t*x t-s_ t*y t) t. Proof. intros. apply (continuous_minus (V:=R_NormedModule)); now apply (continuous_mult (K:=R_AbsRing)). Qed.
Lemma crp (c s_ x y:R->R) t : continuous c t -> continuous s_ t -> continuous x t -> continuous y t -> continuous (fun t => c t*x t+s_ t*y t) t. Proof. intros. apply (continuous_plus (V:=R_NormedModule)); now apply (continuous_mult (K:=R_AbsRing)). Qed.
Lemma ccs (a:R->R) t : continuous a t -> continuous (fun t => cos (a t)) t /\ continuous (fun t => sin (a t)) t. Proof. intro Ca. split. apply (continuous_comp a cos). auto. apply continuity_pt_filterlim. apply continuity_cos. apply (continuous_comp a sin). auto. apply continuity_pt_filterlim. apply continuity_sin. Qed.
Lemma tourne_c (ch nu:R->R) (f v:R->vec) t : continuous ch t -> continuous nu t -> (forall i, (i<4)%nat -> continuous (fun t => f t i) t) -> (forall i, (i<4)%nat -> continuous (fun t => v t i) t) -> forall i, (i<4)%nat -> continuous (fun t => tourne (ch t) (nu t) (f t) (v t) i) t.
Proof. intros Cc Cn Cf Cv. destruct (ccs ch t Cc) as [C1 C2]. assert (Cm: forall i, (i<4)%nat -> continuous (fun t => nu t*f t i) t) by (intros i Hi; apply (continuous_mult (K:=R_AbsRing) nu (fun t => f t i)); auto).
 assert (A: forall i j, (i<4)%nat -> (j<4)%nat -> continuous (fun t => v t i-nu t*f t j) t) by (intros i j Hi Hj; apply (continuous_minus (V:=R_NormedModule) (fun t => v t i) (fun t => nu t*f t j)); auto). assert (B: forall i j, (i<4)%nat -> (j<4)%nat -> continuous (fun t => v t i+nu t*f t j) t) by (intros i j Hi Hj; apply (continuous_plus (V:=R_NormedModule) (fun t => v t i) (fun t => nu t*f t j)); auto).
 apply q4; cbn [tourne].
 - exact (crm _ _ _ _ t C1 C2 (A 0%nat 1%nat ltac:(lia) ltac:(lia)) (B 1%nat 0%nat ltac:(lia) ltac:(lia))).
 - exact (crp _ _ _ _ t C2 C1 (A 0%nat 1%nat ltac:(lia) ltac:(lia)) (B 1%nat 0%nat ltac:(lia) ltac:(lia))).
 - exact (crm _ _ _ _ t C1 C2 (A 2%nat 3%nat ltac:(lia) ltac:(lia)) (B 3%nat 2%nat ltac:(lia) ltac:(lia))).
 - exact (crp _ _ _ _ t C2 C1 (A 2%nat 3%nat ltac:(lia) ltac:(lia)) (B 3%nat 2%nat ltac:(lia) ltac:(lia))). Qed.
Lemma rot_c (ch:R->R) (f:R->vec) t : continuous ch t -> (forall i, (i<10)%nat -> continuous (fun t => f t i) t) -> forall i, (i<10)%nat -> continuous (fun t => rot (ch t) (f t) i) t.
Proof. intros Cc Cf. destruct (ccs ch t Cc) as [c1 c2]. destruct (ccs (fun t => ch t/2) t) as [c3 c4]. apply (continuous_mult (K:=R_AbsRing) ch (fun _ => /2)). auto. apply continuous_const.
 apply i10_; cbn [rot]; [exact (crm _ _ _ _ t c1 c2 (Cf 0%nat ltac:(lia)) (Cf 1%nat ltac:(lia)))|exact (crp _ _ _ _ t c2 c1 (Cf 0%nat ltac:(lia)) (Cf 1%nat ltac:(lia)))|exact (crm _ _ _ _ t c1 c2 (Cf 2%nat ltac:(lia)) (Cf 3%nat ltac:(lia)))|exact (crp _ _ _ _ t c2 c1 (Cf 2%nat ltac:(lia)) (Cf 3%nat ltac:(lia)))|exact (crm _ _ _ _ t c3 c4 (Cf 4%nat ltac:(lia)) (Cf 5%nat ltac:(lia)))|exact (crp _ _ _ _ t c4 c3 (Cf 4%nat ltac:(lia)) (Cf 5%nat ltac:(lia)))|exact (crm _ _ _ _ t c3 c4 (Cf 6%nat ltac:(lia)) (Cf 7%nat ltac:(lia)))|exact (crp _ _ _ _ t c4 c3 (Cf 6%nat ltac:(lia)) (Cf 7%nat ltac:(lia)))|exact (crm _ _ _ _ t c3 c4 (Cf 8%nat ltac:(lia)) (Cf 9%nat ltac:(lia)))|exact (crp _ _ _ _ t c4 c3 (Cf 8%nat ltac:(lia)) (Cf 9%nat ltac:(lia)))]. Qed.
Lemma Kq_tourne a nu z v : Kq (tourne a nu z v) = Kq v+nu*Dq v (Jx z)+nu^2*Kq z.
Proof. assert (E: ext4 (tourne a nu z v) (rot a (fun i => v i+nu*Jx z i))) by (intros i Hi; revert i Hi; apply q4; cbn [tourne rot Jx]; ring). rewrite (Kq_ext m1 m2 m3 _ _ E),Kq_rot.
 rewrite (Kq_lin m1 m2 m3 M1 M2 M3 v (Jx z) nu (fun i => v i+nu*Jx z i)) by reflexivity. assert (J: Kq (Jx z) = Kq z). { unfold Base30.Kq,tr. cbn [s1 s2 Jx]. field. pose proof (Ms0 m1 m2 m3 M1 M2 M3). lra. } rewrite J. reflexivity. Qed.
End C.
