(* Question 7, suite : entre deux alignements la taille est multipliee au plus par une constante. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Champ Flot Bloc4 Lien2 Aire Mono Ricc. Import ListNotations. Open Scope R_scope.
(* un morceau de mouvement : equations, cotes, moment cinetique nul, energie -h *)
Definition Mv7 (y:R->nat->R) (h a b:R) := forall t, a<=t<=b -> (forall i, (i<11)%nat -> is_derive (fun t => y t i) t (Gn 1 (y t) i)) /\ cotes (y t) /\ J3y (y t) = 0 /\ T6y (y t) = 6*(Uy (y t)-h).
Lemma Mv7_inc y h a b a' b' : a<=a' -> b'<=b -> Mv7 y h a b -> Mv7 y h a' b'. Proof. intros A B M t Ht. apply M. lra. Qed.
Definition KR := exp (2*PI/cR).
Lemma cR_p : 0<cR. Proof. unfold cR. lra. Qed.
Lemma KR_1 : 1<=KR. Proof. unfold KR. rewrite <- exp_0. apply Rlt_le,exp_increasing. apply Rdiv_lt_0_compat. pose proof PI_RGT_0. lra. exact cR_p. Qed.
Section T.
Variables (y:R->nat->R)(h:R). Hypothesis h0 : 0<=h.
Notation W := (fun t => Wy (y t)). Notation W1 := (fun t => W1y (y t)). Notation D := (fun t => Dy (y t)). Notation D1 := (fun t => D1y (y t)). Notation r := (fun t => ry (y t)). Notation v := (fun t => v2y (y t)).
Section Pt.
Variables (a b t:R). Hypotheses (M:Mv7 y h a b)(Ht:a<=t<=b).
Lemma M_D i : (i<11)%nat -> is_derive (fun t => y t i) t (Gn 1 (y t) i). Proof. apply (M t Ht). Qed.
Lemma M_c : cotes (y t). Proof. apply (M t Ht). Qed.
Lemma M_J : J3y (y t) = 0. Proof. apply (M t Ht). Qed.
Lemma M_E : T6y (y t) = 6*(Uy (y t)-h). Proof. apply (M t Ht). Qed.
Lemma rp : 0<r t. Proof. apply ry_p. exact M_c. Qed.
Lemma r2 : 3*(r t*r t) = W t. Proof. apply ry2. exact M_c. Qed.
Lemma dr : is_derive r t (W1 t/(6*r t)).
Proof. pose proof rp as R0. unfold ry in *. eapply dval. apply (is_derive_sqrt (fun t => W t/3) t (W1 t/3)). apply (ddiv W t (W1 t) 3). apply dWy. exact M_D. pose proof (Wpos (y t) M_c). lra. cbv beta. field. lra. Qed.
Lemma dF : is_derive (fun t => v t+2*(h*r t)) t (W1 t/(6*r t)*(T6y (y t)/3-W1 t*W1 t/(12*W t))).
Proof. pose proof rp as R0. pose proof r2 as R2. pose proof dr as Dr. pose proof (dW1y y t M_D M_c) as DW. pose proof M_E as E. unfold v2y. eapply dval.
 apply (dadd (fun t => W1 t*W1 t/(36*r t)) (fun t => 2*(h*r t))). apply (dmul (fun t => W1 t*W1 t) (fun t => /(36*r t))). apply (dmul W1 W1); exact DW. apply (dinv (fun t => 36*r t)). apply (dmul (fun _ => 36) r). apply dcst. exact Dr. lra.
 apply (dmul (fun _ => 2) (fun t => h*r t)). apply dcst. apply (dmul (fun _ => h) r). apply dcst. exact Dr.
 cbv beta. cbv beta in *. rewrite <- R2. assert (U: Uy (y t) = T6y (y t)/6+h) by lra. rewrite U. field. lra. Qed.
Hypotheses (Hh:h*r t<=3/100).
Lemma U_big : 2*h<=Uy (y t).
Proof. pose proof rp as R0. destruct (VS (y t) M_c) as [V3 _]. unfold Vy in V3. apply Rmult_le_reg_l with (r t); auto. nra. Qed.
Lemma W2p : 0<=2*T6y (y t)-6*Uy (y t). Proof. pose proof U_big. pose proof M_E. lra. Qed.
Hypotheses (P1:0<W1 t)(Hv:64/10<=v t)(Dn:D t<>0).
Definition Nn t := W t*D1 t/(W1 t*D t).
Definition Rg t := Nn t*Nn t-(2-(Vy (y t)/(2*v t)-h*r t/v t))*Nn t+((Vy (y t)-h*r t)/v t+Sy (y t)/(2*v t)).
Lemma dNn' : is_derive Nn t (-(W1 t/W t)*Rg t).
Proof. pose proof rp as R0. pose proof r2 as R2. pose proof M_E as E. pose proof M_J as J. pose proof (id_aire (y t) J) as Ia. pose proof (dWy y t M_D) as DW. pose proof (dW1y y t M_D M_c) as DW1. pose proof (dDy y t M_D) as DD. pose proof (dD1y y t M_D) as DD1.
 unfold Nn. eapply dval. apply (dmul (fun t => W t*D1 t) (fun t => /(W1 t*D t))). apply (dmul W D1); [exact DW|exact DD1]. apply (dinv (fun t => W1 t*D t)). apply (dmul W1 D); [exact DW1|exact DD]. apply Rmult_integral_contrapositive_currified; [lra|exact Dn].
 cbv beta in *. unfold Rg,Nn,Vy,Sy,v2y. set (k := vp (y t)*vs (y t)-vq (y t)*vr (y t)) in *. set (w := Wy (y t)) in *. set (w1 := W1y (y t)) in *. set (d := Dy (y t)) in *. set (d1 := D1y (y t)) in *. set (u := Uy (y t)) in *. set (s3 := S3y (y t)) in *. set (r0 := ry (y t)) in *. set (t6 := T6y (y t)) in *.
 assert (Ek: k = (w1*d1-2*t6*d)/(2*w)). { apply Rmult_eq_reg_l with (2*w). rewrite Ia. field. rewrite <- R2. nra. rewrite <- R2. nra. } rewrite Ek,E,<- R2. field. repeat split; lra. Qed.
Lemma Rg_ge : ((Nn t-7/8)*(Nn t-7/8)+cR*cR)/2<=Rg t.
Proof. pose proof rp as R0. destruct (VS (y t) M_c) as [V3 [S1 S2]]. pose proof (v2_le (y t) h M_c M_E) as VL. unfold Rg. apply ric_alg; auto; try lra. assert (0<=h*r t) by (apply Rmult_le_pos; lra). cbv beta in *. lra. split; auto. apply Rmult_le_pos; lra. Qed.
Definition Gg t := atan ((Nn t-7/8)/cR)+cR/2*ln (W t).
Lemma dGg : exists l, is_derive Gg t l /\ l<=0.
Proof. pose proof (Wpos (y t) M_c) as W0. pose proof cR_p as c0. pose proof Rg_ge as Q. exists (-(W1 t/W t)*Rg t/cR*/(1+((Nn t-7/8)/cR)^2)+cR/2*(W1 t/W t)). split.
 - unfold Gg. apply (dadd (fun t => atan ((Nn t-7/8)/cR)) (fun t => cR/2*ln (W t))).
   + eapply dval. apply (is_derive_comp atan (fun t => (Nn t-7/8)/cR) t (/(1+((Nn t-7/8)/cR)^2)) (-(W1 t/W t)*Rg t/cR)). * apply is_derive_Reals. pose proof (derivable_pt_lim_atan ((Nn t-7/8)/cR)) as K. exact K.
     * apply (ddiv (fun t => Nn t-7/8) t (-(W1 t/W t)*Rg t) cR). eapply dval. apply (dsub Nn (fun _ => 7/8)). exact dNn'. apply dcst. cbv beta. ring.
     * unfold scal; simpl; unfold mult; simpl. cbv beta. ring.
   + eapply dval. apply (dmul (fun _ => cR/2) (fun t => ln (W t))). apply dcst. apply (is_derive_comp ln W t (/W t) (W1 t)). apply is_derive_Reals. now apply derivable_pt_lim_ln. apply dWy. exact M_D. unfold scal; simpl; unfold mult; simpl. cbv beta. field. lra.
 - set (m := Nn t-7/8) in *. set (g := W1 t/W t). assert (g0: 0<g) by (apply Rdiv_lt_0_compat; auto). assert (B: 0<m*m+cR*cR) by (pose proof (Rle_0_sqr m) as K; unfold Rsqr in K; nra).
   replace (-g*Rg t/cR*/(1+(m/cR)^2)) with (-g*(cR*(Rg t/(m*m+cR*cR)))) by (field; split; lra). assert (H: 1/2<=Rg t/(m*m+cR*cR)). { apply Rmult_le_reg_r with (m*m+cR*cR); auto. unfold Rdiv at 2. rewrite Rmult_assoc,Rinv_l by lra. lra. } assert (cR*(1/2)<=cR*(Rg t/(m*m+cR*cR))) by (apply Rmult_le_compat_l; lra). nra. Qed.
End Pt.
(* v^2 reste grand, et la taille croit, tant que h r <= 3/100 *)
Lemma persiste a b : a<=b -> Mv7 y h a b -> (forall t, a<=t<=b -> h*r t<=3/100) -> 0<W1 a -> 647/100<=v a -> forall t, a<=t<=b -> 0<W1 t /\ 64/10<=v t.
Proof. intros ab M H P1 Pv t Ht. assert (Q: forall t, a<=t<=b -> W1 a<=W1 t). { intros u Hu. apply (mono W1 (fun t => 2*T6y (y t)-6*Uy (y t))). lra. intros s Hs. apply dW1y. apply (M_D a b s M). lra. apply (M_c a b s M). lra. intros s Hs. apply (W2p a b s M ltac:(lra)). apply H. lra. }
 split. pose proof (Q t Ht). lra. assert (G: v a+2*(h*r a)<=v t+2*(h*r t)). { apply (mono (fun t => v t+2*(h*r t)) (fun t => W1 t/(6*r t)*(T6y (y t)/3-W1 t*W1 t/(12*W t)))). lra. intros s Hs. apply (dF a b s M). lra.
   intros s Hs. assert (Is: a<=s<=b) by lra. pose proof (rp a b s M Is) as R0. pose proof (Q s Is). apply Rmult_le_pos. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. lra. pose proof (cauchy (y s)) as K. pose proof (Wpos (y s) (M_c a b s M Is)) as W0. apply Rmult_le_reg_r with (12*W s). lra. unfold Rminus. rewrite Rmult_plus_distr_r. replace (-(W1 s*W1 s/(12*W s))*(12*W s)) with (-(W1 s*W1 s)) by (field; lra). nra. }
 pose proof (H t Ht). pose proof (rp a b a M ltac:(lra)) as R0. assert (0<=h*r a) by (apply Rmult_le_pos; lra). lra. Qed.
(* sans alignement : W est multiplie au plus par KR *)
Lemma sans a b : a<=b -> Mv7 y h a b -> (forall t, a<=t<=b -> h*r t<=3/100) -> (forall t, a<=t<=b -> 0<W1 t /\ 64/10<=v t) -> (forall t, a<=t<=b -> D t<>0) -> W b<=KR*W a.
Proof. intros ab M H P N. pose proof (Wpos (y a) (M_c a b a M ltac:(lra))) as Wa. pose proof (Wpos (y b) (M_c a b b M ltac:(lra))) as Wb. pose proof cR_p as c0.
 assert (G: Gg b<=Gg a). { apply (monoi Gg (Derive Gg)); auto; intros t Ht; destruct (dGg a b t M Ht (H t Ht) (proj1 (P t Ht)) (proj2 (P t Ht)) (N t Ht)) as [l [L1 L2]]. rewrite (is_derive_unique _ _ _ L1). exact L1. rewrite (is_derive_unique _ _ _ L1). exact L2. }
 unfold Gg in G. pose proof (atan_bound ((Nn a-7/8)/cR)) as Ba. pose proof (atan_bound ((Nn b-7/8)/cR)) as Bb. set (A1 := atan ((Nn a-7/8)/cR)) in *. set (A2 := atan ((Nn b-7/8)/cR)) in *. clearbody A1 A2.
 assert (L: ln (W b)<=2*PI/cR+ln (W a)). { apply Rmult_le_reg_l with (cR/2). lra. replace (cR/2*(2*PI/cR+ln (W a))) with (PI+cR/2*ln (W a)) by (field; lra). lra. }
 cbv beta in *. rewrite <- (exp_ln (Wy (y b))) by auto. rewrite <- (exp_ln (Wy (y a))) by auto. unfold KR. rewrite <- exp_plus. destruct L as [L|L]; [apply Rlt_le,exp_increasing; exact L|rewrite L; lra]. Qed.
(* avec au plus n alignements *)
Lemma avec l : forall a b, a<=b -> Mv7 y h a b -> (forall t, a<=t<=b -> h*r t<=3/100) -> (forall t, a<=t<=b -> 0<W1 t /\ 64/10<=v t) -> (forall t, a<t<b -> D t = 0 -> In t l) -> W b<=KR^(2^(length l))*W a.
Proof. pose proof KR_1 as K1. assert (Kn: forall n, 1<=KR^n) by (intro; apply pow_R1_Rle; auto). induction l as [|z l IH]; intros a b ab M H P N.
 - cbn [length Nat.pow pow]. rewrite Rmult_1_r. pose proof (Wpos (y a) (M_c a b a M ltac:(lra))) as Wa. destruct ab as [ab| ->]. 2:{ nra. } apply (bouts W W a b KR ab). apply (ex_derive_continuous W). exists (W1 b). apply dWy. apply (M_D a b b M). lra. apply (ex_derive_continuous W). exists (W1 a). apply dWy. apply (M_D a b a M). lra. lra.
   intros s t Hs Hst Ht. apply (sans s t); auto. apply (Mv7_inc y h a b); auto; lra. intros; apply H; lra. intros; apply P; lra. intros u Hu Z. apply (N u ltac:(lra) Z).
 - assert (E: KR^(2^(length (z::l))) = KR^(2^length l)*KR^(2^length l)). { rewrite <- pow_add. f_equal. cbn [length Nat.pow]. lia. } rewrite E. set (k := KR^(2^length l)) in *. assert (k1: 1<=k) by apply Kn. pose proof (Wpos (y a) (M_c a b a M ltac:(lra))) as Wa.
   destruct (Rlt_dec a z) as [Za|Za]; [destruct (Rlt_dec z b) as [Zb|Zb]|].
   + assert (A1: W z<=k*W a). { apply IH. lra. apply (Mv7_inc y h a b); auto; lra. intros; apply H; lra. intros; apply P; lra. intros t Ht Z. destruct (N t ltac:(lra) Z) as [->|I]; auto. lra. }
     assert (A2: W b<=k*W z). { apply IH. lra. apply (Mv7_inc y h a b); auto; lra. intros; apply H; lra. intros; apply P; lra. intros t Ht Z. destruct (N t ltac:(lra) Z) as [->|I]; auto. lra. } cbv beta in *. rewrite Rmult_assoc. eapply Rle_trans; [exact A2|]. apply Rmult_le_compat_l; lra.
   + assert (A: W b<=k*W a). { apply IH; auto. intros t Ht Z. destruct (N t Ht Z) as [->|I]; auto. lra. } cbv beta in *. rewrite Rmult_assoc. eapply Rle_trans; [exact A|]. apply Rmult_le_compat_l; [lra|]. rewrite <- (Rmult_1_l (Wy (y a))) at 1. apply Rmult_le_compat_r; lra.
   + assert (A: W b<=k*W a). { apply IH; auto. intros t Ht Z. destruct (N t Ht Z) as [->|I]; auto. lra. } cbv beta in *. rewrite Rmult_assoc. eapply Rle_trans; [exact A|]. apply Rmult_le_compat_l; [lra|]. rewrite <- (Rmult_1_l (Wy (y a))) at 1. apply Rmult_le_compat_r; lra. Qed.
(* sans hypothese sur la taille intermediaire : elle ne peut pas atteindre L *)
Theorem croissance l a b L : a<=b -> Mv7 y h a b -> 0<L -> (forall x:nat->R, cotes x -> Wy x<=L -> h*ry x<=3/100) -> 0<W1 a -> 647/100<=v a -> (forall t, a<t<b -> D t = 0 -> In t l) -> KR^(2^(length l))*W a<L -> forall t, a<=t<=b -> W t<L.
Proof. intros ab M L0 HL P1 Pv N K t Ht. pose proof KR_1 as K1. assert (Kn: 1<=KR^(2^length l)) by (apply pow_R1_Rle; auto). pose proof (Wpos (y a) (M_c a b a M ltac:(lra))) as Wa. apply Rnot_le_lt. intro F. destruct (premier W a t L ltac:(lra)) as [u [Hu [Eu Bu]]]; auto.
 - intros s Hs. apply (ex_derive_continuous W). exists (W1 s). apply dWy. apply (M_D a b s M). lra. - cbv beta in *. nra.
 - assert (Mu: Mv7 y h a u) by (apply (Mv7_inc y h a b); auto; lra). assert (H: forall s, a<=s<=u -> h*r s<=3/100). { intros s Hs. apply HL. apply (M_c a b s M). lra. destruct (Req_dec s u) as [->|ne]. rewrite Eu. lra. apply Rlt_le,Bu. lra. }
   pose proof (persiste a u ltac:(lra) Mu H P1 Pv) as P. pose proof (avec l a u ltac:(lra) Mu H P (fun s Hs => N s ltac:(lra))) as Q. cbv beta in *. rewrite Eu in Q. lra. Qed.
End T.
