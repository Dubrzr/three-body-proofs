(* Le moment cinetique, et ce que dessinent les trois corps dans le passe lointain et dans le futur lointain. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Conti Mouv Asy Fin25 Asym25 AnyShape Newton25. Open Scope R_scope.
Lemma t3_ (Q:nat->Prop) : Q 0%nat -> Q 1%nat -> Q 2%nat -> forall i, (i<3)%nat -> Q i. Proof. intros. do 3 (destruct i as [|i]; [assumption|]). lia. Qed.
Lemma dneg (g:R->R) l t : is_derive g (-1*t) l -> is_derive (fun t => g (-1*t)) t (-l).
Proof. intro D. evar_last. apply (is_derive_comp g (fun t => -1*t) t l (-1) D). auto_derive; auto. ring. unfold scal; simpl; unfold mult; simpl. ring. Qed.
(* les positions divisees par le temps suivent les vitesses *)
Theorem draws_ok q s v : s = 1 \/ s = -1 -> (forall i j t, (i<3)%nat -> (j<3)%nat -> is_derive (fun t => pos q i t j) t (vel q i t j)) -> (forall i j, (i<3)%nat -> (j<3)%nat -> vers (fun t => vel q i (s*t) j) (v i j)) -> draws q s v.
Proof. intros Hs D H i j Hi Hj h h0. pose proof (H i j Hi Hj) as V. assert (Q: vers (fun t => pos q i (s*t) j/(s*t)) (v i j)).
 { destruct Hs as [-> | ->].
   - apply (vers_ext (fun t => pos q i t j/t)). intro t. now rewrite Rmult_1_l. apply (pente (fun t => pos q i t j) (fun t => vel q i t j)). intro t. now apply D. apply (vers_ext (fun t => vel q i (1*t) j)). intro t. now rewrite Rmult_1_l. exact V.
   - pose proof (pente (fun t => pos q i (-1*t) j) (fun t => -vel q i (-1*t) j) (-v i j) (fun t => dneg (fun t => pos q i t j) _ t (D i j (-1*t) Hi Hj)) (vers_o _ _ V)) as P. apply vers_o in P. rewrite Ropp_involutive in P. apply (vers_ext (fun t => -(pos q i (-1*t) j/t))); [|exact P]. intro t. unfold Rdiv. replace (/(-1*t)) with (-/t). ring. replace (-1*t) with (-t) by ring. now rewrite Rinv_opp. }
 destruct (V h h0) as [T1 H1]. destruct (Q h h0) as [T2 H2]. exists (Rmax T1 T2). intros t Ht. split. apply H1. eapply Rle_trans; [apply Rmax_l|exact Ht]. apply H2. eapply Rle_trans; [apply Rmax_r|exact Ht]. Qed.
Section S.
Variables (M a m e mm sg f0:R)(x:vec). Hypotheses (HM:0<M)(Ha:0<a)(He:1/2<e<=1)(Hmm:0<mm)(Sg:sg = 1 \/ sg = -1)(J:Mouv.Inv e mm x)(M6:x 6%nat = m).
Let Sg2 : sg*sg = 1. Proof. destruct Sg as [-> | ->]; ring. Qed.
Notation q := (mo M a m sg f0 x). Notation c := (cad M a). Notation X := (X_ M a x). Notation H := (H_ M a f0 x).
Let c0 : 0<c := cad0 M a HM Ha.
Let m0 : 0<m. Proof. destruct J as [_ [_ [_ [_ [[Q _] _]]]]]. now rewrite M6 in Q. Qed.
Lemma spin_ t : spin M M (m*M) q t = sg*(2*M*a^2*c).
Proof. destruct (IX M a m e mm x He Hmm J M6 t) as [Ur _]. unfold spin,swirl. cbn [mo pos vel]. set (r := X 0%nat t) in *. set (u := X 4%nat t) in *. set (p := X 1%nat t). set (h := H t). pose proof (cs_ h) as C. transitivity (2*M*a^2*c*sg*((r*u)*(cos h*cos h+sin h*sin h))). ring. rewrite Ur,C. ring. Qed.
Lemma dpos i j t : (i<3)%nat -> (j<3)%nat -> is_derive (fun t => pos q i t j) t (vel q i t j).
Proof. intros Hi Hj. destruct (mo_newton M a m e mm sg f0 x HM Ha He Hmm Sg2 J M6 t j Hj) as [D0 [_ [D1 [_ [D2 _]]]]]. revert i Hi. apply t3_; assumption. Qed.
(* vitesses limites *)
Section L.
Variables (s Pl Wl Hl:R). Hypotheses (L1 : vers (fun t => X 1%nat (s*t)) Pl) (L4 : vers (fun t => X 4%nat (s*t)) 0) (L3 : vers (fun t => X 3%nat (s*t)) Wl) (L7 : vers (fun t => H (s*t)) Hl).
Lemma Lc : vers (fun t => cos (H (s*t))) (cos Hl). Proof. apply (vers_co cos). apply continuous_cos. exact L7. Qed.
Lemma Ls : vers (fun t => sin (H (s*t))) (sin Hl). Proof. apply (vers_co sin). apply continuous_sin. exact L7. Qed.
Lemma Lx : vers (fun t => c*(a*(X 1%nat (s*t)*cos (H (s*t))-X 4%nat (s*t)*sin (H (s*t))))) (c*a*Pl*cos Hl).
Proof. replace (c*a*Pl*cos Hl) with (c*(a*(Pl*cos Hl+-(0*sin Hl)))) by ring. apply vers_m. apply vers_c. apply vers_m. apply vers_c. apply vers_p. apply vers_m; [exact L1|exact Lc]. apply vers_o. apply vers_m; [exact L4|exact Ls]. Qed.
Lemma Ly : vers (fun t => c*(sg*a*(X 1%nat (s*t)*sin (H (s*t))+X 4%nat (s*t)*cos (H (s*t))))) (c*a*Pl*(sg*sin Hl)).
Proof. replace (c*a*Pl*(sg*sin Hl)) with (c*(sg*a*(Pl*sin Hl+0*cos Hl))) by ring. apply vers_m. apply vers_c. apply vers_m. apply vers_c. apply vers_p. apply vers_m; [exact L1|exact Ls]. apply vers_m; [exact L4|exact Lc]. Qed.
Lemma Lz b : vers (fun t => b*(c*(a*X 3%nat (s*t)))) (b*(c*(a*Wl))). Proof. apply vers_m. apply vers_c. apply vers_m. apply vers_c. apply vers_m. apply vers_c. exact L3. Qed.
Theorem draws_l V phi C : s = 1 \/ s = -1 -> V*cos phi = c*a*Pl*cos Hl -> V*sin phi = c*a*Pl*(sg*sin Hl) -> C = c*a*Wl -> draws q s (triangle M (m*M) V phi C).
Proof. intros Hs E1 E2 E3. assert (K1: m*M/(2*M+m*M) = m/(2+m)) by (field; split; nra). assert (K2: 2*M/(2*M+m*M) = 2/(2+m)) by (field; split; nra). apply draws_ok; auto. exact dpos.
 intros i j Hi Hj. revert j Hj. revert i Hi. apply (t3_ (fun i => forall j, (j<3)%nat -> vers (fun t => vel q i (s*t) j) (triangle M (m*M) V phi C i j))); apply t3_; cbn [mo vel triangle]; rewrite ?E1,?E2,?K1,?K2,?E3.
 - exact Lx. - exact Ly. - replace (-(m/(2+m))*(c*a*Wl)) with (-(m/(2+m))*(c*(a*Wl))) by ring. apply Lz.
 - apply vers_o. exact Lx. - apply vers_o. exact Ly. - replace (-(m/(2+m))*(c*a*Wl)) with (-(m/(2+m))*(c*(a*Wl))) by ring. apply Lz.
 - apply vers_c. - apply vers_c. - replace (2/(2+m)*(c*a*Wl)) with (2/(2+m)*(c*(a*Wl))) by ring. apply Lz. Qed.
End L.
Lemma csg_ h : cos (sg*h) = cos h /\ sin (sg*h) = sg*sin h.
Proof. destruct Sg as [-> | ->]. rewrite !Rmult_1_l. auto. replace (-1*h) with (-h) by ring. rewrite cos_neg,sin_neg. split; ring. Qed.
(* le futur *)
Theorem futur : 0<S2 e x -> exists phi, draws q 1 (triangle M (m*M) (c*a*Sv e x) phi (c*a*om x)).
Proof. intro S0. destruct (angle_lim e mm He Hmm x J S0) as [f F]. exists (sg*(f+f0)). destruct (csg_ (f+f0)) as [E1 E2]. assert (T: forall i l, vers (fun t => mv x t i) l -> vers (fun t => X i (1*t)) l). { intros i l V. apply (vers_ext (fun t => mv x (0+c*t) i)). intro t. unfold X_. now rewrite Rmult_1_l. apply (vers_af (fun t => mv x t i) l c 0 c0 V). }
 apply (draws_l 1 (Sv e x) (om x) (f+f0)); auto.
 - apply T. now apply (p_lim e mm He Hmm x J). - apply T. now apply (u_lim e mm He Hmm x J). - apply T. now apply (w_lim e mm He Hmm x J). - unfold H_. apply vers_p. now apply T. apply vers_c. - now rewrite E1. - now rewrite E2. Qed.
(* le passe : le mouvement a l'envers *)
Theorem passe25 f : 0<S2 e (rev x) -> vers (fun t => mv (rev x) t 7%nat) f -> draws q (-1) (triangle M (m*M) (c*a*Sv e (rev x)) (sg*(-f+f0+PI)) (c*a*om_ x)).
Proof. intros S0 F. pose proof (rev_I e mm x J) as Jr. destruct (csg_ (-f+f0+PI)) as [E1 E2]. rewrite neg_cos in E1. rewrite neg_sin in E2.
 assert (T: forall i l, (i<8)%nat -> (forall t, mv x (-t) i = -mv (rev x) t i) -> vers (fun t => mv (rev x) t i) l -> vers (fun t => X i (-1*t)) (-l)). { intros i l Hi E V. apply (vers_ext (fun t => -mv (rev x) (0+c*t) i)). intro t. unfold X_. rewrite <- E. f_equal. ring. apply vers_o. apply (vers_af (fun t => mv (rev x) t i) l c 0 c0 V). }
 assert (R: forall t i, (i<8)%nat -> mv (rev x) t i = rev (mv x (-t)) i) by (intros t i Hi; now apply (rev_mv e mm He Hmm)).
 apply (draws_l (-1) (-Sv e (rev x)) (om_ x) (-f+f0)); auto.
 - apply T; try lia. intro t. rewrite R by lia. cbn [rev]. ring. now apply (p_lim e mm He Hmm (rev x) Jr).
 - pose proof (u_lim e mm He Hmm (rev x) Jr S0) as U. apply (vers_ext (fun t => mv (rev x) (0+c*t) 4%nat)). intro t. rewrite R by lia. cbn [rev]. unfold X_. f_equal. ring. apply (vers_af (fun t => mv (rev x) t 4%nat) 0 c 0 c0 U).
 - unfold om_. apply T; try lia. intro t. rewrite R by lia. cbn [rev]. ring. now apply (w_lim e mm He Hmm (rev x) Jr).
 - unfold H_. apply vers_p. apply T; try lia. intro t. rewrite R by lia. cbn [rev]. ring. exact F. apply vers_c.
 - rewrite E1. ring. - rewrite E2. ring. Qed.
End S.
