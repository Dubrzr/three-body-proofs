(* Quand le troisieme corps descend, assez vite pour sa distance, il ne revient plus, et sa vitesse finale est minoree. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Mouv Asy Fin25. Open Scope R_scope.
Definition Phi (m z w:R) := w^2/2+4*(2+m)/z.
Lemma dPhi (z w:R->R) m t w' : z t<>0 -> is_derive z t (w t) -> is_derive w t w' -> is_derive (fun t => Phi m (z t) (w t)) t (w t*w'-4*(2+m)*w t/z t^2).
Proof. intros H H1 H2. unfold Phi. dv. field. auto. Qed.
Section E.
Variables e mm : R. Hypotheses (He : 1/2<e<=1) (Hmm : 0<mm).
Notation Inv := (Mouv.Inv e mm).
Variable x : vec. Hypothesis J : Inv x.
Notation m := (x 6%nat). Notation z := (fun t => mv x t 2%nat). Notation w := (fun t => mv x t 3%nat).
Lemma dPhi_ t : z t<0 -> w t<=0 -> exists l, is_derive (fun t => Phi m (z t) (w t)) t l /\ 0<=l.
Proof. intros Z W. cbv beta in Z,W. pose proof (D_ e mm He Hmm x t 2 J ltac:(lia)) as D2. pose proof (D_ e mm He Hmm x t 3 J ltac:(lia)) as D3. cbn [df] in D2,D3. rewrite (m6 e mm He Hmm x t J) in D3. eexists. split. apply (dPhi z w m t _ ltac:(cbv beta; lra) D2 D3).
 pose proof (mv_I e mm He Hmm x t J) as It. pose proof (bornes e mm He Hmm _ It) as [_ [_ [_ [_ [_ B]]]]]. destruct It as [_ [_ [k0 _]]]. destruct J as [_ [_ [_ [_ [[m0 _] _]]]]]. set (k := mv x t 5%nat) in *. set (z0 := mv x t 2%nat) in *. set (w0 := mv x t 3%nat) in *. rewrite Rabs_left in B by lra.
 replace (w0*(-4*(2+m)*z0*k^3)-4*(2+m)*w0/z0^2) with (4*(2+m)*-w0*((1-(-z0*k)^3)/z0^2)) by (field; lra). assert (A0: 0<=-z0*k) by (apply Rmult_le_pos; lra). assert (A1: (-z0*k)^3<=1^3) by (apply pow_incr; split; [exact A0|exact B]). apply Rmult_le_pos. apply Rmult_le_pos; lra. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. nra. Qed.
Theorem fuite : z 0<0 -> w 0<0 -> 0<Phi m (z 0) (w 0) -> forall t, 0<=t -> z t<=z 0 /\ w t<0 /\ Phi m (z 0) (w 0)<=Phi m (z t) (w t).
Proof. intros Z0 W0 P0. assert (m0: 0<m) by (destruct J as [_ [_ [_ [_ [[m0 _] _]]]]]; exact m0). assert (K: forall t, 0<=t -> (forall s, 0<=s<t -> w s<0) -> z t<=z 0 /\ Phi m (z 0) (w 0)<=Phi m (z t) (w t)).
 { intros t Ht H. assert (Zs: forall s, 0<=s<=t -> z s<=z 0). { intros s Hs. assert (Q: -z 0<=-z s); [|lra]. apply (croit (fun s => -z s) (fun s => -w s) 0 s ltac:(lra)). intros y _. apply (is_derive_opp z y (w y)). exact (D_ e mm He Hmm x y 2 J ltac:(lia)). intros y Hy. specialize (H y ltac:(lra)). cbv beta. lra. }
   split. apply Zs. lra. assert (Wt: w t<=0). { destruct (Req_dec t 0) as [->|N]. lra. assert (Q: 0<=-w t); [|lra]. apply (cont_ferme (fun s => -w s) t 0 ltac:(lra)). apply (continuous_opp w). apply (mv_c e mm He Hmm x t 3 J ltac:(lia)). intros s Hs. specialize (H s Hs). cbv beta. lra. }
   set (l := fun s => mv x s 3%nat*df (mv x s) 3%nat-4*(2+m)*mv x s 3%nat/mv x s 2%nat^2). assert (Ws: forall s, 0<=s<=t -> w s<=0) by (intros s Hs; destruct (Req_dec s t) as [->|]; [exact Wt|apply Rlt_le,H; lra]).
   assert (Dl: forall s, 0<=s<=t -> is_derive (fun t => Phi m (z t) (w t)) s (l s)). { intros s Hs. pose proof (Zs s Hs). apply dPhi. cbv beta in *. lra. exact (D_ e mm He Hmm x s 2 J ltac:(lia)). exact (D_ e mm He Hmm x s 3 J ltac:(lia)). }
   apply (croit (fun t => Phi m (z t) (w t)) l 0 t Ht Dl). intros s Hs. pose proof (Zs s ltac:(lra)) as Zs'. destruct (dPhi_ s ltac:(lra) (Ws s ltac:(lra))) as [l' [D' P']]. rewrite <- (is_derive_unique _ _ _ (Dl s ltac:(lra))). rewrite (is_derive_unique _ _ _ D'). exact P'. }
 assert (W: forall t, 0<=t -> w t<0). { intros t Ht. apply Rnot_le_lt. intro G. destruct (premier (fun t => -1*w t+0) 0 t Ht) as [T [HT [ET PT]]]. apply (ctn_af w). intros s _. apply (mv_c e mm He Hmm x s 3 J ltac:(lia)). lra. lra.
   destruct (K T ltac:(lra)) as [Z1 P1]. intros s Hs. specialize (PT s Hs). lra. assert (E: w T = 0) by lra. cbv beta in E. unfold Phi in P1 at 2. rewrite E in P1. assert (4*(2+m)/mv x T 2%nat<0) by (cbv beta in *; apply Rmult_pos_neg; [lra|apply Rinv_lt_0_compat; lra]). replace (0^2/2) with 0 in P1 by field. lra. }
 intros t Ht. destruct (K t Ht) as [A B]. intros s Hs. apply W; lra. repeat split; auto. Qed.
Theorem fuite_om : z 0<0 -> w 0<0 -> 0<Phi m (z 0) (w 0) -> om x<0 /\ 2*Phi m (z 0) (w 0)<=om x^2.
Proof. intros Z0 W0 P0. pose proof (fuite Z0 W0 P0) as F. set (P := Phi m (z 0) (w 0)) in *. assert (m0: 0<m) by (destruct J as [_ [_ [_ [_ [[m0 _] _]]]]]; exact m0). set (c := sqrt (2*P)). assert (c0: 0<c) by (apply sqrt_lt_R0; lra). assert (c2: c*c = 2*P) by (apply sqrt_sqrt; lra).
 assert (Q: om x<=-c). { apply Rnot_lt_le. intro G. destruct (om_lim e mm He Hmm x J ((om x+c)/2) ltac:(lra)) as [T [T0 H]]. specialize (H T (Rle_refl T)). destruct (F T T0) as [F1 [F2 F3]]. cbv beta in F1,F2,F3,Z0. unfold Phi in F3. assert (N: 4*(2+m)/mv x T 2%nat<0) by (apply Rmult_pos_neg; [lra|apply Rinv_lt_0_compat; lra]).
   assert (W2: c*c<=mv x T 3%nat*mv x T 3%nat) by lra. assert (mv x T 3%nat<=-c) by nra. apply Rabs_le_between in H. lra. }
 split. lra. replace (om x^2) with (-om x*-om x) by ring. rewrite <- c2. apply Rmult_le_compat; lra. Qed.
End E.
(* le critere, a un instant quelconque *)
Theorem critere e mm x T W : 1/2<e<=1 -> 0<mm -> Mouv.Inv e mm x -> mv x T 2%nat<0 -> mv x T 3%nat<0 -> 0<=W -> W^2/2<Phi (x 6%nat) (mv x T 2%nat) (mv x T 3%nat) -> om x < -W.
Proof. intros He Hmm J Z Wn W0 H. pose proof (mv_I e mm He Hmm x T J) as JT. pose proof (m6 e mm He Hmm x T J) as M. pose proof (fun i Hi => mv_0 e mm He Hmm (mv x T) JT i Hi) as E0. pose proof (pow2_ge_0 W).
 destruct (fuite_om e mm He Hmm (mv x T) JT) as [A B]. rewrite E0 by lia. exact Z. rewrite E0 by lia. exact Wn. rewrite !E0,M by lia. lra. rewrite !E0,M in B by lia. rewrite (om_mv e mm He Hmm x T J) in A,B. nra. Qed.
