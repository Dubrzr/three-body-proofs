(* Ce que devient le mouvement special quand on remonte le temps : la paire rejoint un mouvement circulaire uniforme, le visiteur une vitesse limite. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Speciale Limite23 Famille Contin Depuis Faible Seuil Retour. Open Scope R_scope.
Lemma dA_ (h z u:R->R) K t w : z t<>0 -> is_derive h t (u t^2) -> is_derive z t w -> is_derive (fun t => K/z t^2-(h t-t)) t (-2*K*w/z t^3-(u t^2-1)).
Proof. intros H1 H2 H3. dv. field. lra. Qed.
Section E.
Variable e : R. Hypothesis He : 0<e<1/2.
Notation Inv := (Inv e). Notation sg := (sg e). Notation Y := (Y e).
Section M.
Variable m : R. Hypothesis M : 0<m<=2.
Notation x := (Y m).
Let J : Inv x := Y_inv e He m M.
Notation z := (fun s => mv x s 2%nat).
Lemma m6 s : mv x s 6%nat = m. Proof. rewrite (mu e He x s J). reflexivity. Qed.
Lemma zloin s : s<=0 -> mv x s 2%nat<=-8+2*sg*s.
Proof. intro s0. assert (Q: mv x s 2%nat-2*sg*s<=mv x 0 2%nat-2*sg*0). { apply (croit (fun t => mv x t 2%nat-2*sg*t) (fun t => mv x t 3%nat-2*sg) s 0 s0). intros t _. exact (dlin (fun t => mv x t 2%nat) (2*sg) t _ (dz e He _ t J)). intros t Ht. destruct (passe e He m t M ltac:(lra)) as [_ [W _]]. lra. } rewrite (Z0 e He m M) in Q. lra. Qed.
Lemma petit s : s<=0 -> let q := -mv x s 2%nat in 8<=q /\ Rabs (mv x s 1%nat)<=/q /\ 0<=mv x s 4%nat-1<=/q /\ mv x s 4%nat-1<=16/q^3.
Proof. intros s0 q. destruct (passe e He m s M s0) as [A1 [_ [A3 [A4 A5]]]]. rewrite m6 in A3,A5. fold q in A3,A5. assert (q8: 8<=q) by (unfold q; lra). assert (q3: 64*q<=q^3). { replace (q^3) with (q*q*q) by ring. apply Rmult_le_compat_r. lra. nra. } assert (Iq: 0</q) by (apply Rinv_0_lt_compat; lra).
 assert (V: forall v, 0<=v -> v*q^3<=16 -> v<=/q). { intros v Hv H. apply Rmult_le_reg_r with q. lra. rewrite Rinv_l by lra. assert (v*(64*q)<=v*q^3) by (apply Rmult_le_compat_l; auto). lra. } split; auto. split. apply V. apply Rabs_pos. lra. split. split. lra. apply V; lra. apply Rmult_le_reg_r with (q^3). apply pow_lt; lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by (apply pow_nonzero; lra). lra. Qed.
Definition Kp := 12/sg.
Theorem phase : exists f, forall s, s<=0 -> Rabs (mv x s 7%nat-s-f)<=Kp/(mv x s 2%nat)^2.
Proof. pose proof (sg0 e He) as S0. assert (K0: 0<Kp) by (unfold Kp; apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]). set (A := fun s => mv x s 7%nat-s).
 assert (dA: forall s, is_derive A s (mv x s 4%nat^2-1)). { intro s. pose proof (dlin (fun s => mv x s 7%nat) 1 s _ (mv_d e He x s 7 J ltac:(lia))) as D. cbn [df] in D. eapply is_derive_ext; [|exact D]. intro t. unfold A. change (mv x t 7%nat-1*t = mv x t 7%nat-t). ring. }
 assert (Mo: forall a b, a<=b -> b<=0 -> A a<=A b). { intros a b ab b0. apply (croit A _ a b ab (fun t _ => dA t)). intros t Ht. cbv beta. destruct (petit t ltac:(lra)) as [_ [_ [U _]]]. nra. }
 assert (Mb: forall a b, a<=b -> b<=0 -> A b-A a<=Kp/mv x b 2%nat^2-Kp/mv x a 2%nat^2). { intros a b ab b0. assert (Q: Kp/mv x a 2%nat^2-A a<=Kp/mv x b 2%nat^2-A b); [|lra].
   apply (croit (fun t => Kp/mv x t 2%nat^2-A t) (fun t => -2*Kp*mv x t 3%nat/mv x t 2%nat^3-(mv x t 4%nat^2-1)) a b ab).
   - intros t Ht. destruct (petit t ltac:(lra)) as [q8 _]. apply (dA_ (fun t => mv x t 7%nat) (fun t => mv x t 2%nat) (fun t => mv x t 4%nat) Kp t). lra. exact (mv_d e He x t 7 J ltac:(lia)). now apply (dz e He).
   - intros t Ht. cbv beta. destruct (petit t ltac:(lra)) as [q8 [_ [U U2]]]. destruct (passe e He m t M ltac:(lra)) as [_ [W _]]. set (q := -mv x t 2%nat) in *. replace (mv x t 2%nat) with (-q) by (unfold q; ring). set (w := mv x t 3%nat) in *. set (u := mv x t 4%nat) in *. assert (q3: 0<q^3) by (apply pow_lt; lra).
     replace (-2*Kp*w/(-q)^3) with (2*Kp*w/q^3) by (field; lra). assert (Iq: /q<=1). { rewrite <- Rinv_1. apply Rinv_le_contravar; lra. } assert (B1: u^2-1<=48/q^3). { replace (48/q^3) with (3*(16/q^3)) by (field; lra). set (V := 16/q^3) in *. assert (0<=(u-1)*(2-u)) by (apply Rmult_le_pos; lra). nra. }
     assert (B2: 48/q^3<=2*Kp*w/q^3). { unfold Rdiv. apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat; auto. replace 48 with (2*Kp*(2*sg)) by (unfold Kp; field; lra). apply Rmult_le_compat_l; lra. } lra. }
 (* la borne inferieure *)
 assert (Lb: forall s, s<=0 -> forall t, t<=0 -> A s-Kp/mv x s 2%nat^2<=A t). { intros s s0 t t0. destruct (petit s s0) as [q8 _]. assert (P: forall v, v<=-8 -> 0<Kp/v^2) by (intros v Hv; apply Rmult_lt_0_compat; [auto|apply Rinv_0_lt_compat; nra]). pose proof (P (mv x s 2%nat) ltac:(lra)). destruct (Rle_dec t s) as [L|L]. pose proof (Mb t s L s0). destruct (petit t t0) as [q8' _]. pose proof (P (mv x t 2%nat) ltac:(lra)). lra. pose proof (Mo s t ltac:(lra) t0). lra. }
 destruct (completeness (fun v => exists t, t<=0 /\ v = -A t)) as [g [U L]]. exists (-(A 0-Kp/mv x 0 2%nat^2)). intros v [t [t0 ->]]. pose proof (Lb 0 ltac:(lra) t t0). lra. exists (-A 0). exists 0. split; auto. lra.
 exists (-g). intros s s0. fold (A s). assert (G1: -A s<=g) by (apply U; now exists s). assert (G2: g<=-(A s-Kp/mv x s 2%nat^2)) by (apply L; intros v [t [t0 ->]]; pose proof (Lb s s0 t t0); lra). apply Rabs_le. lra. Qed.
Definition Wi := sqrt (2*(2+m)/m*e).
Lemma Wi0 : 2*sg<=Wi. Proof. pose proof (sg0 e He) as S0. unfold Wi. rewrite <- (sqrt_square (2*sg)) by lra. apply sqrt_le_1_alt. replace (2*sg*(2*sg)) with (4*(sg*sg)) by ring. rewrite (sg2 e He). apply Rmult_le_compat_r. lra. now apply cm_. Qed.
Lemma vlim s : s<=0 -> Rabs (mv x s 3%nat-Wi)<=9/sg*/(-mv x s 2%nat).
Proof. intro s0. pose proof (sg0 e He) as S0. pose proof Wi0 as W0. destruct (petit s s0) as [q8 [P [U _]]]. destruct (passe e He m s M s0) as [_ [W _]]. pose proof (mv_I e He x s J) as Js. pose proof (nrjw e _ Js) as N. pose proof (kz e He _ Js) as K. rewrite m6 in N. destruct Js as [_ [_ [k0 _]]]. set (q := -mv x s 2%nat) in *. rewrite Rabs_left in K by (unfold q in q8; lra). fold q in K. set (w := mv x s 3%nat) in *. set (k := mv x s 5%nat) in *.
 assert (Iq: 0</q) by (apply Rinv_0_lt_compat; lra). assert (Iq8: /q<=/8) by (apply Rinv_le_contravar; lra). assert (Kq: k<=/q) by (apply Rmult_le_reg_r with q; [lra|rewrite Rinv_l by lra; exact K]).
 assert (W2: Wi^2 = 2*(2+m)/m*e). { unfold Wi. simpl. rewrite Rmult_1_r. apply sqrt_sqrt. apply Rmult_le_pos; [pose proof (cm_ m M)|]; lra. }
 (* la paire a peu d'energie *)
 destruct (passe e He m s M s0) as [_ [_ [A3 [_ A5]]]]. rewrite m6 in A3,A5. fold q in A3,A5. assert (q3: 512<=q^3) by (replace 512 with (8^3) by ring; apply pow_incr; lra).
 assert (Bm: Bb (mv x s)<=m*/q/8). { unfold Bb. rewrite <- (pow2_abs (mv x s 1%nat)). set (v := mv x s 4%nat-1) in *. set (p := Rabs (mv x s 1%nat)) in *. assert (p0: 0<=p) by apply Rabs_pos. assert (A1: p<=m/128) by (assert (p*512<=p*q^3) by (apply Rmult_le_compat_l; auto); lra). assert (A2: v<=m/64) by (assert (v*512<=v*q^3) by (apply Rmult_le_compat_l; lra); lra).
   assert (B1: p^2<=m/128*/q) by (replace (p^2) with (p*p) by ring; apply Rmult_le_compat; lra). assert (B2: v^2<=m/64*/q) by (replace (v^2) with (v*v) by ring; apply Rmult_le_compat; lra). assert (0<m*/q) by (apply Rmult_lt_0_compat; lra). lra. }
 assert (B0: 0<=Bb (mv x s)) by (unfold Bb; pose proof (pow2_ge_0 (mv x s 4%nat-1)); pose proof (pow2_ge_0 (mv x s 1%nat)); lra).
 assert (D: Rabs ((w-Wi)*(w+Wi))<=33*/q). { replace ((w-Wi)*(w+Wi)) with (w^2-Wi^2) by ring. rewrite N,W2. replace (2*(2+m)/m*(e+4*m*k-Bb (mv x s)/2)-2*(2+m)/m*e) with (8*(2+m)*k-(2+m)*(Bb (mv x s)/m)) by (field; lra).
   assert (Bm': 0<=Bb (mv x s)/m<=/q/8). { split. apply Rmult_le_pos; auto. apply Rlt_le,Rinv_0_lt_compat; lra. apply Rmult_le_reg_r with m. lra. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l by lra. lra. } assert (0<=(2+m)*k<=4*/q) by (split; [apply Rmult_le_pos; lra|apply Rmult_le_compat; lra]). assert (0<=(2+m)*(Bb (mv x s)/m)<=4*(/q/8)) by (split; [apply Rmult_le_pos; lra|apply Rmult_le_compat; lra]). apply Rabs_le. lra. }
 rewrite Rabs_mult,(Rabs_right (w+Wi)) in D by lra. pose proof (Rabs_pos (w-Wi)) as D0. apply Rmult_le_reg_r with (4*sg). lra. apply Rle_trans with (Rabs (w-Wi)*(w+Wi)). apply Rmult_le_compat_l; lra. eapply Rle_trans; [exact D|]. replace (9/sg*/q*(4*sg)) with (36*/q) by (field; lra). lra. Qed.
(* tout est petit assez loin dans le passe *)
Theorem passe_lim : exists f, forall eps, 0<eps -> exists S, S<=0 /\ forall s, s<=S -> Rabs (mv x s 0%nat-1)<=eps /\ Rabs (mv x s 1%nat)<=eps /\ Rabs (mv x s 4%nat-1)<=eps /\ Rabs (mv x s 7%nat-s-f)<=eps /\ Rabs (mv x s 3%nat-Wi)<=eps /\ mv x s 2%nat<=-/eps.
Proof. destruct phase as [f Hf]. exists f. intros eps E0. pose proof (sg0 e He) as S0. assert (K0: 0<Kp) by (unfold Kp; apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]). assert (K1: 0<9/sg) by (apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]). set (C := 1+Kp+9/sg). set (Q := C/eps). assert (Q0: 0<Q) by (unfold Q; apply Rmult_lt_0_compat; [unfold C; lra|now apply Rinv_0_lt_compat]).
 exists (-(Q/(2*sg))). assert (Z: 0<=Q/(2*sg)) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra]). split. lra. intros s Hs. assert (s0: s<=0) by lra. pose proof (zloin s s0) as Zs. destruct (petit s s0) as [q8 [P [U _]]]. pose proof (Hf s s0) as F. pose proof (vlim s s0) as W.
 assert (Eq: 2*sg*s<=-Q). { apply Rle_trans with (2*sg*-(Q/(2*sg))). apply Rmult_le_compat_l; lra. right. field. lra. } set (q := -mv x s 2%nat) in *. assert (qQ: Q<=q) by (unfold q; lra). assert (Iq: 0</q) by (apply Rinv_0_lt_compat; lra).
 assert (B: C*/q<=eps). { apply Rmult_le_reg_r with q. lra. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. apply Rle_trans with (eps*Q). unfold Q. right. field. lra. apply Rmult_le_compat_l; lra. } unfold C in B. assert (B1: 0<Kp*/q) by (now apply Rmult_lt_0_compat). assert (B2: 0<9/sg*/q) by (now apply Rmult_lt_0_compat).
 split. { destruct (mv_I e He x s J) as [Ur [r0 _]]. set (r := mv x s 0%nat) in *. set (u := mv x s 4%nat) in *. rewrite Rabs_left1 by nra. nra. } split. lra. split. rewrite Rabs_right; lra. split.
 { eapply Rle_trans; [exact F|]. replace (mv x s 2%nat^2) with (q*q) by (unfold q; ring). apply Rle_trans with (Kp*/q); [|lra]. unfold Rdiv. apply Rmult_le_compat_l. lra. apply Rinv_le_contravar. lra. nra. }
 split. fold q in W. lra. assert (/eps<=q); [|unfold q in *; lra]. apply Rle_trans with Q; auto. unfold Q,Rdiv. rewrite <- (Rmult_1_l (/eps)) at 1. apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat; auto. unfold C; lra. Qed.
End M.
End E.
