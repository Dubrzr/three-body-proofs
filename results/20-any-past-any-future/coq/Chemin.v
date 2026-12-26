(* Un chemin qui traverse la fenetre donne, apres une longue absence, un autre chemin qui la traverse. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Outils Topo1 Phy Loin Orb Depart Passage Fen. Open Scope R_scope.
Notation Hx x := (H (cz x) (cw x)). Notation Gx x := (G (cz x) (cw x)). Notation Rx x := (Rev (cz x) (cw x) T1). Notation Ax x := (Ab (cz x) (cw x) T1).
Lemma cont_eps (f:R->R) s0 e : continuous f s0 -> 0<e -> exists d, 0<d /\ forall s, Rabs (s-s0)<d -> Rabs (f s-f s0)<e.
Proof. intros C e0. destruct (proj1 (filterlim_locally f (f s0)) C (mkposreal e e0)) as [d Hd]. exists d. split. apply cond_pos. intros s Hs. exact (Hd s Hs). Qed.
Lemma eps_cont (f:R->R) s0 : (forall e, 0<e -> exists d, 0<d /\ forall s, Rabs (s-s0)<d -> Rabs (f s-f s0)<e) -> continuous f s0.
Proof. intro H. apply filterlim_locally. intros [e e0]. destruct (H e e0) as [d [d0 Hd]]. exists (mkposreal d d0). intros s Hs. exact (Hd s Hs). Qed.
Section Un_depart.
Variables r p : R. Hypothesis B : Box r p. Notation x := (Dep r p).
Let I : Inv x := Inv_Dep r p B.
Lemma sortie : 95.8<=cz x T1 /\ 0<cw x T1<=507/1000 /\ -46/100000<=Hx x T1 /\ (p = p0-Pp -> GK (cz x) (cw x) 130 T1<=-(3/1000000)) /\ (p = p0+Pp -> 4/100000<=Hx x T1) /\ -0.8685<=cu x T1-1<=-0.863 /\ 0.0098<=cp_ x T1<=0.0288.
Proof. assert (Pp0: 0<Pp) by (unfold Pp; lra). assert (dl0: 0<dl) by (unfold dl; lra). destruct B as [Hr Hp]. set (a := (p-p0)/Pp). set (b := (r-rc)/dl).
 assert (Ha: Rabs a<=1) by (unfold a,Rdiv; rewrite Rabs_mult,(Rabs_right (/Pp)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto); apply Rmult_le_reg_r with Pp; auto; rewrite Rmult_assoc,Rinv_l by lra; lra).
 assert (Hb: Rabs b<=1) by (unfold b,Rdiv; rewrite Rabs_mult,(Rabs_right (/dl)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto); apply Rmult_le_reg_r with dl; auto; rewrite Rmult_assoc,Rinv_l by lra; lra).
 assert (Er: r = rc+b*dl) by (unfold b; field; lra). assert (Ep: p = p0+a*Pp) by (unfold a; field; lra). destruct (passage a b Ha Hb r p Er Ep) as [Z [W [E1 [E2 [E3 [R1 Q1]]]]]]. fold (cz x T1) in *. fold (cw x T1) in *. fold (cr x T1) in *. fold (cp_ x T1) in *. destruct (Iv_ x I T1) as [Ur _].
 assert (Hz: Hx x T1 = (cw x T1^2/6*cz x T1-4)/cz x T1) by (unfold Loin.H; field; lra). assert (Gz: GK (cz x) (cw x) 130 T1 = (cw x T1^2/6*cz x T1-4)/cz x T1+130/cz x T1^3) by (unfold GK; now rewrite Hz). rewrite Hz,Gz. clear Hz Gz.
 set (z := cz x T1) in *. set (w := cw x T1) in *. set (rr := cr x T1) in *. set (pp := cp_ x T1) in *. set (u := cu x T1) in *. clearbody z w rr pp u. set (e := w^2/6*z-4) in *. clearbody e. assert (Iz: 0</z) by (apply Rinv_0_lt_compat; lra). assert (Iz1: /z<=/95.8) by (apply Rinv_le_contravar; lra). assert (Iz2: /96.1<=/z) by (apply Rinv_le_contravar; lra).
 assert (Ez: e/z = e*/z) by reflexivity. assert (Tz: 130/z^3 = 130*(/z*/z)*/z) by (field; lra). rewrite Ez,Tz. set (v := /z) in *. clearbody v. assert (Vb: 0.010405<=v<=0.0104385) by lra. split. lra. split. lra. split. nra. split.
 { intro Ea. assert (Ea': a = -1) by (unfold a; rewrite Ea; field; lra). specialize (E2 Ea'). assert (Vv: v*v<=0.0104385*0.0104385) by nra. assert (Q: e+130*(v*v)<=-0.000334) by lra. replace (e*v+130*(v*v)*v) with ((e+130*(v*v))*v) by ring. nra. } split.
 { intro Ea. assert (Ea': a = 1) by (unfold a; rewrite Ea; field; lra). specialize (E3 Ea'). nra. }
 assert (Ub: /7.6<=u<=/7.3). { assert (Uu: u = /rr) by (apply Rmult_eq_reg_l with rr; [rewrite Rinv_r by lra; exact Ur|lra]). rewrite Uu. split; apply Rinv_le_contravar; lra. } split. lra. split; nra. Qed.
End Un_depart.
