(* Pour tout s assez petit : un tore invariant pour chaque rayon dont les frequences sont diophantiennes, tous ensemble, avec leur constante de Lipschitz. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat Iter Tore Echelle Init Init2 Init3 Init4 Dioph. Import ListNotations. Open Scope R_scope.
Section K.
Variables (al:R*R)(b bi:nat->nat->R)(q g:nat->nat->list mot)(rho:R)(Wq V:nat->R)(Wm Vm gam:R)(t1:nat).
Hypotheses (Hbi:forall c c', (c<2)%nat -> (c'<2)%nat -> b c 0%nat*bi 0%nat c'+b c 1%nat*bi 1%nat c' = dl c c').
Hypotheses (r0:0<rho)(Hq:forall j, ser (fun n => wps rho (q j n)) (Wq j))(HWm:forall j, Wq j<=Wm)(Hg:forall j, ser (fun n => wps rho (g j n)) (V j))(HV:forall j, V j<=Vm)(H5:forall j, ord5 (g j)).
Hypothesis NF : forall j X, (j<4)%nat -> bv X rho -> val (q j) X = RR al b j X+val (g j) X.
Hypotheses (Hgam:0<gam)(Ht1:(1<=t1)%nat).
Notation D s := (DD al b s gam t1). Notation tau := (tau t1). Notation Gg := (Gg b gam). Notation A1 := (A1 b).
Definition Ycst := 4+(Bz b bi+1)+20+(1+Gg)*(INR (fact tau)*20^tau)+4*Wm*/rho+32*Wm*(/rho*/rho).
Definition Ccst := (Ycst*2^tau)^87*Cx b rho Vm.
Definition scst := Rmin 1 (Rmin (rho/(2*(A1+1))) (/(2*(Ccst+1)))).
Lemma Wm0 : 0<=Wm. Proof. eapply Rle_trans; [|apply (HWm 0%nat)]. eapply ser_pos; [|apply Hq]. intro n. apply wps0. lra. Qed.
Lemma Gg0 : 0<=Gg. Proof. unfold Dioph.Gg. pose proof (Bb0 b). assert (0</gam) by now apply Rinv_0_lt_compat. apply Rplus_le_le_0_compat. lra. repeat apply Rmult_le_pos; lra. Qed.
Lemma parts : 0<=Bz b bi+1 /\ 0<=(1+Gg)*(INR (fact tau)*20^tau) /\ 0<=4*Wm*/rho /\ 0<=32*Wm*(/rho*/rho).
Proof. pose proof Wm0. pose proof Gg0. pose proof (Bi0 bi). pose proof (Bb0 b). pose proof (A3 b). assert (0</rho) by now apply Rinv_0_lt_compat. split. unfold Bz. lra. split. apply Rmult_le_pos. lra. apply Rmult_le_pos. apply pos_INR. apply pow_le. lra. split; repeat apply Rmult_le_pos; lra. Qed.
Lemma Ccst0 : 0<=Ccst. Proof. destruct parts as [a1 [a2 [a3 a4]]]. unfold Ccst. apply Rmult_le_pos. apply pow_le. apply Rmult_le_pos. unfold Ycst. lra. apply pow_le. lra. apply (Cx0 b g rho V Vm r0 Hg HV). Qed.
Lemma scst0 : 0<scst<=1. Proof. pose proof Ccst0. pose proof (A3 b). unfold scst. split. apply Rmin_glb_lt. lra. apply Rmin_glb_lt. apply Rdiv_lt_0_compat; lra. apply Rinv_0_lt_compat. lra. apply Rmin_l. Qed.
Theorem kam1 s : 0<s<=scst -> exists T0 T1:nat->Lam (D s)*(R*R)->R,
 (forall i, (i<4)%nat -> @bd _ (cb (D s)) (1/2) (fun p => T0 i p-KK (rad (D s)) (h0 (D s)) i p) (2*(s*(Ccst*s)))) /\
 (forall i p, (i<4)%nat -> Rabs (T0 i p)<=A1+1) /\ (forall j p, (j<4)%nat -> PV (Ps s q) j T0 p = T1 j p) /\
 (forall i, (i<4)%nat -> pairs (fun _ => (0,0)) (sig i) (T0 i) /\ pairs (omL al b s (D s)) (sig i) (T1 i)).
Proof. intros [s0 s1]. pose proof scst0 as [c0 c1]. pose proof Ccst0 as cc. pose proof (A3 b) as a3. pose proof Wm0 as w0. pose proof Gg0 as g0. destruct parts as [p1 [p2 [p3 p4]]]. pose proof (Cx0 b g rho V Vm r0 Hg HV) as x0. assert (Hs: 0<s<=1) by lra.
 assert (s2: s*(A1+1)<=rho/2). { apply Rle_trans with (rho/(2*(A1+1))*(A1+1)). apply Rmult_le_compat_r. lra. apply Rle_trans with scst; auto. unfold scst. eapply Rle_trans; [apply Rmin_r|apply Rmin_l]. right. field. lra. }
 assert (s3: Ccst*s<=1/2). { apply Rle_trans with ((Ccst+1)*/(2*(Ccst+1))). apply Rmult_le_compat; try lra. apply Rle_trans with scst; auto. unfold scst. eapply Rle_trans; [apply Rmin_r|apply Rmin_r]. right. field. lra. }
 assert (is0: 0</s) by (apply Rinv_0_lt_compat; lra). assert (ir: 0</rho) by now apply Rinv_0_lt_compat.
 pose proof (depart al b bi s (D s) Hs (HDD al b s gam t1) Hbi q g rho Wq V Vm r0 Hq Hg HV H5 NF s2 1 ltac:(lra)) as G.
 assert (Ez: z0 tau Ycst (s*Cx b rho Vm) = Ccst*s) by (unfold z0,Ccst; ring).
 destruct (tore (CB (D s)) (omL al b s (D s)) (Gm b s gam) tau s) with (Ps := Ps s q) (rho := rho/s) (a := A1+1) (e := rho/(4*s)) (W := fun j => /s*Wq j) (r0 := 1) (Y0 := Ycst) (B0 := Bz b bi) (a0 := A1) (x0 := s*Cx b rho Vm) (S0 := S0 al b bi s (D s)) as [T0 [T1 [H1 [H2 [H3 H4]]]]].
 all: try (rewrite Ez).
 - unfold Dioph.tau. lia.
 - unfold Gm. apply Rmult_le_pos; auto. apply Rlt_le,Rinv_0_lt_compat. nra.
 - intros k l Hk. now apply sin0D.
 - intros k Hk. now apply cotD.
 - exact Hs.
 - intro j. unfold Ps. apply ser_sc; [lra|apply Hq].
 - apply Rdiv_lt_0_compat; lra.
 - lra.
 - apply Rmult_le_reg_l with s; [lra|]. replace (s*(A1+1+2*(rho/(4*s)))) with (s*(A1+1)+rho/2) by (field; lra). replace (s*(rho/s)) with rho by (field; lra). lra.
 - lra.
 - unfold Ycst. lra.
 - pose proof (Bb0 b). pose proof (Bi0 bi). split. unfold Bz. lra. unfold Ycst. lra.
 - unfold Ycst. lra.
 - replace (20/1) with 20 by field. apply Rle_trans with ((1+Gg)*(INR (fact tau)*20^tau)). apply Rmult_le_compat_r. apply Rmult_le_pos. apply pos_INR. apply pow_le. lra. unfold Gm. replace ((1+Gg*/(s*s))*(s*s)) with (s*s+Gg) by (field; lra). nra. unfold Ycst. lra.
 - intro j. replace (2*(/(rho/(4*s))*/(rho/(4*s)))*(/s*Wq j)) with (32*Wq j*(/rho*/rho)*s) by (field; lra). apply Rmult_le_compat_r. lra. apply Rle_trans with (32*Wm*(/rho*/rho)). apply Rmult_le_compat_r. apply Rmult_le_pos; lra. specialize (HWm j). lra. unfold Ycst. lra.
 - apply Rmult_le_pos; lra.
 - exact s3.
 - lra.
 - assert (0<=s*(Ccst*s)) by (apply Rmult_le_pos; [lra|apply Rmult_le_pos; lra]). assert (s*(Ccst*s)<=1*(1/2)) by (apply Rmult_le_compat; try lra; apply Rmult_le_pos; lra). lra.
 - assert (s*(Ccst*s)<=1*(1/2)) by (apply Rmult_le_compat; try lra; apply Rmult_le_pos; lra). apply Rle_trans with 1. lra. apply Rmult_le_reg_l with s. lra. replace (s*(rho/(4*s))) with (rho/4) by (field; lra). assert (s*19<=s*(A1+1)) by (apply Rmult_le_compat_l; lra). lra.
 - exact G.
 - exists T0,T1. split; [|split; [exact H2|split; [exact H3|exact H4]]]. intros i Hi. destruct (H1 i Hi) as [Q _]. rewrite Ez in Q. exact Q. Qed.
End K.
