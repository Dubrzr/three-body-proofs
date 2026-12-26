(* The theorem: any past and any future, among the four final motions of Chazy, for three equal masses. The statement is in Fates.v. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Outils Topo1 Phy Loin Orb Depart Passage Fen Chemin Orbite Absence Suites Seize Asym Horloge Fates Final20. Open Scope R_scope.
(* sur le bord r = rc - dl de la fenetre, l'astre vient de l'infini avec une vitesse non nulle *)
Lemma bord_H r p : Box r p -> r = rc-dl -> 4/10000000<=H (zb r p) (wb r p) 0 /\ 0<wb r p 0 /\ zb r p 0 = 142.
Proof. intros B Er. pose proof (Hw_b r p B) as Hh. pose proof (Inv_Dep r p B) as I. assert (Z: zb r p 0 = 142) by (rewrite zb_eq,Ropp_0,z0_ by auto; ring). assert (W: wb r p 0 = sqrt (6*Hw r p)) by (rewrite wb_eq,Ropp_0 by auto; exact (mv_0 _ I 3%nat ltac:(lia))). split; [|split; auto; rewrite W; apply sqrt_lt_R0; lra].
 unfold H. rewrite Z,W. replace (sqrt (6*Hw r p)^2) with (sqrt (6*Hw r p)*sqrt (6*Hw r p)) by ring. rewrite sqrt_sqrt by lra. unfold Hw. destruct B as [_ Hp]. apply Rabs_le_between in Hp. assert (Ep: r = Rb) by exact Er. rewrite Ep. clear Er Ep.
 assert (K1: 703256390/100000000000<=/sqrt (Rb^2+142^2)) by (apply isq_ge; [lra|unfold Rb,rc,dl; lra]). assert (U: 1341067748/10000000000<=/Rb<=1341067749/10000000000) by (unfold Rb,rc,dl; split; lra). set (v := /Rb) in *. set (k := /sqrt (Rb^2+142^2)) in *. clearbody v k. assert (P2: p^2<=(p0+Pp)^2) by (unfold p0,Pp in *; nra). assert (V2: v^2<=1341067748/10000000000*(2*v)-(1341067748/10000000000)^2+1/1000000000000) by nra. unfold p0,Pp in *. nra. Qed.
Theorem every_fate : every_fate_statement.
Proof. intros before after. destruct (seize (fof before) (fof after)) as [r [p [B [Past Fut]]]]. pose proof (Inv_Dep r p B) as I. set (x := Dep r p) in *. assert (X7: x 7%nat = 0) by reflexivity. exists (mo_ x). split. exact (newton_ x I X7). split. exact (nc_ x I). split. exact (mom_ x I). split. exact (ener_ x I). split.
 - apply (fate_gen x I (-1) (zb r p) (wb r p) (fun t => -ec x (-1*t))).
   + intros t Ht. pose proof (ec_mon x I X7 (-1*t) 0 ltac:(lra)) as Q. rewrite (ec_0 x I X7) in Q. lra.
   + intros E HE. exists (-cT x (-E)). split. pose proof (T_mon x I (-E) 0 ltac:(lra)) as Q. rewrite (T_0 x I X7) in Q. lra. replace (-1*-cT x (-E)) with (cT x (-E)) by ring. rewrite (ec_T x I X7). ring.
   + intros t Ht. rewrite zb_eq,wb_eq,Ropp_involutive,Rabs_Ropp by auto. split; reflexivity.
   + destruct before; cbn [fof L2 Res] in *; auto.
     * exact (para (bar x) (bar_I x I) 0 Past).
     * destruct (bord_H r p B Past) as [H1 [H2 H3]]. change (zb r p 0) with (cz (bar x) 0) in H3. destruct (hyper (bar x) (bar_I x I) 0 (4/10000000) ltac:(lra) ltac:(rewrite H3; lra) H2 H1) as [_ Q]. exact Q.
 - apply (fate_gen x I 1 (zx r p) (wx r p) (fun t => ec x (1*t))).
   + intros t Ht. pose proof (ec_mon x I X7 0 (1*t) ltac:(lra)) as Q. rewrite (ec_0 x I X7) in Q. lra.
   + intros E HE. exists (cT x E). split. pose proof (T_mon x I 0 E ltac:(lra)) as Q. rewrite (T_0 x I X7) in Q. lra. rewrite Rmult_1_l. apply (ec_T x I X7).
   + intros t Ht. split; reflexivity.
   + destruct after; cbn [fof L2 Res] in *; auto.
     * exact (para x I T1 Fut).
     * destruct (sortie r p B) as [Z1 [W1 [_ [_ [Gp _]]]]]. destruct (hyper x I T1 (4/100000) ltac:(lra) Z1 (proj1 W1) (Gp Fut)) as [_ Q]. exact Q. Qed.
