(* Contraction : apres multiplication par une matrice fixe, les trois quantites lues varient presque comme les trois parametres. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Huit5 Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Val Ech Point2 Repere Pasok Pasok3 Coupe Depart ProgH Huit1 Huit2 Huit3 Huit4 Huit10 Huit11 Huit12 Huit13 Huit14. Import ListNotations. Open Scope R_scope.
Section K.
Variables (k:boi)(C:list (list BigZ.t))(nu de:BigZ.t). Hypotheses (K:contracte k C nu de = true)(d0:(0<Num.zz de)%Z).
(* demi-largeurs de la boite, en reels *)
Definition lar (i:nat) := match i with O => iz (bdp k)/u1 | 1%nat => iz (bdl k)/u1 | _ => hc (bfin k)*eB k end.
Definition cr (i l:nat) := iz (ci C i l)/u1.
Definition dd2 := IZR (2^Num.zz (sb (bfin k))).
Lemma ctr_M : exists M, matrice k = Some (true,M) /\ ctr k C M nu de = true.
Proof. unfold contracte in K. destruct (matrice k) as [[b M]|]; [|discriminate]. apply andb_true_iff in K as [-> Q]. now exists M. Qed.
Lemma ctr_b : (0<Num.zz (sa (bfin k)))%Z /\ (0<=Num.zz (sb (bfin k)))%Z /\ 0<eB k.
Proof. destruct ctr_M as [M [HM _]]. unfold matrice in HM. destruct (suiteD (bpas k) (debut (bp k) (bdp k) (bl k) (bdl k)) col0) as [[X C']|] eqn:Su; [|discriminate]. destruct (ser (bfin k) X) as [[V w]|] eqn:Se; [|discriminate]. destruct (serD (bfin k) (map plat X++C')) as [[V2 w2]|] eqn:Sd; [|discriminate]. cbv zeta in HM.
 injection HM as HB _. apply andb_true_iff in HB as [HB _]. unfold fenB in HB. cbv zeta in HB. apply andb_true_iff in HB as [HB _]. apply andb_true_iff in HB as [HB _]. apply andb_true_iff in HB as [HB Ep]. apply andb_true_iff in HB as [HB Bl]. apply andb_true_iff in HB as [HB Bm]. apply andb_true_iff in HB as [Bp Cs]. destruct (bon_h _ Bp). split; auto. split; auto. now apply eB0. Qed.
Lemma dd2p : 0<dd2. Proof. unfold dd2. apply IZR_lt. apply Z.pow_pos_nonneg. lia. apply ctr_b. Qed.
Lemma ech_ok j : iz (ech k j) = lar j*u1*dd2.
Proof. pose proof u1p as Up. pose proof dd2p as Dp. destruct ctr_b as [_ [q _]]. unfold dd2 in *. destruct j as [|[|j]]; unfold ech,lar.
 - rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2,mult_IZR by exact q. field. lra.
 - rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2,mult_IZR by exact q. field. lra.
 - rewrite zmul. unfold hc,hh,eB. field. lra. Qed.
Theorem contr (u u':nat->R) mu : 0<=mu -> cube u -> cube u' -> (forall j, (j<3)%nat -> Rabs (u j-u' j)<=mu) -> (forall j, (j<3)%nat -> 0<=lar j) ->
 forall i, (i<3)%nat -> Rabs (lar i*(u i-u' i)-(cr i 0*(GB k u 0-GB k u' 0)+cr i 1*(GB k u 1-GB k u' 1)+cr i 2*(GB k u 2-GB k u' 2)))<=iz nu/iz de*(mu*lar i).
Proof. intros m0 Hu Hu' Hm Lp i Hi. destruct ctr_M as [M [HM HC]]. pose proof (mat k M u u' HM Hu Hu') as [m [Pm Em]]. pose proof u1p as Up. pose proof dd2p as Dp. assert (de0: 0<iz de) by (now apply IZR_lt).
 assert (Pr: forall j l, (j<3)%nat -> (l<3)%nat -> Rabs (m j l*u1-iz (c0 (mc M j l)))<=iz (ray (mc M j l))). { intros j l Hj Hl. destruct (Pm j l Hj Hl) as [U [HU Q]]. now apply (ray_ok U). }
 assert (EE: forall j, (j<3)%nat -> Rabs ((if Nat.eqb i j then 1 else 0)-(cr i 0*m j 0%nat+cr i 1*m j 1%nat+cr i 2*m j 2%nat))*(u1*u1)<=iz (eij C M i j)).
 { intros j Hj. pose proof (Pr j 0%nat Hj ltac:(lia)) as r0. pose proof (Pr j 1%nat Hj ltac:(lia)) as r1. pose proof (Pr j 2%nat Hj ltac:(lia)) as r2. rewrite <- (Rabs_right (u1*u1)) by (apply Rle_ge,Rlt_le,Rmult_lt_0_compat; exact Up). rewrite <- Rabs_mult. unfold eij. rewrite !zadd,!zmul,!zabs,zsub,!zadd,!zmul.
   assert (Ed: iz (if Nat.eqb i j then (Un*Un)%bigZ else 0%bigZ) = (if Nat.eqb i j then 1 else 0)*(u1*u1)). { destruct (Nat.eqb i j). rewrite zmul. change (iz Un) with u1. ring. change (iz 0%bigZ) with 0. ring. } rewrite Ed.
   set (dl := if Nat.eqb i j then 1 else 0). set (a0 := iz (ci C i 0)). set (a1 := iz (ci C i 1)). set (a2 := iz (ci C i 2)). set (g0 := iz (c0 (mc M j 0))) in *. set (g1 := iz (c0 (mc M j 1))) in *. set (g2 := iz (c0 (mc M j 2))) in *.
   replace ((dl-(cr i 0*m j 0%nat+cr i 1*m j 1%nat+cr i 2*m j 2%nat))*(u1*u1)) with ((dl*(u1*u1)-(a0*g0+a1*g1+a2*g2))-(a0*(m j 0%nat*u1-g0)+a1*(m j 1%nat*u1-g1)+a2*(m j 2%nat*u1-g2))) by (unfold cr; fold a0 a1 a2; field; lra).
   assert (T: forall a b c d, Rabs (a-(b+c+d))<=Rabs a+(Rabs b+Rabs c+Rabs d)). { intros a b c d. unfold Rminus. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. apply Rplus_le_compat_l. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat_r. apply Rabs_triang. }
   eapply Rle_trans; [apply T|]. rewrite !Rabs_mult. apply Rplus_le_compat_l. apply Rplus_le_compat; [apply Rplus_le_compat|]; (apply Rmult_le_compat_l; [apply Rabs_pos|assumption]). }
 set (v := fun j => lar j*(u j-u' j)). assert (Ev: forall l, (l<3)%nat -> GB k u l-GB k u' l = m 0%nat l*v 0%nat+m 1%nat l*v 1%nat+m 2%nat l*v 2%nat) by (intros l Hl; rewrite (Em l Hl); unfold v,lar; reflexivity).
 rewrite !Ev by lia. fold (v i). set (e := fun j => (if Nat.eqb i j then 1 else 0)-(cr i 0*m j 0%nat+cr i 1*m j 1%nat+cr i 2*m j 2%nat)) in *.
 replace (v i-(cr i 0*(m 0%nat 0%nat*v 0%nat+m 1%nat 0%nat*v 1%nat+m 2%nat 0%nat*v 2%nat)+cr i 1*(m 0%nat 1%nat*v 0%nat+m 1%nat 1%nat*v 1%nat+m 2%nat 1%nat*v 2%nat)+cr i 2*(m 0%nat 2%nat*v 0%nat+m 1%nat 2%nat*v 1%nat+m 2%nat 2%nat*v 2%nat))) with (e 0%nat*v 0%nat+e 1%nat*v 1%nat+e 2%nat*v 2%nat) by (unfold e; destruct i as [|[|[|i]]]; try lia; cbn [Nat.eqb]; ring).
 assert (Vb: forall j, (j<3)%nat -> Rabs (v j)<=mu*lar j). { intros j Hj. unfold v. rewrite Rabs_mult,(Rabs_right (lar j)) by (apply Rle_ge; auto). rewrite Rmult_comm. apply Rmult_le_compat_r; auto. }
 (* la verification entiere *)
 unfold ctr in HC. rewrite forallb_forall in HC. assert (Ii: In i [0%nat;1%nat;2%nat]) by (cbn; lia). specialize (HC i Ii). rewrite BigZ.spec_leb in HC. apply Z.leb_le in HC. apply IZR_le in HC. rewrite !zmul,!zadd,!zmul,!ech_ok in HC. change (iz Un) with u1 in HC.
 assert (P: forall j, (j<3)%nat -> Rabs (e j*v j)*(u1*u1)<=mu*lar j*iz (eij C M i j)). { intros j Hj. rewrite Rabs_mult. replace (Rabs (e j)*Rabs (v j)*(u1*u1)) with (Rabs (v j)*(Rabs (e j)*(u1*u1))) by ring. apply Rmult_le_compat. apply Rabs_pos. apply Rmult_le_pos. apply Rabs_pos. apply Rlt_le,Rmult_lt_0_compat; exact Up. auto. now apply EE. }
 pose proof (P 0%nat ltac:(lia)) as P0. pose proof (P 1%nat ltac:(lia)) as P1. pose proof (P 2%nat ltac:(lia)) as P2.
 assert (T: Rabs (e 0%nat*v 0%nat+e 1%nat*v 1%nat+e 2%nat*v 2%nat)<=Rabs (e 0%nat*v 0%nat)+Rabs (e 1%nat*v 1%nat)+Rabs (e 2%nat*v 2%nat)) by (eapply Rle_trans; [apply Rabs_triang|]; apply Rplus_le_compat_r,Rabs_triang).
 set (E0 := iz (eij C M i 0)) in *. set (E1 := iz (eij C M i 1)) in *. set (E2 := iz (eij C M i 2)) in *.
 assert (HC': (lar 0*E0+lar 1*E1+lar 2*E2)*iz de<=iz nu*(lar i*(u1*u1))). { apply (Rmult_le_reg_r (u1*dd2)). apply Rmult_lt_0_compat; [exact Up|exact Dp]. eapply Rle_trans; [|eapply Rle_trans; [exact HC|]]; apply Req_le; ring. }
 apply (Rmult_le_reg_r (u1*u1*iz de)). apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; exact Up|exact de0].
 replace (iz nu/iz de*(mu*lar i)*(u1*u1*iz de)) with (mu*(iz nu*(lar i*(u1*u1)))) by (field; lra).
 apply Rle_trans with (mu*((lar 0*E0+lar 1*E1+lar 2*E2)*iz de)). 2: apply Rmult_le_compat_l; assumption.
 replace (Rabs (e 0%nat*v 0%nat+e 1%nat*v 1%nat+e 2%nat*v 2%nat)*(u1*u1*iz de)) with (Rabs (e 0%nat*v 0%nat+e 1%nat*v 1%nat+e 2%nat*v 2%nat)*(u1*u1)*iz de) by ring. replace (mu*((lar 0*E0+lar 1*E1+lar 2*E2)*iz de)) with ((mu*(lar 0*E0+lar 1*E1+lar 2*E2))*iz de) by ring. apply Rmult_le_compat_r. lra.
 apply Rle_trans with ((Rabs (e 0%nat*v 0%nat)+Rabs (e 1%nat*v 1%nat)+Rabs (e 2%nat*v 2%nat))*(u1*u1)). apply Rmult_le_compat_r. apply Rlt_le,Rmult_lt_0_compat; exact Up. exact T. lra. Qed.
(* unicite : si les trois quantites sont nulles aux deux points, les deux points sont egaux *)
Theorem unique_zero (u u':nat->R) : (Num.zz nu<Num.zz de)%Z -> (forall j, (j<3)%nat -> 0<lar j) -> cube u -> cube u' -> (forall i, (i<3)%nat -> GB k u i = 0) -> (forall i, (i<3)%nat -> GB k u' i = 0) -> forall j, (j<3)%nat -> u j = u' j.
Proof. intros nd Lp Hu Hu' Z Z'. assert (de0: 0<iz de) by (now apply IZR_lt). apply IZR_lt in nd. set (d := fun j => Rabs (u j-u' j)). set (mu := Rmax (d 0%nat) (Rmax (d 1%nat) (d 2%nat))).
 assert (M0: forall j, (j<3)%nat -> d j<=mu). { intros j Hj. unfold mu. destruct j as [|[|[|j]]]; try lia. apply Rmax_l. eapply Rle_trans; [apply Rmax_l|apply Rmax_r]. eapply Rle_trans; [apply Rmax_r|apply Rmax_r]. }
 assert (m0: 0<=mu) by (eapply Rle_trans; [apply Rabs_pos|apply (M0 0%nat); lia]).
 assert (B: forall i, (i<3)%nat -> d i<=iz nu/iz de*mu). { intros i Hi. pose proof (contr u u' mu m0 Hu Hu' M0 (fun j Hj => Rlt_le _ _ (Lp j Hj)) i Hi) as Q. rewrite !Z,!Z' in Q by lia. replace (lar i*(u i-u' i)-(cr i 0*(0-0)+cr i 1*(0-0)+cr i 2*(0-0))) with (lar i*(u i-u' i)) in Q by ring. pose proof (Lp i Hi) as li. rewrite Rabs_mult,(Rabs_right (lar i)) in Q by lra. fold (d i) in Q. apply (Rmult_le_reg_l (lar i)); auto. lra. }
 assert (E: mu<=iz nu/iz de*mu). { unfold mu at 1. apply Rmax_lub. apply B; lia. apply Rmax_lub; apply B; lia. } assert (mu = 0). { apply Rle_antisym; auto. apply Rnot_lt_le. intro P. assert (iz nu/iz de<1). { apply (Rmult_lt_reg_r (iz de)); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l; lra. } assert (iz nu/iz de*mu<1*mu) by (now apply Rmult_lt_compat_r). lra. }
 intros j Hj. pose proof (M0 j Hj) as Q. rewrite H in Q. unfold d in Q. pose proof (Rabs_pos (u j-u' j)). apply Rminus_diag_uniq. apply Rabs_eq_0. lra. Qed.
End K.
