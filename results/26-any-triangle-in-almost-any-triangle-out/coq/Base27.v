(* Le dernier trajet : une rencontre, puis les trois corps s'en vont pour toujours. On sait viser toute forme voisine de la forme ideale. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot Prog26 Outil26 Kep Cote Cote2 Demi Passage27 Flot26 Fam26 Leg27 Vol27 Lip27 Reg27 Fut27 Outil27 Pas27. Import ListNotations. Open Scope R_scope.
Lemma moy' (g g':R->R) l K : 0<=K -> (forall t, 2<=t -> is_derive g t (g' t)) -> (forall t, 2<=t -> Rabs (l-g' t)<=K/t) -> Va (fun t => g t/t) l.
Proof. intros HK D H e He. destruct (moy g g' l K HK D H e He) as [T [_ HT]]. now exists T. Qed.
Section B.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Mb := (m2+m3). Notation MM := (m1+m2+m3). Notation nu := (m3/(m2+m3)). Notation kP := (m2*m3/(m2+m3)). Notation kV := (m1*(m1+m2+m3)/(m2+m3)).
(* huit nombres : la fin v = (w,u), puis la forme voulue T = (w,u) *)
Definition va (w u:R) := Mb/MM*(w-nu*u).
Definition imz (v T:vec) := im_ (T 2%nat) (T 3%nat) (va (T 0%nat) (T 2%nat)) (va (T 1%nat) (T 3%nat)) (v 2%nat) (v 3%nat) (va (v 0%nat) (v 2%nat)) (va (v 1%nat) (v 3%nat)).
Definition rez (v T:vec) := re_ (T 2%nat) (T 3%nat) (va (T 0%nat) (T 2%nat)) (va (T 1%nat) (T 3%nat)) (v 2%nat) (v 3%nat) (va (v 0%nat) (v 2%nat)) (va (v 1%nat) (v 3%nat)).
Definition n2 (v:vec) := va (v 0%nat) (v 2%nat)^2+va (v 1%nat) (v 3%nat)^2.
Definition ecz (v T:vec) := n2 v-n2 T*(kP*(v 2%nat^2+v 3%nat^2)+kV*n2 v).
Lemma kin_n v : kT m1 m2 m3 v = kP*(v 2%nat^2+v 3%nat^2)+kV*n2 v. Proof. unfold kT,kin,n2,va. field. split; lra. Qed.
(* les vitesses d'un etat, comme fin *)
Definition fin (x:vec) : vec := fun i => x (4+i)%nat.
Definition pho (T x:vec) := ecz (fin x) T.
Lemma va_so x l : va (so m2 m3 x l 4) (so m2 m3 x l 6) = va (x 4%nat) (x 6%nat) /\ va (so m2 m3 x l 5) (so m2 m3 x l 7) = va (x 5%nat) (x 7%nat).
Proof. unfold va,so. cbv zeta. split; f_equal; ring. Qed.
Lemma so_n x l : so m2 m3 x l 6^2+so m2 m3 x l 7^2 = x 6%nat^2+x 7%nat^2. Proof. unfold so. cbv zeta. apply Zn'. lra. Qed.
Lemma pho_so T x l : ecz (fun i => so m2 m3 x l (4+i)) T = pho T x.
Proof. unfold pho,ecz,n2,fin. cbn [Nat.add]. destruct (va_so x l) as [-> ->]. rewrite so_n. reflexivity. Qed.
(* regularite de ces fonctions, sur une boite *)
Definition bx N (z:vec) := forall i, (i<8)%nat -> Rabs (z i)<=N.
Definition co (v T:vec) : vec := fun i => if Nat.ltb i 4 then v i else T (i-4)%nat.
Section Bx.
Variable N : R. Hypothesis N0 : 0<=N.
Lemma LBx i : (i<8)%nat -> LB 8 (bx N) (fun z => z i). Proof. intro Hi. apply (LB_p 8 (bx N) i N); auto. Qed.
Lemma n8 : (0<8)%nat. Proof. lia. Qed.
Ltac lbp := first [apply LB_c; lia|apply LBx; lia]. Ltac lb := repeat first [lbp|apply LB_plus|apply LB_minus|apply LB_opp|apply LB_mult|apply LB_sq]; try exact n8.
Definition d4 (z:vec) : vec := fun i => z (4+i)%nat.
Lemma LB3 : LB 8 (bx N) (fun z => imz z (d4 z)) /\ LB 8 (bx N) (fun z => rez z (d4 z)) /\ LB 8 (bx N) (fun z => ecz z (d4 z)).
Proof. unfold imz,rez,ecz,im_,re_,n2,va,d4. cbn [Nat.add]. repeat split; lb. Qed.
Lemma lip3 : exists C, 0<=C /\ forall v v' T T' D, (forall i, (i<4)%nat -> Rabs (v i)<=N /\ Rabs (v' i)<=N /\ Rabs (T i)<=N /\ Rabs (T' i)<=N) -> (forall i, (i<4)%nat -> Rabs (v i-v' i)<=D /\ Rabs (T i-T' i)<=D) ->
 Rabs (imz v T-imz v' T')<=C*D /\ Rabs (rez v T-rez v' T')<=C*D /\ Rabs (ecz v T-ecz v' T')<=C*D.
Proof. destruct LB3 as [[C1 [b1 [c1 [_ [_ H1]]]]] [[C2 [b2 [c2 [_ [_ H2]]]]] [C3 [b3 [c3 [_ [_ H3]]]]]]]. exists (C1+C2+C3). split. lra. intros v v' T T' D HN HD. set (z := co v T). set (z' := co v' T').
 assert (Bz: bx N z /\ bx N z'). { split; intros i Hi; unfold z,z',co; destruct (Nat.ltb i 4) eqn:E; [apply Nat.ltb_lt in E; apply (HN i E)|apply Nat.ltb_ge in E; apply (HN (i-4)%nat); lia|apply Nat.ltb_lt in E; apply (HN i E)|apply Nat.ltb_ge in E; apply (HN (i-4)%nat); lia]. } destruct Bz as [Bz Bz'].
 assert (Dz: forall i, (i<8)%nat -> Rabs (z i-z' i)<=D). { intros i Hi. unfold z,z',co. destruct (Nat.ltb i 4) eqn:E. apply Nat.ltb_lt in E. now apply HD. apply Nat.ltb_ge in E. apply (HD (i-4)%nat). lia. } assert (D0: 0<=D) by (eapply Rle_trans; [|apply (Dz 0%nat); lia]; apply Rabs_pos).
 specialize (H1 z z' D Bz Bz' Dz). specialize (H2 z z' D Bz Bz' Dz). specialize (H3 z z' D Bz Bz' Dz). assert (0<=C1*D) by now apply Rmult_le_pos. assert (0<=C2*D) by now apply Rmult_le_pos. assert (0<=C3*D) by now apply Rmult_le_pos. rewrite !Rmult_plus_distr_r.
 change (Rabs (imz v T-imz v' T')<=C1*D) in H1. change (Rabs (rez v T-rez v' T')<=C2*D) in H2. change (Rabs (ecz v T-ecz v' T')<=C3*D) in H3. repeat split; lra. Qed.
End Bx.
(* si les deux nombres sont justes, la fin a la forme voulue *)
Theorem juste v T : kT m1 m2 m3 T = 1 -> imz v T = 0 -> 0<rez v T -> ecz v T = 0 -> exists r c s, 0<r /\ c^2+s^2 = 1 /\ forall i, (i<4)%nat -> v i = tour r c s T i.
Proof. intros KT I0 R0 E0. assert (k0: 0<kP) by (apply Rdiv_lt_0_compat; [nra|lra]). assert (k1: 0<kV) by (apply Rdiv_lt_0_compat; [nra|lra]). set (E := kT m1 m2 m3 v). assert (EE: E = kP*(v 2%nat^2+v 3%nat^2)+kV*n2 v) by apply kin_n.
 assert (u0: 0<v 2%nat^2+v 3%nat^2). { pose proof (pow2_ge_0 (v 2%nat)). pose proof (pow2_ge_0 (v 3%nat)). destruct (Rle_or_lt (v 2%nat^2+v 3%nat^2) 0) as [G|G]; auto. exfalso. assert (v 2%nat = 0) by nra. assert (v 3%nat = 0) by nra. unfold rez,re_ in R0. rewrite H1,H2 in R0. lra. }
 assert (t0: 0<n2 T). { unfold n2. pose proof (pow2_ge_0 (va (T 0%nat) (T 2%nat))). pose proof (pow2_ge_0 (va (T 1%nat) (T 3%nat))). destruct (Rle_or_lt (va (T 0%nat) (T 2%nat)^2+va (T 1%nat) (T 3%nat)^2) 0) as [G|G]; auto. exfalso. assert (A: va (T 0%nat) (T 2%nat) = 0) by nra. assert (B: va (T 1%nat) (T 3%nat) = 0) by nra. unfold rez,re_ in R0. rewrite A,B in R0. lra. }
 assert (v0: 0<=n2 v) by (unfold n2; pose proof (pow2_ge_0 (va (v 0%nat) (v 2%nat))); pose proof (pow2_ge_0 (va (v 1%nat) (v 3%nat))); lra). assert (Ep: 0<E). { rewrite EE. assert (0<kP*(v 2%nat^2+v 3%nat^2)) by now apply Rmult_lt_0_compat. assert (0<=kV*n2 v) by (apply Rmult_le_pos; lra). lra. }
 rewrite kin_n in KT. unfold ecz in E0. rewrite <- EE in E0.
 destruct (forme (T 2%nat) (T 3%nat) (va (T 0%nat) (T 2%nat)) (va (T 1%nat) (T 3%nat)) kP kV E (v 2%nat) (v 3%nat) (va (v 0%nat) (v 2%nat)) (va (v 1%nat) (v 3%nat)) k0 Ep t0 KT (eq_sym EE)) as [c [s [cs1 [[U1 U2] [V1 V2]]]]]; auto. { fold (n2 v). fold (n2 T). lra. }
 exists (sqrt E),c,s. split. now apply sqrt_lt_R0. split; auto. set (e := sqrt E) in *. assert (Wv: forall w u, w = MM/Mb*va w u+nu*u) by (intros; unfold va; field; lra). apply c4; cbn [tour]; auto.
 - rewrite (Wv (v 0%nat) (v 2%nat)),V1,U1. unfold va. field. lra. - rewrite (Wv (v 1%nat) (v 3%nat)),V2,U2. unfold va. field. lra. Qed.
End B.
