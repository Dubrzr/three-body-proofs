(* Changement de repere : la case sortie d'un pas tient dans un repere presque orthogonal. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Zeros Compte Val Point2. Import ListNotations. Open Scope R_scope.
Lemma mulu_ok a b : iz a*iz b<=iz (mulu a b)*u1.
Proof. unfold mulu. pose proof (shP1 (a*b)%bigZ) as K. rewrite zmul in K. pose proof u1p as U. apply Rmult_le_compat_r with (r := u1) in K; [|lra]. unfold Rdiv in K. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in K by lra. exact K. Qed.
Lemma zmax a b : iz a<=iz (BigZ.max a b) /\ iz b<=iz (BigZ.max a b). Proof. rewrite BigZ.spec_max. split; apply IZR_le; lia. Qed.
Lemma max6_ok l : forall x, In x l -> iz x<=iz (max6 l). Proof. induction l as [|a l IH]; intros x H. destruct H. cbn [max6 fold_right]. destruct (zmax a (max6 l)) as [m1 m2]. destruct H as [<-|H]; auto. eapply Rle_trans; [apply IH; auto|exact m2]. Qed.
Lemma max6_pos l : 0<=iz (max6 l). Proof. induction l as [|a l IH]. unfold max6. cbn [fold_right]. rewrite z0. lra. cbn [max6 fold_right]. destruct (zmax a (max6 l)) as [_ m2]. fold (max6 l) in *. lra. Qed.
Lemma somz_app l l' : iz (somz (l++l')) = iz (somz l)+iz (somz l'). Proof. induction l as [|a l IH]; cbn [somz app]. rewrite z0. ring. rewrite !zadd,IH. ring. Qed.
Lemma somz6 (f:nat->BigZ.t) n : forall m, iz (somz (map f (seq m n))) = som n (fun k => iz (f (m+k)%nat)).
Proof. induction n as [|n IH]; intro m. cbn [seq map somz som]. apply z0. rewrite seq_S,map_app,somz_app,IH. cbn [map somz som]. rewrite zadd,z0. ring. Qed.
Lemma nr_som l : length l = 6%nat -> iz (nr l) = som 6 (fun i => Rabs (iz (nz i l))).
Proof. intro H. apply len6 in H as [a [b [c [d [e [f ->]]]]]]. cbn [nr fold_right som nz nth]. rewrite !zadd,!zabs,z0. ring. Qed.
Section Rep.
Variables (Qt:list (list BigZ.t)). Hypothesis FQ : forme Qt = true.
Definition Qr (i a:nat) : R := iz (nz i (nl a Qt))/u1.
Notation Q := (trz Qt).
Lemma LQ : length Qt = 6%nat. Proof. now apply forme_ok in FQ as [L _]. Qed.
Lemma LQi a : (a<6)%nat -> length (nl a Qt) = 6%nat. Proof. apply forme_ok in FQ as [_ L]. auto. Qed.
Lemma nl_trz i : (i<6)%nat -> nl i Q = map (nz i) Qt. Proof. intro H. unfold trz. cas i 6%nat; try lia; reflexivity. Qed.
Lemma nz_trz i a : (i<6)%nat -> (a<6)%nat -> nz a (nl i Q) = nz i (nl a Qt).
Proof. intros Hi Ha. rewrite nl_trz by auto. unfold nz at 1. rewrite (nth_indep _ 0%bigZ (nz i [])) by (rewrite map_length,LQ; lia). now rewrite (map_nth (nz i)). Qed.
Lemma len_trz : length Q = 6%nat. Proof. unfold trz. now rewrite map_length,seq_length. Qed.
Lemma len_trzi i : (i<6)%nat -> length (nl i Q) = 6%nat. Proof. intro H. rewrite nl_trz by auto. rewrite map_length. exact LQ. Qed.
Definition rr := (BigZ.shiftr (max6 (map somz (restQ Q))) P+1)%bigZ.
Definition RR (i j:nat) := (if Nat.eqb i j then 1 else 0)-som 6 (fun a => Qr i a*Qr j a).
Lemma dotz l l' : length l = 6%nat -> length l' = 6%nat -> iz (somz (map2 BigZ.mul l l')) = som 6 (fun a => iz (nz a l)*iz (nz a l')).
Proof. intros H H'. apply len6 in H as [a [b [c [d [e [f ->]]]]]]. apply len6 in H' as [a' [b' [c' [d' [e' [f' ->]]]]]]. cbn [map2 somz som nz nth]. rewrite !zadd,!zmul,z0. ring. Qed.
Lemma rest_ok i : (i<6)%nat -> som 6 (fun j => Rabs (RR i j))<=iz rr/u1.
Proof. intro Hi. pose proof u1p as U. pose proof iu as I. set (row := map2 (fun j l' => BigZ.abs ((if Nat.eqb i j then Un*Un else 0)-somz (map2 BigZ.mul (nl i Q) l'))) (seq 0 6) Q).
 assert (Rw: In (somz row) (map somz (restQ Q))). { apply in_map. unfold restQ. replace row with (nth i (map2 (fun i l => map2 (fun j l' => BigZ.abs ((if Nat.eqb i j then Un*Un else 0)-somz (map2 BigZ.mul l l'))) (seq 0 6) Q) (seq 0 6) Q) []). apply nth_In. rewrite map2_len by (rewrite seq_length; symmetry; exact len_trz). rewrite seq_length. exact Hi.
   rewrite (map2_nth _ (seq 0 6) Q 0%nat []); [|rewrite seq_length; exact Hi|rewrite seq_length; symmetry; exact len_trz]. rewrite seq_nth by auto. reflexivity. }
 pose proof (max6_ok _ _ Rw) as M. pose proof (shP1 (max6 (map somz (restQ Q)))) as K. fold rr in K. apply Rmult_le_reg_r with u1; auto. replace (iz rr/u1*u1) with (iz rr) by (field; lra). eapply Rle_trans; [|exact K]. apply Rmult_le_reg_r with u1; auto. replace (iz (max6 (map somz (restQ Q)))/u1*u1) with (iz (max6 (map somz (restQ Q)))) by (field; lra). eapply Rle_trans; [|exact M].
 assert (E: row = map (fun j => BigZ.abs ((if Nat.eqb i j then Un*Un else 0)-somz (map2 BigZ.mul (nl i Q) (nl j Q)))) (seq 0 6)). { unfold row. pose proof len_trz as L. destruct (len6 Q L) as [q0 [q1 [q2 [q3 [q4 [q5 ->]]]]]]. reflexivity. }
 rewrite E,somz6. right. replace (som 6 (fun j => Rabs (RR i j))*u1*u1) with (som 6 (fun j => Rabs (RR i j)*(u1*u1))) by (cbn [som]; ring). apply Rle_antisym; apply som_le; intros j Hj; rewrite Nat.add_0_l,zabs,zsub,dotz by (apply len_trzi; lia); right.
 all: rewrite <- (Rabs_right (u1*u1)) at 1 by nra; rewrite <- ?Rabs_mult; try symmetry; f_equal; unfold RR,Qr.
 all: assert (Eq: som 6 (fun a => iz (nz a (nl i Q))*iz (nz a (nl j Q))) = som 6 (fun a => iz (nz i (nl a Qt))/u1*(iz (nz j (nl a Qt))/u1))*(u1*u1)) by (cbn [som]; rewrite !nz_trz by lia; field; lra).
 all: rewrite Eq; destruct (Nat.eqb i j); rewrite ?zmul,?Un_ok,?z0; ring. Qed.
Lemma app_b (M:nat->nat->R) r (v:nat->R) m i : 0<=m -> som 6 (fun j => Rabs (M i j))<=r -> (forall j, (j<6)%nat -> Rabs (v j)<=m) -> Rabs (som 6 (fun j => M i j*v j))<=r*m.
Proof. intros M0 H K. eapply Rle_trans; [apply som_abs|]. apply Rle_trans with (som 6 (fun j => Rabs (M i j)*m)). apply som_le. intros j Hj. rewrite Rabs_mult. apply Rmult_le_compat_l; auto using Rabs_pos.
 replace (som 6 (fun j => Rabs (M i j)*m)) with (som 6 (fun j => Rabs (M i j))*m) by (cbn [som]; ring). now apply Rmult_le_compat_r. Qed.
Section D.
Variables (d:nat->R)(dm:R). Hypotheses (Hr:2*iz rr<=u1)(Hd:forall i, (i<6)%nat -> Rabs (d i)<=dm).
Notation rho := (iz rr/u1).
Lemma rho2 : 0<=rho<=1/2. Proof. pose proof u1p as U. split. eapply Rle_trans; [|apply (rest_ok 0)]; [|lia]. apply som_pos. intros; apply Rabs_pos. apply Rmult_le_reg_r with u1; auto. replace (rho*u1) with (iz rr) by (field; lra). lra. Qed.
Lemma dm0 : 0<=dm. Proof. eapply Rle_trans; [apply Rabs_pos|apply (Hd 0%nat); lia]. Qed.
Lemma repere : exists y, (forall i, (i<6)%nat -> Rabs (y i-d i)<=2*rho*dm) /\ forall i, (i<6)%nat -> d i = som 6 (fun a => som 6 (fun j => Qr j a*y j)*Qr i a).
Proof. pose proof rho2 as [r1 r2]. pose proof dm0 as d0. assert (P0: 0<=2*rho*dm) by nra.
 destruct (point_fixe 6 (fun p i => d i+som 6 (fun j => RR i j*p j)) d (2*rho*dm) P0) as [y [Y1 Y2]].
 - intros p p' m m0 _ _ H i Hi. replace (d i+som 6 (fun j => RR i j*p j)-(d i+som 6 (fun j => RR i j*p' j))) with (som 6 (fun j => RR i j*(p j-p' j))) by (cbn [som]; ring). eapply Rle_trans. apply (app_b RR rho (fun j => p j-p' j) m i m0 (rest_ok i Hi)). exact H. nra.
 - intros i Hi. replace (d i+som 6 (fun j => RR i j*d j)-d i) with (som 6 (fun j => RR i j*d j)) by ring. eapply Rle_trans. apply (app_b RR rho d dm i d0 (rest_ok i Hi) Hd). lra.
 - exists y. split. exact Y1. intros i Hi. pose proof (Y2 i Hi) as E. cbv beta in E. assert (E2: d i = y i-som 6 (fun j => RR i j*y j)) by lra. rewrite E2. assert (I0: som 6 (fun j => (if Nat.eqb i j then 1 else 0)*y j) = y i) by (cas i 6%nat; try lia; cbn [som Nat.eqb]; ring). rewrite <- I0 at 1. unfold RR. cbn [som]. ring. Qed.
End D.
End Rep.
