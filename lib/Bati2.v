(* Enonce d'ensemble : une solution regularisee partie de l'arret, sans collision jusqu'a T, est un mouvement de Newton ; ses zeros se lisent comme des alignements. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Bloc1 Bloc4 Bloc5 Bloc7 Lien1 Lien2 Lien3 Lien4 Lien6 Mot Horl Bati Trois. Require Ham. Import ListNotations. Open Scope R_scope.
Lemma al_z m f ep ps0 u t : ep*ep = 1 -> Pk (f u) -> Sf f ep u*Sf f ep u = Ss (f u) -> (forall i, (i<11)%nat -> Zh f ep ps0 u i = Yn m t i) -> aligne m t -> exists q, (q<3)%nat /\ f u (2*q)%nat = 0.
Proof. intros Ep [P1 [P2 P3]] S2 E Al. pose proof (Ss_pos (f u) P1) as Sp. pose proof (E 0%nat ltac:(lia)) as E0. pose proof (E 1%nat ltac:(lia)) as E1. pose proof (E 2%nat ltac:(lia)) as E2. pose proof (E 3%nat ltac:(lia)) as E3. clear E. cbn [Zh Yn] in *. unfold px_,py_ in *. pose proof (CN f ep ps0 u) as Q.
 set (C := Cc f ep ps0 u) in *. set (Nw := Nn f ep ps0 u) in *. set (S := Sf f ep u) in *. clearbody C Nw S. assert (S0: S<>0) by (intro Z; rewrite Z in S2; lra). pose proof (yq2 (f u) P1) as Y2.
 assert (H: S*(-2*f u 0%nat*f u 2%nat*f u 4%nat) = 0).
 { rewrite <- Al. replace (X m 2 t-X m 1 t) with (-((X m 3 t-X m 2 t)+(X m 1 t-X m 3 t))) by ring. replace (Y m 2 t-Y m 1 t) with (-((Y m 3 t-Y m 2 t)+(Y m 1 t-Y m 3 t))) by ring. replace (X m 3 t-X m 1 t) with (-(X m 1 t-X m 3 t)) by ring. replace (Y m 3 t-Y m 1 t) with (-(Y m 1 t-Y m 3 t)) by ring. rewrite <- E0,<- E1,<- E2,<- E3,<- Y2. symmetry. transitivity ((C*C+Nw*Nw)*(R1 (f u)*Yq2 (f u)*S)). ring. rewrite Q. ring. }
 apply Rmult_integral in H. destruct H as [H|H]; [now elim S0|]. apply Rmult_integral in H. destruct H as [H|H]; [|exists 2%nat; split; [lia|exact H]]. apply Rmult_integral in H. destruct H as [H|H]; [|exists 1%nat; split; [lia|exact H]]. exists 0%nat. split. lia. change (f u 0%nat = 0). lra. Qed.
Lemma lPkB f A B t : solB f A B -> A<t<B -> Pk (f t) -> locally t (fun u => Pk (f u)).
Proof. intros So Ht [P1 [P2 P3]]. assert (D: forall i, (i<9)%nat -> is_derive (fun t => f t i) t (F (f t) i)) by (intros i Hi; now apply (So t Ht)). pose proof (D 0%nat ltac:(lia)) as D0. pose proof (D 2%nat ltac:(lia)) as D2. pose proof (D 4%nat ltac:(lia)) as D4. clear D.
 assert (G: forall g, (g = R1 \/ g = R2 \/ g = R3) -> g (f t)<>0 -> locally t (fun u => g (f u)<>0)). { intros g Hg H. assert (Cg: continuous (fun u => g (f u)) t) by (destruct Hg as [-> |[-> | ->]]; eapply cont_der; unfold R1,R2,R3; der). exact (Cg (fun y => y<>0) (open_neq 0 (g (f t)) H)). }
 apply filter_and; [apply G; auto|apply filter_and; apply G; auto]. Qed.
Theorem bati f A B T : solB f A B -> A<0 -> 0<T -> T<B -> f 0 6%nat = 1 -> f 0 7%nat = 1 -> Kx (f 0) = 0 -> (forall t, 0<=t<=T -> Pk (f t)) -> f 0 1%nat = 0 -> f 0 3%nat = 0 -> f 0 5%nat = 0 -> f 0 0%nat<>0 -> f 0 2%nat<>0 -> f 0 4%nat<>0 ->
 exists (m:mouvement) A' B' (h:R->R), newton m A' B' /\ A'<0 /\ arret m 0 /\ ~aligne m 0 /\ h 0 = 0 /\ h T<B' /\ (forall s t, 0<=s<t -> t<=T -> h s<h t) /\ (forall t, 0<t<=h T -> exists s, 0<s<=T /\ h s = t) /\
 (forall s q, 0<=s<=T -> (q<3)%nat -> (f s (2*q)%nat = 0 <-> milieu m (S q) (h s))) /\ (forall s, 0<=s<=T -> aligne m (h s) -> exists q, (q<3)%nat /\ f s (2*q)%nat = 0).
Proof. intros So A0 T0 TB E6 E7 EK HP b1 b3 b5 n0 n2 n4.
 destruct (loc_eps _ 0 (lPkB f A B 0 So ltac:(lra) (HP 0 ltac:(lra)))) as [d1 [d1p H1]]. destruct (loc_eps _ T (lPkB f A B T So ltac:(lra) (HP T ltac:(lra)))) as [d2 [d2p H2]].
 set (A1 := -Rmin d1 (-A)). set (B1 := T+Rmin d2 (B-T)).
 assert (HA: A1<0 /\ A<=A1 /\ -d1<=A1). { unfold A1. pose proof (Rmin_l d1 (-A)). pose proof (Rmin_r d1 (-A)). assert (0<Rmin d1 (-A)) by (apply Rmin_glb_lt; lra). lra. } assert (HB: T<B1 /\ B1<=B /\ B1<=T+d2). { unfold B1. pose proof (Rmin_l d2 (B-T)). pose proof (Rmin_r d2 (B-T)). assert (0<Rmin d2 (B-T)) by (apply Rmin_glb_lt; lra). lra. }
 clearbody A1 B1. assert (S1: solB f A1 B1) by (apply (solB_inc f A B); auto; lra).
 assert (P': forall t, A1<t<B1 -> Pk (f t)). { intros t Ht. destruct (Rlt_dec t 0). apply H1. rewrite Rabs_left; lra. destruct (Rle_dec t T). apply HP. lra. apply H2. rewrite Rabs_right; lra. }
 assert (G6: forall t, A1<t<B1 -> f t 6%nat = 1) by (intros t Ht; rewrite (par_cst f A1 B1 S1 t 0 6%nat) by (lra||lia); exact E6). assert (G7: forall t, A1<t<B1 -> f t 7%nat = 1) by (intros t Ht; rewrite (par_cst f A1 B1 S1 t 0 7%nat) by (lra||lia); exact E7).
 assert (GK: forall t, A1<t<B1 -> Kx (f t) = 0) by (intros t Ht; rewrite (K_cst f A1 B1 S1 0 ltac:(lra) E6 E7 t Ht); exact EK).
 set (a := A1/2). set (b := (T+B1)/2). assert (ha: A1<a<0) by (unfold a; lra). assert (hb: T<b<B1) by (unfold b; lra). clearbody a b. assert (B10: 0<B1) by lra. assert (A10: A1<0) by lra.
 destruct (minl f A1 B1 S1 P' a b ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)) as [M [Mp LM]].
 pose proof (newton_mb f A1 B1 S1 A10 B10 G6 G7 GK P' a b ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) M Mp LM) as NW. pose proof (Dh f A1 B1 S1 A10 B10 a b ltac:(lra) ltac:(lra)) as DH.
 pose proof (strict (th f) (fun u => lam (f u)) a b M Mp DH LM) as ST. pose proof (gh f A1 B1 S1 A10 B10 a b ltac:(lra) ltac:(lra) M Mp LM) as GH.
 assert (H0: th f 0 = 0) by (unfold th; rewrite RInt_point; reflexivity). pose proof one1 as one.
 assert (SF: forall s, a<=s<=b -> Sf f 1 s*Sf f 1 s = Ss (f s)) by (intros s Hs; exact (Sf2 f A1 B1 1 one P' s ltac:(lra))).
 assert (YN: forall s, a<=s<=b -> forall i, (i<11)%nat -> Zh f 1 0 s i = Yn (mb f a b) (th f s) i) by (intros s Hs i Hi; exact (Yn_mb f A1 B1 S1 A10 B10 P' a b ltac:(lra) ltac:(lra) M Mp LM s i Hs Hi)).
 exists (mb f a b),(th f a),(th f b),(th f). split; [exact NW|]. split. { pose proof (ST a 0 ltac:(lra) ltac:(lra)). lra. } split.
 { intros i Hi. unfold mb. cbn [U V]. pose proof (GH 0 ltac:(lra)) as G0. rewrite H0 in G0. rewrite G0. assert (V0: Xv2 (f 0) = 0 /\ Yv2 (f 0) = 0 /\ Xv3 (f 0) = 0 /\ Yv3 (f 0) = 0) by (unfold Xv2,Yv2,Xv3,Yv3,M1,M2,M3; rewrite b1,b3,b5; repeat split; unfold Rdiv; ring). destruct V0 as [V1 [V2 [V3 V4]]].
   destruct Hi as [-> |[-> | ->]]; cbn [P1v Nat.add Zh]; unfold px_,py_; rewrite ?V1,?V2,?V3,?V4; split; ring. }
 split. { intro Al. assert (Al': aligne (mb f a b) (th f 0)) by (rewrite H0; exact Al). clear Al. rename Al' into Al. destruct (al_z (mb f a b) f 1 0 0 (th f 0) one (HP 0 ltac:(lra)) (SF 0 ltac:(lra)) (YN 0 ltac:(lra)) Al) as [q [Hq Z]]. cas q 3%nat; try lia; cbn [Nat.mul Nat.add] in Z; auto. }
 split; [exact H0|]. split; [apply ST; lra|]. split; [intros s t Hs Ht; apply ST; lra|]. split.
 { intros t Ht. destruct (tvi (th f) 0 T t ltac:(lra)) as [s [Hs Es]]. intros u Hu. eapply cont_der. apply DH. lra. rewrite H0. lra. exists s. split; auto. assert (s<>0) by (intros ->; lra). lra. }
 split. { intros s q Hs Hq. exact (lettre (mb f a b) f 1 0 s (th f s) q one (HP s Hs) (SF s ltac:(lra)) (YN s ltac:(lra)) Hq). }
 intros s Hs Al. exact (al_z (mb f a b) f 1 0 s (th f s) one (HP s Hs) (SF s ltac:(lra)) (YN s ltac:(lra)) Al). Qed.
