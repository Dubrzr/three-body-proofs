(* Un morceau de la chaine : le calcul part d'un etat ecrit d'avance et doit retomber dans l'etat suivant ; composition des morceaux. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Verif3c Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2 Long2 Orb2 Geo2 Nomb2 Exist2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pasn Pas3b Pas3ok Chaine3. Import ListNotations. Open Scope R_scope.
Lemma HSc : zz Sc = (zz P-24)%Z. Proof. reflexivity. Qed.
Lemma incb_ok a b x : incb a b = true -> inb x a -> inb x b.
Proof. unfold incb. rewrite andb_true_iff,!BigZ.spec_leb,!Z.leb_le. rewrite !BigZ.spec_add,!BigZ.spec_abs,BigZ.spec_sub. intros [H K] [A _]. split.
 - apply IZR_le in H. rewrite plus_IZR,abs_IZR,minus_IZR in H. replace (x*Num.un P-IZR (zz (bm b))) with ((x*Num.un P-IZR (zz (bm a)))+(IZR (zz (bm a))-IZR (zz (bm b)))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra.
 - rewrite BigZ.spec_shiftl in K. rewrite Z.shiftl_mul_pow2 in K by (vm_compute; discriminate). apply IZR_le in K. rewrite plus_IZR,mult_IZR in K. exact K. Qed.
Lemma incl_ok_ l : forall l' (v:nat->R), incl_ l l' = true -> length l' = length l /\ ((forall i, (i<length l)%nat -> inb (v i) (nb i l)) -> forall i, (i<length l)%nat -> inb (v i) (nb i l')).
Proof. induction l as [|a l IH]; intros [|b l'] v H; cbn [incl_] in H; try discriminate. - split; auto. - apply andb_true_iff in H as [H1 H2]. destruct (IH l' (fun i => v (S i)) H2) as [L K]. split. cbn. now rewrite L. intros J [|i] Hi. { apply (incb_ok a b); [exact H1|]. exact (J 0%nat ltac:(cbn; lia)). } { cbn in Hi. apply (K (fun i Hi => J (S i) ltac:(cbn; lia)) i). lia. } Qed.
Section V.
Variables (u t:etat2). Hypothesis EC' : forall i j, mC u i j = mC t i j. Hypothesis Ez : q (cz u)<=q (cz t). Hypothesis z0' : 0<=q (cz u).
Lemma okV_inc X w n w' n' : incl_ w w' = true -> BigZ.leb n n' = true -> okV u X w n -> okV t X w' n'.
Proof. intros H K [v [[m0 [Hv Hd]] [L J]]]. apply q_leb in K. exists v. destruct (incl_ok_ w w' v H) as [L' J']. rewrite L in *. split; [|split; auto]. split. lra. split. intros i Hi. pose proof (Hv i Hi). lra.
 intros i Hi. rewrite (ap_ext _ (mC u) _ X) by (intros; rewrite ?EC'; auto). eapply Rle_trans; [apply Hd; auto|]. apply Rmult_le_compat; auto. Qed.
Lemma okD_inc D E X1 X2 X3 : incd D E = true -> okD u D X1 X2 X3 -> okD t E X1 X2 X3.
Proof. unfold incd. rewrite !andb_true_iff. intros [[[[[A1 A2] A3] A4] A5] A6] [O1 [O2 O3]]. split; [|split]; eapply okV_inc; eassumption. Qed.
End V.
Lemma incD_ok L : forall M, incD L M = true -> length M = length L /\ forall k, (k<length L)%nat -> incd (nth k L D0) (nth k M D0) = true.
Proof. induction L as [|D L IH]; intros [|E M] H; cbn [incD] in H; try discriminate. split; auto. cbn. intros; lia. apply andb_true_iff in H as [H1 H2]. destruct (IH M H2) as [L1 K]. split. cbn. now rewrite L1. intros [|k] Hk; cbn [nth]; auto. apply K. cbn in Hk. lia. Qed.
Theorem verif3_ok N0 N1 N K K2 l s L t M : l <> [] -> wf s -> verif3 N0 N1 N K K2 l s L t M = true -> bonne t = true /\ mene s t l /\ okC s L l t M /\ 0<=duree l.
Proof. intros NE W H. unfold verif3 in H. apply andb_true_iff in H as [Bt H]. destruct (chaine3 N0 N1 N K K2 l s L) as [[u L']|] eqn:E; [|discriminate]. rewrite !andb_true_iff in H. destruct H as [[[[[H1 H2] H5] H3] H4] H6].
 destruct (chaine3_ok N0 N1 N K K2 l s L u L' W E) as [Wu [d0 [[LL OC] MM]]]. specialize (MM NE). destruct MM as [A1 [A2 A3]]. split; auto.
 assert (Ec: forall i, vc u i = vc t i) by (intro; now apply eql_ok). assert (EC': forall i j, mC u i j = mC t i j) by (intros; now apply eqm_ok). apply q_leb in H3,H4,H5.
 assert (D: forall x, dedans u x -> dedans t x). { intros x Hx i Hi. rewrite (ap_ext _ (mC u) _ (fun k => x k-vc u k)) by (intros; rewrite ?EC',?Ec; auto). pose proof (Hx i Hi). lra. }
 assert (D': forall x, serre u x -> serre t x). { intros x Hx i Hi. rewrite (ap_ext _ (mC u) _ (fun k => x k-vc u k)) by (intros; rewrite ?EC',?Ec; auto). pose proof (Hx i Hi). lra. }
 assert (S: forall d v m, suit u d v m -> suit t d v m). { intros d v m [m0 [Hv Hd]]. split; [auto|split; auto]. intros i Hi. rewrite (ap_ext _ (mC u) _ d) by (intros; rewrite ?EC'; auto). pose proof (Hd i Hi). eapply Rle_trans; [eassumption|]. now apply Rmult_le_compat_r. }
 split; [|split; [|exact d0]]. split; [|split]. - intros x Hx. destruct (A1 x Hx) as [n1 [n2 [a1 [d1 r1]]]]. auto 10. - intros; apply S,A2; auto. - intros x d v m Hx S0. destruct (A3 x d v m Hx S0) as [d' [S1 a1]]. exists d'. auto.
 - destruct (incD_ok L' M H6) as [LM IM]. split. now rewrite LM. intros x k X1 X2 X3 Dx Hk O. destruct (OC x k X1 X2 X3 Dx Hk O) as [Y1 [Y2 [Y3 [O' J]]]]. exists Y1,Y2,Y3. split; auto. apply (okD_inc u t EC' H4) with (D := nth k L' D0); auto. destruct (w1 u Wu) as [_ [_ [_ [_ [_ [h _]]]]]]. exact h. apply IM. now rewrite LL. Qed.
Theorem okC_app s L l t M l' u N : 0<=duree l -> 0<=duree l' -> mene s t l -> okC s L l t M -> okC t M l' u N -> okC s L (l++l') u N.
Proof. intros d0 d1 [A1 _] [L1 O1] [L2 O2]. split. now rewrite L2. intros x k X1 X2 X3 Dx Hk O. destruct (O1 x k X1 X2 X3 Dx Hk O) as [Y1 [Y2 [Y3 [O' J']]]]. destruct (A1 x Dx) as [_ [_ [_ [Dt _]]]]. destruct (O2 (flot l x) k Y1 Y2 Y3 Dt ltac:(lia) O') as [Z1 [Z2 [Z3 [O'' J'']]]].
 exists Z1,Z2,Z3. split; auto. rewrite duree_app,flot_app. intros z B r r0 Hz Hz0 i Hi. pose proof (J' z B r r0 (phys_g _ _ _ _ _ d1 Hz) Hz0) as Q1. apply (J'' (fun e t => z e (duree l+t)) B r r0 (phys_d _ _ _ _ _ d0 Hz)); auto. intros j Hj. apply (J3_ext' (fun e => z e (duree l) j)). intro e. now rewrite Rplus_0_r. now apply Q1. Qed.
