(* De tous les couples (V,T) de ]0,1] a tous les triangles : changement d'echelle et permutation des corps. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Ech Red Zeros Bloc1 Bloc7 Evt Trans Pas Depart Case Lien1 Lien4 Lien5 Fin1 Trois. Require Ham. Import ListNotations. Open Scope R_scope.
Definition DOMAINE := forall V T, 0<V<=1 -> 0<T<=1 -> Conc V T.
Definition st (a b c:R) : vec := fun i => match i with 0 => a | 2 => b | 4 => c | 6 => 1%R | 7 => 1%R | 8 => (/(b*b+c*c)+/(a*a+c*c)+/(a*a+b*b))%R | _ => 0%R end%nat.
Definition PP a b c := Ev decide3 (st a b c) nn0 \/ Inf_ (st a b c) nn0.
Lemma dec_12 a b c : decide3 a b c = true -> decide3 b a c = true.
Proof. unfold decide3. cbv zeta. rewrite (andb_comm (Nat.eqb b 1) (Nat.eqb a 1)),(andb_comm (Nat.eqb b 0) (Nat.eqb a 0)),(andb_comm (Nat.eqb a 1) (Nat.eqb c 1)),(andb_comm (Nat.eqb a 0) (Nat.eqb c 0)),(andb_comm (Nat.eqb c 1) (Nat.eqb b 1)),(andb_comm (Nat.eqb c 0) (Nat.eqb b 0)). rewrite !orb_true_iff. tauto. Qed.
Lemma dec_23 a b c : decide3 a b c = true -> decide3 a c b = true.
Proof. unfold decide3. cbv zeta. rewrite (andb_comm (Nat.eqb a 1) (Nat.eqb c 1)),(andb_comm (Nat.eqb a 0) (Nat.eqb c 0)),(andb_comm (Nat.eqb c 1) (Nat.eqb b 1)),(andb_comm (Nat.eqb c 0) (Nat.eqb b 0)),(andb_comm (Nat.eqb b 1) (Nat.eqb a 1)),(andb_comm (Nat.eqb b 0) (Nat.eqb a 0)). rewrite !orb_true_iff. tauto. Qed.
Lemma ps a : 0<a -> 0<a*a. Proof. intro. nra. Qed.
Lemma trie (Dm:DOMAINE) a b c : 0<c -> c<=b -> b<=a -> PP a b c.
Proof. intros Hc Hcb Hba. assert (Ha: 0<a) by lra. assert (Hb: 0<b) by lra. set (V := b/a). set (T := c/b). assert (HV: 0<V<=1). { unfold V. split. now apply Rdiv_lt_0_compat. apply Rmult_le_reg_r with a; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l; lra. } assert (HT: 0<T<=1). { unfold T. split. now apply Rdiv_lt_0_compat. apply Rmult_le_reg_r with b; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l; lra. }
 pose proof (ps a Ha) as pa. pose proof (ps b Hb) as pb. pose proof (ps c Hc) as pc.
 assert (E: eq9 (Red V T (x0 V T)) (Sl (/a) (st a b c))). { intros i Hi. cas i 9%nat; try lia; cbn [Red x0 Sl st]; unfold V,T; try reflexivity; try ring; try (field; lra). unfold PiR. field. repeat split; try lra; nra. }
 assert (Ia: 0</a) by (now apply Rinv_0_lt_compat). destruct (Dm V T HV HT) as [H|H]; [left|right]. apply (Ev_Sl decide3 (/a)); auto. exact (Ev_eq _ _ _ _ E H). apply (Inf_Sl (/a)); auto. exact (Inf_eq _ _ _ E H). Qed.
Lemma ec12 a b c : PP a b c -> PP b a c.
Proof. assert (E: eq9 (Sw (st a b c)) (st b a c)). { intros i Hi. unfold Sw,ph. cas i 9%nat; try lia; cbn [pw st]; try ring. rewrite (Rplus_comm (b*b) (a*a)). ring. }
 intros [H|H]; [left|right]. apply (Ev_eq _ _ _ _ E). apply (Ev_Sw decide3 decide3 (st a b c) nn0); auto. apply dec_12. apply (Inf_eq _ _ _ E). apply (Inf_ph (fun _ => 1) pw 1 sw 1 1) with (N := nn0); auto. lra. intros i Hi. cas i 9%nat; try lia; cbn [pw]; lia. apply FSw. intros q Hq. split. lra. cas q 3%nat; try lia; cbn [pw sw Nat.mul Nat.add]; lia. intro M. cbn [sw]. lia. Qed.
Definition pv (i:nat) := match i with 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | _ => i end%nat. Definition sv_ (q:nat) := match q with 1 => 2 | 2 => 1 | _ => q end%nat.
Lemma FSv y : y 6%nat = 1 -> y 7%nat = 1 -> forall i, (i<9)%nat -> F (ph (fun _ => 1) pv y) i = 1*F y (pv i)/1.
Proof. intros Y6 Y7 i Hi. rewrite !Ham.F_h; auto; try (unfold ph; cbn [pv]; lra). 2:{ cas i 9%nat; try lia; cbn [pv]; lia. } unfold ph. cas i 9%nat; try lia; cbn [pv Ham.Fh]; Ham.hd; field. Qed.
Lemma ec23 a b c : PP a b c -> PP a c b.
Proof. assert (E: eq9 (ph (fun _ => 1) pv (st a b c)) (st a c b)). { intros i Hi. unfold ph. cas i 9%nat; try lia; cbn [pv st]; try ring. rewrite (Rplus_comm (b*b) (c*c)). ring. }
 assert (Q1: forall i, (i<9)%nat -> (pv i<9)%nat) by (intros i Hi; cas i 9%nat; try lia; cbn [pv]; lia). assert (Q2: forall q, (q<3)%nat -> 1<>0 /\ pv (2*q)%nat = (2*sv_ q)%nat /\ (sv_ q<3)%nat) by (intros q Hq; split; [lra|]; cas q 3%nat; try lia; cbn [pv sv_ Nat.mul Nat.add]; lia).
 intros [H|H]; [left|right]. apply (Ev_eq _ _ _ _ E). apply (Ev_ph (fun _ => 1) pv 1 sv_ 1 1 ltac:(lra) Q1 FSv Q2 decide3 decide3 (st a b c) nn0); auto. intros M. cbn [sv_]. apply dec_23. apply (Inf_eq _ _ _ E). apply (Inf_ph (fun _ => 1) pv 1 sv_ 1 1 ltac:(lra) Q1 FSv Q2 (st a b c) nn0); auto. intro M. cbn [sv_]. lia. Qed.
Theorem tous (Dm:DOMAINE) a b c : 0<a -> 0<b -> 0<c -> PP a b c.
Proof. intros Ha Hb Hc. destruct (Rle_dec b a); destruct (Rle_dec c b); destruct (Rle_dec c a); try (exfalso; lra).
 - apply (trie Dm); lra. - apply ec23. apply (trie Dm); lra. - apply ec23,ec12. apply (trie Dm); lra. - apply ec12. apply (trie Dm); lra. - apply ec12,ec23. apply (trie Dm); lra. - apply ec12,ec23,ec12. apply (trie Dm); lra. Qed.
Theorem depart_newton (Dm:DOMAINE) m A B : newton m A B -> A<0 -> 0<B -> ~aligne m 0 -> Ev decide3 (y0 m) nn0 \/ Inf_ (y0 m) nn0.
Proof. intros N A0 B0 NA. destruct (al_ m A B N A0 B0 NA) as [l1 [l2 [l3 [a1 [a2 a3]]]]]. destruct (qp m A B N A0 B0) as [P1 [P2 P3]]. assert (E: eq9 (st (al1 m) (al2 m) (al3 m)) (y0 m)). { intros i Hi. cas i 9%nat; try lia; cbn [st y0]; try reflexivity. rewrite a1,a2,a3. f_equal; [f_equal|]; f_equal; lra. }
 destruct (tous Dm _ _ _ l1 l2 l3) as [H|H]; [left|right]. exact (Ev_eq _ _ _ _ E H). exact (Inf_eq _ _ _ E H). Qed.
(* LA LETTRE FORCEE, a partir du calcul sur toutes les cases *)
Theorem lettre_forcee_si (Dm:DOMAINE) : forall (m:mouvement) (A B:R), A<0 -> newton m A B -> arret m 0 -> ~aligne m 0 -> forall t1 t2 t3 t4 t5, 0<t1 -> t1<t2 -> t2<t3 -> t3<t4 -> t4<t5 -> t5<B ->
 (forall t, 0<t<=t5 -> aligne m t -> t = t1 \/ t = t2 \/ t = t3 \/ t = t4 \/ t = t5) -> forall i j k, corps i -> corps j -> corps k -> i<>j -> milieu m i t1 -> milieu m i t2 -> milieu m j t3 -> milieu m i t4 -> milieu m k t5 -> k<>i /\ k<>j.
Proof. intros m A B A0 N Ar NA t1 t2 t3 t4 t5 h1 h2 h3 h4 h5 h6 Tous i j k Ci Cj Ck Dij m1 m2 m3 m4 m5. pose proof (depart_newton Dm m A B N A0 ltac:(lra) NA) as H.
 split; intro E; [assert (M: k = i \/ k = j) by auto|assert (M: k = i \/ k = j) by auto]; exact (absurde m A B t1 t2 t3 t4 t5 i j k A0 N Ar NA h1 h2 h3 h4 h5 h6 Tous Ci Cj Ck Dij m1 m2 m3 m4 m5 M H). Qed.
