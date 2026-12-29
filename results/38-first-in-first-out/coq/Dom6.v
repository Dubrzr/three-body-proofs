(* De tous les couples (V,T) de ]0,1] a tous les triangles, pour la conclusion NC. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Pave Gen1 Gen2 Gen5 Prog Champ Flot Ech Red Zeros Bloc1 Bloc7 Evt Trans Pas Depart Case Lien1 Lien4 Lien5 Fin1 Trois Dom Regles Blocg Concl6 Casg Sortes. Require Ham. Import ListNotations. Open Scope R_scope.
Definition DOM6 := forall V T, 0<V<=1 -> 0<T<=1 -> NX V T.
Definition PN a b c := NCn (st a b c) z0.
Lemma trie6 (Dm:DOM6) a b c : 0<c -> c<=b -> b<=a -> PN a b c.
Proof. intros Hc Hcb Hba. assert (Ha: 0<a) by lra. assert (Hb: 0<b) by lra. set (V := b/a). set (T := c/b). assert (HV: 0<V<=1). { unfold V. split. now apply Rdiv_lt_0_compat. apply Rmult_le_reg_r with a; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l; lra. } assert (HT: 0<T<=1). { unfold T. split. now apply Rdiv_lt_0_compat. apply Rmult_le_reg_r with b; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l; lra. }
 pose proof (ps a Ha) as pa. pose proof (ps b Hb) as pb. pose proof (ps c Hc) as pc.
 assert (E: eq9 (Red V T (x0 V T)) (Sl (/a) (st a b c))). { intros i Hi. cas i 9%nat; try lia; cbn [Red x0 Sl st]; unfold V,T; try reflexivity; try ring; try (field; lra). unfold PiR. field. repeat split; try lra; nra. }
 assert (Ia: 0</a) by (now apply Rinv_0_lt_compat). apply (NCn_Sl (/a)); auto. exact (NCn_eq _ _ _ E (Dm V T HV HT)). Qed.
Lemma en12 a b c : PN a b c -> PN b a c.
Proof. intro H. assert (E: eq9 (Sw (st a b c)) (st b a c)). { intros i Hi. unfold Sw,ph. cas i 9%nat; try lia; cbn [pw st]; try ring. rewrite (Rplus_comm (b*b) (a*a)). ring. } exact (NCn_eq _ _ _ E (NC_Sw (st a b c) eq_refl eq_refl H)). Qed.
Lemma en23 a b c : PN a b c -> PN a c b.
Proof. intro H. assert (E: eq9 (ph (fun _ => 1) pv (st a b c)) (st a c b)). { intros i Hi. unfold ph. cas i 9%nat; try lia; cbn [pv st]; try ring. rewrite (Rplus_comm (b*b) (c*c)). ring. } exact (NCn_eq _ _ _ E (NC_Sv (st a b c) eq_refl eq_refl H)). Qed.
Theorem tous6 (Dm:DOM6) a b c : 0<a -> 0<b -> 0<c -> PN a b c.
Proof. intros Ha Hb Hc. destruct (Rle_dec b a); destruct (Rle_dec c b); destruct (Rle_dec c a); try (exfalso; lra).
 - apply (trie6 Dm); lra. - apply en23. apply (trie6 Dm); lra. - apply en23,en12. apply (trie6 Dm); lra. - apply en12. apply (trie6 Dm); lra. - apply en12,en23. apply (trie6 Dm); lra. - apply en12,en23,en12. apply (trie6 Dm); lra. Qed.
Theorem depart6 (Dm:DOM6) m A B : newton m A B -> A<0 -> 0<B -> ~aligne m 0 -> NCn (y0 m) z0.
Proof. intros N A0 B0 NA. destruct (al_ m A B N A0 B0 NA) as [l1 [l2 [l3 [a1 [a2 a3]]]]]. destruct (qp m A B N A0 B0) as [P1 [P2 P3]]. assert (E: eq9 (st (al1 m) (al2 m) (al3 m)) (y0 m)). { intros i Hi. cas i 9%nat; try lia; cbn [st y0]; try reflexivity. rewrite a1,a2,a3. f_equal; [f_equal|]; f_equal; lra. }
 exact (NCn_eq _ _ _ E (tous6 Dm _ _ _ l1 l2 l3)). Qed.
Lemma dom_ : Bx NX 0 0 0 0 -> DOM6.
Proof. intros H V T HV HT. assert (E0: Pave.d2 0 0 = 0) by (unfold Pave.d2; simpl; lra). assert (E1: Pave.d2 (0+1) 0 = 1) by (unfold Pave.d2; simpl; lra). apply H; rewrite ?E0,?E1; lra. Qed.
