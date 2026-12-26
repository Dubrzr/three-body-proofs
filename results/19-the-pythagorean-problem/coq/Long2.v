(* Enchainement des pas, et raccord entre deux calculs faits separement. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2. Import ListNotations. Open Scope R_scope.
Definition flot (l:list BigZ.t) (x:vec) : vec := fold_left (fun x a => Phi a x) l x.
Definition duree (l:list BigZ.t) : R := fold_right (fun a t => TT a+t) 0 l.
(* ce que le calcul etablit entre deux etats *)
Definition mene (s t:etat2) (l:list BigZ.t) :=
  (forall x, dedans s x -> net x /\ net (flot l x) /\ arcB (full x) (duree l) (full (flot l x)) /\ dedans t (flot l x) /\ (serre s x -> serre t (flot l x))) /\
  (forall x x' v m, dedans s x -> dedans s x' -> suit s (fun k => x k-x' k) v m -> suit t (fun k => flot l x k-flot l x' k) v m) /\
  (forall x d v m, dedans s x -> suit s d v m -> exists d', suit t d' v m /\ arcU (full x) (ext x x d) (duree l) (full (flot l x)) (ext (flot l x) (flot l x) d')).
Lemma flot_app l l' x : flot (l++l') x = flot l' (flot l x). Proof. unfold flot. apply fold_left_app. Qed.
Lemma duree_app l l' : duree (l++l') = duree l+duree l'. Proof. induction l as [|a l IH]; simpl. ring. unfold duree in *. rewrite IH. ring. Qed.
Lemma opU' : okp 22 p_un. Proof. exact opU. Qed.
Lemma mene_app s t u l l' : mene s t l -> mene t u l' -> mene s u (l++l').
Proof. intros [A1 [A2 A3]] [B1 [B2 B3]]. split; [|split].
 - intros x Hx. destruct (A1 x Hx) as [n1 [n2 [a1 [d1 r1]]]]. destruct (B1 _ d1) as [n3 [n4 [a2 [d2 r2]]]]. rewrite flot_app,duree_app. split; [auto|]. split; [auto|]. split; [|auto]. exact (arc_app 11 p_base (oo o_base) opB ooB _ _ _ _ _ a1 a2).
 - intros x x' v m Hx Hx' S. rewrite !flot_app. apply B2; try (apply A1; auto). now apply A2.
 - intros x d v m Hx S. destruct (A3 x d v m Hx S) as [d1 [S1 a1]]. destruct (B3 (flot l x) d1 v m) as [d2 [S2 a2]]; auto. apply A1; auto. exists d2. rewrite flot_app,duree_app. split; auto. exact (arc_app 22 p_un (oo o_un) opU ooU _ _ _ _ _ a1 a2). Qed.
Lemma mene_un K s t a : wf s -> pas2 K s a = Some t -> mene s t [a] /\ wf t.
Proof. intros W H. destruct (pas2_ok K s t a W H) as [W' [Ha [A1 [A2 A3]]]]. split; auto. assert (E: duree [a] = TT a) by (simpl; ring). unfold mene. rewrite E. split; [|split]; auto. Qed.
Lemma chaine_ok K l : forall a s t, wf s -> chaine K (a::l) s = Some t -> mene s t (a::l) /\ wf t.
Proof. induction l as [|b l IH]; intros a s t W H; cbn [chaine] in H; destruct (pas2 K s a) as [u|] eqn:E; try discriminate; destruct (mene_un K s u a W E) as [M1 Wu].
 - apply some_inj in H. subst u. auto. - destruct (IH b u t Wu H) as [M2 Wt]. split; auto. exact (mene_app s u t [a] (b::l) M1 M2). Qed.
(* changement d'etat : memes nombres, bornes plus larges *)
Lemma eql_ok l : forall l', eql l l' = true -> forall i, q (nz i l) = q (nz i l').
Proof. induction l as [|x l IH]; intros [|y l'] H i; cbn [eql] in H; try discriminate; auto. apply andb_true_iff in H as [H1 H2]. destruct i as [|i]; cbn [nz nth]. unfold q. f_equal. f_equal. rewrite BigZ.spec_eqb in H1. now apply Z.eqb_eq. now apply IH. Qed.
Lemma eqm_ok l : forall l', eqm l l' = true -> forall i j, BR l i j = BR l' i j.
Proof. unfold BR. induction l as [|x l IH]; intros [|y l'] H i j; cbn [eqm] in H; try discriminate; auto. apply andb_true_iff in H as [H1 H2]. destruct i as [|i]; cbn [nl nth]. now apply eql_ok. now apply IH. Qed.
Lemma wf_prep c B X Y z : bonne (prepare c B X Y z) = true -> wf (prepare c B X Y z).
Proof. intro H. destruct (prep_e c B X Y z) as [p1 [p2 [p3 [p4 _]]]]. split; [exact H|]. rewrite p4. auto. Qed.
Theorem verif_ok K a l s t : wf s -> verif K (a::l) s t = true -> mene s t (a::l).
Proof. intros W H. unfold verif in H. rewrite !andb_true_iff in H. destruct H as [[_ Bt] H]. destruct (chaine K (a::l) s) as [u|] eqn:E; [|discriminate]. rewrite !andb_true_iff in H. destruct H as [[[[H1 H2] H5] H3] H4]. destruct (chaine_ok K l a s u W E) as [[A1 [A2 A3]] Wu].
 assert (Ec: forall i, vc u i = vc t i) by (intro; now apply eql_ok). assert (EC': forall i j, mC u i j = mC t i j) by (intros; now apply eqm_ok). apply q_leb in H3,H4,H5.
 assert (D: forall x, dedans u x -> dedans t x). { intros x Hx i Hi. rewrite (ap_ext _ (mC u) _ (fun k => x k-vc u k)) by (intros; rewrite ?EC',?Ec; auto). pose proof (Hx i Hi). lra. }
 assert (D': forall x, serre u x -> serre t x). { intros x Hx i Hi. rewrite (ap_ext _ (mC u) _ (fun k => x k-vc u k)) by (intros; rewrite ?EC',?Ec; auto). pose proof (Hx i Hi). lra. }
 assert (S: forall d v m, suit u d v m -> suit t d v m). { intros d v m [m0 [Hv Hd]]. split; [auto|split; auto]. intros i Hi. rewrite (ap_ext _ (mC u) _ d) by (intros; rewrite ?EC'; auto). pose proof (Hd i Hi). eapply Rle_trans; [eassumption|]. now apply Rmult_le_compat_r. }
 split; [|split]. - intros x Hx. destruct (A1 x Hx) as [n1 [n2 [a1 [d1 r1]]]]. auto 10. - intros; apply S,A2; auto. - intros x d v m Hx S0. destruct (A3 x d v m Hx S0) as [d' [S1 a1]]. exists d'. auto. Qed.
