(* Assemblage des 16 calculs, et theoreme. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Long2 Orb2 Geo2 Nomb2 Exist2 Dep2 Etats2 Inv2 Rel2 Pas3 Pas3ok Chaine3 Verif3c Verif3 Fin3 Juge Carte5 Carte6 Enonce Fin37 Dernier Etats4 Dirs4 W4_1 W4_2 W4_3 W4_4 W4_5 W4_6 W4_7 W4_8 W4_9 W4_10 W4_11 W4_12 W4_13 W4_14 W4_15 W4_16. Import ListNotations. Open Scope R_scope.
Definition pont (s:etat2) (L:list dirv) (l:list BigZ.t) (t:etat2) (M:list dirv) := wf t /\ mene s t l /\ okC s L l t M /\ 0<=duree l.
Lemma pont_app s L l t M l' u N : pont s L l t M -> pont t M l' u N -> pont s L (l++l') u N.
Proof. intros [A1 [A2 [A3 A4]]] [B1 [B2 [B3 B4]]]. split; auto. split. now apply (mene_app s t u). split. now apply (okC_app s L l t M l' u N). rewrite duree_app. lra. Qed.
Lemma pont_v N0 N1 N K K2 l s L c B X Y z M : l<>[] -> wf s -> verif3 N0 N1 N K K2 l s L (prepare c B X Y z) M = true -> pont s L l (prepare c B X Y z) M.
Proof. intros NE W H. destruct (verif3_ok N0 N1 N K K2 l s L _ M NE W H) as [Bt [Mn [Ok D0_]]]. split; [|auto]. now apply wf_prep. Qed.
Ltac nv := let H := fresh in intro H; apply (f_equal (@length BigZ.t)) in H; vm_compute in H; discriminate.
Lemma P_1 : pont etat_0 L_0 seg_1 etat_1 L_1. Proof. apply (pont_v 170 140 100 8 12); [nv|exact wf0|exact ver_1]. Qed.
Lemma P_2 : pont etat_1 L_1 seg_2 etat_2 L_2. Proof. apply (pont_v 170 140 100 8 12); [nv|exact (proj1 P_1)|exact ver_2]. Qed.
Lemma P_3 : pont etat_2 L_2 seg_3 etat_3 L_3. Proof. apply (pont_v 170 140 100 8 12); [nv|exact (proj1 P_2)|exact ver_3]. Qed.
Lemma P_4 : pont etat_3 L_3 seg_4 etat_4 L_4. Proof. apply (pont_v 170 140 100 8 12); [nv|exact (proj1 P_3)|exact ver_4]. Qed.
Lemma P_5 : pont etat_4 L_4 seg_5 etat_5 L_5. Proof. apply (pont_v 170 140 100 8 12); [nv|exact (proj1 P_4)|exact ver_5]. Qed.
Lemma P_6 : pont etat_5 L_5 seg_6 etat_6 L_6. Proof. apply (pont_v 170 140 100 8 12); [nv|exact (proj1 P_5)|exact ver_6]. Qed.
Lemma P_7 : pont etat_6 L_6 seg_7 etat_7 L_7. Proof. apply (pont_v 170 140 100 8 12); [nv|exact (proj1 P_6)|exact ver_7]. Qed.
Lemma P_8 : pont etat_7 L_7 seg_8 etat_8 L_8. Proof. apply (pont_v 170 140 100 8 12); [nv|exact (proj1 P_7)|exact ver_8]. Qed.
Lemma P_9 : pont etat_8 L_8 seg_9 etat_9 L_9. Proof. apply (pont_v 170 140 100 8 12); [nv|exact (proj1 P_8)|exact ver_9]. Qed.
Lemma P_10 : pont etat_9 L_9 seg_10 etat_10 L_10. Proof. apply (pont_v 170 140 100 8 12); [nv|exact (proj1 P_9)|exact ver_10]. Qed.
Lemma P_11 : pont etat_10 L_10 seg_11 etat_11 L_11. Proof. apply (pont_v 170 140 100 8 12); [nv|exact (proj1 P_10)|exact ver_11]. Qed.
Lemma P_12 : pont etat_11 L_11 seg_12 etat_12 L_12. Proof. apply (pont_v 170 140 100 8 12); [nv|exact (proj1 P_11)|exact ver_12]. Qed.
Lemma P_13 : pont etat_12 L_12 seg_13 etat_13 L_13. Proof. apply (pont_v 170 140 100 8 12); [nv|exact (proj1 P_12)|exact ver_13]. Qed.
Lemma P_14 : pont etat_13 L_13 seg_14 etat_14 L_14. Proof. apply (pont_v 170 140 100 8 12); [nv|exact (proj1 P_13)|exact ver_14]. Qed.
Lemma P_15 : pont etat_14 L_14 seg_15 etat_15 L_15. Proof. apply (pont_v 170 140 100 8 12); [nv|exact (proj1 P_14)|exact ver_15]. Qed.
Lemma P_16 : pont etat_15 L_15 seg_16 etat_16 L_16. Proof. apply (pont_v 170 140 100 8 12); [nv|exact (proj1 P_15)|exact ver_16]. Qed.
Lemma dec : lpas = seg_1++(seg_2++(seg_3++(seg_4++(seg_5++(seg_6++(seg_7++(seg_8++(seg_9++(seg_10++(seg_11++(seg_12++(seg_13++(seg_14++(seg_15++(seg_16))))))))))))))). Proof. vm_compute. reflexivity. Qed.
Lemma PP : pont etat_0 L_0 lpas etat_16 L_16.
Proof. rewrite dec. apply (pont_app etat_0 L_0 _ etat_1 L_1); [exact P_1|]. apply (pont_app etat_1 L_1 _ etat_2 L_2); [exact P_2|]. apply (pont_app etat_2 L_2 _ etat_3 L_3); [exact P_3|]. apply (pont_app etat_3 L_3 _ etat_4 L_4); [exact P_4|]. apply (pont_app etat_4 L_4 _ etat_5 L_5); [exact P_5|]. apply (pont_app etat_5 L_5 _ etat_6 L_6); [exact P_6|]. apply (pont_app etat_6 L_6 _ etat_7 L_7); [exact P_7|]. apply (pont_app etat_7 L_7 _ etat_8 L_8); [exact P_8|]. apply (pont_app etat_8 L_8 _ etat_9 L_9); [exact P_9|]. apply (pont_app etat_9 L_9 _ etat_10 L_10); [exact P_10|]. apply (pont_app etat_10 L_10 _ etat_11 L_11); [exact P_11|]. apply (pont_app etat_11 L_11 _ etat_12 L_12); [exact P_12|]. apply (pont_app etat_12 L_12 _ etat_13 L_13); [exact P_13|]. apply (pont_app etat_13 L_13 _ etat_14 L_14); [exact P_14|]. apply (pont_app etat_14 L_14 _ etat_15 L_15); [exact P_15|]. exact P_16. Qed.
(* l'orbite existe *)
Definition J400 : list (list BigZ.t) := map (map (fun x => BigZ.shiftl x 200)) J8.
Lemma ex_ok_ : existe_ etat_0 etat_16 J400 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma st_ok_ : stable etat_0 etat_16 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma dep0 : forall k, (3<=k<8)%nat -> vc etat_0 k = 0.
Proof. intros k Hk. unfold vc. replace (cc etat_0) with dep by reflexivity. cas k 8%nat; try lia; unfold q; replace (zz _) with 0%Z by (vm_compute; reflexivity); unfold Rdiv; ring. Qed.
Definition somz (l:list BigZ.t) : Z := fold_right (fun a s => (BigZ.to_Z a+s)%Z) 0%Z l.
Lemma duree_z l : duree l = 31/32*(IZR (somz l)/IZR (2^48)).
Proof. induction l as [|a l IH]. unfold duree,somz; cbn [fold_right]. unfold Rdiv. ring. unfold duree,somz in *. cbn [fold_right]. rewrite IH,plus_IZR. unfold TT,sig,HH. field. apply not_0_IZR. lia. Qed.
Lemma dp : 0<duree lpas. Proof. rewrite duree_z. replace (somz lpas) with 195220621139600%Z by (vm_compute; reflexivity). assert (0<IZR (2^48)) by (apply IZR_lt; reflexivity). apply Rmult_lt_0_compat. lra. apply Rdiv_lt_0_compat; [apply IZR_lt; reflexivity|assumption]. Qed.
(* les derniers calculs : l'arrivee des vingt directions et le test *)
Lemma nd_ : ndb etat_16 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tous_ : tousS (resB 12 8 etat_16 L_16) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma juge_ : juge (tabV (BB (resB 12 8 etat_16 L_16))) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem theoreme : the_statement.
Proof. destruct PP as [W [M [C _]]]. exact (tests etat_16 L_16 12 8 (orbite_ex etat_0 etat_16 lpas J400 wf0 W M ex_ok_ dep0 st_ok_ dp) W M C nd_ tous_ juge_). Qed.
Print Assumptions theoreme.
