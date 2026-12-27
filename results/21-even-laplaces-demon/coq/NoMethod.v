(* The theorems. *)
From Coq Require Import Reals Lra Lia. Require Import Outils Depart Chemin3 Final20 Fates Cheminf Machine Arbre Arc Boucle. Open Scope R_scope.
Lemma dist0 a : dist a a = 0. Proof. unfold dist. replace ((a 0%nat-a 0%nat)^2+(a 1%nat-a 1%nat)^2+(a 2%nat-a 2%nat)^2) with 0 by ring. apply sqrt_0. Qed.
Lemma hyp_leaves m : has_fate m 1 Hyperbolic -> leaves m.
Proof. intros [_ [E _]]. cbv zeta in E. exists 2%nat. split. lia. intro D. destruct (E D) as [T HT]. exists T. intros t Ht j Hj N. destruct (HT t Ht) as [H1 H2]. rewrite Rmult_1_l in H1,H2. destruct j as [|[|[|j]]]; try lia; rewrite dist_sym; auto. Qed.
Lemma bor_stay m : has_fate m 1 Bounded -> stay m.
Proof. intros [D HD]. exists (Rabs D). intros t Ht i j Hi Hj. destruct (HD t Ht) as [H1 [H2 H3]]. rewrite Rmult_1_l in H1,H2,H3. pose proof (Rle_abs D). pose proof (Rabs_pos D). destruct i as [|[|[|i]]]; try lia; (destruct j as [|[|[|j]]]; try lia); rewrite ?dist0; try lra; try (rewrite dist_sym; lra). Qed.
Lemma stay_not m : stay m -> ~leaves m.
Proof. intros [D HD] [i [Hi H]]. destruct (H (D+1)) as [T HT]. set (t := Rabs T). pose proof (Rle_abs T). pose proof (Rabs_pos T). assert (J: exists j, (j<3)%nat /\ j<>i) by (destruct i as [|i]; [exists 1%nat|exists 0%nat]; lia). destruct J as [j [Hj N]]. pose proof (HT t ltac:(unfold t; lra) j Hj N). pose proof (HD t ltac:(unfold t; lra) i j Hi Hj). lra. Qed.
Lemma arc_asked s : asked (arc 0) (arc s) (mvt s).
Proof. pose proof (Inv_Dep _ _ (proj1 (proj2 (proj2 chem1)) s)) as I. split. apply arc_start. split. intros k Hk. do 9 (destruct k as [|k]; [reflexivity|]). lia. split. exact (ener_ _ I). exact (mom_ _ I). Qed.
Theorem no_method_s : no_method_strong.
Proof. exists (arc 0). intros P P1 P2 M NW L. destruct pas_chemf as [N0 PC]. destruct (silence N0 PC P P1 P2 M (fun s _ => NW _ _ (arc_asked s)) L) as [s [B [N Q]]]. exists (arc s),(mvt s). split. apply arc_asked. split; auto. now apply bor_stay. Qed.
Theorem no_method : no_method_statement.
Proof. intros M NW. destruct no_method_s as [place S]. destruct (S leaves hyp_leaves (fun m H => stay_not m (bor_stay m H)) M (fun x m A => NW x m (proj1 A)) (fun _ _ => 0)) as [x [m [A [B [_ Q]]]]]. exists x,m. split. apply A. auto. Qed.
