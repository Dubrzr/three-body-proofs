(* Justesse des controles faits a chaque pas. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 Controle.
Import ListNotations. Open Scope R_scope.
Lemma pos_ok x b : inb x b -> pos_ b = true -> 0<x.
Proof. intros [H _] K. unfold pos_ in K. rewrite BigZ.spec_ltb in K. apply Z.ltb_lt,IZR_lt in K. pose proof (un0 P HP) as U. apply Rabs_le_between in H. apply Rmult_lt_reg_r with (un P); auto. lra. Qed.
Lemma neg_ok x b : inb x b -> neg_ b = true -> x<0.
Proof. intros [H _] K. unfold neg_ in K. rewrite BigZ.spec_ltb,BigZ.spec_opp in K. apply Z.ltb_lt,IZR_lt in K. rewrite opp_IZR in K. pose proof (un0 P HP) as U. apply Rabs_le_between in H. apply Rmult_lt_reg_r with (un P); auto. lra. Qed.
Definition lettreP (c:nat) (dx dy:R) : Prop := match c with 0%nat => 0<dx | 1%nat => dx<0 | 2%nat => 0<dy | _ => dy<0 end.
Lemma lettre_ok c x y X Y : inb x X -> inb y Y -> lettre c X Y = true -> lettreP c x y.
Proof. intros HX HY H. destruct c as [|[|[|c]]]; cbn [lettre lettreP] in *. now apply (pos_ok _ X). now apply (neg_ok _ X). now apply (pos_ok _ Y). now apply (neg_ok _ Y). Qed.
Lemma moins_ok x y X Y : inb x X -> inb y Y -> inb (x-y) (moins X Y). Proof. intros. unfold moins,Rminus. apply (plus_ok P Sc HS HP); auto. now apply (opp_ok P Sc). Qed.
(* relation entre l'etat q de l'astre qui bouge et l'etat g de l'astre gare, dans une cellule *)
Definition relation (k:code) (q g:list R) := let a := nth 2 q 0 in lettreP (c1 k) (nth 3 q 0-nth 3 g 0) (nth 4 q 0-nth 4 g 0) /\ lettreP (c2 k) (nth 3 q 0-a) (nth 4 q 0) /\ lettreP (c3 k) (nth 3 q 0+a) (nth 4 q 0) /\
 lettreP (c4 k) (nth 3 g 0-a) (nth 4 g 0) /\ lettreP (c5 k) (nth 3 g 0+a) (nth 4 g 0) /\ (c6 k<>4%nat -> lettreP (c6 k) (nth 3 q 0+nth 3 g 0) (nth 4 q 0+nth 4 g 0)).
Lemma carte_wf I : wfo (carte I) outs (length outs) = true. Proof. destruct I; reflexivity. Qed.
Lemma L9 : length outs = 9%nat. Proof. reflexivity. Qed.
Lemma F2n l L i : Forall2 inb l L -> length l = 9%nat -> (i<9)%nat -> inb (nth i l 0) (kk L i). Proof. intros H E Hi. apply (F2_nth _ _ _ 0 z0 i H). now rewrite E. Qed.
Notation ro0' := (ro0 0%bigZ (Z.le_refl _)).
Lemma rho0 : rho 0%bigZ = 1. Proof. unfold rho. change (zz 0%bigZ) with 0%Z. simpl. field. Qed.
(* deux solutions d'un meme pas : leur difference, quand elles partent proches *)
Definition ecartl (k q:list R) (x:R) := map (fun i => nth i k 0+x*(nth i q 0-nth i k 0)) (seq 0 9).
Lemma ecartl_nth k q x i : length k = 9%nat -> length q = 9%nat -> nth i (ecartl k q x) 0 = nth i k 0+x*(nth i q 0-nth i k 0).
Proof. intros L1 L2. unfold ecartl. rewrite (nth_map_seq (fun i => nth i k 0+x*(nth i q 0-nth i k 0))). destruct (Nat.ltb_spec i 9); auto. rewrite !nth_overflow by lia. ring. Qed.
Lemma ecartl_len k q x : length (ecartl k q x) = 9%nat. Proof. unfold ecartl. now rewrite map_length,seq_length. Qed.
Lemma ecartl_1 k q : length k = 9%nat -> length q = 9%nat -> ecartl k q 1 = q. Proof. intros L1 L2. apply (nth_ext _ _ 0 0). now rewrite ecartl_len. intros i _. rewrite ecartl_nth by auto. ring. Qed.
Lemma ecartl_0 k q : length k = 9%nat -> length q = 9%nat -> ecartl k q 0 = k. Proof. intros L1 L2. apply (nth_ext _ _ 0 0). now rewrite ecartl_len. intros i _. rewrite ecartl_nth by auto. ring. Qed.
Lemma proche I p k q C F s : length k = 9%nat -> length q = 9%nat -> Forall2 inb k C -> Forall2 inb q F -> 0<=s<=1 ->
 let r := etape P Sc 0 (carte I) outs p (Et C [map2 moins F C]) in fst (fst r) = true -> let h := hr (pa p) (pb p) in forall i, (i<9)%nat -> inb (nth i (Y (carte I) outs h q s) 0-nth i (Y (carte I) outs h k s) 0) (kk (nth 0 (eS (snd r)) []) i).
Proof. intros L1 L2 HC HF Hs r Hr h i Hi. pose proof (F2_len _ _ _ HC) as LC. rewrite L1 in LC. pose proof (F2_len _ _ _ HF) as LF. rewrite L2 in LF.
 assert (V: inv P Sc 0 outs 1 (fun x => ecartl k q (x 0%nat)) (Et C [map2 moins F C])).
 { split; [intro x; apply ecartl_len|]. split; [intros x x' H; now rewrite (H 0%nat) by lia|]. split; [cbn [eC]; now rewrite ecartl_0|]. split; [reflexivity|]. intros j Hj x x' Bx Bx' H T. assert (j = 0%nat) by lia. subst j. cbn [eS nth].
   exists (map (fun i => nth i q 0-nth i k 0) (seq 0 9)). assert (N: forall m, nth m (map (fun i => nth i q 0-nth i k 0) (seq 0 9)) 0 = nth m q 0-nth m k 0). { intro m. rewrite (nth_map_seq (fun i => nth i q 0-nth i k 0)). destruct (Nat.ltb_spec m 9); auto. rewrite !nth_overflow by lia. ring. }
   split; [|split; [now rewrite map_length,seq_length|]].
   - apply (F2_of _ 0 z0). rewrite map_length,seq_length,map2_len. exact LF. rewrite <- LF. exact LC. intros m Hm. rewrite map_length,seq_length in Hm. rewrite N,(map2_nth _ z0 z0); [|rewrite <- LF; exact LC|rewrite <- LF; exact Hm]. apply moins_ok. apply (F2_nth _ _ _ 0 z0 m HF). now rewrite L2. apply (F2_nth _ _ _ 0 z0 m HC). now rewrite L1.
   - intro m. rewrite N,!ecartl_nth by auto. ring. }
 destruct (etape_ok P Sc 0 HS HP (Z.le_refl _) (carte I) outs (carte_wf I) 1 _ _ p V Hr) as [_ [_ [En _]]]. destruct (En s Hs) as [_ Sl].
 destruct (Sl 0%nat ltac:(lia) (fun _ => 1) (fun _ => 0)) as [m [M1 [M2 M3]]]. intros j _; rewrite rho0; lra. intros j _; rewrite rho0; lra. intros j Hj Hn; lia. lra.
 specialize (M3 i). cbv beta in M3. rewrite ecartl_1,ecartl_0 in M3 by auto. fold h in M3. replace (nth i (Y (carte I) outs h q s) 0-nth i (Y (carte I) outs h k s) 0) with (nth i m 0) by lra. apply F2n; auto. Qed.
