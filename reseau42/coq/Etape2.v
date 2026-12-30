(* Un pas certifie : theoreme. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Etape.
Import ListNotations. Open Scope R_scope.
Lemma calc_tube s A B : 0<=s<=1 -> 0<=A-B -> s/8*(A-B)<=(A-B)/8.
Proof. intros H K. unfold Rdiv. rewrite Rmult_assoc. apply Rle_trans with (1*(/8*(A-B))). apply Rmult_le_compat_r; lra. apply Req_le. ring. Qed.
Section Ok.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation okS := (okS P Sc).
Variables (Q:list op) (outs:list nat). Notation d := (length outs). Hypothesis WF : wfo Q outs d = true.
Let VQ := proj1 (wf1 Q outs WF). Let VO := proj2 (wf1 Q outs WF).
Variables a b : BigZ.t. Hypotheses (a0:(0<=zz a)%Z)(b0:(0<=zz b)%Z).
Notation h := (hr a b).
Let h0 : 0<=h := hr0 a b a0 b0.
Lemma maj_ok y F Z : length y = d -> Forall2 inb y F -> okM a b Q outs (hauts P F) Z = true -> majo Q outs h y (vz Z) /\ length Z = d.
Proof. intros L H K. unfold okM in K. apply andb_prop in K. destruct K as [K1 K2]. destruct (leL_ok _ _ K1) as [K3 K4]. pose proof (posL_ok _ K2) as K5. pose proof (F2_len _ _ _ H) as LF. rewrite L in LF.
 assert (LH: length (hauts P F) = d) by (unfold hauts; rewrite map_length; symmetry; exact LF). unfold rhs in K3,K4. rewrite map2_len in K3 by exact LH. split; [|rewrite <- K3; exact LH]. split. intro i. apply K5.
 intros i Hi. rewrite L in Hi. specialize (K4 i). rewrite (map2_nth _ 0%bigZ 0%nat) in K4; [|exact LH|rewrite LH; exact Hi]. rewrite vq_add in K4. rewrite nth_vq. eapply Rle_trans; [|exact K4]. apply Rplus_le_compat.
 - unfold hauts. rewrite (nth_indep _ 0%bigZ (haut P z0)) by (rewrite map_length; eapply Nat.lt_le_trans; [exact Hi|apply Nat.eq_le_incl; exact LF]). rewrite map_nth. apply (haut_ok P Sc HP). apply (F2_nth _ _ _ 0 z0 i H). now rewrite L.
 - eapply Rle_trans; [|apply hk_ok; exact b0]. rewrite <- Rmult_assoc. apply Rmult_le_compat_l. apply Rmult_le_pos. lra. exact h0. apply (runB_ok Q _ _ K5). Qed.
Lemma majD_ok k0 D Z W : length k0 = d -> Forall2 inb k0 D -> posL Z = true -> Calc.okD a b Q outs Z (hauts P D) W = true -> (forall i, 0<=nth i (vz W) 0) /\ (forall i, (i<d)%nat -> Rabs (nth i k0 0)+8*(h*nth (nth i outs 0%nat) (runmd Q (vz Z) (vz W)) 0)<=nth i (vz W) 0) /\ length W = d.
Proof. intros L H K0 K. unfold Calc.okD in K. apply andb_prop in K. destruct K as [K1 K2]. destruct (leL_ok _ _ K1) as [K3 K4]. pose proof (posL_ok _ K2) as K5. pose proof (posL_ok _ K0) as K6. pose proof (F2_len _ _ _ H) as LF. rewrite L in LF.
 assert (LH: length (hauts P D) = d) by (unfold hauts; rewrite map_length; symmetry; exact LF). unfold rhsD in K3,K4. rewrite map2_len in K3 by exact LH. split; [|split; [|rewrite <- K3; exact LH]]. intro i. apply K5.
 intros i Hi. specialize (K4 i). rewrite (map2_nth _ 0%bigZ 0%nat) in K4; [|exact LH|rewrite LH; exact Hi]. rewrite vq_add in K4. rewrite (nth_vq W). eapply Rle_trans; [|exact K4]. apply Rplus_le_compat.
 - unfold hauts. rewrite (nth_indep _ 0%bigZ (haut P z0)) by (rewrite map_length; eapply Nat.lt_le_trans; [exact Hi|apply Nat.eq_le_incl; exact LF]). rewrite map_nth. apply (haut_ok P Sc HP). apply (F2_nth _ _ _ 0 z0 i H). now rewrite L.
 - eapply Rle_trans; [|apply hk_ok; exact b0]. rewrite <- Rmult_assoc. apply Rmult_le_compat_l. apply Rmult_le_pos. lra. exact h0. apply (rundB_ok Q _ _ _ _ K6 K5). Qed.
Lemma n1_ok N : zz (n1 N) = (3*Z.of_nat (S N))%Z. Proof. unfold n1. now rewrite BigZ.spec_of_Z. Qed.
Lemma bornes_F y Z : length y = d -> length Z = d -> majo Q outs h y (vz Z) -> forall i, borne (nth i (Fs Q outs h y) z_) (vq (nth i Z 0%bigZ)).
Proof. intros L LZ H i. rewrite nth_Fs,<- nth_vq. now apply bF. Qed.
(* valeur finale d'un etat y, avec un majorant valable pour un ensemble F qui le contient *)
Lemma fin_val y C Z N : length y = d -> length Z = d -> Forall2 inb y C -> majo Q outs h y (vz Z) -> Forall2 inb (Y Q outs h y 1) (fin1 P Sc (n1 N) (fst (jet P Sc a b Q outs N C)) Z).
Proof. intros L LZ H M. destruct (jet_ok P Sc HS HP a b a0 b0 Q outs y (eq_sym L) ltac:(rewrite L; exact VQ) ltac:(rewrite L; exact VO) C N H) as [J _]. unfold Y,ps. apply (fin1_ok P Sc HS HP N); auto. apply n1_ok. unfold Fs. now rewrite map_length,seq_length,L. now apply bornes_F. Qed.
Lemma tube_val y F Z s : length y = d -> length Z = d -> Forall2 inb y F -> majo Q outs h y (vz Z) -> 0<=s<=1 -> Forall2 inb (Y Q outs h y s) (tube P Sc F Z).
Proof. intros L LZ H M Hs. pose proof (F2_len _ _ _ H) as LF. rewrite L in LF. unfold tube. assert (LL: length F = length Z) by (rewrite LZ; symmetry; exact LF). apply (F2_of _ 0 z0). rewrite Y_len,L,map2_len; [exact LF|exact LL].
 intros i Hi. rewrite Y_len,L in Hi. rewrite (map2_nth _ z0 0%bigZ); [|exact LL|eapply Nat.lt_le_trans; [exact Hi|apply Nat.eq_le_incl; exact LF]]. apply (tube_ok P Sc HS HP (nth i y 0)). apply (F2_nth _ _ _ 0 z0 i H). now rewrite L.
 eapply Rle_trans. apply (Y_tube Q outs h y (eq_sym L) h0 _ M). rewrite Rabs_right; lra. rewrite nth_vq. rewrite Rabs_right by lra. destruct M as [M1 M2]. specialize (M2 i ltac:(now rewrite L)). rewrite nth_vq in M2. pose proof (runm_pos Q (vz Z) M1 (nth i outs 0%nat)) as R0. pose proof (Rmult_le_pos _ _ h0 R0).
 apply calc_tube; [exact Hs|]. apply Rle_trans with (8*(h*nth (nth i outs 0%nat) (runm Q (vz Z)) 0)). lra. apply Rplus_le_reg_l with (Rabs (nth i y 0)). eapply Rle_trans; [exact M2|]. apply Req_le. rewrite Rplus_comm. unfold Rminus. rewrite Rplus_assoc,Rplus_opp_l,Rplus_0_r. reflexivity. Qed.
(* pentes *)
Section Pe.
Variables (y y':list R) (F:list bo) (Z:list BigZ.t) (t:R) (k0:list R) (D:list bo) (W:list BigZ.t) (N:nat).
Hypotheses (L:length y = d)(L':length y' = d)(Hy:Forall2 inb y F)(Hy':Forall2 inb y' F)(OM:okM a b Q outs (hauts P F) Z = true)(t0:t<>0)(Hk:forall i, nth i y 0-nth i y' 0 = t*nth i k0 0)(Lk:length k0 = d)(HD:Forall2 inb k0 D)(OD:Calc.okD a b Q outs Z (hauts P D) W = true).
Notation E1 := (Fs Q outs h y). Notation E2 := (Fs Q outs h y'). Notation KS := (Ks Q outs h y y' t). Notation KC := (Kc Q outs h y y' t).
Let M1 := proj1 (maj_ok y F Z L Hy OM). Let M2 := proj1 (maj_ok y' F Z L' Hy' OM). Let LZ := proj2 (maj_ok y F Z L Hy OM).
Lemma PZ : posL Z = true. Proof. pose proof OM as X. unfold okM in X. apply andb_prop in X. apply X. Qed.
Let WW := majD_ok k0 D Z W Lk HD PZ OD.
Notation VV := (map (@rev bo) (fst (jet P Sc a b Q outs N F))). Notation WV := (map (@rev bo) (snd (jet P Sc a b Q outs N F))).
Lemma Ks_len : length KS = d. Proof. unfold Ks. now rewrite map_length,seq_length. Qed.
Lemma Fs_l y0 : length y0 = d -> length (Fs Q outs h y0) = d. Proof. intro. unfold Fs. now rewrite map_length,seq_length. Qed.
Lemma F2_mapr {A B C} (f:B->C) (R0:A->C->Prop) l m : Forall2 (fun x y => R0 x (f y)) l m -> Forall2 R0 l (map f m). Proof. induction 1; simpl; constructor; auto. Qed.
Lemma VV_ok y0 n : length y0 = d -> Forall2 inb y0 F -> (n<N)%nat -> Forall2 (okD P Sc n) (Fs Q outs h y0) VV /\ PV P Sc Q (Fs Q outs h y0) WV n.
Proof. intros L0 H0 Hn. destruct (jet_ok P Sc HS HP a b a0 b0 Q outs y0 (eq_sym L0) ltac:(rewrite L0; exact VQ) ltac:(rewrite L0; exact VO) F N H0) as [J1 J2]. split. apply F2_mapr. eapply F2_imp; [|exact J1]. intros f l Hf. apply (okS_D P Sc (S N)); auto. now apply (PW_V P Sc Q _ _ N). Qed.
Lemma rund_len Q0 : forall e e' k, length (rund Q0 e e' k) = (length Q0+length k)%nat. Proof. induction Q0 as [|o Q0 IH]; intros; simpl; auto. rewrite IH. simpl. lia. Qed.
Lemma avanceD n E V k : zz k = Z.of_nat (S n) -> Forall2 (okS (S n)) KS V -> Forall2 (okS (S n)) (rund Q E1 E2 KS) E -> Forall2 (okS (S (S n))) KS (avance Sc a b E k V outs).
Proof. intros Ek H K. pose proof (F2_len _ _ _ H) as LV. rewrite Ks_len in LV. unfold avance. apply (F2_of _ z_ []). rewrite map2_len; [|symmetry; exact LV]. rewrite Ks_len. exact LV.
 intros i Hi. rewrite Ks_len in Hi. rewrite (map2_nth _ [] 0%nat); [|symmetry; exact LV|eapply Nat.lt_le_trans; [exact Hi|apply Nat.eq_le_incl; exact LV]]. constructor.
 - rewrite Ks_nth; [|now rewrite L|now rewrite L']. rewrite Kc_S; [|now rewrite L|now rewrite L'|exact t0|now rewrite L]. apply lin1_ok; auto. eapply tete_ok. apply (F2_nth _ _ _ z_ [] _ K). rewrite rund_len,Ks_len. auto.
 - apply (F2_nth _ _ _ z_ [] i H). now rewrite Ks_len. Qed.
Lemma djets_ok m : forall n k V X, zz k = Z.of_nat (S n) -> (n+m<=N)%nat -> Forall2 (okS (S n)) KS V -> PWD P Sc Q E1 E2 KS X n -> Forall2 (okS (S (n+m))) KS (djets P Sc a b Q outs m k VV WV V X).
Proof. induction m as [|m IH]; intros n k V X Ek Hn H K; cbn [djets]. now rewrite Nat.add_0_r.
 destruct (VV_ok y n L Hy ltac:(lia)) as [A1 A2]. destruct (VV_ok y' n L' Hy' ltac:(lia)) as [A1' A2'].
 destruct (passeD_ok P Sc HS HP Q E1 E2 KS VV V WV X n) as [P1 P2]; auto. rewrite Fs_l; auto. now rewrite !Fs_l. now rewrite Ks_len,Fs_l.
 destruct (passeD P Sc Q WV VV X V) as [X' H']. cbn [fst snd] in *. replace (n+S m)%nat with (S n+m)%nat by lia. apply IH. rewrite BigZ.spec_succ. lia. lia. now apply avanceD. exact P1. Qed.
Lemma djet_ok : Forall2 (okS (S N)) KS (djet P Sc a b Q outs N VV WV D).
Proof. unfold djet. apply (djets_ok N 0%nat). reflexivity. lia. pose proof (F2_len _ _ _ HD) as LD. rewrite Lk in LD. apply (F2_of _ z_ []). rewrite Ks_len,map_length. exact LD.
 intros i Hi. rewrite Ks_len in Hi. rewrite (nth_indep _ [] [z0]) by (rewrite map_length; eapply Nat.lt_le_trans; [exact Hi|apply Nat.eq_le_incl; exact LD]). rewrite (map_nth (fun x => [x]) D z0 i). constructor; [|constructor]. rewrite Ks_nth; [|now rewrite L|now rewrite L']. rewrite (Kc_0 Q outs h y y' t k0); auto. apply (F2_nth _ _ _ 0 z0 i HD). now rewrite Lk. apply PWD_0. Qed.
Definition pente (s:R) := map (fun i => PSeries (KC i) s) (seq 0 d).
Lemma pente_len s : length (pente s) = d. Proof. unfold pente. now rewrite map_length,seq_length. Qed.
Lemma pente_nth s i : (i<d)%nat -> nth i (pente s) 0 = PSeries (KC i) s. Proof. intro Hi. unfold pente. rewrite (nth_map_seq (fun i => PSeries (KC i) s)). destruct (Nat.ltb_spec i d); auto; lia. Qed.
Lemma mE1 : maj E1 (vz Z). Proof. apply majore; auto. Qed. Lemma mE2 : maj E2 (vz Z). Proof. apply majore; auto. Qed.
Lemma pente_eq s i : 0<=s<=1 -> nth i (Y Q outs h y s) 0-nth i (Y Q outs h y' s) 0 = t*nth i (pente s) 0.
Proof. intro Hs. destruct (Nat.ltb_spec i d) as [Hi|Hi]. rewrite pente_nth by auto. apply (Y_sub Q outs h y y' t t0 (vz Z)); auto. apply mE1. apply mE2. rewrite Rabs_right; lra. rewrite !nth_overflow; [ring|now rewrite pente_len|rewrite Y_len; lia|rewrite Y_len; lia]. Qed.
Lemma bKC i : borne (KC i) (nth i (vz W) 0).
Proof. destruct WW as [W1 [W2 W3]]. apply (bK Q outs h h0 y y' t k0 (eq_sym L) (eq_sym L') t0 Hk (vz Z) (vz W)); auto. apply mE1. apply mE2. apply M1. intros j Hj. apply W2. now rewrite <- L. Qed.
Lemma pente_fin : Forall2 inb (pente 1) (fin1 P Sc (n1 N) (djet P Sc a b Q outs N VV WV D) W).
Proof. replace (pente 1) with (map (fun f => PSeries f 1) KS) by (unfold pente,Ks; rewrite map_map,L; reflexivity). apply (fin1_ok P Sc HS HP N). apply n1_ok. apply djet_ok. rewrite Ks_len. apply WW. intro i. rewrite <- nth_vq. intro m. rewrite (Nf_ext _ (KC i)). apply bKC. intros j _. apply Ks_nth; [now rewrite L|now rewrite L']. Qed.
Lemma pente_tube s : 0<=s<=1 -> Forall2 inb (pente s) (tube P Sc D W).
Proof. intro Hs. pose proof (F2_len _ _ _ HD) as LD. rewrite Lk in LD. destruct WW as [W1 [W2 W3]]. assert (LL: length D = length W) by (rewrite W3; symmetry; exact LD). unfold tube. apply (F2_of _ 0 z0). rewrite pente_len,map2_len; [exact LD|exact LL].
 intros i Hi. rewrite pente_len in Hi. rewrite (map2_nth _ z0 0%bigZ); [|exact LL|eapply Nat.lt_le_trans; [exact Hi|apply Nat.eq_le_incl; exact LD]]. rewrite pente_nth by auto. apply (tube_ok P Sc HS HP (nth i k0 0)). apply (F2_nth _ _ _ 0 z0 i HD). now rewrite Lk.
 assert (S8: Rabs s<8) by (rewrite Rabs_right; lra). pose proof (reste_fin (KC i) (nth i (vz W) 0) s 0 (bKC i) S8) as R0. unfold Nf in R0. cbn [sum_f_R0 pow] in R0. rewrite !Rmult_1_r,(Kc_0 Q outs h y y' t k0) in R0 by auto. rewrite nth_vq in R0. rewrite (Rabs_right s) in R0 by lra. eapply Rle_trans. exact R0.
 specialize (W2 i Hi). rewrite nth_vq in W2. pose proof (runmd_pos Q (vz Z) (vz W) (proj1 M1) W1 (nth i outs 0%nat)) as R1. pose proof (Rmult_le_pos _ _ h0 R1). apply calc_tube; [exact Hs|]. apply Rle_trans with (8*(h*nth (nth i outs 0%nat) (runmd Q (vz Z) (vz W)) 0)). lra. apply Rplus_le_reg_l with (Rabs (nth i k0 0)). eapply Rle_trans; [exact W2|]. apply Req_le. rewrite Rplus_comm. unfold Rminus. rewrite Rplus_assoc,Rplus_opp_l,Rplus_0_r. reflexivity. Qed.
End Pe.
End Ok.
