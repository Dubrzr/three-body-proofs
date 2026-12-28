(* L'etat d'arrivee est bien un etat du mouvement, a un instant proche de T. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Long2 Orb2 Geo2 Nomb2 Exist2 Dep2 Etats2 Inv2 Rel2 Prog3 Jets Jets2 Champ3 Struc Pas3 Pas3a Pas3b Pas3ok Fin3 Arr Arr2 Prog4. Import ListNotations. Open Scope R_scope.
Lemma ok_deux : okpb 24 p_deux = true /\ length o_deux = 24%nat /\ forallb (fun o => Nat.ltb o (length p_deux+24)) o_deux = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma op_deux : okp 24 p_deux. Proof. apply okpb_ok,ok_deux. Qed. Lemma oo_deux i : (i<24)%nat -> (oo o_deux i<length p_deux+24)%nat. Proof. apply oo_ok; apply ok_deux. Qed.
Lemma ch_d1 z i s : (i<13)%nat -> champ p_deux (oo o_deux) z i s = cfin (fun k => z k s) i.
Proof. intro H. unfold cfin,a2f. cas i 13%nat; try lia; unfold champ,evR; lazy [ev p_deux o_deux oo nth cs opA Nat.ltb Nat.leb Nat.eqb L F Fa_ Fb_ pr dG3 dG2 dG1 G3 G2 G1 dq3 dq2 dq1 q3 q2 q1 s3 s2 s1 X1 Y1 U1 V1 facR]; ring. Qed.
Lemma ch_d2 z i s : (i<11)%nat -> champ p_deux (oo o_deux) z (13+i)%nat s = -(z 12%nat s*z 11%nat s)*F (fun k => z (13+k)%nat s) i.
Proof. intro H. cas i 11%nat; try lia; unfold champ,evR; lazy [ev p_deux o_deux oo nth cs opA Nat.add F Fa_ Fb_ pr G3 G2 G1 q3 q2 q1 s3 s2 s1 X1 Y1 U1 V1 facR]; ring. Qed.
Lemma cfin_ext z z' i : (forall k, (k<13)%nat -> z k = z' k) -> (i<13)%nat -> cfin z i = cfin z' i.
Proof. intros H Hi. assert (H11: forall k, (k<11)%nat -> z k = z' k) by (intros; apply H; lia). assert (HF: forall k, (k<11)%nat -> F z k = F z' k) by (intros; now apply F_ext). unfold cfin. destruct (Nat.ltb_spec i 11). rewrite (H 12%nat),(H 11%nat),HF by lia. reflexivity. destruct (Nat.eqb i 11); auto. rewrite (H 12%nat),(H 11%nat) by lia. f_equal. unfold a2f. rewrite !(H11 6%nat),!(H11 7%nat),!(H11 2%nat),!(H11 3%nat) by lia. rewrite !(HF 6%nat),!(HF 7%nat) by lia. rewrite (Lx z z' (F z) (F z') 6),(Lx z z' (F z) (F z') 7) by (auto; lia). reflexivity. Qed.
Section T.
Variables (zz_:R->vec)(T eta:R)(w:R->vec)(e' Kb:R).
Hypotheses (T0:0<=T)(E0:0<eta)(E1:0<e')(Sz:solB zz_ (-eta) (T+eta))(Sw:forall t, -e'<t<31/32+e' -> forall i, (i<13)%nat -> is_derive (fun t => w t i) t (cfin (w t) i)).
Hypotheses (H0:forall i, (i<11)%nat -> w 0 i = zz_ T i)(HK:forall s, 0<=s<=31/32 -> Rabs (w s 11%nat)<=Kb)(HA:Rabs (w 0 12%nat)*Kb<eta).
Notation I0 := (fun s => -e'<s<31/32+e').
Lemma A_cst s : I0 s -> w s 12%nat = w 0 12%nat.
Proof. intro Hs. assert (D: forall t, I0 t -> is_derive (fun t => w t 12%nat) t (zero:R_NormedModule)) by (intros t Ht; exact (Sw t Ht 12%nat ltac:(lia))). destruct (Rtotal_order 0 s) as [h|[h|h]].
 - symmetry. apply (eq_is_derive (V:=R_NormedModule) (fun t => w t 12%nat) 0 s); auto. intros t Ht. apply D. lra. - now rewrite <- h. - apply (eq_is_derive (V:=R_NormedModule) (fun t => w t 12%nat) s 0); auto. intros t Ht. apply D. lra. Qed.
Definition gv (s:R) : R := -(w 0 12%nat*w s 11%nat).
Lemma gv_c s : I0 s -> continuous gv s.
Proof. intro Hs. unfold gv. apply (continuous_opp (V:=R_NormedModule) (fun s => w 0 12%nat*w s 11%nat)). apply (continuous_scal_r (V:=R_NormedModule) (w 0 12%nat) (fun s => w s 11%nat)). apply (ex_derive_continuous (V:=R_NormedModule) (fun s => w s 11%nat)). eexists. exact (Sw s Hs 11%nat ltac:(lia)). Qed.
Definition th (s:R) : R := RInt gv 0 s.
Lemma th_i s : I0 s -> is_RInt gv 0 s (th s).
Proof. intro Hs. apply (RInt_correct (V:=R_CompleteNormedModule)). apply (ex_RInt_continuous (V:=R_CompleteNormedModule)). intros u Hu. apply gv_c. unfold Rmin,Rmax in Hu. destruct (Rle_dec 0 s); lra. Qed.
Lemma th_d s : I0 s -> is_derive th s (gv s).
Proof. intro Hs. apply (is_derive_RInt (V:=R_NormedModule) gv th 0 s). 2: now apply gv_c. assert (P: 0<Rmin (s+e') (31/32+e'-s)) by (apply Rmin_glb_lt; lra). exists (mkposreal _ P). intros y Hy. apply th_i. unfold ball in Hy; cbn in Hy; unfold AbsRing_ball,abs,minus,plus,opp in Hy; cbn in Hy. pose proof (Rmin_l (s+e') (31/32+e'-s)). pose proof (Rmin_r (s+e') (31/32+e'-s)). apply Rabs_lt_between in Hy. lra. Qed.
Lemma th_0 : th 0 = 0. Proof. unfold th. apply (RInt_point (V:=R_CompleteNormedModule)). Qed.
Lemma th_b s : 0<=s<=31/32 -> Rabs (th s)<eta.
Proof. intro Hs. eapply Rle_lt_trans; [|exact HA]. set (M := Rabs (w 0 12%nat)*Kb). assert (Kp: 0<=Kb) by (eapply Rle_trans; [apply Rabs_pos|apply (HK 0); lra]). assert (M0: 0<=M) by (apply Rmult_le_pos; auto; apply Rabs_pos).
 unfold th. eapply Rle_trans; [apply (abs_RInt_le_const gv 0 s M); [lra|exists (th s); apply th_i; lra|]|]. intros t Ht. unfold gv. rewrite Rabs_Ropp,Rabs_mult. apply Rmult_le_compat_l. apply Rabs_pos. apply HK. lra. rewrite Rminus_0_r. rewrite <- (Rmult_1_l M) at 2. apply Rmult_le_compat_r; lra. Qed.
Lemma th_loc s0 : 0<=s0<=31/32 -> exists d, 0<d /\ forall s, Rabs (s-s0)<d -> I0 s /\ Rabs (th s)<eta.
Proof. intro Hs. assert (I: I0 s0) by lra. pose proof (th_b s0 Hs) as B. assert (C: continuous th s0) by (apply (ex_derive_continuous (V:=R_NormedModule) th); eexists; now apply th_d). assert (P: 0<eta-Rabs (th s0)) by lra.
 destruct (C (fun y => Rabs (y-th s0)<eta-Rabs (th s0))) as [d Hd]. { exists (mkposreal _ P). intros y Hy. exact Hy. } exists (Rmin d (Rmin (s0+e') (31/32+e'-s0))). assert (0<Rmin (s0+e') (31/32+e'-s0)) by (apply Rmin_glb_lt; lra). split. apply Rmin_glb_lt; auto. apply cond_pos.
 intros s Hs'. pose proof (Rmin_l d (Rmin (s0+e') (31/32+e'-s0))). pose proof (Rmin_r d (Rmin (s0+e') (31/32+e'-s0))). pose proof (Rmin_l (s0+e') (31/32+e'-s0)). pose proof (Rmin_r (s0+e') (31/32+e'-s0)). split. { assert (HH: Rabs (s-s0)<Rmin (s0+e') (31/32+e'-s0)) by lra. apply Rabs_lt_between in HH. lra. }
 assert (Bl: ball s0 d s) by (change (Rabs (s-s0)<d); lra). pose proof (Hd s Bl) as Q. cbv beta in Q. replace (th s) with ((th s-th s0)+th s0) by ring. eapply Rle_lt_trans; [apply Rabs_triang|]. lra. Qed.
Theorem arr_tout : forall s, 0<=s<=31/32 -> forall i, (i<11)%nat -> w s i = zz_ (T+th s) i.
Proof. destruct (th_loc 0 ltac:(lra)) as [d0 [p0 q0]]. destruct (th_loc (31/32) ltac:(lra)) as [d1 [p1 q1]]. set (d := Rmin d0 d1). assert (dp: 0<d) by now apply Rmin_glb_lt. pose proof (Rmin_l d0 d1) as l0. pose proof (Rmin_r d0 d1) as l1. fold d in l0,l1.
 assert (G: forall s, -d<s<31/32+d -> I0 s /\ Rabs (th s)<eta). { intros s Hs. destruct (Rle_dec s 0) as [a|a]. apply q0. apply Rabs_lt_between. lra. destruct (Rle_dec s (31/32)) as [b|b]. split. lra. apply th_b. lra. apply q1. apply Rabs_lt_between. lra. }
 set (Z1 := fun (s:R) (i:nat) (_:bool) => if Nat.ltb i 13 then w s i else w s (i-13)%nat). set (Z2 := fun (s:R) (i:nat) (_:bool) => if Nat.ltb i 13 then w s i else zz_ (T+th s) (i-13)%nat).
 assert (LT: forall i, (i<13)%nat -> Nat.ltb i 13 = true) by (intros; now apply Nat.ltb_lt). assert (LF: forall i, Nat.ltb (13+i) 13 = false) by (intros; apply Nat.ltb_ge; lia).
 assert (S1: sol 24 p_deux (oo o_deux) Z1 (-d) (31/32+d)). { intros s Hs i b Hi. destruct (G s Hs) as [Is _]. destruct (Nat.lt_ge_cases i 13) as [h|h].
   - rewrite ch_d1 by auto. rewrite (cfin_ext _ (w s)); [|intros k Hk; unfold Z1; rewrite LT by lia; reflexivity|lia]. apply (is_derive_ext (fun t => w t i)). intro t. unfold Z1. rewrite LT by lia. reflexivity. now apply Sw.
   - replace i with (13+(i-13))%nat by lia. set (j := (i-13)%nat). assert (Hj: (j<11)%nat) by (unfold j; lia). rewrite ch_d2 by auto. rewrite (F_ext _ (w s)); [|intros k Hk; unfold Z1; rewrite LF; f_equal; lia|lia]. apply (is_derive_ext (fun t => w t j)). intro t. unfold Z1. rewrite LF. f_equal. lia.
     pose proof (Sw s Is j ltac:(lia)) as D. unfold cfin in D. replace (Nat.ltb j 11) with true in D by (symmetry; now apply Nat.ltb_lt). exact D. }
 assert (S2: sol 24 p_deux (oo o_deux) Z2 (-d) (31/32+d)). { intros s Hs i b Hi. destruct (G s Hs) as [Is Bs]. destruct (Nat.lt_ge_cases i 13) as [h|h].
   - rewrite ch_d1 by auto. rewrite (cfin_ext _ (w s)); [|intros k Hk; unfold Z2; rewrite LT by lia; reflexivity|lia]. apply (is_derive_ext (fun t => w t i)). intro t. unfold Z2. rewrite LT by lia. reflexivity. now apply Sw.
   - replace i with (13+(i-13))%nat by lia. set (j := (i-13)%nat). assert (Hj: (j<11)%nat) by (unfold j; lia). rewrite ch_d2 by auto. rewrite (F_ext _ (zz_ (T+th s))); [|intros k Hk; unfold Z2; rewrite LF; f_equal; lia|lia]. apply (is_derive_ext (fun t => zz_ (T+th t) j)). intro t. unfold Z2. rewrite LF. f_equal. lia.
     assert (Eg: -(Z2 s 12%nat b*Z2 s 11%nat b) = gv s). { change (-(w s 12%nat*w s 11%nat) = gv s). rewrite (A_cst s Is). reflexivity. } rewrite Eg. apply Rabs_lt_between in Bs. pose proof (Sz (T+th s) ltac:(lra) j Hj) as D.
     assert (DT: is_derive (fun t => T+th t) s (gv s)). { replace (gv s) with (0+gv s) by ring. apply (is_derive_plus (V:=R_NormedModule) (fun _ => T) th s 0 (gv s)). apply (is_derive_const (V:=R_NormedModule)). now apply th_d. } exact (is_derive_comp (V:=R_NormedModule) (fun t => zz_ t j) (fun t => T+th t) s _ (gv s) D DT). }
 intros s0 Hs0 i Hi. pose proof (unicite 24 p_deux (oo o_deux) op_deux oo_deux Z1 Z2 (-d) (31/32+d) 0 S1 S2 ltac:(lra)) as U. assert (E: eqn 24 (Z1 0) (Z2 0)). { intros j b Hj. unfold Z1,Z2. destruct (Nat.ltb_spec j 13); auto. rewrite th_0,Rplus_0_r. apply H0. lia. }
 specialize (U E s0 ltac:(lra) (13+i)%nat false ltac:(lia)). unfold Z1,Z2 in U. rewrite LF in U. replace (13+i-13)%nat with i in U by lia. exact U. Qed.
Theorem arr_temps : exists tau, Rabs tau<=Rabs (w 0 12%nat)*Kb /\ forall i, (i<11)%nat -> w (31/32) i = zz_ (T+tau) i.
Proof. exists (th (31/32)). split. { unfold th. eapply Rle_trans; [apply (abs_RInt_le_const gv 0 (31/32) (Rabs (w 0 12%nat)*Kb)); [lra|exists (th (31/32)); apply th_i; lra|]|]. intros t Ht. unfold gv. rewrite Rabs_Ropp,Rabs_mult. apply Rmult_le_compat_l. apply Rabs_pos. apply HK. lra. assert (0<=Rabs (w 0 12%nat)*Kb) by (apply Rmult_le_pos; [apply Rabs_pos|eapply Rle_trans; [apply Rabs_pos|apply (HK 0); lra]]). lra. }
 intros i Hi. apply arr_tout; auto. lra. Qed.
End T.
