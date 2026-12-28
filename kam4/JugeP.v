(* Si le test repond oui, toutes les hypotheses de la forme normale sont vraies. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Pas2 Boule2 Mat2 Chaine2 Nomb2 Norm NormB NormP Mots Grando Etape Etape2 Lineaire Base Forme Forme2 Juge. Import ListNotations. Open Scope R_scope.
Notation ro := NormB.ro.
Lemma nzO_ok x o : ro x o -> nzO o = true -> x<>0. Proof. intros H T. destruct (ro_iv x o H) as [_ Q]. unfold nzO,isS in T. destruct (ivO o); [auto|discriminate]. Qed.
Lemma poO_ok x o : ro x o -> poO o = true -> 0<x. Proof. intros H T. destruct o as [b|]; [|discriminate]. exact (pos_ok x b H T). Qed.
Lemma mots_in k : forall w, length w = k -> let4 w -> In w (mots k).
Proof. induction k as [|k IH]; intros w L H. destruct w; [now left|discriminate]. destruct w as [|i w]; [discriminate|]. inversion H; subst. injection L as L. cbn [mots]. apply in_flat_map. exists i. split. cs4 i; cbn; auto 6. apply in_map. now apply IH. Qed.
Section S.
Variables (v:nat->nat->nat->R)(V:nat->nat->nat->ob). Hypothesis Hv : forall k i m, ro (v k i m) (V k i m).
Notation M := (Mt V). Notation O := (Ot V). Notation u := (ut V).
Lemma r_Mt i j : rc (Rr M_ v i j) (M i j). Proof. apply r_tab2. intros. now apply r_M. Qed.
Lemma r_Ot i j : rc (Rr O_ v i j) (O i j). Proof. apply r_tab2. intros. now apply r_O. Qed.
Lemma r_ut i : rc (Rr u_ v i) (u i). Proof. apply r_tab1. intros. now apply r_u. Qed.
Lemma r_h0t j w : rc (Rr h0 v j w) (h0t V M O j w). Proof. unfold h0,h0t. apply r_S4. intro i. apply r_cm. apply r_Ot. apply r_gsub. apply r_Mt. intro w'. apply r_cr. now apply r_q2. Qed.
Lemma r_d0t j w : rc (Rr d0 v j w) (d0t V M O j w). Proof. unfold d0,d0t. apply r_S4. intro i. apply r_cm. apply r_Ot. apply r_gsub. apply r_Mt. intro w'. apply r_cr. now apply r_q3. Qed.
Lemma r_vvt j w : rc (Rr vv v j w) (vvt u j w). Proof. unfold vv,vvt. apply r_cm. apply r_cj,r_ut. apply r_uw. apply r_ut. Qed.
Lemma r_ggt c c' j w : rc c c' -> ro (Rr gg v c j w) (ggt u c' j w). Proof. intro H. unfold gg,ggt. apply ro_mu. apply (r_cm _ _ _ _ (r_cj _ _ (r_ut j)) H). apply riv. apply r_vvt. Qed.
Lemma r_fft c c' j w : rc c c' -> ro (Rr ff v c j w) (fft u c' j w). Proof. intro H. unfold ff,fft. apply ro_su. apply ro_mu. apply r_vvt. now apply r_ggt. apply (r_cm _ _ _ _ (r_cj _ _ (r_ut j)) H). Qed.
Definition h' := tabf (h0t V M O). Definition F' := tabf (Ft u h'). Definition G' := tabf (Gt u h'). Definition K' := tabf (Kt u h' F').
Lemma r_h' i w : rc (Rr h0 v i w) (h' i w). Proof. apply (r_tabf (Rr h0 v)). apply r_h0t. Qed.
Lemma r_hh i w : rc (Rr h_ v i w) (hh_ h' i w). Proof. unfold h_,hh_. destruct i as [|[|i]]; [apply r_h'|apply r_h'|apply r_cj,r_h']. Qed.
Lemma r_F' i w : rc (Rr F_ v i w) (F' i w). Proof. apply (r_tabf (Rr F_ v)). intros k w'. unfold F_,Ft. destruct k as [|[|k]]; apply r_cr,r_fft,r_h'. Qed.
Lemma r_G' i w : rc (cr IZR (Rr G_ v i w)) (G' i w). Proof. apply (r_tabf (fun i w => cr IZR (Rr G_ v i w))). intros k w'. unfold G_,Gt. apply r_cr,r_ggt,r_h'. Qed.
Lemma r_K' i w : rc (Rr K_ v i w) (K' i w). Proof. apply (r_tabf (Rr K_ v)). intros k w'. unfold K_,Kt. apply r_ca. apply r_cm. apply r_ut. apply r_F'. apply r_hh. Qed.
Lemma r_d1t j w : rc (Rr d1 v j w) (d1t V M O u h' F' K' G' j w).
Proof. unfold d1,d1t. apply r_cu. apply r_ca. apply r_d0t. apply r_x2; intros; [apply r_h'|apply r_h'|apply r_F']. apply r_x2; intros; [apply r_cm; [apply r_G'|apply r_ut]|apply r_cm; [apply r_G'|apply r_ut]|apply r_K']. Qed.
Lemma r_imt j w : ro (Rr im v j w) (imt V M O u h' F' K' G' j w). Proof. unfold im,imt. apply (r_cm _ _ _ _ (r_cj _ _ (r_ut j)) (r_d1t j w)). Qed.
Lemma r_bt j k : ro (Rr b_ v j k) (bt V M O u h' F' K' G' j k). Proof. unfold b_,bt. destruct (Nat.eqb j k); [apply ro_ad; [apply ro_ad|]|apply ro_ad; [apply ro_ad; apply ro_ad|apply ro_ad]]; apply r_imt. Qed.
Lemma nrt_ok k : nrt u k = true -> nr v k.
Proof. intros T j w Hj L W R. unfold nrt in T. rewrite forallb_forall in T. assert (Ij: In j [0;1]%nat) by (destruct j as [|[|j]]; try lia; cbn; auto). specialize (T j Ij). cbv beta in T. rewrite forallb_forall in T. specialize (T w (mots_in k w L W)). cbv beta in T. rewrite R in T. cbn [orb] in T.
 pose proof (r_vvt j w) as [_ Q]. pose proof (nzO_ok _ _ Q T) as N. unfold vv in N. rewrite <- cmcj. exact N. Qed.
Theorem juge_ok : juge V = true -> (detr (lA v)<>0 /\ detr (lD v)<>0 /\ detr (mmr (lA v) (UU v))<>0 /\ detr (mmr (lC v) (UU v))<>0 /\ 0<L1 v /\ 0<L2 v /\ 0<=dsc Rplus Rminus Rmult IZR (gr v)) /\ nr v 2 /\ nr v 3 /\ nr v 4 /\ bR v 0 0*bR v 1 1-bR v 0 1*bR v 1 0<>0.
Proof. intro T. unfold juge in T. cbv zeta in T. rewrite !andb_true_iff in T. destruct T as [[[[[[[[[[T1 T2] T3] T4] T5] T6] T7] T8] T9] T10] T11].
 pose proof (r_UU v V Hv) as RU. pose proof (r_bA v V Hv) as RA. pose proof (r_bC v V Hv) as RC. pose proof (r_bD v V Hv) as RD.
 split; [|split; [|split; [|split]]].
 - split; [|split; [|split; [|split; [|split; [|split]]]]]. exact (nzO_ok _ _ (r_det _ _ RA) T1). exact (nzO_ok _ _ (r_det _ _ RD) T2). exact (nzO_ok _ _ (r_det _ _ (r_mm _ _ _ _ RA RU)) T3). exact (nzO_ok _ _ (r_det _ _ (r_mm _ _ _ _ RC RU)) T4). exact (poO_ok _ _ (r_l1 v V Hv) T5). exact (poO_ok _ _ (r_l2 v V Hv) T6). apply Rlt_le. exact (poO_ok _ _ (r_dsc v V Hv) T7).
 - now apply nrt_ok. - now apply nrt_ok. - now apply nrt_ok.
 - apply (nzO_ok _ _ (ro_su _ _ _ _ (ro_mu _ _ _ _ (r_bt 0 0) (r_bt 1 1)) (ro_mu _ _ _ _ (r_bt 0 1) (r_bt 1 0)))). exact T11. Qed.
End S.
