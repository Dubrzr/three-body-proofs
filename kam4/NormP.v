(* Chaque formule, evaluee sur des encadrements, encadre sa valeur reelle. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Pas2 Boule2 Mat2 Chaine2 Nomb2 Norm NormB. Import ListNotations. Open Scope R_scope.
Notation Rr f := (f R Rplus Rminus Rmult Rinv sqrt IZR). Notation Oo f := (f ob adO suO muO ivO sqO fzO).
Definition rc (z:R*R) (w:ob*ob) := ro (fst z) (fst w) /\ ro (snd z) (snd w).
Lemma riv x a : ro x a -> ro (/x) (ivO a). Proof. intro H. now apply ro_iv. Qed.
Lemma rsq x a : ro x a -> ro (sqrt x) (sqO a). Proof. intro H. now apply ro_sq. Qed.
Hint Resolve ro_ad ro_su ro_mu ro_fz riv rsq : ro.
Lemma r_ca a b a' b' : rc a a' -> rc b b' -> rc (ca Rplus a b) (ca adO a' b'). Proof. intros [] []. split; cbn [ca fst snd]; auto with ro. Qed.
Lemma r_cu a b a' b' : rc a a' -> rc b b' -> rc (cu Rminus a b) (cu suO a' b'). Proof. intros [] []. split; cbn [cu fst snd]; auto with ro. Qed.
Lemma r_cm a b a' b' : rc a a' -> rc b b' -> rc (cm Rplus Rminus Rmult a b) (cm adO suO muO a' b'). Proof. intros [] []. split; cbn [cm fst snd]; auto with ro. Qed.
Lemma r_ng x a : ro x a -> ro (ng Rminus IZR x) (ng suO fzO a). Proof. intro. unfold ng. auto with ro. Qed.
Hint Resolve r_ng : ro.
Lemma r_cj a a' : rc a a' -> rc (cj Rminus IZR a) (cj suO fzO a'). Proof. intros []. split; cbn [cj fst snd]; auto with ro. Qed.
Lemma r_cr x a : ro x a -> rc (cr IZR x) (cr fzO a). Proof. intro. split; cbn [cr fst snd]; auto with ro. Qed.
Lemma r_ci x a : ro x a -> rc (ci IZR x) (ci fzO a). Proof. intro. split; cbn [ci fst snd]; auto with ro. Qed.
Lemma r_hf x a : ro x a -> ro (hf Rmult Rinv IZR x) (hf muO ivO fzO a). Proof. intro. unfold hf. auto with ro. Qed.
Lemma r_00 : rc (IZR 0,IZR 0) (fzO 0,fzO 0). Proof. split; cbn [fst snd]; auto with ro. Qed.
Lemma r_10 : rc (IZR 1,IZR 0) (fzO 1,fzO 0). Proof. split; cbn [fst snd]; auto with ro. Qed.
Hint Resolve r_ca r_cu r_cm r_cj r_cr r_ci r_hf r_00 r_10 : ro.
Lemma r_S4 f g : (forall i, rc (f i) (g i)) -> rc (S4 Rplus f) (S4 adO g). Proof. intro H. unfold S4. auto with ro. Qed.
Lemma r_gsub M M' w : (forall i j, rc (M i j) (M' i j)) -> forall c c', (forall w, rc (c w) (c' w)) -> rc (gsub Rplus Rminus Rmult M c w) (gsub adO suO muO M' c' w).
Proof. intro HM. induction w as [|j w IH]; intros c c' H; cbn [gsub]. apply H. apply r_S4. intro i. apply r_cm. apply HM. apply IH. intro w'. apply H. Qed.
Lemma r_x2 c c' F d d' G w : (forall w, rc (c w) (d w)) -> (forall w, rc (c' w) (d' w)) -> (forall i w, rc (F i w) (G i w)) -> rc (x2 Rplus Rminus Rmult IZR c c' F w) (x2 adO suO muO fzO d d' G w).
Proof. intros H H' K. destruct w as [|a [|b [|e [|f w]]]]; cbn [x2]; auto with ro. apply r_ca; apply r_S4; intro i; auto with ro. Qed.
Lemma r_uw u u' w : (forall i, rc (u i) (u' i)) -> rc (uw Rplus Rminus Rmult IZR u w) (uw adO suO muO fzO u' w). Proof. intro H. induction w as [|i w IH]; cbn [uw]; auto with ro. Qed.
Section V.
Variables (v:nat->nat->nat->R)(V:nat->nat->nat->ob). Hypothesis Hv : forall k i m, ro (v k i m) (V k i m).
Hint Resolve Hv : ro.
Lemma r_q2 i w : ro (q2 Rminus IZR v i w) (q2 suO fzO V i w). Proof. destruct w as [|a [|b [|c w]]]; cbn [q2]; auto with ro. destruct (Nat.eqb a b); auto. destruct (Nat.ltb a b); auto with ro. Qed.
Lemma r_aab i a b : ro (aab R Rminus Rmult Rinv IZR v i a b) (aab ob suO muO ivO fzO V i a b). Proof. unfold aab. auto 6 with ro. Qed.
Lemma r_abb i a b : ro (abb R Rplus Rminus Rmult Rinv IZR v i a b) (abb ob adO suO muO ivO fzO V i a b). Proof. unfold abb. auto 6 with ro. Qed.
Hint Resolve r_q2 r_aab r_abb : ro.
Lemma r_q3 i w : ro (q3 Rplus Rminus Rmult Rinv IZR v i w) (q3 adO suO muO ivO fzO V i w).
Proof. destruct w as [|a [|b [|c [|d w]]]]; cbn [q3]; auto with ro. destruct (Nat.eqb a b); [destruct (Nat.eqb b c); auto; destruct (Nat.ltb b c); auto with ro|]. destruct (Nat.ltb a b); auto with ro. destruct (Nat.eqb b c); auto with ro. destruct (Nat.ltb b c); auto with ro. apply ro_su; auto. apply ro_ad; apply ro_ad; auto with ro; apply ro_ad; auto with ro. Qed.
Hint Resolve r_q3 : ro.
Definition rm (a:nat->nat->R) (b:nat->nat->ob) := forall i j, ro (a i j) (b i j).
Lemma r_mm a b a' b' : rm a a' -> rm b b' -> rm (mm Rplus Rmult a b) (mm adO muO a' b'). Proof. intros H K i j. unfold mm. pose proof (H i 0%nat). pose proof (H i 1%nat). pose proof (K 0%nat j). pose proof (K 1%nat j). auto with ro. Qed.
Lemma r_det a a' : rm a a' -> ro (det Rminus Rmult a) (det suO muO a'). Proof. intro H. unfold det. pose proof (H 0%nat 0%nat). pose proof (H 0%nat 1%nat). pose proof (H 1%nat 0%nat). pose proof (H 1%nat 1%nat). auto with ro. Qed.
Lemma r_inv a a' : rm a a' -> rm (inv Rminus Rmult Rinv IZR a) (inv suO muO ivO fzO a'). Proof. intros H i j. pose proof (riv _ _ (r_det _ _ H)) as D. pose proof (H 0%nat 0%nat). pose proof (H 0%nat 1%nat). pose proof (H 1%nat 0%nat). pose proof (H 1%nat 1%nat). unfold inv. destruct i,j; auto with ro. Qed.
Lemma r_dg x y a b : ro x a -> ro y b -> rm (dg IZR x y) (dg fzO a b). Proof. intros H K i j. unfold dg. destruct i,j; auto with ro. Qed.
Lemma r_a : rm (v 1%nat) (V 1%nat). Proof. intros i j. apply Hv. Qed.
Lemma r_bA : rm (bA (v 1%nat)) (bA (V 1%nat)). Proof. intros i j. apply Hv. Qed. Lemma r_bB : rm (bB (v 1%nat)) (bB (V 1%nat)). Proof. intros i j. apply Hv. Qed.
Lemma r_bC : rm (bC (v 1%nat)) (bC (V 1%nat)). Proof. intros i j. apply Hv. Qed. Lemma r_bD : rm (bD (v 1%nat)) (bD (V 1%nat)). Proof. intros i j. apply Hv. Qed.
Lemma r_g : rm (g_ R Rplus Rminus Rmult Rinv IZR v) (g_ ob adO suO muO ivO fzO V). Proof. intros i j. unfold g_,gG,a_. apply r_ng. apply r_mm; apply r_mm; auto using r_inv,r_bA,r_bB,r_bC,r_bD. Qed.
Lemma r_dsc : ro (dsc Rplus Rminus Rmult IZR (g_ R Rplus Rminus Rmult Rinv IZR v)) (dsc adO suO muO fzO (g_ ob adO suO muO ivO fzO V)).
Proof. pose proof r_g as H. unfold dsc. pose proof (H 0%nat 0%nat). pose proof (H 0%nat 1%nat). pose proof (H 1%nat 0%nat). pose proof (H 1%nat 1%nat). auto 6 with ro. Qed.
Hint Resolve r_dsc : ro.
Lemma r_l1 : ro (Rr l1 v) (Oo l1 V). Proof. pose proof r_g as H. pose proof (H 0%nat 0%nat). pose proof (H 1%nat 1%nat). unfold l1,mu1. auto 6 with ro. Qed.
Lemma r_l2 : ro (Rr l2 v) (Oo l2 V). Proof. pose proof r_g as H. pose proof (H 0%nat 0%nat). pose proof (H 1%nat 1%nat). unfold l2,mu2. auto 6 with ro. Qed.
Hint Resolve r_l1 r_l2 : ro.
Lemma r_t1 : ro (Rr t1 v) (Oo t1 V). Proof. unfold t1. auto with ro. Qed. Lemma r_t2 : ro (Rr t2 v) (Oo t2 V). Proof. unfold t2. auto with ro. Qed.
Lemma r_c1 : ro (Rr c1 v) (Oo c1 V). Proof. unfold c1. auto 6 with ro. Qed. Lemma r_c2 : ro (Rr c2 v) (Oo c2 V). Proof. unfold c2. auto 6 with ro. Qed.
Hint Resolve r_t1 r_t2 r_c1 r_c2 : ro.
Lemma r_s1 : ro (Rr s1 v) (Oo s1 V). Proof. unfold s1. auto with ro. Qed. Lemma r_s2 : ro (Rr s2 v) (Oo s2 V). Proof. unfold s2. auto with ro. Qed.
Hint Resolve r_s1 r_s2 : ro.
Lemma r_UU : rm (Rr UU_ v) (Oo UU_ V). Proof. pose proof r_g as H. pose proof (H 0%nat 0%nat). pose proof (H 0%nat 1%nat). pose proof (H 1%nat 0%nat). pose proof (H 1%nat 1%nat). pose proof r_l1 as h1. pose proof r_l2 as h2. unfold l1 in h1. unfold l2 in h2. intros i j. unfold UU_,U_. destruct i,j; auto with ro. Qed.
Lemma r_CU : rm (Rr CU v) (Oo CU V). Proof. unfold CU,a_. apply r_mm. apply r_bC. apply r_UU. Qed.
Lemma r_VV : rm (Rr VV_ v) (Oo VV_ V). Proof. unfold VV_,a_. apply r_mm. apply r_mm. apply r_inv,r_bD. apply r_CU. apply r_dg; auto with ro. Qed.
Lemma r_UP : rm (Rr UP v) (Oo UP V). Proof. unfold UP,a_. apply r_mm. apply r_dg; auto with ro. apply r_inv,r_mm. apply r_bA. apply r_UU. Qed.
Lemma r_VP : rm (Rr VP v) (Oo VP V). Proof. unfold VP. apply r_mm. apply r_dg; auto with ro. apply r_inv,r_CU. Qed.
Lemma r_M i j : rc (Rr M_ v i j) (Oo M_ V i j). Proof. pose proof r_UU as H. pose proof r_VV as K. unfold M_. destruct i as [|[|i]]; [apply r_cr,r_hf,H|apply r_cr,r_hf,H|]. destruct (Nat.ltb j 2); apply r_ci; [apply r_ng|]; apply r_hf,K. Qed.
Lemma r_O j i : rc (Rr O_ v j i) (Oo O_ V j i). Proof. pose proof r_UP as H. pose proof r_VP as K. unfold O_. destruct i as [|[|i]]; [apply r_cr,H|apply r_cr,H|apply r_ci,K]. Qed.
Lemma r_u i : rc (Rr u_ v i) (Oo u_ V i). Proof. unfold u_. destruct i as [|[|[|i]]]; split; cbn [fst snd]; auto with ro. Qed.
Hint Resolve r_M r_O r_u : ro.
Lemma r_h0 j w : rc (Rr h0 v j w) (Oo h0 V j w). Proof. unfold h0. apply r_S4. intro i. apply r_cm; auto with ro. apply r_gsub; auto with ro. Qed.
Lemma r_d0 j w : rc (Rr d0 v j w) (Oo d0 V j w). Proof. unfold d0. apply r_S4. intro i. apply r_cm; auto with ro. apply r_gsub; auto with ro. Qed.
Hint Resolve r_h0 r_d0 : ro.
Lemma r_h i w : rc (Rr h_ v i w) (Oo h_ V i w). Proof. unfold h_. destruct i as [|[|i]]; auto with ro. Qed.
Lemma r_vv j w : rc (Rr vv v j w) (Oo vv V j w). Proof. unfold vv. apply r_cm; auto with ro. apply r_uw; auto with ro. Qed.
Hint Resolve r_h r_vv : ro.
Lemma r_gg c c' j w : rc c c' -> ro (Rr gg v c j w) (Oo gg V c' j w). Proof. intro H. unfold gg. apply ro_mu. apply (r_cm _ _ _ _ (r_cj _ _ (r_u j)) H). apply riv. apply r_vv. Qed.
Lemma r_ff c c' j w : rc c c' -> ro (Rr ff v c j w) (Oo ff V c' j w). Proof. intro H. unfold ff. apply ro_su. apply ro_mu. apply r_vv. now apply r_gg. apply (r_cm _ _ _ _ (r_cj _ _ (r_u j)) H). Qed.
Lemma r_F i w : rc (Rr F_ v i w) (Oo F_ V i w). Proof. unfold F_. destruct i as [|[|i]]; apply r_cr,r_ff; auto with ro. Qed.
Lemma r_G j w : ro (Rr G_ v j w) (Oo G_ V j w). Proof. unfold G_. apply r_gg. auto with ro. Qed.
Hint Resolve r_F r_G : ro.
Lemma r_K i w : rc (Rr K_ v i w) (Oo K_ V i w). Proof. unfold K_. auto with ro. Qed.
Lemma r_d1 j w : rc (Rr d1 v j w) (Oo d1 V j w). Proof. unfold d1. apply r_cu. apply r_ca; auto with ro. apply r_x2; auto with ro. apply r_x2; intros; auto with ro. apply r_K. Qed.
Lemma r_im j w : ro (Rr im v j w) (Oo im V j w). Proof. unfold im. apply (r_cm _ _ _ _ (r_cj _ _ (r_u j)) (r_d1 j w)). Qed.
Hint Resolve r_im : ro.
Lemma r_b j k : ro (Rr b_ v j k) (Oo b_ V j k). Proof. unfold b_. destruct (Nat.eqb j k); auto 8 with ro. Qed.
Lemma r_db : ro (Rr db v) (Oo db V). Proof. unfold db. apply ro_su; apply ro_mu; apply r_b. Qed.
End V.
