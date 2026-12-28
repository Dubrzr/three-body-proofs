(* Les 72 vols acceptes par le noyau donnent leurs maillons, pour TOUS les poids assez proches de 1, 1, 1/2. *)
From Coq Require Import Reals ZArith Lra Lia List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num SuiteM FlotM CodeM JetsM BoutsM SymM Code6M ConstM Depart6M Vol6M Fam6M Lien6M Contr6M Appli6M Norm6M Forme6M Unic6M Vols6M Glob6M Point6M Real9M Miroir10M FiguresM VersM PoidsM DonM.
Require Import WH0 WH1 WH2 WE0 WE1 WE2 WE3 WE4 WE5 WE6 WE7 WE8 WE9 WE10 WE11 WE12 WE13 WE14 WE15 WE16 WE17 WE18 WE19 WE20 WE21 WE22 WE23 WE24 WE25 WE26 WE27 WE28 WE29 WE30 WE31 WE32 WF0 WF1 WF2 WF3 WF4 WF5 WF6 WF7 WF8 WF9 WF10 WF11 WF12 WF13 WF14 WF15 WF16 WF17 WF18 WF19 WF20 WF21 WF22 WF23 WF24 WF25 WF26 WF27 WF28 WF29 WF30 WF31 WF32 WF33 WF34 WFB.
Import ListNotations. Open Scope R_scope.
Definition tmM : R := /IZR (2^18).
Lemma tmM_0 : 0<tmM. Proof. unfold tmM. apply Rinv_0_lt_compat,IZR_lt. reflexivity. Qed.
Ltac cal := vm_compute; reflexivity.
Lemma EO1 : zz n10_ = (3*Z.of_nat (S N0_))%Z. Proof. cal. Qed. Lemma EO2 : zz m90_ = (9^Z.of_nat (S N0_))%Z. Proof. cal. Qed. Lemma EO3 : zz d60_ = (6*Z.of_nat (S N0_))%Z. Proof. cal. Qed.
Lemma EC1 : zz nC10_ = (3*Z.of_nat (S NC_))%Z. Proof. cal. Qed. Lemma EC2 : zz mC90_ = (9^Z.of_nat (S NC_))%Z. Proof. cal. Qed. Lemma EC3 : zz dC60_ = (6*Z.of_nat (S NC_))%Z. Proof. cal. Qed.
Lemma ES1 : zz n1_ = (3*Z.of_nat (S N_))%Z. Proof. cal. Qed. Lemma ES2 : zz m9_ = (9^Z.of_nat (S N_))%Z. Proof. cal. Qed. Lemma ES3 : zz d6_ = (6*Z.of_nat (S N_))%Z. Proof. cal. Qed.
Lemma EG1 : zz nG1_ = (3*Z.of_nat (S NG_))%Z. Proof. cal. Qed. Lemma EG2 : zz mG9_ = (9^Z.of_nat (S NG_))%Z. Proof. cal. Qed. Lemma EG3 : zz dG6_ = (6*Z.of_nat (S NG_))%Z. Proof. cal. Qed.
(* un vol, le corps leger portant le nom local l au depart *)
Definition mail (l k:nat) (A B:pos) := forall mu, proche mu (nom l) -> exists x:(v4->v4->R->i5->R)*(R->R), maillon mu tmM k (carte P_ A) (carte P_ B) (fst x) (snd x).
Definition trois (l:nat) := (l = 1 \/ l = 2 \/ l = 3)%nat.
Definition versO l (Hl:trois l) mu (H:proche mu (nom l)) := vers_maillon P_ Sc_ D1 D2 mu (proche_pos mu l H) (Ko_ l) (konok_ok mu l H Hl) (cz_ l) (presque_ok mu l H Hl) iM_ iD_ N0_ n10_ m90_ d60_ EO1 EO2 EO3 N_ n1_ m9_ d6_ ES1 ES2 ES3 tmM.
Definition versC l (Hl:trois l) mu (H:proche mu (nom l)) := vers_maillon P_ Sc_ D1 D2 mu (proche_pos mu l H) (Ko_ l) (konok_ok mu l H Hl) (cz_ l) (presque_ok mu l H Hl) iM_ iD_ NC_ nC10_ mC90_ dC60_ EC1 EC2 EC3 N_ n1_ m9_ d6_ ES1 ES2 ES3 tmM.
Definition versG l (Hl:trois l) mu (H:proche mu (nom l)) := vers_maillon P_ Sc_ D1 D2 mu (proche_pos mu l H) (Ko_ l) (konok_ok mu l H Hl) (cz_ l) (presque_ok mu l H Hl) iM_ iD_ NC_ nC10_ mC90_ dC60_ EC1 EC2 EC3 NG_ nG1_ mG9_ dG6_ EG1 EG2 EG3 tmM.
Lemma t1 : trois 1. Proof. now left. Qed. Lemma t2 : trois 2. Proof. right; now left. Qed. Lemma t3 : trois 3. Proof. right; now right. Qed.
Ltac fini vers t H V := let mu := fresh in let K := fresh in intros mu K; refine (vers _ t mu K _ _ V _ _ _ H _ _); [first [left; reflexivity|right; left; reflexivity|right; right; reflexivity]|exact (assez_ok 18 V ltac:(discriminate) ltac:(vm_compute; reflexivity))].
Lemma mH0 : mail 3 (v_k vH0) pP0 pH1. Proof. fini versO t3 okH0 vH0. Qed.
Lemma mH1 : mail 1 (v_k vH1) pH1 pH2. Proof. fini versO t1 okH1 vH1. Qed.
Lemma mH2 : mail 1 (v_k vH2) pH2 pHb. Proof. fini versO t1 okH2 vH2. Qed.
Lemma mE0 : mail 3 (v_k vE0) pP0 pE1. Proof. fini versO t3 okE0 vE0. Qed.
Lemma mE1 : mail 1 (v_k vE1) pE1 pE2. Proof. fini versO t1 okE1 vE1. Qed.
Lemma mE2 : mail 1 (v_k vE2) pE2 pE3. Proof. fini versO t1 okE2 vE2. Qed.
Lemma mE3 : mail 1 (v_k vE3) pE3 pE4. Proof. fini versO t1 okE3 vE3. Qed.
Lemma mE4 : mail 1 (v_k vE4) pE4 pE5. Proof. fini versO t1 okE4 vE4. Qed.
Lemma mE5 : mail 3 (v_k vE5) pE5 pE6. Proof. fini versO t3 okE5 vE5. Qed.
Lemma mE6 : mail 2 (v_k vE6) pE6 pE7. Proof. fini versO t2 okE6 vE6. Qed.
Lemma mE7 : mail 2 (v_k vE7) pE7 pE8. Proof. fini versO t2 okE7 vE7. Qed.
Lemma mE8 : mail 2 (v_k vE8) pE8 pE9. Proof. fini versO t2 okE8 vE8. Qed.
Lemma mE9 : mail 2 (v_k vE9) pE9 pE10. Proof. fini versO t2 okE9 vE9. Qed.
Lemma mE10 : mail 3 (v_k vE10) pE10 pE11. Proof. fini versO t3 okE10 vE10. Qed.
Lemma mE11 : mail 1 (v_k vE11) pE11 pE12. Proof. fini versC t1 okE11 vE11. Qed.
Lemma mE12 : mail 1 (v_k vE12) pE12 pE13. Proof. fini versC t1 okE12 vE12. Qed.
Lemma mE13 : mail 1 (v_k vE13) pE13 pE14. Proof. fini versC t1 okE13 vE13. Qed.
Lemma mE14 : mail 1 (v_k vE14) pE14 pE15. Proof. fini versC t1 okE14 vE14. Qed.
Lemma mE15 : mail 3 (v_k vE15) pE15 pE16. Proof. fini versC t3 okE15 vE15. Qed.
Lemma mE16 : mail 2 (v_k vE16) pE16 pE17. Proof. fini versC t2 okE16 vE16. Qed.
Lemma mE17 : mail 2 (v_k vE17) pE17 pE18. Proof. fini versC t2 okE17 vE17. Qed.
Lemma mE18 : mail 2 (v_k vE18) pE18 pE19. Proof. fini versC t2 okE18 vE18. Qed.
Lemma mE19 : mail 2 (v_k vE19) pE19 pE20. Proof. fini versC t2 okE19 vE19. Qed.
Lemma mE20 : mail 3 (v_k vE20) pE20 pE21. Proof. fini versC t3 okE20 vE20. Qed.
Lemma mE21 : mail 1 (v_k vE21) pE21 pE22. Proof. fini versC t1 okE21 vE21. Qed.
Lemma mE22 : mail 1 (v_k vE22) pE22 pE23. Proof. fini versC t1 okE22 vE22. Qed.
Lemma mE23 : mail 1 (v_k vE23) pE23 pE24. Proof. fini versC t1 okE23 vE23. Qed.
Lemma mE24 : mail 1 (v_k vE24) pE24 pE25. Proof. fini versC t1 okE24 vE24. Qed.
Lemma mE25 : mail 3 (v_k vE25) pE25 pE26. Proof. fini versC t3 okE25 vE25. Qed.
Lemma mE26 : mail 2 (v_k vE26) pE26 pE27. Proof. fini versC t2 okE26 vE26. Qed.
Lemma mE27 : mail 2 (v_k vE27) pE27 pE28. Proof. fini versC t2 okE27 vE27. Qed.
Lemma mE28 : mail 2 (v_k vE28) pE28 pE29. Proof. fini versC t2 okE28 vE28. Qed.
Lemma mE29 : mail 2 (v_k vE29) pE29 pE30. Proof. fini versC t2 okE29 vE29. Qed.
Lemma mE30 : mail 3 (v_k vE30) pE30 pE31. Proof. fini versC t3 okE30 vE30. Qed.
Lemma mE31 : mail 1 (v_k vE31) pE31 pE32. Proof. fini versG t1 okE31 vE31. Qed.
Lemma mE32 : mail 1 (v_k vE32) pE32 pE33. Proof. fini versG t1 okE32 vE32. Qed.
Lemma mF0 : mail 3 (v_k vF0) pP0 pF1. Proof. fini versO t3 okF0 vF0. Qed.
Lemma mF1 : mail 1 (v_k vF1) pF1 pF2. Proof. fini versO t1 okF1 vF1. Qed.
Lemma mF2 : mail 1 (v_k vF2) pF2 pF3. Proof. fini versO t1 okF2 vF2. Qed.
Lemma mF3 : mail 1 (v_k vF3) pF3 pF4. Proof. fini versO t1 okF3 vF3. Qed.
Lemma mF4 : mail 1 (v_k vF4) pF4 pF5. Proof. fini versO t1 okF4 vF4. Qed.
Lemma mF5 : mail 3 (v_k vF5) pF5 pF6. Proof. fini versO t3 okF5 vF5. Qed.
Lemma mF6 : mail 2 (v_k vF6) pF6 pF7. Proof. fini versO t2 okF6 vF6. Qed.
Lemma mF7 : mail 2 (v_k vF7) pF7 pF8. Proof. fini versO t2 okF7 vF7. Qed.
Lemma mF8 : mail 2 (v_k vF8) pF8 pF9. Proof. fini versO t2 okF8 vF8. Qed.
Lemma mF9 : mail 2 (v_k vF9) pF9 pF10. Proof. fini versO t2 okF9 vF9. Qed.
Lemma mF10 : mail 3 (v_k vF10) pF10 pF11. Proof. fini versO t3 okF10 vF10. Qed.
Lemma mF11 : mail 1 (v_k vF11) pF11 pF12. Proof. fini versC t1 okF11 vF11. Qed.
Lemma mF12 : mail 1 (v_k vF12) pF12 pF13. Proof. fini versC t1 okF12 vF12. Qed.
Lemma mF13 : mail 1 (v_k vF13) pF13 pF14. Proof. fini versC t1 okF13 vF13. Qed.
Lemma mF14 : mail 1 (v_k vF14) pF14 pF15. Proof. fini versC t1 okF14 vF14. Qed.
Lemma mF15 : mail 3 (v_k vF15) pF15 pF16. Proof. fini versC t3 okF15 vF15. Qed.
Lemma mF16 : mail 2 (v_k vF16) pF16 pF17. Proof. fini versC t2 okF16 vF16. Qed.
Lemma mF17 : mail 2 (v_k vF17) pF17 pF18. Proof. fini versC t2 okF17 vF17. Qed.
Lemma mF18 : mail 2 (v_k vF18) pF18 pF19. Proof. fini versC t2 okF18 vF18. Qed.
Lemma mF19 : mail 2 (v_k vF19) pF19 pF20. Proof. fini versC t2 okF19 vF19. Qed.
Lemma mF20 : mail 3 (v_k vF20) pF20 pF21. Proof. fini versC t3 okF20 vF20. Qed.
Lemma mF21 : mail 1 (v_k vF21) pF21 pF22. Proof. fini versC t1 okF21 vF21. Qed.
Lemma mF22 : mail 1 (v_k vF22) pF22 pF23. Proof. fini versC t1 okF22 vF22. Qed.
Lemma mF23 : mail 1 (v_k vF23) pF23 pF24. Proof. fini versC t1 okF23 vF23. Qed.
Lemma mF24 : mail 1 (v_k vF24) pF24 pF25. Proof. fini versC t1 okF24 vF24. Qed.
Lemma mF25 : mail 3 (v_k vF25) pF25 pF26. Proof. fini versC t3 okF25 vF25. Qed.
Lemma mF26 : mail 2 (v_k vF26) pF26 pF27. Proof. fini versC t2 okF26 vF26. Qed.
Lemma mF27 : mail 2 (v_k vF27) pF27 pF28. Proof. fini versC t2 okF27 vF27. Qed.
Lemma mF28 : mail 2 (v_k vF28) pF28 pF29. Proof. fini versC t2 okF28 vF28. Qed.
Lemma mF29 : mail 2 (v_k vF29) pF29 pF30. Proof. fini versC t2 okF29 vF29. Qed.
Lemma mF30 : mail 3 (v_k vF30) pF30 pF31. Proof. fini versC t3 okF30 vF30. Qed.
Lemma mF31 : mail 1 (v_k vF31) pF31 pF32. Proof. fini versC t1 okF31 vF31. Qed.
Lemma mF32 : mail 1 (v_k vF32) pF32 pF33. Proof. fini versC t1 okF32 vF32. Qed.
Lemma mF33 : mail 1 (v_k vF33) pF33 pF34. Proof. fini versG t1 okF33 vF33. Qed.
Lemma mF34 : mail 1 (v_k vF34) pF34 pF35. Proof. fini versG t1 okF34 vF34. Qed.
Lemma mFB : mail 3 (v_k vFB) pF35 pFb. Proof. fini versG t3 okFB vFB. Qed.
Definition nH : nat := 2%nat. Definition lH : list nat := [1;2]%nat. Definition kH (i:nat) : nat := nth i lH 1%nat.
Definition posH (i:nat) : pos := nth i [pP0;pH1;pH2] pP0. Definition cH (i:nat) := carte P_ (posH i).
Definition locH (i:nat) : nat := fold_left (fun l k => tau k l) (map kH (seq 0 i)) 3%nat.
Lemma mH i : (i<nH)%nat -> mail (locH i) (kH i) (posH i) (posH (S i)).
Proof. intro H. unfold nH in H. destruct i as [|i]; [exact mH0|]. destruct i as [|i]; [exact mH1|]. exfalso; lia. Qed.
Definition nE : nat := 33%nat. Definition lE : list nat := [1;2;2;2;1;2;1;1;1;2;1;2;2;2;1;2;1;1;1;2;1;2;2;2;1;2;1;1;1;2;1;2;2]%nat. Definition kE (i:nat) : nat := nth i lE 1%nat.
Definition posE (i:nat) : pos := nth i [pP0;pE1;pE2;pE3;pE4;pE5;pE6;pE7;pE8;pE9;pE10;pE11;pE12;pE13;pE14;pE15;pE16;pE17;pE18;pE19;pE20;pE21;pE22;pE23;pE24;pE25;pE26;pE27;pE28;pE29;pE30;pE31;pE32;pE33] pP0. Definition cE (i:nat) := carte P_ (posE i).
Definition locE (i:nat) : nat := fold_left (fun l k => tau k l) (map kE (seq 0 i)) 3%nat.
Lemma mE i : (i<nE)%nat -> mail (locE i) (kE i) (posE i) (posE (S i)).
Proof. intro H. unfold nE in H. destruct i as [|i]; [exact mE0|]. destruct i as [|i]; [exact mE1|]. destruct i as [|i]; [exact mE2|]. destruct i as [|i]; [exact mE3|]. destruct i as [|i]; [exact mE4|]. destruct i as [|i]; [exact mE5|]. destruct i as [|i]; [exact mE6|]. destruct i as [|i]; [exact mE7|]. destruct i as [|i]; [exact mE8|]. destruct i as [|i]; [exact mE9|]. destruct i as [|i]; [exact mE10|]. destruct i as [|i]; [exact mE11|]. destruct i as [|i]; [exact mE12|]. destruct i as [|i]; [exact mE13|]. destruct i as [|i]; [exact mE14|]. destruct i as [|i]; [exact mE15|]. destruct i as [|i]; [exact mE16|]. destruct i as [|i]; [exact mE17|]. destruct i as [|i]; [exact mE18|]. destruct i as [|i]; [exact mE19|]. destruct i as [|i]; [exact mE20|]. destruct i as [|i]; [exact mE21|]. destruct i as [|i]; [exact mE22|]. destruct i as [|i]; [exact mE23|]. destruct i as [|i]; [exact mE24|]. destruct i as [|i]; [exact mE25|]. destruct i as [|i]; [exact mE26|]. destruct i as [|i]; [exact mE27|]. destruct i as [|i]; [exact mE28|]. destruct i as [|i]; [exact mE29|]. destruct i as [|i]; [exact mE30|]. destruct i as [|i]; [exact mE31|]. destruct i as [|i]; [exact mE32|]. exfalso; lia. Qed.
Definition nF : nat := 35%nat. Definition lF : list nat := [1;2;2;2;1;2;1;1;1;2;1;2;2;2;1;2;1;1;1;2;1;2;2;2;1;2;1;1;1;2;1;2;2;2;1]%nat. Definition kF (i:nat) : nat := nth i lF 1%nat.
Definition posF (i:nat) : pos := nth i [pP0;pF1;pF2;pF3;pF4;pF5;pF6;pF7;pF8;pF9;pF10;pF11;pF12;pF13;pF14;pF15;pF16;pF17;pF18;pF19;pF20;pF21;pF22;pF23;pF24;pF25;pF26;pF27;pF28;pF29;pF30;pF31;pF32;pF33;pF34;pF35] pP0. Definition cF (i:nat) := carte P_ (posF i).
Definition locF (i:nat) : nat := fold_left (fun l k => tau k l) (map kF (seq 0 i)) 3%nat.
Lemma mF i : (i<nF)%nat -> mail (locF i) (kF i) (posF i) (posF (S i)).
Proof. intro H. unfold nF in H. destruct i as [|i]; [exact mF0|]. destruct i as [|i]; [exact mF1|]. destruct i as [|i]; [exact mF2|]. destruct i as [|i]; [exact mF3|]. destruct i as [|i]; [exact mF4|]. destruct i as [|i]; [exact mF5|]. destruct i as [|i]; [exact mF6|]. destruct i as [|i]; [exact mF7|]. destruct i as [|i]; [exact mF8|]. destruct i as [|i]; [exact mF9|]. destruct i as [|i]; [exact mF10|]. destruct i as [|i]; [exact mF11|]. destruct i as [|i]; [exact mF12|]. destruct i as [|i]; [exact mF13|]. destruct i as [|i]; [exact mF14|]. destruct i as [|i]; [exact mF15|]. destruct i as [|i]; [exact mF16|]. destruct i as [|i]; [exact mF17|]. destruct i as [|i]; [exact mF18|]. destruct i as [|i]; [exact mF19|]. destruct i as [|i]; [exact mF20|]. destruct i as [|i]; [exact mF21|]. destruct i as [|i]; [exact mF22|]. destruct i as [|i]; [exact mF23|]. destruct i as [|i]; [exact mF24|]. destruct i as [|i]; [exact mF25|]. destruct i as [|i]; [exact mF26|]. destruct i as [|i]; [exact mF27|]. destruct i as [|i]; [exact mF28|]. destruct i as [|i]; [exact mF29|]. destruct i as [|i]; [exact mF30|]. destruct i as [|i]; [exact mF31|]. destruct i as [|i]; [exact mF32|]. destruct i as [|i]; [exact mF33|]. destruct i as [|i]; [exact mF34|]. exfalso; lia. Qed.
(* les poids au debut de chaque vol *)
Section Mu.
Variable mu0 : ms. Hypothesis Hmu : proche mu0 (nom 3).
Lemma nu_p e : proche (nu mu0 e) (nom 3). Proof. destruct e; cbn [nu]; auto. exact (proche_rms _ _ Hmu). Qed.
Lemma mk_p k e i : (forall j, lt2 (k j)) -> proche (mk_ mu0 k e i) (nom (fold_left (fun l k => tau k l) (map k (seq 0 i)) 3%nat)).
Proof. intro H. unfold mk_. apply proche_evo. apply nu_p. auto. intros x Hx. apply in_map_iff in Hx. destruct Hx as [j [<- _]]. apply H. Qed.
Lemma lt2_nth L i : (forall x, In x L -> lt2 x) -> lt2 (nth i L 1%nat). Proof. intro H. destruct (Nat.lt_ge_cases i (length L)). apply H,nth_In; auto. rewrite nth_overflow by auto. now left. Qed.
Lemma lt2_l L : forallb (fun k => Nat.eqb k 1 || Nat.eqb k 2)%bool L = true -> forall x, In x L -> lt2 x.
Proof. intros T x Hx. rewrite forallb_forall in T. specialize (T x Hx). rewrite orb_true_iff,!Nat.eqb_eq in T. unfold lt2. tauto. Qed.
Lemma kH2 j : lt2 (kH j). Proof. apply lt2_nth,lt2_l. reflexivity. Qed. Lemma kE2 j : lt2 (kE j). Proof. apply lt2_nth,lt2_l. reflexivity. Qed. Lemma kF2 j : lt2 (kF j). Proof. apply lt2_nth,lt2_l. reflexivity. Qed.
Theorem atlasH : exists (N:bool->nat->v4->v4->R->i5->R) (T:bool->nat->R->R), forall e i, (i<nH)%nat -> maillon (mk_ mu0 kH e i) tmM (kH i) (cH i) (cH (S i)) (N e i) (T e i).
Proof. pose (x0 := ((fun _ _ _ _ => 0),(fun _ => 0)) : (v4->v4->R->i5->R)*(R->R)).
 assert (C: forall e, exists f:nat->(v4->v4->R->i5->R)*(R->R), forall i, (i<nH)%nat -> maillon (mk_ mu0 kH e i) tmM (kH i) (cH i) (cH (S i)) (fst (f i)) (snd (f i))).
 { intro e. apply (choix_fini _ x0 (fun i x => maillon (mk_ mu0 kH e i) tmM (kH i) (cH i) (cH (S i)) (fst x) (snd x))). intros i Hi. exact (mH i Hi _ (mk_p kH e i kH2)). }
 destruct (C true) as [f F]. destruct (C false) as [g G]. exists (fun (e:bool) i => fst (if e then f i else g i)),(fun (e:bool) i => snd (if e then f i else g i)). intros [|] i Hi; [now apply F|now apply G]. Qed.
Theorem atlasE : exists (N:bool->nat->v4->v4->R->i5->R) (T:bool->nat->R->R), forall e i, (i<nE)%nat -> maillon (mk_ mu0 kE e i) tmM (kE i) (cE i) (cE (S i)) (N e i) (T e i).
Proof. pose (x0 := ((fun _ _ _ _ => 0),(fun _ => 0)) : (v4->v4->R->i5->R)*(R->R)).
 assert (C: forall e, exists f:nat->(v4->v4->R->i5->R)*(R->R), forall i, (i<nE)%nat -> maillon (mk_ mu0 kE e i) tmM (kE i) (cE i) (cE (S i)) (fst (f i)) (snd (f i))).
 { intro e. apply (choix_fini _ x0 (fun i x => maillon (mk_ mu0 kE e i) tmM (kE i) (cE i) (cE (S i)) (fst x) (snd x))). intros i Hi. exact (mE i Hi _ (mk_p kE e i kE2)). }
 destruct (C true) as [f F]. destruct (C false) as [g G]. exists (fun (e:bool) i => fst (if e then f i else g i)),(fun (e:bool) i => snd (if e then f i else g i)). intros [|] i Hi; [now apply F|now apply G]. Qed.
Theorem atlasF : exists (N:bool->nat->v4->v4->R->i5->R) (T:bool->nat->R->R), forall e i, (i<nF)%nat -> maillon (mk_ mu0 kF e i) tmM (kF i) (cF i) (cF (S i)) (N e i) (T e i).
Proof. pose (x0 := ((fun _ _ _ _ => 0),(fun _ => 0)) : (v4->v4->R->i5->R)*(R->R)).
 assert (C: forall e, exists f:nat->(v4->v4->R->i5->R)*(R->R), forall i, (i<nF)%nat -> maillon (mk_ mu0 kF e i) tmM (kF i) (cF i) (cF (S i)) (fst (f i)) (snd (f i))).
 { intro e. apply (choix_fini _ x0 (fun i x => maillon (mk_ mu0 kF e i) tmM (kF i) (cF i) (cF (S i)) (fst x) (snd x))). intros i Hi. exact (mF i Hi _ (mk_p kF e i kF2)). }
 destruct (C true) as [f F]. destruct (C false) as [g G]. exists (fun (e:bool) i => fst (if e then f i else g i)),(fun (e:bool) i => snd (if e then f i else g i)). intros [|] i Hi; [now apply F|now apply G]. Qed.
(* le vol du milieu du demi-tour, et le vol par l'arret *)
Lemma SHb : carte P_ pHb = mC (cH nH). Proof. exact (mirE_ok P_ pH2 pHb ltac:(vm_compute; reflexivity)). Qed.
Lemma SFb : carte P_ pFb = rC (cF nF). Proof. exact (mir6_ok P_ pF35 pFb ltac:(vm_compute; reflexivity)). Qed.
Lemma S0 : rC (cH O) = cH O. Proof. exact (sym6_ok P_ pP0 ltac:(vm_compute; reflexivity)). Qed.
Lemma SE : mC (cE nE) = cE nE. Proof. exact (symE_ok P_ pE33 ltac:(vm_compute; reflexivity)). Qed.
Theorem atlasC : exists (N:bool->v4->v4->R->i5->R) (T:bool->R->R), forall e, maillon (mk_ mu0 kH e nH) tmM 2 (cH nH) (mC (cH nH)) (N e) (T e).
Proof. assert (C: forall e, exists x:(v4->v4->R->i5->R)*(R->R), maillon (mk_ mu0 kH e nH) tmM 2 (cH nH) (mC (cH nH)) (fst x) (snd x)). { intro e. rewrite <- SHb. exact (mH2 _ (mk_p kH e nH kH2)). }
 destruct (C true) as [f F]. destruct (C false) as [g G]. exists (fun e:bool => fst (if e then f else g)),(fun e:bool => snd (if e then f else g)). intros [|]; [exact F|exact G]. Qed.
Theorem atlasB : exists (N:bool->v4->v4->R->i5->R) (T:bool->R->R), forall e, maillon (mk_ mu0 kF e nF) tmM 3 (cF nF) (rC (cF nF)) (N e) (T e).
Proof. assert (C: forall e, exists x:(v4->v4->R->i5->R)*(R->R), maillon (mk_ mu0 kF e nF) tmM 3 (cF nF) (rC (cF nF)) (fst x) (snd x)). { intro e. rewrite <- SFb. exact (mFB _ (mk_p kF e nF kF2)). }
 destruct (C true) as [f F]. destruct (C false) as [g G]. exists (fun e:bool => fst (if e then f else g)),(fun e:bool => snd (if e then f else g)). intros [|]; [exact F|exact G]. Qed.
Lemma EC e : pms 2 (mk_ mu0 kH e nH) = mk_ mu0 kH (negb e) nH. Proof. destruct mu0 as [a b c]. destruct e; reflexivity. Qed.
End Mu.
