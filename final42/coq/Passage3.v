(* Avec l'astre gare ; avec les bras. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 LienOk3 Controle ControleOk ControleOk2 Phys Passage Passage2.
Import ListNotations. Open Scope R_scope.
Definition dcod := (Pas 0 0 0 0 0,Cod false 0 0 0 0 0 4).
Lemma gare_len I l : forall o C, length (snd (gare I l o C)) = length l. Proof. intros o C. destruct (gare_ok I l o C) as [_ H]. rewrite H,map_length. apply etats_len. Qed.
Lemma codes_len kb I l : forall L, length L = length l -> map fst (codes kb I l L) = map fst l /\ length (codes kb I l L) = length l.
Proof. induction l as [|[p k] l IH]; intros [|K L] H; simpl in H; try lia; cbn [codes map length fst]. auto. destruct (IH L ltac:(lia)) as [A B]. now rewrite A,B. Qed.
Lemma codes_nth kb I l : forall L i, length L = length l -> (i<length l)%nat -> nth i (codes kb I l L) dft = (fst (nth i l dcod),cellule kb I (fst (nth i l dcod)) (snd (nth i l dcod)) (nth i L ([],[]))).
Proof. induction l as [|[p k] l IH]; intros [|K L] i H Hi; simpl in H,Hi; try lia. destruct i as [|i]; cbn [codes nth fst snd]; auto. apply IH; lia. Qed.
Theorem passageK kb I W q0 l cK F F' G : (0<=zz kb)%Z -> bienb F = true -> bienb F' = true -> detb G = true -> lienK kb I W (q0::l) cK F F' G = true ->
 let T := tpsp (map fst (q0::l)) (length (q0::l)) in exists f, Passage kb I W T F F' G f /\ forall X1 Y1 U1 V1, voisin cK X1 Y1 U1 V1 ->
 exists g, g 0 = etatv I (vr W) X1 Y1 U1 V1 /\ (exists dl, 0<dl /\ forall t, -dl<t<T+dl -> newton I (vr W) g t) /\
 forall k, (k<length (q0::l))%nat -> forall t, tpsp (map fst (q0::l)) k<=t<=tpsp (map fst (q0::l)) (S k) -> forall x, boite kb 4 x -> relation (snd (nth k (q0::l) dcod)) (f x t) (g t).
Proof. intros HK BF BF' DG OK T. unfold lienK in OK. destruct (boite0 I W cK) as [o C] eqn:EB. destruct (gare I (map fst (q0::l)) o C) as [o' L] eqn:EG. apply andb_prop in OK. destruct OK as [-> OK].
 assert (o = true). { destruct o; auto. destruct (gare_ok I (map fst (q0::l)) false C) as [A _]. rewrite EG,route_false in A. discriminate. } subst o.
 assert (LL: length L = length (q0::l)). { pose proof (gare_len I (map fst (q0::l)) true C) as A. rewrite EG,map_length in A. exact A. }
 destruct (codes_len kb I (q0::l) L LL) as [CF CL]. destruct (codes kb I (q0::l) L) as [|c0 cl] eqn:EC; [discriminate|].
 destruct (passage kb I W c0 cl F F' G HK BF BF' DG OK) as [f [P1 [F0 [F1 PK]]]]. rewrite tps_p,CF,CL in P1. exists f. split; [exact P1|]. intros X1 Y1 U1 V1 HV.
 assert (OB: fst (boite0 I W cK) = true) by now rewrite EB. assert (OG: fst (gare I (fst q0::map fst l) true (snd (boite0 I W cK))) = true) by (rewrite EB; change (fst q0::map fst l) with (map fst (q0::l)); cbn [snd]; now rewrite EG).
 destruct (gare_sol I (map fst l) (fst q0) W cK X1 Y1 U1 V1 HV OB OG) as [g [G0 [GL [[dl [D0 DS]] GK]]]]. change (fst q0::map fst l) with (map fst (q0::l)) in *. rewrite map_length in DS,GK. exists g. split; [exact G0|]. split.
 - exists dl. split; auto. intros t Ht. assert (T0: 0<=T). { pose proof OK as O. unfold lien in O. pose proof (depart_ok kb HK I W F BF) as D. destruct (depart kb I W F) as [o e] eqn:ED. destruct (route P Sc kb (carte I) outs (c0::cl) o e) as [o' e'] eqn:ER. apply andb_prop in O. destruct O as [-> _]. assert (o = true) by (destruct o; auto; pose proof (route_false P Sc kb (carte I) outs (c0::cl) e) as RF; rewrite ER in RF; discriminate). subst o. specialize (D eq_refl).
     pose proof (tps_pos P Sc kb HS HP HK (carte I) outs (carte_wf I) 4 (c0::cl) _ e D ltac:(now rewrite ER)) as A. rewrite tps_p,CF,CL in A. exact A. }
   pose proof OB as O. unfold boite0 in O. cbn [fst] in O. apply andb_prop in O. destruct O as [A1 A2]. destruct HV as (H0&H1&_). pose proof (vois1 _ _ H0) as B0. pose proof (vois1 _ _ H1) as B1. pose proof (ab_ok I W) as HA.
   apply (newton_ok I (vr W) g (-dl) (T+dl) X1 Y1 U1 V1); auto. lra. eapply gb_ok; [|exact B1|exact A1]. now apply moins_ok. eapply gb_ok; [|exact B1|exact A2]. now apply (plus_ok P Sc HS HP).
 - intros k Hk t Ht x Bx. unfold pasok in PK. rewrite CL in PK. specialize (PK k Hk t). rewrite !tps_p,CF in PK. destruct (PK Ht) as [ek [tb [_ [CC [IV [EN FF]]]]]].
   rewrite <- EC,codes_nth in CC,FF by auto. cbn [fst snd] in CC,FF. destruct (GK k Hk t Ht) as [GL9 [K1 [K2 K3]]]. rewrite EB in K1,K2. cbn [snd] in K1,K2. rewrite EG in K1,K2. cbn [snd] in K1,K2. set (KK:=nth k L ([],[])) in *. set (p:=fst (nth k (q0::l) dcod)) in *. set (c:=snd (nth k (q0::l) dcod)) in *.
   assert (EP: nth k (map fst (q0::l)) (fst q0) = p). { unfold p. rewrite (nth_indep _ (fst q0) (fst dcod)) by (rewrite map_length; exact Hk). apply map_nth. } rewrite EP in K3.
   destruct EN as [EN _]. specialize (EN x Bx). pose proof (fun i Hi => F2n _ _ i EN (F0 x t) Hi) as Qi. pose proof (fun i Hi => F2n _ _ i K2 (GL t) Hi) as Gi.
   unfold cellule in CC. apply andb_prop in CC. destruct CC as [CC C1]. apply andb_prop in CC. destruct CC as [CC C6]. apply andb_prop in CC. destruct CC as [CC C5]. apply andb_prop in CC. destruct CC as [CC C4]. apply andb_prop in CC. destruct CC as [C2 C3].
   pose proof (Qi 2%nat ltac:(lia)) as Q2. pose proof (Qi 3%nat ltac:(lia)) as Q3. pose proof (Qi 4%nat ltac:(lia)) as Q4. pose proof (Gi 3%nat ltac:(lia)) as G3. pose proof (Gi 4%nat ltac:(lia)) as G4.
   unfold relation. split; [|split; [|split; [|split; [|split]]]].
   + destruct (cp c).
     * set (D:=map2 moins (gros Sc kb (eC ek) (eS ek)) (fst KK)) in *. destruct (etape P Sc 0 (carte I) outs p (Et (fst KK) [D])) as [[o2 e2] s2] eqn:E2. apply andb_prop in C1. destruct C1 as [-> C1].
       assert (Hp: 0<hp p). { pose proof (etape_ok P Sc kb HS HP HK (carte I) outs (carte_wf I) 4) as EO. unfold hp. destruct p as [a b N iM iD]. pose proof (f_equal (fun r => fst (fst r)) E2) as E3. cbn [fst] in E3. unfold etape in E3. destruct (jet P Sc a b (carte I) outs N _) as [V W0]. cbn [fst] in E3. apply andb_prop in E3. destruct E3 as [E3 Kb]. apply andb_prop in E3. destruct E3 as [_ Ka]. apply leb_le in Ka,Kb. change (zz 1%bigZ) with 1%Z in Ka. change (zz 0%bigZ) with 0%Z in Kb. cbn [pa pb]. unfold hr. apply Rmult_lt_0_compat. apply IZR_lt. lia. apply Rinv_0_lt_compat,IZR_lt,p2. exact Kb. }
       assert (S1: 0<=(t-tpsp (map fst (q0::l)) k)/hp p<=1). { assert (ES: tpsp (map fst (q0::l)) (S k) = tpsp (map fst (q0::l)) k+hp p). { rewrite <- EP. clear -Hk. assert (HL: (k<length (map fst (q0::l)))%nat) by (rewrite map_length; exact Hk). revert k Hk HL. generalize (fst q0). generalize (map fst (q0::l)). clear. intros m d0 k _. revert k. induction m as [|p1 m IH]; intros [|k] HL; simpl in HL; try lia. cbn [tpsp nth]. destruct m; cbn [tpsp]; ring. change (tpsp (p1::m) (S (S k))) with (hp p1+tpsp m (S k)). change (tpsp (p1::m) (S k)) with (hp p1+tpsp m k). cbn [nth]. rewrite IH by lia. ring. }
         rewrite ES in Ht. split. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat; auto. apply Rmult_le_reg_r with (hp p); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
       pose proof (gros_ok P Sc kb HS HP HK outs 4 _ ek x IV Bx) as GR. assert (R1: fst (fst (etape P Sc 0 (carte I) outs p (Et (fst KK) [map2 moins (gros Sc kb (eC ek) (eS ek)) (fst KK)]))) = true) by (fold D; now rewrite E2).
       pose proof (proche I p _ _ _ _ _ GL9 (F0 x _) K1 GR S1 R1) as PR. cbv zeta in PR. fold D in PR. rewrite E2 in PR. cbn [snd] in PR. rewrite (FF x),K3. eapply lettre_ok; [apply (PR 3%nat); lia|apply (PR 4%nat); lia|exact C1].
     * eapply lettre_ok; [| |exact C1]; now apply moins_ok.
   + eapply lettre_ok; [|exact Q4|exact C2]. now apply moins_ok.
   + eapply lettre_ok; [|exact Q4|exact C3]. now apply (plus_ok P Sc HS HP).
   + eapply lettre_ok; [|exact G4|exact C4]. now apply moins_ok.
   + eapply lettre_ok; [|exact G4|exact C5]. now apply (plus_ok P Sc HS HP).
   + intro N6. apply Nat.eqb_neq in N6. rewrite N6 in C6. eapply lettre_ok; [| |exact C6]; now apply (plus_ok P Sc HS HP). Qed.
