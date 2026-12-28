(* Resultat XXXV. Les memes marges de securite pour toutes les suites. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality Arith. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Miroir10 Boucle10 Reseau10 Tour10 Reduit10 Infini10 Figures10 Lien6 Voisin38 Local38 Arret38 Decale38 Chaines38 Continu38 Eventail38.
Import ListNotations. Open Scope R_scope.
Definition volsur (k C:R) (w:v4) := forall Q' T', (forall A B, sol 1 Q' A B) -> Q' 0 = S6 w -> 0<T' -> (forall t, 0<t<T' -> aire (Q' t)<>0) -> forall t, 0<=t<=T' -> surv k C (Q' t).
Lemma volsur_mono k C k' C' w : k'<=k -> C<=C' -> 0<C -> volsur k C w -> volsur k' C' w.
Proof. intros a b c H Q T S E T0 N t Ht. apply (surv_mono k C); auto. now apply (H Q T). Qed.
(* deux suites de morceaux qui coincident pres de l'origine ont les memes maillons pres de l'origine *)
Section W.
Variables (B B':Z->list lien)(c:Z->v4->v4)(n:nat). Hypothesis same : forall i, (Z.abs i<=Z.of_nat n)%Z -> B i = B' i.
Lemma len_s i : (Z.abs i<=Z.of_nat n)%Z -> len B i = len B' i. Proof. intro H. unfold len. now rewrite same. Qed.
Lemma it_s m : (m<=n)%nat -> it (suc B) m (x0) = it (suc B') m x0 /\ (0<=fst (it (suc B) m x0)<=Z.of_nat m)%Z.
Proof. induction m as [|m IH]; intro H; cbn [it]. split; auto. cbn. lia. destruct (IH ltac:(lia)) as [E F]. rewrite <- E. set (x := it (suc B) m x0) in *. unfold suc. rewrite <- len_s by lia. split; auto. destruct (Nat.ltb (S (snd x)) (len B (fst x))); cbn [fst]; lia. Qed.
Lemma it_p m : (m<=n)%nat -> it (pre B) m (x0) = it (pre B') m x0 /\ (-Z.of_nat m<=fst (it (pre B) m x0)<=0)%Z.
Proof. induction m as [|m IH]; intro H; cbn [it]. split; auto. cbn. lia. destruct (IH ltac:(lia)) as [E F]. rewrite <- E. set (x := it (pre B) m x0) in *. unfold pre. rewrite <- len_s by lia. split; auto. destruct (snd x); cbn [fst]; lia. Qed.
Lemma ps_s l : (Z.abs l<=Z.of_nat n)%Z -> ps_ B l = ps_ B' l /\ (Z.abs (fst (ps_ B l))<=Z.of_nat n)%Z.
Proof. intro H. unfold ps_. destruct (Z.leb_spec 0 l). destruct (it_s (Z.to_nat l) ltac:(lia)) as [E F]. split; auto. lia. destruct (it_p (Z.to_nat (-l)) ltac:(lia)) as [E F]. split; auto. lia. Qed.
Lemma at_s l : (Z.abs l<=Z.of_nat n)%Z -> at_ B c l = at_ B' c l.
Proof. intro H. destruct (ps_s l H) as [E F]. unfold at_. rewrite <- E,same by exact F. reflexivity. Qed.
End W.
(* tout vol est dans un morceau *)
Lemma ps_inv B (NB:forall i:Z, B i<>[]) l : l = (cut B (fst (ps_ B l))+Z.of_nat (snd (ps_ B l)))%Z.
Proof. revert l. apply Zind2. reflexivity. intro l. rewrite (ps_S B NB). pose proof (ps_ok B NB l) as O. unfold ok in O. destruct (ps_ B l) as [i j]. cbn [fst snd] in *. unfold suc. cbn [fst snd]. destruct (Nat.ltb_spec (S j) (len B i)); cbn [fst snd]; [|rewrite cut_S]; lia. Qed.
Section M.
Variables (kP kF kY kZ:nat->nat) (nP nF nY nZ:nat) (cP cF cY cZ:nat->v4->v4) (NP NF NY NZ:nat->v4->v4->R->i5->R) (NB:v4->v4->R->i5->R) (TP TF TY TZ:nat->R->R) (TB:R->R) (tm:R).
Hypothesis t0m : 0<tm.
Hypothesis MP : forall i, (i<nP)%nat -> maillon tm (kP i) (cP i) (cP (S i)) (NP i) (TP i).
Hypothesis MF : forall i, (i<nF)%nat -> maillon tm (kF i) (cF i) (cF (S i)) (NF i) (TF i).
Hypothesis ML : maillon tm 3 (cF nF) (rC (cF nF)) NB TB.
Hypothesis MY : forall i, (i<nY)%nat -> maillon tm (kY i) (cY i) (cY (S i)) (NY i) (TY i).
Hypothesis MZ : forall i, (i<nZ)%nat -> maillon tm (kZ i) (cZ i) (cZ (S i)) (NZ i) (TZ i).
Hypotheses (BF:cF O = cP O)(BY:cY O = cP O)(BZ:cZ O = cP O)(SB:rC (cP O) = cP O)(SA:rC (cP nP) = cP nP)(SY:mC (cY nY) = cY nY)(SZ:mC (cZ nZ) = cZ nZ).
Hypotheses (CP:forall i, contc (cP i))(CF:forall i, contc (cF i))(CY:forall i, contc (cY i))(CZ:forall i, contc (cZ i)).
Variable bl:nat->list bloc.
Notation lkP := (map kP (seq 0 nP)). Notation lkF := (map kF (seq 0 nF)). Notation lkY := (map kY (seq 0 nY)). Notation lkZ := (map kZ (seq 0 nZ)).
Notation MOT := (mot kP kF kY kZ nP nF nY nZ cP cF cY cZ NP NF NY NZ NB TP TF TY TZ TB).
Notation VV := (V kP kF kY kZ nP nF nY nZ bl).
Hypothesis H0 : forall a, lettre a -> VV a<>[].
Hypothesis H2 : forall a, lettre a -> fs (1,2,3)%nat (motk lkP lkF lkY lkZ false (bl a)) = (2,1,3)%nat.
Hypothesis H3 : forall a, lettre a -> fin_m false (bl a) = true.
Hypothesis centre : forall (e:Z->nat) (k:Z->Z) (u:Z->nat), (forall i, lettre (u i)) -> (forall i, k (i+1) = k i+Z.of_nat (length (VV (u i))))%Z -> (forall i, tranche e (k i) (length (VV (u i))) = VV (u i)) ->
 forall i p, (p<length (VV (u i)))%nat -> ~(forall j:nat, e (k i+Z.of_nat p+1+Z.of_nat j)%Z = e (k i+Z.of_nat p-Z.of_nat j)%Z).
Definition BB (U:Z->nat) (i:Z) : list lien := MOT (Z.odd i) (bl (U i)).
Definition cc (i:Z) := base cP (Z.odd i).
Definition ss (i:Z) := s0 (Z.odd i).
Lemma odd1 i : Z.odd (i+1) = negb (Z.odd i). Proof. rewrite Z.odd_add. destruct (Z.odd i); reflexivity. Qed.
Lemma cl_mot bs : forall m, List.Forall cl (MOT m bs).
Proof. assert (LL: forall b, List.Forall cl (lb kP kF kY kZ nP nF nY nZ cP cF cY cZ NP NF NY NZ NB TP TF TY TZ TB b)).
 { intros [| | |]; cbn [lb]; unfold LP,LF,LY,LZ; apply cl_app.
   - now apply cl_suite. - apply cl_rev,cl_map. apply cl_rvl. now apply cl_suite. - now apply cl_suite.
   - constructor. split; cbn [LB lg ld]. apply CF. apply contc_rC,CF. apply cl_rev,cl_map. apply cl_rvl. now apply cl_suite.
   - now apply cl_suite. - apply cl_rev,cl_map. apply cl_mvl. now apply cl_suite. - now apply cl_suite. - apply cl_rev,cl_map. apply cl_mvl. now apply cl_suite. }
 induction bs as [|b r IH]; intro m; cbn [mot]. constructor. apply cl_app; [|apply IH]. destruct m; [|apply LL]. apply cl_map. apply cl_avl. apply LL. Qed.
Section U.
Variable U:Z->nat. Hypothesis MU : mots U.
Lemma HB i : chem tm (cc i) (BB U i) (cc (i+1)%Z).
Proof. unfold BB,cc. pose proof (mot_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tm MP MF ML MY MZ BF BY BZ SB SA SY SZ (bl (U i)) (Z.odd i)) as q. destruct (un kP kF kY kZ nP nF nY nZ bl H2 H3 (U i) (Z.odd i) (MU i)) as [_ [_ e]]. rewrite e in q. rewrite odd1. exact q. Qed.
Lemma Hs i : lets (ss i) (map lk (BB U i)) = VV (U i) /\ fs (ss i) (map lk (BB U i)) = ss (i+1)%Z.
Proof. unfold BB,ss. rewrite lk_mot,odd1. destruct (un kP kF kY kZ nP nF nY nZ bl H2 H3 (U i) (Z.odd i) (MU i)) as [e1 [e2 _]]. auto. Qed.
Lemma NBB i : BB U i<>[]. Proof. intro E. destruct (Hs i) as [e _]. rewrite E in e. cbn [map lets] in e. now apply (H0 (U i) (MU i)). Qed.
Lemma lenU i : len (BB U) i = length (VV (U i)). Proof. rewrite <- (proj1 (Hs i)),lets_len,map_length. reflexivity. Qed.
Notation AT := (at_ (BB U) cc).
Lemma at_cl l : contc (lg (AT l)).
Proof. unfold at_. pose proof (ps_ok (BB U) NBB l) as O. unfold ok,len in O. set (x := ps_ (BB U) l) in *. apply (proj1 (Forall_forall cl (BB U (fst x))) (cl_mot _ _)). now apply nth_In. Qed.
Lemma ex_chaine : exists z s, solch Z nx (fun l => lN (AT l)) z s.
Proof. apply (chaine Z nx (fun l => l-1)%Z pnz tm (fun l => lk (AT l)) (fun l => lg (AT l)) (fun l => lN (AT l)) (fun l => lT (AT l))). exact (HM tm (BB U) cc HB NBB). Qed.
Variables (z:Z->v4)(s:Z->R). Hypothesis HS : solch Z nx (fun l => lN (AT l)) z s.
Notation K := (Kz (BB U) cc). Notation W := (Wz (BB U) cc z). Notation T := (Tz (BB U) cc s).
Lemma HVU l : vol tm (K l) (W l) (W (l+1)%Z) (T l). Proof. exact (HV tm (BB U) cc HB NBB z s HS l). Qed.
Lemma debout t : ~nul (Q W T t).
Proof. intro N. destruct (symetrie tm K W T t0m HVU t N) as [l [_ H]]. set (e := le (BB U) cc).
 set (m := (l-1)%Z). pose proof (ps_inv (BB U) NBB m) as Em. pose proof (ps_ok (BB U) NBB m) as O. unfold ok in O. rewrite lenU in O. destruct (ps_ (BB U) m) as [i p]. cbn [fst snd] in *.
 apply (centre e (cut (BB U)) U MU) with (i:=i) (p:=p); auto.
 - intro i0. rewrite cut_S,lenU. reflexivity.
 - intro i0. rewrite <- lenU. exact (le_w tm (BB U) cc ss (fun i => VV (U i)) HB NBB Hs eq_refl z s HS i0).
 - intro j. rewrite <- Em. unfold e,le. specialize (H j). replace (m+1+Z.of_nat j+1)%Z with (l+1+Z.of_nat j)%Z by (unfold m; lia). replace (m-Z.of_nat j+1)%Z with (l-Z.of_nat j)%Z by (unfold m; lia). exact H. Qed.
Lemma t_pos l : 0<T l. Proof. apply (HVU l). Qed.
Lemma tz_1 n : tz (dec n T) 1%Z = T n. Proof. replace 1%Z with (0+1)%Z by lia. rewrite tz_S,tz0. unfold dec. replace (0+n)%Z with n by lia. ring. Qed.
Lemma tz_2 n : tz (dec n T) 2%Z = T n+T (n+1)%Z. Proof. replace 2%Z with (1+1)%Z by lia. rewrite tz_S,tz_1. unfold dec. replace (1+n)%Z with (n+1)%Z by lia. reflexivity. Qed.
(* un vol et tous ceux des suites voisines *)
Lemma un_vol l0 : exists n k C, 0<k /\ 0<C /\ forall U' z' s', mots U' -> pareil n U U' -> solch Z nx (fun l => lN (at_ (BB U') cc l)) z' s' -> volsur k C (Wz (BB U') cc z' l0).
Proof. pose proof (vols_dec tm K W T HVU l0) as HD. destruct (Q_ok tm _ _ _ t0m HD) as [S1 [E1 [N1 _]]]. set (Qs := Q (dec l0 W) (dec l0 T)) in *. unfold dec in E1. cbv beta in E1. rewrite Z.add_0_l in E1.
 assert (T1: 0<T l0) by apply t_pos. assert (T2: 0<T (l0+1)%Z) by apply t_pos. assert (W1: sain (W l0)) by apply (HVU l0).
 assert (NA: forall t, 0<t<T l0 -> aire (Qs t)<>0). { intros t Ht. apply (N1 0%Z). rewrite tz0. replace (0+1)%Z with 1%Z by lia. rewrite tz_1. exact Ht. }
 pose proof (Q_sens tm _ _ _ t0m HD 1%Z (T l0/2) (T l0+T (l0+1)%Z/2)) as X. fold Qs in X. replace (1-1)%Z with 0%Z in X by lia. replace (1+1)%Z with 2%Z in X by lia. rewrite tz0,tz_1,tz_2,!sens_aire in X. specialize (X ltac:(lra) ltac:(lra)).
 pose proof (aire_neg Qs (W l0) (T l0) S1 E1 W1 T1 NA (T l0/2) ltac:(lra)) as X1. assert (X2: 0<aire (Qs (T l0+T (l0+1)%Z/2))) by nra.
 assert (NN: forall t, ~nul (Qs t)). { intros t N. unfold Qs in N. rewrite (nul_dec tm K W T t0m HVU) in N. now apply debout in N. }
 destruct (local Qs (W l0) (T l0+T (l0+1)%Z/2) S1 E1 W1 ltac:(lra) X2 NN) as [de [k [C [de0 [k0 [C0 L]]]]]]. destruct (contc_eps (lg (AT l0)) (z l0) de (at_cl l0) de0) as [d [d0 Hd]]. destruct (petit d d0) as [m Hm].
 exists (S (Z.abs_nat l0+m)),k,C. split; auto. split; auto. intros U' z' s' MU' PU HS'. set (R0 := (Z.abs_nat l0+m)%nat).
 assert (AB: forall i, (Z.abs i<=Z.of_nat R0)%Z -> BB U i = BB U' i) by (intros i Hi; unfold BB; rewrite (PU i); [reflexivity|unfold R0 in Hi; lia]).
 assert (AA: forall l, (-Z.of_nat R0<=l<=Z.of_nat R0)%Z -> at_ (BB U) cc l = at_ (BB U') cc l) by (intros l Hl; apply (at_s _ _ cc R0 AB); lia).
 assert (HB': forall i, chem tm (cc i) (BB U' i) (cc (i+1)%Z)).
 { intro i. unfold BB,cc. pose proof (mot_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tm MP MF ML MY MZ BF BY BZ SB SA SY SZ (bl (U' i)) (Z.odd i)) as q. destruct (un kP kF kY kZ nP nF nY nZ bl H2 H3 (U' i) (Z.odd i) (MU' i)) as [_ [_ e]]. rewrite e in q. rewrite odd1. exact q. }
 assert (NB': forall i, BB U' i<>[]). { intros i E. assert (e: lets (ss i) (map lk (BB U' i)) = VV (U' i)) by (unfold BB,ss; rewrite lk_mot; apply (un kP kF kY kZ nP nF nY nZ bl H2 H3 (U' i) (Z.odd i) (MU' i))). rewrite E in e. cbn [map lets] in e. now apply (H0 (U' i) (MU' i)). }
 pose proof (deux_a_deux tm _ _ (HM tm (BB U) cc HB NBB) z z' s s' HS HS' R0 AA m ltac:(unfold R0; lia) l0 ltac:(unfold R0; lia)) as [P _].
 assert (EW: Wz (BB U') cc z' l0 = lg (AT l0) (z' l0)) by (unfold Wz; rewrite (AA l0) by (unfold R0; lia); reflexivity).
 pose proof (HV tm (BB U') cc HB' NB' z' s' HS' l0) as HV'. assert (W2: sain (Wz (BB U') cc z' l0)) by apply HV'.
 intros Q' T' S' E' T0' N'. apply (L (Wz (BB U') cc z' l0) Q' T' W2); auto. intro i. rewrite EW. apply Hd. intro j. rewrite Rabs_minus_sym. pose proof (P j) as pj. pose proof (Point6.k0 m). lra. Qed.
End U.
Lemma plusieurs U (MU:mots U) N : exists n k C, 0<k /\ 0<C /\ forall U' z' s', mots U' -> pareil n U U' -> solch Z nx (fun l => lN (at_ (BB U') cc l)) z' s' -> forall l:nat, (l<N)%nat -> volsur k C (Wz (BB U') cc z' (Z.of_nat l)).
Proof. destruct (ex_chaine U MU) as [z [s HS]]. induction N as [|N IH].
 - exists 0%nat,1,1. split. lra. split. lra. intros. lia.
 - destruct IH as [n1 [k1 [C1 [a1 [b1 h1]]]]]. destruct (un_vol U MU z s HS (Z.of_nat N)) as [n2 [k2 [C2 [a2 [b2 h2]]]]].
   exists (Nat.max n1 n2),(Rmin k1 k2),(C1+C2). split. now apply Rmin_pos. split. lra. intros U' z' s' M' P' S' l Hl.
   destruct (Nat.eq_dec l N) as [->|N'].
   + apply (volsur_mono k2 C2). apply Rmin_r. lra. lra. apply (h2 U' z' s'); auto. intros i Hi. apply P'. lia.
   + apply (volsur_mono k1 C1). apply Rmin_l. lra. lra. apply (h1 U' z' s'); auto. intros i Hi. apply P'. lia. lia. Qed.
Definition N1 := (length (VV 1)+length (VV 2)+length (VV 3))%nat.
Definition N0 := (2*N1)%nat.
Lemma len_N1 U : mots U -> forall i, (len (BB U) i<=N1)%nat. Proof. intros MU i. rewrite (lenU U MU). unfold N1. destruct (MU i) as [->|[->| ->]]; lia. Qed.
Definition bon_n (n:nat) (U:Z->nat) := exists k C, 0<k /\ 0<C /\ forall U' z' s', mots U' -> pareil n U U' -> solch Z nx (fun l => lN (at_ (BB U') cc l)) z' s' -> forall l:nat, (l<N0)%nat -> volsur k C (Wz (BB U') cc z' (Z.of_nat l)).
Theorem partout : forall U, mots U -> bon_n 0 U.
Proof. apply eventail.
 - intros n U U' P [k [C [k0 [C0 H]]]]. exists k,C. split; auto. split; auto. intros V z' s' MV PV. apply H; auto. intros i Hi. rewrite (P i Hi). now apply PV.
 - intros n U MU H. set (PP := fun a b k C => forall U' z' s', mots U' -> pareil (S n) (modi n a b U) U' -> solch Z nx (fun l => lN (at_ (BB U') cc l)) z' s' -> forall l:nat, (l<N0)%nat -> volsur k C (Wz (BB U') cc z' (Z.of_nat l))).
   assert (MM: forall a b k C k' C', 0<k' -> k'<=k -> C<=C' -> 0<C -> PP a b k C -> PP a b k' C'). { intros a b k C k' C' h1 h2 h3 h4 h U' z' s' M' P' S' l Hl. apply (volsur_mono k C); auto. now apply (h U' z' s'). }
   destruct (trois_min (fun a k C => forall b, lettre b -> PP a b k C)) as [k [C [k0 [C0 F]]]].
   + intros a k C k' C' h1 h2 h3 h4 h b Hb. apply (MM a b k C); auto.
   + intros a Ha. apply (trois_min (fun b => PP a b)). intros b. apply MM. intros b Hb. exact (H a b Ha Hb).
   + exists k,C. split; auto. split; auto. intros U' z' s' M' P' S'. apply (F (U' (Z.of_nat n)) (M' _) (U' (-Z.of_nat n)%Z) (M' _) U' z' s' M'); auto. assert (P2: pareil n U' U) by (intros i Hi; symmetry; now apply P'). pose proof (modi_S n U U' P2) as P3. intros i Hi. symmetry. now apply P3.
 - intros U MU. destruct (plusieurs U MU N0) as [n H]. exists n. exact H. Qed.
(* on se ramene aux deux premiers morceaux en decalant la suite d'un nombre pair de lettres *)
Lemma BB_dec U q i : BB (dec (2*q) U) i = BB U (i+2*q)%Z. Proof. unfold BB,dec. now rewrite Z.odd_add_mul_2. Qed.
Section D.
Variables (U:Z->nat)(q:Z). Hypothesis MU : mots U.
Notation U' := (dec (2*q) U).
Lemma MU' : mots U'. Proof. intro i. apply MU. Qed.
Lemma cut_dec i : cut (BB U') i = (cut (BB U) (i+2*q)-cut (BB U) (2*q))%Z.
Proof. revert i. apply Zind2. rewrite Z.add_0_l. unfold cut at 1. cbn. lia. intro i. rewrite cut_S. replace (i+1+2*q)%Z with (i+2*q+1)%Z by lia. rewrite cut_S. unfold len. rewrite BB_dec. lia. Qed.
Lemma at_dec l : at_ (BB U') cc l = at_ (BB U) cc (l+cut (BB U) (2*q))%Z.
Proof. pose proof (ps_inv (BB U') (NBB U' MU') l) as E. pose proof (ps_ok (BB U') (NBB U' MU') l) as O. unfold ok in O. unfold at_ at 1. destruct (ps_ (BB U') l) as [i j]. cbn [fst snd] in *. rewrite cut_dec in E.
 assert (O': (j<len (BB U) (i+2*q))%nat) by (unfold len in *; now rewrite BB_dec in O). replace (l+cut (BB U) (2*q))%Z with (cut (BB U) (i+2*q)+Z.of_nat j)%Z by lia. unfold at_. rewrite (ps_j (BB U) (NBB U MU) _ _ O'). cbn [fst snd]. now rewrite BB_dec. Qed.
Lemma chaine_dec z s : solch Z nx (fun l => lN (at_ (BB U) cc l)) z s -> solch Z nx (fun l => lN (at_ (BB U') cc l)) (dec (cut (BB U) (2*q)) z) (dec (cut (BB U) (2*q)) s).
Proof. intros [a b c]. constructor. intro p. apply a. intro p. apply b. intros p i. cbv beta. rewrite at_dec. unfold dec. replace (p+1+cut (BB U) (2*q))%Z with (p+cut (BB U) (2*q)+1)%Z by lia. apply (c (p+cut (BB U) (2*q))%Z i). Qed.
End D.
Theorem tous_les_vols : exists k C, 0<k /\ 0<C /\ forall U z s, mots U -> solch Z nx (fun l => lN (at_ (BB U) cc l)) z s -> forall l, volsur k C (Wz (BB U) cc z l).
Proof. destruct (partout (fun _ => 1%nat) (fun _ => or_introl eq_refl)) as [k [C [k0 [C0 H]]]]. exists k,C. split; auto. split; auto. intros U z s MU HS l.
 pose proof (ps_inv (BB U) (NBB U MU) l) as E. pose proof (ps_ok (BB U) (NBB U MU) l) as O. unfold ok in O. set (i := fst (ps_ (BB U) l)) in *. set (j := snd (ps_ (BB U) l)) in *. set (q := (i/2)%Z). set (r := (i mod 2)%Z). assert (Er: i = (2*q+r)%Z) by (apply Z.div_mod; lia). assert (Hr: (0<=r<2)%Z) by (apply Z.mod_pos_bound; lia).
 set (cu := cut (BB U) (2*q)) in *. set (V := dec (2*q) U). pose proof (MU' U q MU) as MV. fold V in MV.
 assert (Cr: cut (BB V) r = (cut (BB U) i-cu)%Z). { unfold V. rewrite cut_dec. fold cu. f_equal. f_equal. lia. }
 assert (Lr: (0<=cut (BB V) r<=Z.of_nat N1)%Z). { assert (r = 0 \/ r = 1)%Z as [->| ->] by lia. unfold cut. cbn. lia. change 1%Z with (0+1)%Z. rewrite cut_S. pose proof (len_N1 V MV 0%Z). unfold cut. cbn [Z.leb Z.compare Z.to_nat cp]. lia. }
 pose proof (len_N1 U MU i) as Li.
 assert (P: pareil 0 (fun _ => 1%nat) V) by (intros x Hx; lia).
 pose proof (H V _ _ MV P (chaine_dec U q MU z s HS) (Z.to_nat (l-cu)) ltac:(unfold N0; lia)) as X. fold cu in X. rewrite Z2Nat.id in X by lia. unfold Wz in X at 1. unfold V in X. rewrite (at_dec U q MU) in X. fold cu in X. unfold dec in X. replace (l-cu+cu)%Z with l in X by lia. exact X. Qed.
Theorem marges : exists k C, 0<k /\ 0<C /\ forall U z s, mots U -> solch Z nx (fun l => lN (at_ (BB U) cc l)) z s -> forall t, surv k C (Q (Wz (BB U) cc z) (Tz (BB U) cc s) t).
Proof. destruct tous_les_vols as [k [C [k0 [C0 H]]]]. exists k,C. split; auto. split; auto. intros U z s MU HS t. set (W := Wz (BB U) cc z). set (T := Tz (BB U) cc s). pose proof (HVU U MU z s HS) as V. fold W T in V.
 destruct (decoupe (tz T) tm t0m (tzi tm _ W T V) t) as [l [h1 h2]]. replace t with (t-tz T l+tz T l) by ring. rewrite <- (surv_dec tm _ W T t0m V). destruct (Q_ok tm _ _ _ t0m (vols_dec tm _ W T V l)) as [S1 [E1 [N1' _]]]. unfold dec in E1. cbv beta in E1. rewrite Z.add_0_l in E1.
 rewrite tz_S in h2. apply (H U z s MU HS l _ (T l) S1 E1). apply V. intros u Hu. apply (N1' 0%Z). rewrite tz0. replace (0+1)%Z with 1%Z by lia. replace 1%Z with (0+1)%Z by lia. rewrite tz_S,tz0. unfold dec. replace (0+l)%Z with l by lia. lra. lra. Qed.
(* ---- les suites infinies ---- *)
Definition infinie (k C:R) (U:Z->nat) := exists (Q:R->etat) (tau:Z->R) (e:Z->nat) (kk:Z->Z), solution_globale 1 1 1 (mv 1 Q) /\ (forall t, bon (Q t)) /\ (forall t, ene (Q t) = -1) /\ (forall t, surv k C (Q t)) /\ (forall l, tau l+tm<=tau (l+1)%Z) /\ (forall l, type (e l) (mv 1 Q) (tau l)) /\ (forall t j, type j (mv 1 Q) t -> exists l, tau l = t /\ e l = j) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens (mv 1 Q) t*sens (mv 1 Q) t'<0) /\ (forall i, kk i<kk (i+1))%Z /\ forall i n, tranche e (kk i) (Z.to_nat (kk (i+Z.of_nat n)%Z-kk i)) = concat (map VV (tranche U i n)).
Lemma ene_t Q w : (forall A B, sol 1 Q A B) -> Q 0 = S6 w -> sain w -> forall t, ene (Q t) = -1.
Proof. intros S E W t. rewrite <- (ene_S6 w) by apply W. rewrite <- E. apply (cons Q (-Rabs t-1) (Rabs t+1) (S _ _)); pose proof (Rabs_pos t); pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra. Qed.
Section V.
Variables (U:Z->nat)(MU:mots U)(z:Z->v4)(s:Z->R). Hypothesis HS : solch Z nx (fun l => lN (at_ (BB U) cc l)) z s.
Notation K := (Kz (BB U) cc). Notation W := (Wz (BB U) cc z). Notation T := (Tz (BB U) cc s). Notation HVV := (HVU U MU z s HS).
Variables (k C:R). Hypothesis SU : forall t, surv k C (Q W T t).
Lemma inf_U : infinie k C U.
Proof. exists (Q W T),(fun l => tz T (l+1)%Z),(le (BB U) cc),(cut (BB U)). split. exact (Q_glob tm K W T t0m HVV). split. exact (bonQ tm K W T t0m HVV). split. { apply (ene_t _ (W 0%Z)); [apply (Q_ok tm K W T t0m HVV)|apply (Q_ok tm K W T t0m HVV)|apply (HVV 0%Z)]. } split. exact SU.
 split. intro l. exact (tzi tm K W T HVV (l+1)%Z). split. intro l. exact (Q_type tm K W T t0m HVV (l+1)%Z).
 split. { intros t j Hj. destruct (Q_tous tm K W T t0m HVV t j Hj) as [l [E1 E2]]. exists (l-1)%Z. unfold le. replace (l-1+1)%Z with l by lia. auto. }
 split. { intros l t t' h h'. apply (Q_sens tm K W T t0m HVV (l+1)%Z). replace (l+1-1)%Z with (l-1+1)%Z by lia. exact h. exact h'. }
 split. intro i. rewrite cut_S. pose proof (len0 (BB U) (NBB U MU) i). lia.
 intros i n. rewrite (le_tr tm (BB U) cc ss (fun i => VV (U i)) (HB U MU) (NBB U MU) (Hs U MU) eq_refl z s HS i n). f_equal. unfold tranche. rewrite !map_map. reflexivity. Qed.
(* ---- les suites periodiques ---- *)
Variable u:list nat. Hypotheses (u0:u<>[])(ue:Nat.even (length u) = true)(Uu:forall i, U i = nth (Z.to_nat (i mod Z.of_nat (length u))) u 0%nat).
Notation N := (Z.of_nat (length u)).
Lemma Npos : (0<N)%Z. Proof. destruct u; [congruence|simpl; lia]. Qed.
Lemma U_per : dec N U = U. Proof. apply functional_extensionality. intro i. unfold dec. rewrite !Uu. f_equal. f_equal. replace (i+N)%Z with (i+1*N)%Z by lia. apply Z.mod_add. pose proof Npos. lia. Qed.
Lemma N2 : exists q, N = (2*q)%Z. Proof. apply Nat.even_spec in ue. destruct ue as [q ->]. exists (Z.of_nat q). lia. Qed.
Definition np : nat := Z.to_nat (cut (BB U) N).
Lemma cut_mono i n : (cut (BB U) i+Z.of_nat n<=cut (BB U) (i+Z.of_nat n))%Z. Proof. induction n as [|n IH]. replace (i+Z.of_nat 0)%Z with i by lia. lia. replace (i+Z.of_nat (S n))%Z with (i+Z.of_nat n+1)%Z by lia. rewrite cut_S. pose proof (len0 (BB U) (NBB U MU) (i+Z.of_nat n)%Z). lia. Qed.
Lemma np_ok : Z.of_nat np = cut (BB U) N /\ (0<np)%nat. Proof. pose proof (cut_mono 0%Z (length u)) as q. change (cut (BB U) 0) with 0%Z in q. replace (0+N)%Z with N in q by lia. pose proof Npos. unfold np. lia. Qed.
Lemma at_P l : at_ (BB U) cc (l+Z.of_nat np)%Z = at_ (BB U) cc l.
Proof. destruct np_ok as [-> _]. destruct N2 as [q Eq]. rewrite Eq. rewrite <- (at_dec U q MU). f_equal. f_equal. rewrite <- Eq. apply U_per. Qed.
Lemma zs_P : (forall l, z (l+Z.of_nat np)%Z = z l) /\ forall l, s (l+Z.of_nat np)%Z = s l.
Proof. assert (H': solch Z nx (fun l => lN (at_ (BB U) cc l)) (fun l => z (l+Z.of_nat np)%Z) (fun l => s (l+Z.of_nat np)%Z)). { destruct HS as [a b d]. constructor; auto. intros l i. replace (l+1+Z.of_nat np)%Z with (l+Z.of_nat np+1)%Z by lia. rewrite <- (at_P l). apply d. }
 destruct (chaine_unique Z nx (fun l => l-1)%Z Tour10.npz tm (fun l => lk (at_ (BB U) cc l)) (fun l => lg (at_ (BB U) cc l)) (fun l => lN (at_ (BB U) cc l)) (fun l => lT (at_ (BB U) cc l)) (HM tm (BB U) cc (HB U MU) (NBB U MU)) _ _ _ _ H' HS) as [a b]. auto. Qed.
Lemma KP l : K (l+Z.of_nat np)%Z = K l. Proof. unfold Kz. now rewrite at_P. Qed.
Lemma WP l : W (l+Z.of_nat np)%Z = W l. Proof. unfold Wz. now rewrite at_P,(proj1 zs_P). Qed.
Lemma TP' l : T (l+Z.of_nat np)%Z = T l. Proof. unfold Tz. now rewrite at_P,(proj2 zs_P). Qed.
Lemma Lam_P : Lam K (Z.of_nat np) = (1,2,3)%nat.
Proof. rewrite (Lam_ps tm (BB U) cc ss (fun i => VV (U i)) (HB U MU) (NBB U MU) (Hs U MU) eq_refl z s HS). destruct np_ok as [-> _]. rewrite (ps_cut (BB U) (NBB U MU)). cbn [fst snd firstn fs]. destruct N2 as [q ->]. unfold ss. rewrite Z.odd_mul. reflexivity. Qed.
Definition mm := concat (map VV u).
Lemma tr_u : tranche U 0 (length u) = u.
Proof. apply (nth_ext _ _ 0%nat 0%nat). unfold tranche. now rewrite map_length,seq_length. unfold tranche at 1. rewrite map_length,seq_length. intros j Hj. unfold tranche. rewrite (nth_indep _ 0%nat ((fun j => U (0+Z.of_nat j)%Z) 0%nat)) by (rewrite map_length,seq_length; exact Hj). rewrite (map_nth (fun j => U (0+Z.of_nat j)%Z)),seq_nth by exact Hj. rewrite Uu. f_equal. rewrite Z.mod_small by lia. lia. Qed.
Lemma mm_le : mm = tranche (le (BB U) cc) 0 np.
Proof. pose proof (le_tr tm (BB U) cc ss (fun i => VV (U i)) (HB U MU) (NBB U MU) (Hs U MU) eq_refl z s HS 0%Z (length u)) as E. change (cut (BB U) 0) with 0%Z in E. replace (0+N)%Z with N in E by lia. rewrite Z.sub_0_r in E. fold np in E. rewrite E. unfold mm. rewrite <- tr_u at 1. unfold tranche. rewrite !map_map. reflexivity. Qed.
Lemma len_mm : length mm = np. Proof. rewrite mm_le. unfold tranche. now rewrite map_length,seq_length. Qed.
Lemma le_P l : le (BB U) cc (l+Z.of_nat np)%Z = le (BB U) cc l.
Proof. unfold le. f_equal. replace (l+Z.of_nat np+1)%Z with (l+1+Z.of_nat np)%Z by lia. apply (Lam_per tm K W T HVV np (proj2 np_ok) KP Lam_P). Qed.
Lemma le_sig l : le (BB U) cc l = sig mm l.
Proof. unfold sig. rewrite len_mm. pose proof (proj2 np_ok) as P. set (r := Z.to_nat (l mod Z.of_nat np)). assert (Hr: (r<np)%nat) by (unfold r; pose proof (Z.mod_pos_bound l (Z.of_nat np) ltac:(lia)); lia).
 rewrite mm_le. unfold tranche. rewrite (nth_indep _ 0%nat ((fun j => le (BB U) cc (0+Z.of_nat j)%Z) 0%nat)) by (rewrite map_length,seq_length; exact Hr). rewrite (map_nth (fun j => le (BB U) cc (0+Z.of_nat j)%Z)),seq_nth by exact Hr. rewrite Nat.add_0_l,Z.add_0_l.
 assert (Q: forall (q x:Z), le (BB U) cc (x+q*Z.of_nat np)%Z = le (BB U) cc x). { intros q x. revert q. apply Zind2. now rewrite Z.mul_0_l,Z.add_0_r. intro q. replace (x+(q+1)*Z.of_nat np)%Z with (x+q*Z.of_nat np+Z.of_nat np)%Z by lia. rewrite le_P. tauto. }
 rewrite <- (Q (l/Z.of_nat np)%Z (Z.of_nat r)). f_equal. unfold r. rewrite Z2Nat.id by (apply Z.mod_pos_bound; lia). pose proof (Z.div_mod l (Z.of_nat np) ltac:(lia)). lia. Qed.
Lemma per_U : exists (Q:R->etat) (P a:R) (tau:Z->R), solution_globale 1 1 1 (mv 1 Q) /\ (forall t, bon (Q t)) /\ (forall t, ene (Q t) = -1) /\ (forall t, surv k C (Q t)) /\ 0<P /\ tourne (mv 1 Q) P a /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length mm))%Z = tau l+P) /\ (forall l, type (sig mm l) (mv 1 Q) (tau l)) /\ (forall t j, type j (mv 1 Q) t -> exists l, tau l = t /\ sig mm l = j) /\ forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens (mv 1 Q) t*sens (mv 1 Q) t'<0.
Proof. pose proof (proj2 np_ok) as P0. destruct (Q_per tm K W T t0m HVV np WP Lam_P) as [co [si [cs QP]]]. destruct (Boucle10.angle co si cs) as [a [Ca Sa]]. subst co si. set (P := Per T np) in *.
 exists (Q W T),P,a,(fun l => tz T (l+1)%Z). split. exact (Q_glob tm K W T t0m HVV). split. exact (bonQ tm K W T t0m HVV). split. { apply (ene_t _ (W 0%Z)); [apply (Q_ok tm K W T t0m HVV)|apply (Q_ok tm K W T t0m HVV)|apply (HVV 0%Z)]. } split. exact SU.
 split. exact (Per0 tm K W T t0m HVV np P0). split. { intro t. cbn [mv x1 y1 x2 y2 x3 y3]. rewrite QP. unfold rot. repeat split; field. }
 split. intro l. pose proof (tzi tm K W T HVV (l+1)%Z). lra. split. intro l. rewrite len_mm. replace (l+Z.of_nat np+1)%Z with (l+1+Z.of_nat np)%Z by lia. exact (tz_per T np P0 TP' (l+1)%Z).
 split. intro l. rewrite <- le_sig. exact (Q_type tm K W T t0m HVV (l+1)%Z).
 split. intros t j Hj. destruct (Q_tous tm K W T t0m HVV t j Hj) as [l [E1 E2]]. exists (l-1)%Z. replace (l-1+1)%Z with l by lia. split; auto. rewrite <- le_sig. unfold le. now replace (l-1+1)%Z with l by lia.
 intros l t t' h h'. apply (Q_sens tm K W T t0m HVV (l+1)%Z). replace (l+1-1)%Z with (l-1+1)%Z by lia. exact h. exact h'. Qed.
End V.
Definition periodique (k C:R) (u:list nat) := let v := concat (map VV u) in exists (Q:R->etat) (P a:R) (tau:Z->R), solution_globale 1 1 1 (mv 1 Q) /\ (forall t, bon (Q t)) /\ (forall t, ene (Q t) = -1) /\ (forall t, surv k C (Q t)) /\ 0<P /\ tourne (mv 1 Q) P a /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (sig v l) (mv 1 Q) (tau l)) /\ (forall t j, type j (mv 1 Q) t -> exists l, tau l = t /\ sig v l = j) /\ forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens (mv 1 Q) t*sens (mv 1 Q) t'<0.
Theorem tout : exists k C, 0<k /\ 0<C /\ (forall u, u<>[] -> Nat.even (length u) = true -> (forall a, In a u -> lettre a) -> periodique k C u) /\ forall U, mots U -> infinie k C U.
Proof. destruct marges as [k [C [k0 [C0 H]]]]. exists k,C. split; auto. split; auto. split.
 - intros u u0 ue Lu. set (U := fun i:Z => nth (Z.to_nat (i mod Z.of_nat (length u))) u 0%nat). assert (MU: mots U). { intro i. apply Lu. unfold U. apply nth_In. assert (0<length u)%nat by (destruct u; [congruence|simpl; lia]). pose proof (Z.mod_pos_bound i (Z.of_nat (length u)) ltac:(lia)). lia. }
   destruct (ex_chaine U MU) as [z [s HS]]. exact (per_U U MU z s HS k C (H U z s MU HS) u u0 ue (fun i => eq_refl)).
 - intros U MU. destruct (ex_chaine U MU) as [z [s HS]]. exact (inf_U U MU z s HS k C (H U z s MU HS)). Qed.
End M.
