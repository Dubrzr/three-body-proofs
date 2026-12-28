(* (d'apres Figures10.v du resultat X) Le reseau, quand les corps 1 et 2 n'ont pas forcement le meme poids : trois blocs de vols (un demi-tour, une figure en miroir, le passage par l'arret).
   L'indicateur e dit si les corps 1 et 2 ont echange leurs places : chaque vol est utilise avec les deux jeux de poids. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import SuiteM FlotM ArcM BoutsM SymM BalletM Code6M Depart6M Vol6M Appli6M Norm6M Forme6M Unic6M Vols6M Glob6M Point6M Real9M Miroir10M Boucle10M Reseau10M Tour10M Reduit10 Infini10M.
Import ListNotations. Open Scope R_scope.
Lemma rk2 k : rk (rk k) = k. Proof. destruct k as [|[|[|k]]]; reflexivity. Qed.
Inductive bloc := DT | FE | FA.
(* le bloc finit-il sur la position miroir ? echange-t-il les corps 1 et 2 ? *)
Definition ret_m (b:bloc) : bool := match b with FA => false | _ => true end.
Definition ret_e (b:bloc) : bool := match b with FE => false | _ => true end.
Fixpoint fin_m (m:bool) (bs:list bloc) : bool := match bs with [] => m | b::r => fin_m (xorb m (ret_m b)) r end.
Fixpoint fin_e (e:bool) (bs:list bloc) : bool := match bs with [] => e | b::r => fin_e (xorb e (ret_e b)) r end.
Lemma fin_m_app a : forall m b, fin_m m (a++b) = fin_m (fin_m m a) b. Proof. induction a; intros; simpl; auto. Qed.
Lemma fin_e_app a : forall m b, fin_e m (a++b) = fin_e (fin_e m a) b. Proof. induction a; intros; simpl; auto. Qed.
Lemma fin_m_neg bs : forall m, fin_m (negb m) bs = negb (fin_m m bs). Proof. induction bs as [|b r IH]; intro m; cbn [fin_m]; auto. rewrite <- IH. f_equal. destruct m,(ret_m b); reflexivity. Qed.
Lemma fin_e_neg bs : forall m, fin_e (negb m) bs = negb (fin_e m bs). Proof. induction bs as [|b r IH]; intro m; cbn [fin_e]; auto. rewrite <- IH. f_equal. destruct m,(ret_e b); reflexivity. Qed.
Section K.
Variables lH lE lF : list nat. Variable kC : nat.
Definition kb (b:bloc) : list nat := match b with DT => lH++kC::List.rev lH | FE => lE++List.rev lE | FA => lF++3%nat::List.rev (map rk lF) end.
Fixpoint motk (m:bool) (bs:list bloc) : list nat := match bs with [] => [] | b::r => (if m then map rk (kb b) else kb b)++motk (xorb m (ret_m b)) r end.
Lemma motk_app a : forall m b, motk m (a++b) = motk m a++motk (fin_m m a) b. Proof. induction a as [|x a IH]; intros; simpl; auto. now rewrite IH,app_assoc. Qed.
Lemma motk_neg bs : forall m, motk (negb m) bs = map rk (motk m bs).
Proof. induction bs as [|b r IH]; intro m; cbn [motk]; auto. rewrite map_app. f_equal. destruct m; cbn [negb]; auto. rewrite map_map. symmetry. rewrite <- (map_id (kb b)) at 2. apply map_ext. apply rk2.
 rewrite <- IH. f_equal. destruct m,(ret_m b); reflexivity. Qed.
End K.
Definition ech (s:et3) : et3 := let '(a,b,c) := s in (b,a,c).
Lemma pas6_rk s k : pas6 (ech s) (rk k) = ech (pas6 s k). Proof. destruct s as [[a b] c]. destruct k as [|[|[|[|k]]]]; reflexivity. Qed.
Lemma lets_rk ks : forall s, lets (ech s) (map rk ks) = lets s ks /\ fs (ech s) (map rk ks) = ech (fs s ks).
Proof. induction ks as [|k r IH]; intro s; cbn [map lets fs]. auto. rewrite pas6_rk. destruct (IH (pas6 s k)) as [a b]. rewrite a,b. split; auto. f_equal. destruct (pas6 s k) as [[x y] z]. reflexivity. Qed.
(* les poids apres quelques vols *)
Fixpoint evo (mu:ms) (ks:list nat) : ms := match ks with [] => mu | k::r => evo (pms k mu) r end.
Lemma evo_app a : forall mu b, evo mu (a++b) = evo (evo mu a) b. Proof. induction a; intros; simpl; auto. Qed.
Section R.
Variable mu0 : ms. Hypothesis Mp0 : pos_ms mu0.
Definition nu (e:bool) : ms := if e then rms mu0 else mu0.
Lemma nu_neg e : rms (nu e) = nu (negb e). Proof. destruct e; cbn [nu negb]; auto. apply rms_rms. Qed.
Variables (kH kE kF:nat->nat) (kC nH nE nF:nat).
(* poids au debut du vol i d'une suite *)
Definition mk_ (k:nat->nat) (e:bool) (i:nat) : ms := evo (nu e) (map k (seq 0 i)).
Lemma mk_S k e i : mk_ k e (S i) = pms (k i) (mk_ k e i). Proof. unfold mk_. rewrite seq_S,map_app,evo_app. reflexivity. Qed.
Variables (cH cE cF:nat->v4->v4) (NH NE NF:bool->nat->v4->v4->R->i5->R) (NC NB:bool->v4->v4->R->i5->R) (TH TE TF:bool->nat->R->R) (TC TB:bool->R->R) (tm:R).
Hypothesis t0m : 0<tm.
Hypothesis MH : forall e i, (i<nH)%nat -> maillon (mk_ kH e i) tm (kH i) (cH i) (cH (S i)) (NH e i) (TH e i).
Hypothesis MC : forall e, maillon (mk_ kH e nH) tm kC (cH nH) (mC (cH nH)) (NC e) (TC e).
Hypothesis ME : forall e i, (i<nE)%nat -> maillon (mk_ kE e i) tm (kE i) (cE i) (cE (S i)) (NE e i) (TE e i).
Hypothesis MF : forall e i, (i<nF)%nat -> maillon (mk_ kF e i) tm (kF i) (cF i) (cF (S i)) (NF e i) (TF e i).
Hypothesis ML : forall e, maillon (mk_ kF e nF) tm 3 (cF nF) (rC (cF nF)) (NB e) (TB e).
(* le vol du milieu du demi-tour echange les corps comme il faut *)
Hypothesis EC : forall e, pms kC (mk_ kH e nH) = mk_ kH (negb e) nH.
Hypotheses (BE:cE O = cH O)(BF:cF O = cH O)(SB:rC (cH O) = cH O)(SE:mC (cE nE) = cE nE).
Definition suite (k:nat->nat) (c:nat->v4->v4) (e:bool) (N:nat->v4->v4->R->i5->R) (T:nat->R->R) (n:nat) : list lien := map (fun i => Li (mk_ k e i) (k i) (c i) (c (S i)) (N i) (T i)) (seq 0 n).
Lemma chem_suite k c e N T n : (forall i, (i<n)%nat -> maillon (mk_ k e i) tm (k i) (c i) (c (S i)) (N i) (T i)) -> chem tm (nu e,c O) (suite k c e N T n) (mk_ k e n,c n).
Proof. induction n as [|n IH]; intro H. reflexivity. unfold suite. rewrite seq_S,map_app. apply (chem_app _ _ _ (mk_ k e n,c n)). apply IH. intros; apply H; lia. cbn [map chem Nat.add]. split. unfold bonl. cbn [lm lk lG lD lN lT]. apply H. lia. split. reflexivity. unfold ld. cbn [lm lk lD]. now rewrite mk_S. Qed.
Lemma lk_suite k c e N T n : map lk (suite k c e N T n) = map k (seq 0 n). Proof. unfold suite. rewrite map_map. reflexivity. Qed.
Definition LH e := suite kH cH e (NH e) (TH e) nH. Definition LE e := suite kE cE e (NE e) (TE e) nE. Definition LF e := suite kF cF e (NF e) (TF e) nF.
Definition LC e := Li (mk_ kH e nH) kC (cH nH) (mC (cH nH)) (NC e) (TC e). Definition LB e := Li (mk_ kF e nF) 3 (cF nF) (rC (cF nF)) (NB e) (TB e).
Definition lb (b:bloc) (e:bool) : list lien := match b with DT => LH e++LC e::List.rev (map mvl (LH (negb e))) | FE => LE e++List.rev (map mvl (LE e)) | FA => LF e++LB e::List.rev (map rvl (LF e)) end.
Definition c0 := cH O.
Definition bas (m:bool) := if m then mC c0 else c0.
Lemma lb_ok b e : chem tm (nu e,c0) (lb b e) (nu (xorb e (ret_e b)),bas (ret_m b)).
Proof. destruct b; cbn [lb ret_m ret_e bas]; unfold c0.
 - pose proof (chem_suite kH cH e _ _ nH (MH e)) as H. pose proof (chem_suite kH cH (negb e) _ _ nH (MH (negb e))) as H'. fold (LH e) in H. fold (LH (negb e)) in H'. pose proof (chem_mvl _ _ _ _ H') as E. unfold mCm in E. cbn [fst snd] in E.
   apply (chem_app _ _ _ (mk_ kH e nH,cH nH)). exact H. cbn [chem]. split. exact (MC e). split. reflexivity. unfold ld,LC. cbn [lm lk lD]. rewrite EC. replace (xorb e true) with (negb e) by (destruct e; reflexivity). exact E.
 - pose proof (chem_suite kE cE e _ _ nE (ME e)) as H. fold (LE e) in H. pose proof (chem_mvl _ _ _ _ H) as E. unfold mCm in E. cbn [fst snd] in E. rewrite BE in H,E. rewrite SE in E. replace (xorb e false) with e by (destruct e; reflexivity). apply (chem_app _ _ _ (mk_ kE e nE,cE nE)). exact H. exact E.
 - pose proof (chem_suite kF cF e _ _ nF (MF e)) as H. fold (LF e) in H. pose proof (chem_rvl _ _ _ _ H) as E. unfold rCm in E. cbn [fst snd] in E. rewrite BF in H,E. rewrite SB,nu_neg in E. replace (xorb e true) with (negb e) by (destruct e; reflexivity). apply (chem_app _ _ _ (mk_ kF e nF,cF nF)). exact H. cbn [chem]. split. exact (ML e). split. reflexivity. exact E. Qed.
Lemma base_m : rC (mC c0) = mC c0. Proof. rewrite <- mC_rC. unfold c0. now rewrite SB. Qed.
Lemma lb_mir b e : chem tm (nu e,mC c0) (map avl (lb b (negb e))) (nu (xorb e (ret_e b)),bas (negb (ret_m b))).
Proof. pose proof (chem_avl tm _ _ _ (lb_ok b (negb e))) as H. unfold rCm,mCm in H. cbn [fst snd] in H. rewrite !nu_neg,negb_involutive,base_m in H. replace (negb (xorb (negb e) (ret_e b))) with (xorb e (ret_e b)) in H by (destruct e,(ret_e b); reflexivity). destruct (ret_m b); cbn [bas negb] in *. rewrite mC_mC in H. unfold c0 in *. now rewrite SB in H. now rewrite base_m in H. Qed.
Fixpoint mot (m e:bool) (bs:list bloc) : list lien := match bs with [] => [] | b::r => (if m then map avl (lb b (negb e)) else lb b e)++mot (xorb m (ret_m b)) (xorb e (ret_e b)) r end.
Lemma mot_ok bs : forall m e, chem tm (nu e,bas m) (mot m e bs) (nu (fin_e e bs),bas (fin_m m bs)).
Proof. induction bs as [|b r IH]; intros m e; cbn [mot fin_m fin_e]. reflexivity. apply (chem_app _ _ _ (nu (xorb e (ret_e b)),bas (xorb m (ret_m b)))); [|apply IH]. destruct m; cbn [xorb]. pose proof (lb_mir b e) as H. destruct (ret_m b); exact H. pose proof (lb_ok b e) as H. destruct (ret_m b); exact H. Qed.
Notation lkH := (map kH (seq 0 nH)). Notation lkE := (map kE (seq 0 nE)). Notation lkF := (map kF (seq 0 nF)). Notation MK := (motk lkH lkE lkF kC).
Lemma lk_rvl L : map lk (List.rev (map rvl L)) = List.rev (map rk (map lk L)). Proof. rewrite map_rev,!map_map. reflexivity. Qed.
Lemma lk_mvl L : map lk (List.rev (map mvl L)) = List.rev (map lk L). Proof. rewrite map_rev,!map_map. reflexivity. Qed.
Lemma lk_lb b e : map lk (lb b e) = kb lkH lkE lkF kC b.
Proof. destruct b; cbn [lb kb]; rewrite map_app; cbn [map]; rewrite ?lk_rvl,?lk_mvl; unfold LH,LE,LF; rewrite !lk_suite; reflexivity. Qed.
Lemma lk_mot bs : forall m e, map lk (mot m e bs) = MK m bs.
Proof. induction bs as [|b r IH]; intros m e; cbn [mot motk]; auto. rewrite map_app,IH. f_equal. destruct m; [rewrite <- (lk_lb b (negb e))|rewrite <- (lk_lb b e)]; auto. rewrite !map_map. reflexivity. Qed.
(* une lettre, un enchainement de blocs qui l'ecrit *)
Variables (bl:nat->list bloc)(f:list nat).
Definition V (a:nat) : list nat := lets (1,2,3)%nat (MK false (bl a)).
Definition lettre (a:nat) := a = 1%nat \/ a = 2%nat \/ a = 3%nat.
Hypothesis H1 : forall a, lettre a -> rl (V a) (f++[a]++List.rev f).
Hypothesis H2 : forall a, lettre a -> fs (1,2,3)%nat (MK false (bl a)) = (2,1,3)%nat.
Hypothesis H3 : forall a, lettre a -> fin_m false (bl a) = true.
Hypothesis H4 : forall a, lettre a -> fin_e false (bl a) = true.
Definition s0 (m:bool) : et3 := if m then (2,1,3)%nat else (1,2,3)%nat.
Lemma un a m : lettre a -> lets (s0 m) (MK m (bl a)) = V a /\ fs (s0 m) (MK m (bl a)) = s0 (negb m) /\ fin_m m (bl a) = negb m /\ fin_e m (bl a) = negb m.
Proof. intro Ha. destruct m; cbn [negb s0]. - pose proof (motk_neg lkH lkE lkF kC (bl a) false) as E. cbn [negb] in E. rewrite E. change (2,1,3)%nat with (ech (1,2,3)%nat) at 1 2. destruct (lets_rk (MK false (bl a)) (1,2,3)%nat) as [e1 e2]. rewrite e1,e2,H2 by auto. split; [reflexivity|]. split; [reflexivity|].
   change true with (negb false) at 1 2. rewrite fin_m_neg,fin_e_neg,H3,H4 by auto. split; reflexivity.
 - split; [reflexivity|]. split; [now apply H2|]. split; [now apply H3|now apply H4]. Qed.
Lemma tous u : (forall a, In a u -> lettre a) -> forall m, let m' := if Nat.even (length u) then m else negb m in lets (s0 m) (MK m (flat_map bl u)) = concat (map V u) /\ fs (s0 m) (MK m (flat_map bl u)) = s0 m' /\ fin_m m (flat_map bl u) = m' /\ fin_e m (flat_map bl u) = m'.
Proof. induction u as [|a r IH]; intros H m; cbn [flat_map map concat length]. cbn. auto. destruct (un a m (H a ltac:(now left))) as [a1 [a2 [a3 a4]]]. destruct (IH ltac:(intros x Hx; apply H; now right) (negb m)) as [b1 [b2 [b3 b4]]].
 rewrite motk_app,lets_app,fs_app,fin_m_app,fin_e_app,a1,a2,a3,a4,b1,b2,b3,b4. rewrite Nat.even_succ,<- Nat.negb_even. rewrite negb_involutive. destruct (Nat.even (length r)); cbn [negb]; auto. Qed.
Theorem reseau : forall u, u<>[] -> Nat.even (length u) = true -> (forall a, In a u -> lettre a) -> exists (q:mouvement) (P a:R) (v:list nat) (tau:Z->R), solution_globale (m1 mu0) (m2 mu0) (m3 mu0) q /\ 0<P /\ tourne q P a /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (sig v l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ sig v l = k) /\ (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ se_reduit v u.
Proof. intros u N E H. destruct (tous u H false) as [e1 [e2 [e3 e4]]]. rewrite E in e2,e3,e4. cbn [s0] in e1,e2. set (L := mot false false (flat_map bl u)).
 assert (C: chem tm (mu0,c0) L (mu0,c0)). { pose proof (mot_ok (flat_map bl u) false false) as q. rewrite e3,e4 in q. exact q. }
 assert (LK: map lk L = MK false (flat_map bl u)) by apply lk_mot.
 assert (L0: L<>[]). { intro Z0. rewrite Z0 in LK. cbn [map] in LK. rewrite <- LK in e1. cbn [lets] in e1. destruct u as [|a r]; [congruence|]. cbn [map concat] in e1. symmetry in e1. apply app_eq_nil in e1. destruct e1 as [e1 _]. pose proof (H1 a (H a ltac:(now left))) as q. rewrite e1 in q. apply rl_nil,app_eq_nil in q. destruct q as [_ q]. discriminate. }
 destruct (boucle tm L (mu0,c0) t0m Mp0 C L0 ltac:(rewrite LK; exact e2)) as [q [P [a [tau [G1 [G2 [G3 G4]]]]]]]. rewrite LK,e1 in G4. cbv zeta in G4. destruct G4 as [G4 [G5 [G6 [G7 G8]]]].
 exists q,P,a,(concat (map V u)),tau. split; [exact G1|]. repeat (split; [assumption|]). apply (se_reduit_concat V f lettre H1); auto. Qed.
(* la meme chose pour une suite infinie dans les deux sens *)
Theorem reseau_infini : forall u:Z->nat, (forall i, lettre (u i)) -> exists (q:mouvement) (tau:Z->R) (e:Z->nat) (k:Z->Z), solution_globale (m1 mu0) (m2 mu0) (m3 mu0) q /\ (forall l, tau l+tm<=tau (l+1)%Z) /\ (forall l, type (e l) q (tau l)) /\ (forall t j, type j q t -> exists l, tau l = t /\ e l = j) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ (forall i, k i<k (i+1))%Z /\ forall i n, (0<n)%nat -> rl (tranche e (k i) (Z.to_nat (k (i+Z.of_nat n)%Z-k i))) (f++tranche u i n++List.rev f).
Proof. intros u H. set (B := fun i => mot (Z.odd i) (Z.odd i) (bl (u i))). assert (OD: forall i, Z.odd (i+1) = negb (Z.odd i)) by (intro i; rewrite Z.odd_add; destruct (Z.odd i); reflexivity).
 set (ci := fun i => (nu (Z.odd i),bas (Z.odd i))).
 assert (HB: forall i, chem tm (ci i) (B i) (ci (i+1)%Z)). { intro i. unfold B,ci. pose proof (mot_ok (bl (u i)) (Z.odd i) (Z.odd i)) as q. destruct (un (u i) (Z.odd i) (H i)) as [_ [_ [e e']]]. rewrite e,e' in q. rewrite OD. exact q. }
 assert (Hs: forall i, lets (s0 (Z.odd i)) (map lk (B i)) = V (u i) /\ fs (s0 (Z.odd i)) (map lk (B i)) = s0 (Z.odd (i+1))). { intro i. unfold B. rewrite lk_mot,OD. destruct (un (u i) (Z.odd i) (H i)) as [e1 [e2 _]]. auto. }
 assert (NB_: forall i, B i<>[]). { intros i E. destruct (Hs i) as [e _]. rewrite E in e. cbn [map lets] in e. pose proof (H1 (u i) (H i)) as q. rewrite <- e in q. apply rl_nil,app_eq_nil in q. destruct q as [_ q]. discriminate. }
 destruct (infini tm B ci (fun i => s0 (Z.odd i)) (fun i => V (u i)) t0m Mp0 HB NB_ Hs eq_refl) as [q [tau [e [k [G1 [G2 [G3 [G4 [G5 [G6 G7]]]]]]]]]].
 exists q,tau,e,k. split; [exact G1|]. repeat (split; [assumption|]). intros i n Hn. rewrite G7. replace (map (fun i => V (u i)) (map (fun j => (i+Z.of_nat j)%Z) (seq 0 n))) with (map V (tranche u i n)) by (unfold tranche; rewrite !map_map; reflexivity). apply (rl_concat V f lettre H1).
 intro E. apply (f_equal (@length _)) in E. unfold tranche in E. rewrite map_length,seq_length in E. cbn in E. lia. intros a Ha. unfold tranche in Ha. apply in_map_iff in Ha. destruct Ha as [j [<- _]]. apply H. Qed.
End R.
