(* TOUTES LES FAMILLES, POUR DES POIDS DIFFERENTS. Trois masses proches de 1, 1, 1/2 (a eps0 pres), dans le plan, loi de Newton, moment cinetique nul, aucune collision.
   Pour TOUTE suite finie u de 1, 2, 3, de longueur paire et non vide, il existe un mouvement periodique, a une rotation pres, dont la suite d'alignements sur une periode
   devient u quand on efface les doublons. Et toute suite infinie est suivie. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import SuiteM ArcM SymM BalletM Code6M Depart6M Vol6M Appli6M Norm6M Vols6M Point6M Real9M Miroir10M Boucle10M Reseau10M Tour10M Reduit10 Infini10M FiguresM VersM PoidsM AtlasM.
Import ListNotations. Open Scope R_scope.
Definition lkH := map kH (seq 0 nH). Definition lkE := map kE (seq 0 nE). Definition lkF := map kF (seq 0 nF).
Notation MK := (motk lkH lkE lkF 2).
Fixpoint fois {A} (n:nat) (l:list A) : list A := match n with O => [] | S n => l++fois n l end.
(* les trois lettres. A_ lit une lettre 1 ; S_ echange les deux voisins de cette arete ; B_ en deduit une lettre 2 ; T_ echange les voisins d'un sommet de cette arete ; de la viennent 1 et 3, avec le meme detour *)
Definition A_ := [FE;FA]. Definition S_ := A_++(fois 13 [DT]++[FA])++A_. Definition B_ := S_++A_++S_. Definition T_ := B_++S_++B_.
Definition L1_ := T_++B_++T_. Definition L3_ := (fois 14 [DT]++[FA])++T_. Definition Y_ := L3_++B_++L3_. Definition L2_ := L3_++Y_++L3_.
Definition bl (a:nat) : list bloc := match a with 1%nat => L1_ | 2%nat => L2_ | _ => L3_ end.
Definition f_ : list nat := (fois 6 [1;2;1;2;3]++[1;2;1;2])%nat.
Definition Vm (b:list bloc) : list nat := lets (1,2,3)%nat (MK false b).
Definition V_ (a:nat) : list nat := Vm (bl a).
Lemma lit3 : red (V_ 3) = f_++[3%nat]++List.rev f_. Proof. vm_compute. reflexivity. Qed.
Lemma lit1 : red (V_ 1) = f_++[1%nat]++List.rev f_. Proof. vm_compute. reflexivity. Qed.
Lemma litY : red (Vm Y_) = f_++[3;2;3]%nat++List.rev f_. Proof. vm_compute. reflexivity. Qed.
Lemma lit2 : V_ 2 = V_ 3++Vm Y_++V_ 3. Proof. vm_compute. reflexivity. Qed.
Lemma mots_ok a : lettre a -> rl (V_ a) (f_++[a]++List.rev f_).
Proof. pose proof (red_ok (V_ 3)) as r3. rewrite lit3 in r3. pose proof (red_ok (Vm Y_)) as r5. rewrite litY in r5. pose proof (red_ok (V_ 1)) as r1. rewrite lit1 in r1. intros [->|[->| ->]]; auto.
 rewrite lit2. eapply rl_trans. exact (rl_prod f_ _ _ _ _ r3 (rl_prod f_ _ _ _ _ r5 r3)). apply rl_ctx. cbn [app]. apply (rl_pas [] 3%nat [2;3;3]%nat). apply (rl_pas [2%nat] 3%nat []). constructor. Qed.
Lemma fin_ok a : lettre a -> fs (1,2,3)%nat (MK false (bl a)) = (2,1,3)%nat /\ fin_m false (bl a) = true /\ fin_e false (bl a) = true.
Proof. intros [->|[->| ->]]; (split; [vm_compute; reflexivity|split; vm_compute; reflexivity]). Qed.
Section Mu.
Variable mu : ms. Hypothesis Hmu : proche mu (nom 3).
Theorem toutes_les_familles : forall u:list nat, u<>[] -> Nat.even (length u) = true -> (forall a, In a u -> a = 1%nat \/ a = 2%nat \/ a = 3%nat) ->
 exists (q:mouvement) (P a:R) (v:list nat) (tau:Z->R), solution_globale (m1 mu) (m2 mu) (m3 mu) q /\ 0<P /\ tourne q P a /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (sig v l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ sig v l = k) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ se_reduit v u.
Proof. destruct (atlasH mu Hmu) as [NH [TH HH]]. destruct (atlasE mu Hmu) as [NE [TE HE]]. destruct (atlasF mu Hmu) as [NF [TF HF]]. destruct (atlasC mu Hmu) as [NC [TC HC]]. destruct (atlasB mu Hmu) as [NB [TB HB]].
 exact (reseau mu (proche_pos mu 3 Hmu) kH kE kF 2 nH nE nF cH cE cF NH NE NF NC NB TH TE TF TC TB tmM tmM_0 HH HC HE HF HB (EC mu Hmu) eq_refl eq_refl S0 SE bl f_ mots_ok (fun a Ha => proj1 (fin_ok a Ha)) (fun a Ha => proj1 (proj2 (fin_ok a Ha))) (fun a Ha => proj2 (proj2 (fin_ok a Ha)))). Qed.
(* chaque famille, d'une infinite de facons : autant d'alignements par periode qu'on veut *)
Lemma efface_len u v : efface u v -> (length v<=length u)%nat. Proof. intros [x a y|x y]; rewrite !app_length; simpl; lia. Qed.
Lemma reduit_len u v : se_reduit u v -> (length v<=length u)%nat. Proof. induction 1; auto. apply efface_len in H. lia. Qed.
Fixpoint doublons (n:nat) : list nat := match n with O => [] | S n => 1%nat::1%nat::doublons n end.
Lemma doublons_ok u n : se_reduit (u++doublons n) u.
Proof. induction n as [|n IH]; cbn [doublons]. rewrite app_nil_r. constructor. eapply sr_pas; [apply (ef_double u 1%nat (doublons n))|exact IH]. Qed.
Theorem une_infinite_de_facons : forall u:list nat, u<>[] -> Nat.even (length u) = true -> (forall a, In a u -> a = 1%nat \/ a = 2%nat \/ a = 3%nat) -> forall N:nat,
 exists (q:mouvement) (P a:R) (v:list nat) (tau:Z->R), solution_globale (m1 mu) (m2 mu) (m3 mu) q /\ 0<P /\ tourne q P a /\
 (forall l, tau l<tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (sig v l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ sig v l = k) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ (N<=length v)%nat /\ se_reduit v u.
Proof. intros u H0 H1 H2 N. assert (LD: length (doublons N) = (2*N)%nat) by (induction N; simpl in *; lia).
 destruct (toutes_les_familles (u++doublons N)) as [q [P [a [v [tau [G1 [G2 [G3 [G4 [G5 [G6 [G7 [G8 G9]]]]]]]]]]]]].
 - intro E. apply app_eq_nil in E. tauto. - rewrite app_length,LD,Nat.even_add,H1. replace (Nat.even (2*N)) with true. reflexivity. symmetry. apply Nat.even_spec. now exists N.
 - intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; auto. left. clear -Hb. induction N as [|N IH]; cbn [doublons In] in Hb; [contradiction|]. destruct Hb as [Hb|[Hb|Hb]]; auto.
 - exists q,P,a,v,tau. repeat (split; [assumption|]). split. apply reduit_len in G9. rewrite app_length,LD in G9. lia. eapply sr_trans. exact G9. apply doublons_ok. Qed.
(* les suites infinies *)
Theorem toutes_les_suites : forall u:Z->nat, (forall i, u i = 1%nat \/ u i = 2%nat \/ u i = 3%nat) ->
 exists (q:mouvement) (tau:Z->R) (e:Z->nat) (k:Z->Z), solution_globale (m1 mu) (m2 mu) (m3 mu) q /\ (forall l, tau l+tmM<=tau (l+1)%Z) /\ (forall l, type (e l) q (tau l)) /\ (forall t j, type j q t -> exists l, tau l = t /\ e l = j) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ (forall i, k i<k (i+1))%Z /\ forall i n, (0<n)%nat -> rl (tranche e (k i) (Z.to_nat (k (i+Z.of_nat n)%Z-k i))) (f_++tranche u i n++List.rev f_).
Proof. destruct (atlasH mu Hmu) as [NH [TH HH]]. destruct (atlasE mu Hmu) as [NE [TE HE]]. destruct (atlasF mu Hmu) as [NF [TF HF]]. destruct (atlasC mu Hmu) as [NC [TC HC]]. destruct (atlasB mu Hmu) as [NB [TB HB]].
 exact (reseau_infini mu (proche_pos mu 3 Hmu) kH kE kF 2 nH nE nF cH cE cF NH NE NF NC NB TH TE TF TC TB tmM tmM_0 HH HC HE HF HB (EC mu Hmu) eq_refl eq_refl S0 SE bl f_ mots_ok (fun a Ha => proj1 (fin_ok a Ha)) (fun a Ha => proj1 (proj2 (fin_ok a Ha))) (fun a Ha => proj2 (proj2 (fin_ok a Ha)))). Qed.
End Mu.
Print Assumptions une_infinite_de_facons.
Print Assumptions toutes_les_suites.
