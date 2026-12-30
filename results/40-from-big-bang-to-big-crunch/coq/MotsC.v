(* Les mots : pour toute suite finie u, une suite de tours et de figures dont le mot, d'une triple collision a l'autre, devient u quand on efface les doublons. Repris de Mots13. *)
From Coq Require Import List Arith Bool ZArith Lia.
Require Frein13. Require Import Norm6 Real9 Chemin9 Boucle10 Reduit10 Don9 Atlas9 Atlas10 Figures10 Familles10 LetC.
Require Mots13. Import Mots13(nt,detour,detour_ok,ec,ec_,noms,rl_map,ec_id,que_123).
Import ListNotations. Open Scope nat_scope.
Notation mk := (motk lkP9 lkF9 lkY lkZ).
(* de la premiere triple collision au manege, du manege a la seconde *)
Definition sC := (1,2,3). Definition gC : list nat := [].

Lemma gC_ok : im3 gC = sC. Proof. reflexivity. Qed.

Definition a0 : list nat := tiers3 sC::lets sC (rev (map rk lkC)).
Definition phi : list nat := lets (1,2,3) lkC.
Lemma a0_noms : fs sC (rev (map rk lkC)) = (1,2,3). Proof. vm_compute. reflexivity. Qed.
Definition de1 : list nat := red (rev f_++rev a0). Definition de2 : list nat := red (rev phi++f_).
Lemma bord1 : rl (a0++f_++de1) []. Proof. pose proof (red_ok (a0++f_++de1)) as H. replace (red (a0++f_++de1)) with (@nil nat) in H by (vm_compute; reflexivity). exact H. Qed.
Lemma bord2 : rl (de2++rev f_++phi) []. Proof. pose proof (red_ok (de2++rev f_++phi)) as H. replace (red (de2++rev f_++phi)) with (@nil nat) in H by (vm_compute; reflexivity). exact H. Qed.
Lemma que_123 (l:list nat) : forallb (fun a => Nat.eqb a 1||Nat.eqb a 2||Nat.eqb a 3) l = true -> forall a, In a l -> a = 1 \/ a = 2 \/ a = 3.
Proof. intros B a Ha. rewrite forallb_forall in B. specialize (B a Ha). clear Ha. apply orb_true_iff in B. destruct B as [B|B]. apply orb_true_iff in B. destruct B as [B|B]; apply Nat.eqb_eq in B; auto. apply Nat.eqb_eq in B; auto. Qed.
Lemma de1_l : forall a, In a de1 -> lettre a. Proof. apply que_123. vm_compute. reflexivity. Qed.
Lemma de2_l : forall a, In a de2 -> lettre a. Proof. apply que_123. vm_compute. reflexivity. Qed.
Lemma de1_n : de1<>[]. Proof. vm_compute. discriminate. Qed.
Lemma a0_def : tiers3 sC::lets sC (rev (map rk lkC)) = a0. Proof. reflexivity. Qed.
Lemma phi_def : lets (1,2,3) lkC = phi. Proof. reflexivity. Qed.
Global Opaque de1 de2 a0 phi.
(* la suite de lettres a dicter pour que le chemin entre les deux arrets se lise u *)
Definition dic (u:list nat) (b:bool) : list nat := de1++u++map (ec_ b) de2.
Definition pair_ (u:list nat) : bool := Nat.even (length (dic u true)).
Lemma dic_len u b : length (dic u b) = length (dic u true). Proof. unfold dic. now rewrite !app_length,!map_length. Qed.
Lemma ec_l b a : lettre a -> lettre (ec_ b a). Proof. unfold lettre. destruct b; cbn [ec_]; auto. intros [->|[->| ->]]; cbn; auto. Qed.
Lemma dic_l u b : (forall a, In a u -> lettre a) -> forall a, In a (dic u b) -> lettre a.
Proof. intros H a Ha. unfold dic in Ha. apply in_app_or in Ha. destruct Ha as [Ha|Ha]. exact (de1_l a Ha). apply in_app_or in Ha. destruct Ha as [Ha|Ha]. exact (H a Ha). rewrite in_map_iff in Ha. destruct Ha as [x [<- Hx]]. apply ec_l. exact (de2_l x Hx). Qed.
(* pour un nombre impair de lettres, une chaine de plus, qui echange les corps 1 et 2 sans rien ecrire *)
Definition E12 : list bloc := L3_++A_.
Definition ferme (b:bool) : list bloc := if b then [] else E12.
Definition VE := lets (1,2,3) (mk false E12).
Lemma ve_red : red VE = f_++map ec (rev f_). Proof. vm_compute. reflexivity. Qed.
Lemma ve_ok : rl VE (f_++map ec (rev f_)). Proof. pose proof (red_ok VE) as H. now rewrite ve_red in H. Qed.
Lemma ve_noms : fs (1,2,3) (mk false E12) = (1,2,3) /\ fin_m false E12 = true. Proof. split; vm_compute; reflexivity. Qed.
Lemma fin_neg bs : forall m, fin_m (negb m) bs = negb (fin_m m bs). Proof. induction bs as [|b r IH]; intro m; cbn [fin_m]; auto. rewrite <- IH. f_equal. destruct m,(retourne_miroir b); reflexivity. Qed.
Lemma ve_mir : lets (2,1,3) (mk true E12) = VE /\ fs (2,1,3) (mk true E12) = (2,1,3) /\ fin_m true E12 = false.
Proof. destruct ve_noms as [n1 n2]. split; [|split]. - change true with (negb false). rewrite motk_neg. change (2,1,3) with (ech (1,2,3)). exact (proj1 (lets_rk (mk false E12) (1,2,3))).
 - change true with (negb false). rewrite motk_neg. change (2,1,3) with (ech (1,2,3)) at 1. rewrite (proj2 (lets_rk (mk false E12) (1,2,3))),n1. reflexivity.
 - change true with (negb false). now rewrite fin_neg,n2. Qed.
(* le chemin sur le manege *)
Definition reste (u:list nat) : list bloc := flat_map bl (dic u (pair_ u))++ferme (pair_ u).
Definition chemin (M:nat) (u:list nat) : list bloc := detour M++reste u.
Notation VV := (V kP9 kF9 kY kZ nP nF nY nZ bl).
Lemma detour_fin M l : fin_m false (detour M++l) = fin_m false l.
Proof. unfold detour. assert (T: forall m l, fin_m false (repeat Tm m++l) = fin_m false l) by (clear; induction m as [|m IH]; intro l; cbn [repeat app fin_m retourne_miroir xorb]; auto). rewrite <- !app_assoc,T. cbn [app fin_m retourne_miroir xorb]. rewrite T. reflexivity. Qed.
Theorem chemin_ok M u : (forall a, In a u -> lettre a) -> let b := pair_ u in
 fin_m false (chemin M u) = false /\ fs (1,2,3) (mk false (chemin M u)) = noms b /\ rl (lets (1,2,3) (mk false (chemin M u))) (f_++dic u b++map (ec_ b) (rev f_)).
Proof. intros H b. pose proof (dic_l u b H) as HL. assert (E: Nat.even (length (dic u b)) = b) by (rewrite dic_len; reflexivity). assert (N: dic u b<>[]). { unfold dic. intro Z. apply app_eq_nil in Z. exact (de1_n (proj1 Z)). }
 destruct (tous kP9 kF9 kY kZ nP nF nY nZ bl (fun a Ha => proj1 (fin_ok a Ha)) (fun a Ha => proj2 (fin_ok a Ha)) (dic u b) HL false) as [e1 [e2 e3]]. change (lets (1,2,3) (mk false (flat_map bl (dic u b))) = concat (map VV (dic u b))) in e1. change (fs (1,2,3) (mk false (flat_map bl (dic u b))) = s0 (if Nat.even (length (dic u b)) then false else true)) in e2. cbn [negb] in e3. rewrite E in e2,e3.
 pose proof (rl_concat VV f_ lettre mots_ok (dic u b) N HL) as R. destruct (detour_ok M (reste u)) as [d1 d2]. unfold nt in d1,d2. unfold chemin. rewrite detour_fin,d2.
 set (m := if b then false else true) in *. assert (L0: lets (1,2,3) (mk false (reste u)) = concat (map VV (dic u b))++lets (s0 m) (mk m (ferme b))) by (unfold reste; fold b; rewrite motk_app,lets_app,e1,e2,e3; reflexivity).
 assert (L1: fs (1,2,3) (mk false (reste u)) = fs (s0 m) (mk m (ferme b))) by (unfold reste; fold b; rewrite motk_app,fs_app,e2,e3; reflexivity). assert (L2: fin_m false (reste u) = fin_m m (ferme b)) by (unfold reste; fold b; rewrite fin_app,e3; reflexivity).
 rewrite L1,L2. rewrite L0 in d1. clear L0 L1 L2 e1 e2 e3. subst m. destruct b; cbn [ferme s0 noms] in *.
 - split. reflexivity. split. reflexivity. cbn [motk lets] in d1. rewrite app_nil_r in d1. rewrite ec_id. exact (rl_trans _ _ _ d1 R).
 - split. exact (proj2 (proj2 ve_mir)). split. exact (proj1 (proj2 ve_mir)). rewrite (proj1 ve_mir) in d1. eapply rl_trans. exact d1. eapply rl_trans. exact (rl_app _ _ _ _ R ve_ok). rewrite <- !app_assoc. apply (rl_app f_ f_ _ _ (rl_fin f_)). apply (rl_app _ _ _ _ (rl_fin _)). rewrite app_assoc. exact (rl_app _ _ _ _ (rl_revf f_) (rl_fin _)). Qed.
(* la suite entiere entre les deux arrets *)
Definition kchemin (M:nat) (u:list nat) : list nat := rev (map rk lkC)++mk false (chemin M u)++lkC.
Theorem lecture M u : (forall a, In a u -> lettre a) -> rl (tiers3 sC::lets sC (kchemin M u)) u.
Proof. intro H. destruct (chemin_ok M u H) as [_ [c1 c2]]. set (b := pair_ u) in *. unfold kchemin. rewrite lets_app,a0_noms,lets_app,c1,app_comm_cons,a0_def. assert (E: lets (noms b) lkC = map (ec_ b) phi). { rewrite <- phi_def. rewrite <- (proj1 (Frein13.lets_map3 (ec_ b) lkC (1,2,3))). f_equal. destruct b; reflexivity. } rewrite E.
 eapply rl_trans. apply (rl_app _ _ _ _ (rl_fin a0) (rl_app _ _ _ _ c2 (rl_fin _))). unfold dic. replace (a0++(f_++(de1++u++map (ec_ b) de2)++map (ec_ b) (rev f_))++map (ec_ b) phi) with ((a0++f_++de1)++u++map (ec_ b) (de2++rev f_++phi)) by (rewrite !map_app,<- !app_assoc; reflexivity).
 pose proof (rl_map (ec_ b) _ _ bord2) as b2. pose proof (rl_app _ _ _ _ bord1 (rl_app _ _ _ _ (rl_fin u) b2)) as K. cbn [map app] in K. now rewrite app_nil_r in K. Qed.
