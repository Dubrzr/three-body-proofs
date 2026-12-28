(* In English: the words. For every finite word u and every body k there is a list of loops around the merry-go-round such that the whole path, from the
   arrival to the departure, reads u once equal neighbours are erased, and the body that leaves is k (lecture_d). All computations are done by Coq's kernel. *)
(* Les mots : de l'arrivee au depart. *)
From Coq Require Import List Arith Bool ZArith Lia.
Require Import Norm6 Real9 Chemin9 Boucle10 Reduit10 Reduit11 Figures11 Tour11 Atlas9 Atlas10 Don9 Mots11 Choix14. Import ListNotations. Open Scope nat_scope.
(* la sortie E parcourue a l'envers *)
Definition lkA : list nat := rev (map rk lkE).
Lemma lkA_noms : fs (1,3,2) lkA = (1,2,3). Proof. vm_compute. reflexivity. Qed.
Definition aa : list nat := 2::lets (1,3,2) lkA.
Definition de3 : list nat := red (rev f_++rev aa).
Lemma bord3 : rl (aa++f_++de3) []. Proof. pose proof (red_ok (aa++f_++de3)) as H. replace (red (aa++f_++de3)) with (@nil nat) in H by (vm_compute; reflexivity). exact H. Qed.
Lemma de3_l : forall a, In a de3 -> lettre a. Proof. apply que_123. vm_compute. reflexivity. Qed.
Lemma de3_n : de3<>[]. Proof. vm_compute. discriminate. Qed.
Definition dic3 (u:list nat) (p:et3) : list nat := de3++u++map (sg3 p) de2.
Definition par3 (u:list nat) : bool := Nat.even (length de3+(length u+length de2)).
Lemma dic3_par u p : Nat.even (length (dic3 u p)) = par3 u. Proof. unfold dic3,par3. now rewrite !app_length,map_length. Qed.
Lemma dic3_l u p : six p -> (forall a, In a u -> lettre a) -> forall a, In a (dic3 u p) -> lettre a.
Proof. intros S H a Ha. unfold dic3 in Ha. apply in_app_or in Ha. destruct Ha as [Ha|Ha]. exact (de3_l a Ha). apply in_app_or in Ha. destruct Ha as [Ha|Ha]. exact (H a Ha). rewrite in_map_iff in Ha. destruct Ha as [x [<- Hx]]. apply sg_l; auto. exact (de2_l x Hx). Qed.
Definition ech3 (u:list nat) (k:nat) : et3 := choix (par3 u) k.
Definition blocs3 (u:list nat) (k:nat) : list bloc := flat_map bl (dic3 u (ech3 u k))++ex (ech3 u k).
Theorem blocs3_ok u k : lettre k -> (forall a, In a u -> lettre a) -> let p := ech3 u k in
 fin_m false (blocs3 u k) = false /\ fs (1,2,3) (mk false (blocs3 u k)) = p /\ rl (lets (1,2,3) (mk false (blocs3 u k))) (f_++dic3 u p++map (sg3 p) (rev f_)).
Proof. intros Hk H p. destruct (choix_ok (par3 u) k Hk) as [S [Pa Sg]]. fold (ech3 u k) in S,Pa,Sg. fold p in S,Pa,Sg. pose proof (dic3_l u p S H) as HL. pose proof (dic3_par u p) as E.
 destruct (tous_n (dic3 u p) HL false) as [e1 [e2 e3]]. rewrite E in e2,e3. change (s0 false) with (1,2,3) in e1,e2. cbn [negb] in e2,e3. set (m := if par3 u then false else true) in *. destruct (un_ex_n p m S ltac:(unfold m; rewrite Pa; destruct (par3 u); reflexivity)) as [x1 [x2 x3]].
 unfold blocs3. fold p. rewrite fin_app,e3,motk_app,lets_app,fs_app. rewrite e1,e2,e3,x1,x2,x3. split; [reflexivity|]. split; [reflexivity|].
 assert (N: dic3 u p<>[]). { unfold dic3. intro Z. apply app_eq_nil in Z. exact (de3_n (proj1 Z)). } set (d := dic3 u p) in *.
 eapply rl_trans. exact (rl_app _ _ _ _ (rl_concat V_ f_ lettre mots_ok d N HL) (ex_ok p S)). rewrite <- !app_assoc. apply (rl_app f_ f_ _ _ (rl_fin f_)). apply (rl_app d d _ _ (rl_fin _)). rewrite app_assoc. exact (rl_app _ _ _ _ (rl_revf f_) (rl_fin _)). Qed.
(* la suite entiere, de l'arrivee au depart *)
Definition kd3 (u:list nat) (k:nat) : list nat := lkA++mk false (blocs3 u k)++lkE.
Theorem lecture_d u k : lettre k -> (forall a, In a u -> lettre a) -> rl (2::lets (1,3,2) (kd3 u k)) u /\ exists a c, fs (1,3,2) (kd3 u k) = (a,k,c).
Proof. intros Hk H. destruct (blocs3_ok u k Hk H) as [_ [c1 c2]]. destruct (choix_ok (par3 u) k Hk) as [S [_ Sg]]. fold (ech3 u k) in S,Sg. set (p := ech3 u k) in *. cbv zeta in c1,c2. fold p in c1,c2. unfold kd3. destruct (eps_p p) as [e1 e2]. split.
 - rewrite lets_app,lkA_noms,lets_app,c1,e1. change (2::lets (1,3,2) lkA++lets (1,2,3) (mk false (blocs3 u k))++map (sg3 p) eps_) with (aa++lets (1,2,3) (mk false (blocs3 u k))++map (sg3 p) eps_). eapply rl_trans. apply (rl_app _ _ _ _ (rl_fin aa) (rl_app _ _ _ _ c2 (rl_fin _))). unfold dic3. replace (aa++(f_++(de3++u++map (sg3 p) de2)++map (sg3 p) (rev f_))++map (sg3 p) eps_) with ((aa++f_++de3)++u++map (sg3 p) (de2++rev f_++eps_)) by (rewrite !map_app,<- !app_assoc; reflexivity).
   pose proof (rl_map (sg3 p) _ _ bord2) as b2. pose proof (rl_app _ _ _ _ bord3 (rl_app _ _ _ _ (rl_fin u) b2)) as K. cbn [map app] in K. now rewrite app_nil_r in K.
 - rewrite fs_app,lkA_noms,fs_app,c1,e2. exists (sg3 p 3),(sg3 p 1). cbn [map3]. now rewrite Sg. Qed.
Print Assumptions lecture_d.
