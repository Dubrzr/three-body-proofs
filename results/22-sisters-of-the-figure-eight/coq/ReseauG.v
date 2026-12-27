(* Le reseau du resultat XI, pour les suites u et les echanges p dont les parites ne vont pas ensemble : la chaine mene de la carte du manege a son image dans un miroir. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Arc Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Vols6 Point6 Real9 Chemin9 Atlas9 Miroir10 Boucle10 Reseau10 Tour10 Reduit10 Infini10 Atlas10 Reduit11 Tour11 Figures11 Mots11 Atlas11 Tresses11 ReseauJ Glisse.
Import ListNotations. Open Scope R_scope.
Notation mk := (motk (map kP9 (seq 0 nP)) (map kF9 (seq 0 nF)) (map kY (seq 0 nY)) (map kZ (seq 0 nZ)) (map kK (seq 0 nK))).
Notation VV := (V kP9 kF9 kY kZ kK nP nF nY nZ nK bl). Notation VX := (VE kP9 kF9 kY kZ kK nP nF nY nZ nK ex).
Lemma ech2 p : ech (ech p) = p. Proof. destruct p as [[a b] c]. reflexivity. Qed.
Lemma fin_neg bs : forall m, fin_m (negb m) bs = negb (fin_m m bs).
Proof. induction bs as [|b r IH]; intro m; cbn [fin_m]; auto. rewrite <- IH. f_equal. destruct m,(retourne_miroir b); reflexivity. Qed.
(* les recettes des echanges, lues a l'envers *)
Lemma un_exg p m : six p -> m = paire p -> lets (s0 m) (mk m (ex p)) = VX p /\ fs (s0 m) (mk m (ex p)) = ech p /\ fin_m m (ex p) = true.
Proof. intros S E. destruct (ex_noms p S) as [h5' h6]. assert (h5: fs (1,2,3)%nat (mk false (ex p)) = (if paire p then p else ech p)) by exact h5'. clear h5'. destruct m; cbn [s0].
 - pose proof (motk_neg (map kP9 (seq 0 nP)) (map kF9 (seq 0 nF)) (map kY (seq 0 nY)) (map kZ (seq 0 nZ)) (map kK (seq 0 nK)) (ex p) false) as N. cbn [negb] in N. rewrite N. change (2,1,3)%nat with (ech (1,2,3)%nat).
   destruct (lets_rk (mk false (ex p)) (1,2,3)%nat) as [e1 e2]. rewrite e1,e2. split; [reflexivity|]. split. f_equal. rewrite h5. now rewrite <- E.
   change true with (negb false) at 1. rewrite fin_neg,h6,<- E. reflexivity.
 - split; [reflexivity|]. split. etransitivity. exact h5. now rewrite <- E. rewrite h6,<- E. reflexivity. Qed.
(* la suite ecrite en toutes lettres *)
Definition ecrit (u:list nat) (p:et3) := concat (map V_ u)++VE_ p.
Theorem tresses_miroir : forall (u:list nat) (p:et3), six p -> Nat.even (length u) = negb (paire p) -> (forall a, In a u -> a = 1%nat \/ a = 2%nat \/ a = 3%nat) ->
 exists (q:mouvement) (P:R) (tau:Z->R) (e:Z->nat), mouvj 0 q /\ 0<P /\ glisse q P (sg3 p) /\
 (forall l, tau l+tm9<=tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length (ecrit u p)))%Z = tau l+P) /\ (forall l, type (e l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ e l = k) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\
 (forall l, e (l+Z.of_nat (length (ecrit u p)))%Z = sg3 p (e l)) /\ (forall i, (i<length (ecrit u p))%nat -> e (Z.of_nat i) = nth i (ecrit u p) 0%nat) /\ se_reduit_p (sg3 p) (ecrit u p) u.
Proof. intros u p S E H. destruct atlas9 as [AP [AF [AB [TP [TF [TB [HP [HF [HB _]]]]]]]]]. destruct atlasY as [AY [TY HY]]. destruct atlasZ as [AZ [TZ HZ]]. destruct atlasK as [AK [TK HK]].
 destruct (tous kP9 kF9 kY kZ kK nP nF nY nZ nK bl (fun a Ha => proj1 (fin_ok a Ha)) (fun a Ha => proj2 (fin_ok a Ha)) u H false) as [e1 [e2 e3]]. cbn [s0 negb] in e1,e2,e3. rewrite E in e2,e3.
 replace (if negb (paire p) then false else true) with (paire p) in e2,e3 by (destruct (paire p); reflexivity).
 destruct (un_exg p (paire p) S eq_refl) as [x1 [x2 x3]].
 set (bs := flat_map bl u++ex p). set (L := mot kP9 kF9 kY kZ kK nP nF nY nZ nK cP9 cF9 cY cZ cK AP AF AY AZ AK AB TP TF TY TZ TK TB false bs).
 assert (C: chem tm9 (cP9 O) L (rC (mC (cP9 O)))).
 { pose proof (mot_ok kP9 kF9 kY kZ kK nP nF nY nZ nK cP9 cF9 cY cZ cK AP AF AY AZ AK AB TP TF TY TZ TK TB tm9 HP HF HB HY HZ HK eq_refl eq_refl eq_refl S0 S1 SY SZ eq_refl SK bs false) as q.
   unfold bs in q. rewrite fin_app,e3,x3 in q. cbn [base] in q. unfold c0 in q. rewrite <- mC_rC,S0. exact q. }
 assert (LKE: map lk L = mk false bs) by apply lk_mot.
 assert (V1: lets (1,2,3)%nat (map lk L) = ecrit u p). { rewrite LKE. unfold bs. rewrite motk_app,lets_app,e1,e2,e3,x1. reflexivity. }
 assert (V2: fs (1,2,3)%nat (map lk L) = ech p). { rewrite LKE. unfold bs. rewrite motk_app,fs_app,e2,e3. exact x2. }
 assert (L0: L<>[]). { intro Z0. rewrite Z0 in V1. cbn [map lets] in V1. symmetry in V1. apply app_eq_nil in V1. destruct V1 as [_ V1]. pose proof (ex_ok p S) as q. rewrite V1 in q. apply rl_nil,app_eq_nil in q. destruct q as [q _]. exact (f_ne q). }
 pose proof (existe tm9 (LL L) (cP9 O) (HLL tm9 L (cP9 O) C) (LL0 tm9 L (cP9 O) C L0)) as [z [s HS]].
 pose proof (fini_glisse tm9 L (cP9 O) tm9_0 C L0 z s HS) as BP. unfold Sgl in BP. rewrite V1,V2,ech2 in BP. destruct BP as [q [P [tau [e [G1 [G2 [G3 [G4 [G5 [G6 [G7 [G8 [G9 G10]]]]]]]]]]]]].
 assert (LV: n1 L = length (ecrit u p)). { rewrite <- V1,lets_len,map_length. reflexivity. } rewrite LV in *.
 exists q,P,tau,e. repeat (split; [assumption|]).
 assert (W: rl (ecrit u p) (f_++u++map (sg3 p) (List.rev f_))).
 { unfold ecrit. destruct u as [|b r]. cbn [map concat app]. exact (ex_ok p S). eapply rl_trans. exact (rl_app _ _ _ _ (rl_concat V_ f_ lettre mots_ok (b::r) ltac:(discriminate) H) (ex_ok p S)).
   rewrite <- !app_assoc. apply (rl_app f_ f_ _ _ (rl_fin f_)). apply (rl_app (b::r) (b::r) _ _ (rl_fin _)). rewrite app_assoc. exact (rl_app _ _ _ _ (rl_revf f_) (rl_fin _)). }
 eapply srp_trans. exact (rl_srp _ _ _ W). apply srp_conj. Qed.
