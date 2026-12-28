(* In English: the same statement for three bodies in the plane, with the names given by ks: the first body comes from infinity until the time 0
   (s_arrive), the syzygies from 0 to tau m are the letters Ld, and from tau m on a body goes away for ever (s_echappe). *)
(* Le meme enonce pour trois corps dans le plan. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Miroir10 Boucle10 Reseau10 Tour11.
Require Import Frein13 Evade14 Fini14 Chaine14 Fuite14 Deux32 Chaine32. Import ListNotations. Open Scope R_scope.
(* jusqu'a l'instant T, le corps k arrive de l'infini, n'est jamais au milieu, et les deux autres restent a moins de 1 l'un de l'autre *)
Definition s_arrive (q:mouvement) (k:nat) (T:R) := forall t, t<=T -> ~type k q t /\ forall i j, lt2 i -> lt2 j -> i<>k -> j<>k -> i<>j -> dist2 q i j t<1 /\ (6+11/10*(T-t))^2<=dist2 q k i t.
Definition deux3 (s:et3) : nat := let '(a,b,c) := s in b.
Lemma loin_dist Q t k D : loin_ (Q t) k D -> bon (Q t) -> ~type k (mv 1 Q) t /\ forall i j, lt2 i -> lt2 j -> i<>k -> j<>k -> i<>j -> dist2 (mv 1 Q) i j t<1 /\ D^2<=dist2 (mv 1 Q) k i t.
Proof. intros [N P] B. split. intro K. apply N. apply type_typ in K; auto. lra. intros i j a b c d e. unfold dist2. rewrite !px_mv,!py_mv. now apply P. Qed.
(* l'energie du mouvement est celle de l'etat *)
Lemma energie_ene Q t : bon (Q t) -> energie 1 1 1 (mv 1 Q) t = ene (Q t).
Proof. intro B. destruct (dis 1 ltac:(lra) Q t B) as [d13 [d12 d23]]. destruct B as [_ [_ [_ [h3 h4]]]]. unfold energie,cinetique,potentiel. rewrite d12,d13,d23. cbn [mv vx1 vy1 vx2 vy2 vx3 vy3]. unfold ene. rewrite h3,h4. unfold Rdiv. rewrite !Rinv_inv. field. Qed.
Lemma ene_cte Q : (forall A B, sol 1 Q A B) -> forall t t', ene (Q t) = ene (Q t').
Proof. intros QS t t'. pose proof (Rabs_pos t). pose proof (Rle_abs t). pose proof (Rle_abs (-t)). pose proof (Rabs_pos t'). pose proof (Rle_abs t'). pose proof (Rle_abs (-t')). rewrite !Rabs_Ropp in *. destruct (cons Q (-(Rabs t+Rabs t'+1)) (Rabs t+Rabs t'+1) (QS _ _) t t') as [_ c2]; [lra|lra|]. exact c2. Qed.
Section Mv.
Variables (tm:R)(cA cF:v4->v4)(H:list lien).
Hypotheses (t0m:0<tm)(CH:chem tm (rC cA) H cF)(H0:H<>[])(HA:forall z, bx z -> crit (S6 (cA z)))(HF:forall z, bx z -> crit (S6 (cF z))).
Variables (ks:list nat)(z:Z->v4)(s:Z->R). Hypotheses (Tk:tous2 ks)(HS:solch Z (fun l => l+1)%Z (fun l => lN (ad tm cA H l)) z s).
Notation m := (length H). Notation KK := (map lk H).
Definition Ld := tiers3 (im3 ks)::lets (im3 ks) KK.
Lemma KK_tous : tous2 KK.
Proof. intros k K. rewrite in_map_iff in K. destruct K as [a [<- Ha]]. destruct (In_nth H a (dm2 tm cA) Ha) as [i [Hi E]]. pose proof (kd2 tm cA cF H CH z s HS i) as q. unfold kd in q. now rewrite E in q. Qed.
Lemma Ld_len : length Ld = S m. Proof. unfold Ld. cbn [length]. now rewrite lets_len,map_length. Qed.
Lemma Ld_nth i : (i<=m)%nat -> nth i Ld 0%nat = tiers3 (fs (im3 ks) (firstn i KK)).
Proof. intro L. destruct i as [|i]. reflexivity. unfold Ld. cbn [nth]. rewrite lets_nth''. reflexivity. rewrite map_length. lia. Qed.
Theorem mouvement_d : exists (q:mouvement) (Q:R->etat) (tau:nat->R), q = mv 1 Q /\ (forall A B, sol 1 Q A B) /\ Q 0 = act ks (S6 (wd tm cA cF H z 0)) /\ solution_globale 1 1 1 q /\ (forall t, energie 1 1 1 q t = -1) /\ tau 0%nat = 0 /\ (forall i, (i<m)%nat -> tau i<tau (S i)) /\
 (forall i, (i<=m)%nat -> type (nth i Ld 0%nat) q (tau i)) /\ (forall t j, 0<=t<=tau m -> type j q t -> exists i, (i<=m)%nat /\ tau i = t /\ nth i Ld 0%nat = j) /\ s_arrive q (deux3 (fs (im3 ks) [3%nat])) 0 /\ s_echappe q (deux3 (fs (im3 ks) KK)) (tau m).
Proof. destruct (suite_d tm cA cF H t0m CH H0 HA HF z s HS) as [G [c [a [G1 [G2 [G3 [G4 [G5 [G6 G7]]]]]]]]]. set (TT := Td tm cA H s) in *. set (tt := tt6 TT) in *.
 pose proof (Td1 tm cA cF H CH z s HS) as T1. fold TT in T1. assert (inc: forall l, tt l+tm<=tt (S l)) by (intro l; unfold tt; simpl; pose proof (T1 l); lra). assert (mon: forall i j, (i<=j)%nat -> tt i<=tt j) by (induction 1 as [|j _ IH]; [lra|pose proof (inc j); lra]).
 assert (Bo: forall t, bon (G t)) by (intro t; apply (G1 (t-1) (t+1)); lra). set (Q := fun t => act ks (G t)). assert (QS: forall A B, sol 1 Q A B) by (intros A B; exact (act_sol ks _ _ _ (G1 A B))).
 assert (Qb: forall t, bon (Q t)) by (intro t; apply act_bon,Bo). exists (mv 1 Q),Q,tt.
 assert (KT: tous2 KK) by exact KK_tous. assert (Kf: forall i, tous2 (firstn i KK)) by (intros i x Hx; apply KT; rewrite <- (firstn_skipn i KK); apply in_or_app; now left).
 assert (Sw: forall l, (l<=m)%nat -> sain (wd tm cA cF H z l)). { intros l Hl. pose proof (Chaine32.mp tm cA cF H CH H0). destruct (Nat.eq_dec l m) as [->|N]. replace m with (S (m-1)) by lia. apply (vol_d tm cA cF H CH z s HS (m-1)). lia. apply (vol_d tm cA cF H CH z s HS l). lia. }
 assert (ty: forall l, (l<=m)%nat -> typ (nth l Ld 0%nat) (Q (tt l))).
 { intros l Hl. unfold Q. destruct (G3 l Hl) as [c1 [a1 [cs1 E1]]]. fold tt in E1. rewrite E1,act_rot. apply typ_rot; auto. rewrite <- act_app. destruct (Sw l Hl) as [w1 [w2 w3]].
   rewrite Ld_nth by exact Hl. rewrite <- im3_app by auto. change (tiers3 (im3 (ks++firstn l KK))) with (im (ks++firstn l KK) 3). apply act_typ. intros x Hx. apply in_app_or in Hx. destruct Hx as [Hx|Hx]; [now apply Tk|now apply (Kf l)]. apply bon_S6; auto. now apply typ_S6. }
 split. reflexivity. split. exact QS. split. unfold Q. now rewrite G2.
 split. { destruct (Sw 0%nat ltac:(lia)) as [w1 [w2 w3]]. apply globale_mv. exact QS. unfold Q. rewrite act_mom,G2 by apply Bo. apply mom_S6. unfold Q. rewrite act_ene,G2 by apply Bo. now apply ene_S6. }
 split. { intro t. destruct (Sw 0%nat ltac:(lia)) as [w1 [w2 w3]]. rewrite energie_ene by apply Qb. rewrite (ene_cte Q QS t 0). unfold Q. rewrite act_ene,G2 by apply Bo. now apply ene_S6. }
 split. reflexivity. split. { intros i Hi. pose proof (inc i). lra. }
 split. { intros i Hi. apply type_typ. lra. apply Qb. now apply ty. }
 split. { intros t j Ht Hj. apply type_typ in Hj; [|lra|apply Qb]. assert (A: aire (G t) = 0) by (apply (act_aire ks); auto; apply Hj). assert (t0z: tt 0%nat = 0) by reflexivity. destruct (cherche tt m t ltac:(lra)) as [[l [l1 l2]]|[l [l1 l2]]].
   exists l. split. exact l1. split. exact l2. apply (typ_unique (Q t)); auto. rewrite <- l2. now apply ty. exfalso. exact (G4 l t l1 l2 A). }
 split.
 - intros t Ht. destruct (G7 t Ht) as [y [e1 e2]]. replace (0-t) with (-t) by ring. apply loin_dist; [|apply Qb]. assert (E: Q t = trv (rot (-1) 0 (act (ks++[3%nat]) y))) by (unfold Q; rewrite e1,<- trv_act,act_rot,act_app; reflexivity). rewrite E. apply loin_trv.
   assert (TL: tous2 (ks++[3%nat])) by (intros x Hx; apply in_app_or in Hx; destruct Hx as [Hx|[<-|[]]]; [now apply Tk|right; now right]). assert (E3: fs (im3 ks) [3%nat] = im3 (ks++[3%nat])) by (symmetry; apply im3_app; [exact Tk|intros x [<-|[]]; right; now right]). rewrite E3. unfold im3,deux3. apply loin_act; auto. ring. lra.
 - intros t Ht. destruct (G6 t Ht) as [y [e1 e2]]. fold tt in e2. apply loin_dist; [|apply Qb]. assert (E: Q t = rot c a (act (ks++KK) y)) by (unfold Q; now rewrite e1,act_rot,act_app). rewrite E. assert (TL: tous2 (ks++KK)) by (intros x Hx; apply in_app_or in Hx; destruct Hx; auto).
   assert (E3: fs (im3 ks) KK = im3 (ks++KK)) by (symmetry; now apply im3_app). rewrite E3. unfold im3,deux3. apply loin_act; auto. lra. Qed.
End Mv.
