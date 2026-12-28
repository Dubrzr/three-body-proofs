(* In English: for every body j and every infinite word u there is a motion in which j comes from infinity, is captured by the two others, and then the
   three bodies follow u for ever and stay bounded. The boxes and flights are hypotheses here; Final32.v replaces them by the certified ones. *)
(* Un corps arrive de l'infini, il est capture pour toujours, et les trois corps suivent une suite sans fin donnee a l'avance. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Arc Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Vols6 Point6 Real9 Chemin9 Repos9 Borne9 Atlas9 Miroir10 Boucle10 Reseau10 Reduit10 Atlas10 Reduit11 Tour11 Figures11 Mots11 Atlas11.
Require Import Evade14 Fini14 Chaine14 Fuite14 Choix14 Ejection14 Voisin14 Imprevu14 Deux32 Chaine32 Mouv32 Mots32 Trajet32 Sansfin32. Require FreinsInf13. Import ListNotations. Open Scope R_scope.
Section E.
Variables (nE:nat)(kE:nat->nat)(cE:nat->v4->v4)(NE:nat->v4->v4->R->i5->R)(TE:nat->R->R).
Hypotheses (HE:forall i, (i<nE)%nat -> maillon tm9 (kE i) (cE i) (cE (S i)) (NE i) (TE i))(BE:cE 0%nat = cP9 0%nat)(LE:map kE (seq 0 nE) = lkE)(HF:forall z, bx z -> crit (S6 (cE nE z))).
Variables (NP NF NY NZ NK:nat->v4->v4->R->i5->R)(NB:v4->v4->R->i5->R)(TP TF TY TZ TK:nat->R->R)(TB:R->R).
Hypotheses (HP:forall i, (i<nP)%nat -> maillon tm9 (kP9 i) (cP9 i) (cP9 (S i)) (NP i) (TP i))(HFr:forall i, (i<nF)%nat -> maillon tm9 (kF9 i) (cF9 i) (cF9 (S i)) (NF i) (TF i))
 (HB:maillon tm9 3 (cF9 nF) (rC (cF9 nF)) NB TB)
 (HY:forall i, (i<nY)%nat -> maillon tm9 (kY i) (cY i) (cY (S i)) (NY i) (TY i))(HZ:forall i, (i<nZ)%nat -> maillon tm9 (kZ i) (cZ i) (cZ (S i)) (NZ i) (TZ i))(HK:forall i, (i<nK)%nat -> maillon tm9 (kK i) (cK i) (cK (S i)) (NK i) (TK i)).
Variables (d TM:R). Hypotheses (d0:0<d)(TM0:0<=TM)(LP:forall i, (i<=nP)%nat -> Voisin14.loin_ d (cP9 i))(LF:forall i, (i<=nF)%nat -> Voisin14.loin_ d (cF9 i))(LY:forall i, (i<=nY)%nat -> Voisin14.loin_ d (cY i))(LZ:forall i, (i<=nZ)%nat -> Voisin14.loin_ d (cZ i))
 (UP:forall i t, (i<nP)%nat -> Rabs t<=1 -> TP i t<=TM)(UF:forall i t, (i<nF)%nat -> Rabs t<=1 -> TF i t<=TM)(UY:forall i t, (i<nY)%nat -> Rabs t<=1 -> TY i t<=TM)(UZ:forall i t, (i<nZ)%nat -> Rabs t<=1 -> TZ i t<=TM)(UB:forall t, Rabs t<=1 -> TB t<=TM).
Notation MT := (MT3 NP NF NY NZ NK NB TP TF TY TZ TK TB). Notation LA := (LAr nE kE cE NE TE).
Lemma MT3a a b m : MT m (a++b) = MT m a++MT (fin_m m a) b. Proof. exact (MTa NP NF NY NZ NK NB TP TF TY TZ TK TB a m b). Qed.
Theorem capture_ : forall (u0:nat->nat)(j:nat), lettre j -> (forall i, lettre (u0 i)) -> exists (q:mouvement)(tau:nat->R)(e:nat->nat)(kk:nat->nat)(M:R), solution_globale 1 1 1 q /\ (forall t, energie 1 1 1 q t = -1) /\ s_arrive q j 0 /\ tau 0%nat = 0 /\ (forall i, tau i<tau (S i)) /\
 (forall i, type (e i) q (tau i)) /\ (forall t j, 0<=t -> type j q t -> exists i, tau i = t /\ e i = j) /\ (forall n, (kk n<kk (S n))%nat) /\ (forall n, rl (map e (seq 0 (kk n))) (map u0 (seq 0 n)++map (nom_ j) (List.rev f_))) /\ (forall t, 0<=t -> borne_par M q t).
Proof. intros u0 j Hj Hu0. set (u := fun i => nom_ j (u0 i)). assert (Hu: forall i, lettre (u i)) by (intro i; now apply nom_inv; auto).
 set (vn := fun n => de3++map u (seq 0 n)). assert (Vl: forall n x, In x (vn n) -> lettre x). { intros n x Hx. unfold vn in Hx. apply in_app_or in Hx. destruct Hx as [Hx|Hx]. exact (de3_l x Hx). rewrite in_map_iff in Hx. destruct Hx as [i [<- _]]. apply Hu. }
 pose proof (cLA3 nE kE cE NE TE HE BE) as CA. pose proof (MT3c NP NF NY NZ NK NB TP TF TY TZ TK TB HP HFr HB HY HZ HK) as Mc. pose proof (MT3k NP NF NY NZ NK NB TP TF TY TZ TK TB) as Mk.
 set (Pn := fun n => LA++MT false (flat_map bl (vn n))). assert (CP: forall n, chem tm9 (rC (cE nE)) (Pn n) (base cP9 (fin_m false (flat_map bl (vn n))))) by (intro n; exact (chem_app tm9 _ _ _ _ _ CA (Mc _ false))).
 assert (PS: forall n, exists r, r<>[] /\ Pn (S n) = Pn n++r).
 { intro n. exists (MT (fin_m false (flat_map bl (vn n))) (bl (u n))). split. { intro E. apply (f_equal (map lk)) in E. rewrite Mk in E. cbn [map] in E. destruct (Hu n) as [q|[q|q]]; rewrite q in E; destruct (fin_m false (flat_map bl (vn n))); discriminate E. }
   assert (E1: flat_map bl (vn (S n)) = flat_map bl (vn n)++bl (u n)). { unfold vn. rewrite seq_S,map_app,app_assoc,flat_map_app. cbn [map flat_map]. rewrite app_nil_r. reflexivity. }
   unfold Pn. rewrite E1,MT3a. now rewrite app_assoc. }
 set (dd := dm2 tm9 (cE nE)). set (Fl := FreinsInf13.lim lien dd Pn). assert (LO: forall n i, (i<length (Pn n))%nat -> Fl i = nth i (Pn n) dd) by (intros; now apply FreinsInf13.lim_ok). assert (LL: forall n, (n<=length (Pn n))%nat) by (intro; now apply FreinsInf13.P_len).
 assert (FB: forall i, bonl tm9 (Fl i)). { intro i. pose proof (LL (S i)). rewrite (LO (S i)) by lia. apply (chem_nth tm9 dd _ _ _ (CP (S i))). lia. }
 assert (F0: lg (Fl 0%nat) = rC (cE nE)). { pose proof (LL 1%nat). rewrite (LO 1%nat) by lia. apply (chem_nth tm9 dd _ _ _ (CP 1%nat) 0%nat). lia. reflexivity. }
 assert (FS: forall i, ld (Fl i) = lg (Fl (S i))). { intro i. pose proof (LL (S (S i))). rewrite !(LO (S (S i))) by lia. apply (chem_nth tm9 dd _ _ _ (CP (S (S i))) i); lia. }
 set (N := length LA). assert (Fb: forall i, (N<=i)%nat -> lien_borne d TM (Fl i)).
 { intros i Hi. pose proof (LL (S i)). rewrite (LO (S i)) by lia. unfold Pn. rewrite app_nth2 by exact Hi. apply (MT_b NP NF NY NZ NK NB TP TF TY TZ TK TB d TM LP LF LY LZ UP UF UY UZ UB (flat_map bl (vn (S i))) ltac:(intros x Hx; apply in_flat_map in Hx; destruct Hx as [c [_ Hx]]; exact (bl_K c x Hx)) false).
   apply nth_In. pose proof (LL (S i)) as q. unfold Pn in H. rewrite app_length in H. assert (Hl: (S i<=length (Pn (S i)))%nat) by exact q. unfold Pn in Hl. rewrite app_length in Hl. fold N in Hl |- *. change (Ejection14.MT NP NF NY NZ NK NB TP TF TY TZ TK TB false (flat_map bl (vn (S i)))) with (MT false (flat_map bl (vn (S i)))). lia. }
 destruct (existe_i tm9 (cE nE) Fl FB) as [z [s HS]].
 destruct (capture_i tm9 (cE nE) Fl tm9_0 FB F0 FS HF (ksj j) z s (ksj_t j) HS) as [q [Q [Eq [SQ [JQ [En [G1 [G2 [G3 [G4 [G5 G6]]]]]]]]]]].
 set (tau := tt6 (Ti Fl s)) in *. set (e := ei Fl (ksj j)) in *. set (k := fun n => S (length (Pn n))).
 assert (SG: forall n, map e (seq 0 (k n)) = tiers3 (im3 (ksj j))::lets (im3 (ksj j)) (map lk (Pn n))).
 { intro n. pose proof (FreinsInf13.map_lu lien lk Fl (Pn n) dd (LO n)) as E2. assert (E3: k n = length (tiers3 (im3 (ksj j))::lets (im3 (ksj j)) (map lk (Pn n)))) by (cbn [length]; rewrite lets_len,map_length; reflexivity). rewrite E3.
   rewrite <- (map_id (tiers3 (im3 (ksj j))::lets (im3 (ksj j)) (map lk (Pn n)))) at 2. apply (FreinsInf13.map_lu nat (fun x => x) e _ 0%nat). intros i Hi. rewrite <- E3 in Hi. unfold k in Hi. unfold e,ei.
   assert (E4: kl Fl i = firstn i (map lk (Pn n))). { rewrite <- E2. unfold kl. rewrite firstn_map. f_equal. replace (length (Pn n)) with (i+(length (Pn n)-i))%nat by lia. rewrite seq_app,firstn_app,seq_length,Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. symmetry. apply firstn_all2. rewrite seq_length. lia. }
   rewrite E4. destruct i as [|i]. reflexivity. cbn [nth]. rewrite lets_nth''. reflexivity. rewrite map_length. lia. }
 assert (WR: forall n, rl (map e (seq 0 (k n))) (map u0 (seq 0 n)++map (nom_ j) (List.rev f_))).
 { intro n. rewrite SG. destruct (lets_map3' (nom_ j) (map lk (Pn n)) (1,3,2)%nat) as [m1 _]. rewrite <- nom_im in m1 by exact Hj. rewrite m1.
   assert (E: tiers3 (im3 (ksj j))::map (nom_ j) (lets (1,3,2)%nat (map lk (Pn n))) = map (nom_ j) (2%nat::lets (1,3,2)%nat (map lk (Pn n)))) by (rewrite nom_im by exact Hj; reflexivity). rewrite E.
   assert (Eu: map u0 (seq 0 n) = map (nom_ j) (map u (seq 0 n))). { rewrite map_map. apply map_ext. intro i. symmetry. now apply nom_inv; auto. } rewrite Eu,<- map_app. apply rl_map.
   unfold Pn. rewrite map_app,Mk,(kLA3 nE kE cE NE TE LE). rewrite lets_app,lkA_noms. change (2%nat::lets (1,3,2)%nat lkA++lets (1,2,3)%nat (motk lkP lkF lkY lkZ Mots11.lkK false (flat_map bl (vn n)))) with (aa++lets (1,2,3)%nat (motk lkP lkF lkY lkZ Mots11.lkK false (flat_map bl (vn n)))).
   destruct (tous_n (vn n) (Vl n) false) as [e1 _]. change (s0 false) with (1,2,3)%nat in e1. rewrite e1.
   assert (Nv: vn n<>[]) by (unfold vn; intro Z; apply app_eq_nil in Z; exact (de3_n (proj1 Z))). eapply rl_trans. exact (rl_app _ _ _ _ (rl_fin aa) (rl_concat V_ f_ lettre mots_ok (vn n) Nv (Vl n))). unfold vn.
   replace (aa++f_++(de3++map u (seq 0 n))++List.rev f_) with ((aa++f_++de3)++map u (seq 0 n)++List.rev f_) by (now rewrite <- !app_assoc). exact (rl_app _ _ _ _ bord3 (rl_fin _)). }
 pose proof HS as [bz bs _].
 assert (JB: forall l, (N<=l)%nat -> JJ (Q (tau l))<=6*(/d)^2 /\ tau (S l)-tau l<=TM). { intros l Hl. destruct (Fb l Hl) as [f1 [_ f3]]. split. rewrite JQ. apply JJ_S6; auto; apply f1,bz. change (tau (S l)) with (tau l+Ti Fl s l). unfold Ti. pose proof (f3 (s (Z.of_nat l)) (bs _)). lra. }
 destruct (bornee_i Q tau N (6*(/d)^2) TM SQ En G2 G3 (fun t => let (n,h) := tt_grand (Ti Fl s) tm9 tm9_0 (Ti1 tm9 (cE nE) Fl FB FS z s HS) t in ex_intro _ n (proj2 h)) TM0 JB) as [M HM].
 exists q,tau,e,k,M. split. exact G1. split. { intro t. rewrite Eq,energie_ene. apply En. apply (SQ (t-1) (t+1)). lra. } split. { assert (E: deux3 (fs (im3 (ksj j)) [3%nat]) = j) by (destruct Hj as [->|[->| ->]]; vm_compute; reflexivity). now rewrite E in G6. }
 repeat (split; [assumption|]). split. { intro n. destruct (PS n) as [r [r0 E]]. unfold k. rewrite E,app_length. destruct r; [congruence|]. cbn [length]. lia. }
 split. exact WR. rewrite Eq. exact HM. Qed.
End E.
