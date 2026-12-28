(* In English: the endless version. A body comes from infinity until the time 0, and then an infinite sequence of flights, given in advance, is followed
   for ever (capture_i). If the boxes and the durations of the flights are bounded from some rank on, the motion stays bounded (bornee_i). *)
(* La version sans fin : un corps arrive de l'infini, puis une suite infinie de vols est suivie pour toujours. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Borne9 Miroir10 Boucle10 Reseau10 Tour11.
Require Import Frein13 Evade14 Fini14 Chaine14 Fuite14 Deux32 Chaine32 Mouv32. Import ListNotations. Open Scope R_scope.
Lemma tt_grand (TT:nat->R) tm : 0<tm -> (forall l, tm<=TT l) -> forall T, exists n, (0<n)%nat /\ T<=tt6 TT n.
Proof. intros t0 HT T. assert (A: forall n, INR n*tm<=tt6 TT n). { induction n as [|n IH]. simpl. lra. rewrite S_INR. change (tt6 TT (S n)) with (tt6 TT n+TT n). pose proof (HT n). lra. }
 destruct (Rlt_dec 0 T) as [q|q]. - assert (0<T/tm) by now apply Rdiv_lt_0_compat. destruct (archimed (T/tm)) as [a _]. exists (S (Z.to_nat (up (T/tm)))). split. lia. eapply Rle_trans; [|apply A]. rewrite S_INR,INR_IZR_INZ,Z2Nat.id by (apply le_IZR; lra). assert (T = T/tm*tm) by (field; lra). nra.
 - exists 1%nat. split. lia. pose proof (A 1%nat) as h. simpl INR in h. lra. Qed.
Lemma decoupe_n (tt:nat->R) t : tt 0%nat<=t -> (exists n, t<=tt n) -> exists l, tt l<=t<tt (S l) \/ t = tt l.
Proof. intros H0 [n Hn]. induction n as [|n IH]. exists 0%nat. right. lra. destruct (Rle_dec t (tt n)) as [q|q]. exact (IH q). destruct (Req_dec t (tt (S n))) as [e|e]. exists (S n). now right. exists n. left. lra. Qed.
Section Inf.
Variables (w:nat->v4)(ks:nat->nat)(TT:nat->R)(tm:R).
Hypotheses (t0m:0<tm)(HK:forall l, lt2 (ks l))(HT:forall l, tm<=TT l)(HV:forall l, vol tm (ks l) (w l) (w (S l)) (TT l))(Ca:crit (S6 (RR (w 0%nat)))).
Notation tf := (tt6 TT).
Theorem globale_i : exists G:R->etat, (forall A B, sol 1 G A B) /\ G 0 = S6 (w 0%nat) /\ (forall l, exists c s, c^2+s^2 = 1 /\ G (tf l) = rot c s (Pm ks l (S6 (w l)))) /\ (forall l t, tf l<t<tf (S l) -> aire (G t)<>0) /\
 (forall t, t<=0 -> exists y, G t = trv (rot (-1) 0 (pm 3 y)) /\ parti y (6+11/10*(-t))).
Proof. set (y0 := S6 (w 0%nat)). pose proof (tf0 TT tm t0m HT) as P0. pose proof (tfm TT tm t0m HT) as Pm_.
 assert (RF: forall n, (0<n)%nat -> exists f d, 0<d /\ sol 1 f (-d) (tf n+d) /\ f 0 = y0 /\ (forall l, (l<=n)%nat -> exists c s, c^2+s^2 = 1 /\ f (tf l) = rot c s (Pm ks l (S6 (w l)))) /\ (forall l t, (l<n)%nat -> tf l<t<tf (S l) -> aire (f t)<>0)) by (intros n Hn; exact (recolle_f w ks TT tm n t0m HK HT (fun l _ => HV l) Hn n (Nat.le_refl n))).
 pose proof (avant w ks TT tm 1 (fun l _ => HV l) Nat.lt_0_1 Ca) as AV. pose proof h10 as h0.
 assert (H: forall T, 0<T -> exists phi, sol 1 phi (-T) T /\ phi 0 = y0).
 { intros T T0. destruct (tt_grand TT tm t0m HT T) as [n [n0 Hn]]. destruct (RF n n0) as [f [d [d0 [Sf [F0 _]]]]]. destruct (AV T T0) as [b [gb [Sb [B0 _]]]]. set (e := Rmin d h1). assert (e0: 0<e /\ e<=d /\ e<=h1) by (unfold e; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]).
   exists (fun t => if Rle_dec t 0 then b t else f t). split. apply (colle_sol 1 b f 0 (-T) T e); try lra. eapply sol_inc; [| |exact Sb]; lra. eapply sol_inc; [| |exact Sf]; lra. rewrite B0. now rewrite F0. destruct (Rle_dec 0 0); [exact B0|lra]. }
 set (G := Gl y0). pose proof (Gl_sol y0 H) as SG. pose proof (Gl_0 y0 H) as GG. fold G in SG,GG.
 assert (UF: forall F A B, A<0<B -> sol 1 F A B -> F 0 = y0 -> forall t, A<t<B -> G t = F t). { intros F A B Hb SF E t Ht. apply (unicite G F A B 0); auto. congruence. }
 exists G. split. exact SG. split. exact GG.
 split. { intro l. destruct (RF (S l) ltac:(lia)) as [f [d [d0 [Sf [F0 [FL _]]]]]]. pose proof (P0 l). pose proof (Pm_ l (S l) ltac:(lia)). pose proof (P0 (S l)). rewrite (UF f (-d) (tf (S l)+d)) by (auto; lra). apply FL. lia. }
 split. { intros l t Ht. destruct (RF (S l) ltac:(lia)) as [f [d [d0 [Sf [F0 [_ NZ]]]]]]. pose proof (P0 l). pose proof (P0 (S l)). rewrite (UF f (-d) (tf (S l)+d)) by (auto; lra). apply (NZ l); auto; lia. }
 intros t Ht. destruct (AV (-t+1) ltac:(lra)) as [b [g [Sb [B0 Bt]]]]. destruct (Bt t ltac:(lra)) as [e1 e2]. exists (g (-t)). split; auto. rewrite <- e1. apply (UF b (-(-t+1)) h1); auto; lra. Qed.
End Inf.
Section Ch.
Variables (tm:R)(cA:v4->v4)(F:nat->lien).
Hypotheses (t0m:0<tm)(FB:forall i, bonl tm (F i))(F0:lg (F 0%nat) = rC cA)(FS:forall i, ld (F i) = lg (F (S i)))(HA:forall z, bx z -> crit (S6 (cA z))).
Definition af (l:Z) : lien := match l with Z0 => F 0%nat | Zpos p => F (Pos.to_nat p) | Zneg _ => dm2 tm cA end.
Lemma af_n i : af (Z.of_nat i) = F i. Proof. destruct i as [|i]. reflexivity. cbn [Z.of_nat af]. now rewrite SuccNat2Pos.id_succ. Qed.
Lemma af_c l : contr (lN (af l)). Proof. destruct l; cbn [af]; try apply FB. exact contr_0. Qed.
Notation nx := (fun l => l+1)%Z. Notation pv := (fun l => l-1)%Z.
Notation Sol := (solch Z nx (fun l => lN (af l))).
Lemma existe_i : exists z s, Sol z s. Proof. exact (chaine_c Z nx pv pnz' (fun l => lN (af l)) af_c). Qed.
Variables (ks:list nat)(z:Z->v4)(s:Z->R). Hypotheses (Tk:tous2 ks)(HS:Sol z s).
Definition wi (i:nat) : v4 := lg (F i) (z (Z.of_nat i)). Definition ki (i:nat) : nat := lk (F i). Definition Ti (i:nat) : R := lT (F i) (s (Z.of_nat i)).
Lemma vol_i i : vol tm (ki i) (wi i) (wi (S i)) (Ti i).
Proof. pose proof HS as [a b c]. unfold ki,Ti,wi. rewrite <- FS. replace (Z.of_nat (S i)) with (Z.of_nat i+1)%Z by lia. apply (FB i); auto. intro j. pose proof (c (Z.of_nat i) j) as C. cbv beta in C. rewrite af_n in C. exact C. Qed.
Lemma ki2 i : lt2 (ki i). Proof. apply (vol_i i). Qed. Lemma Ti1 i : tm<=Ti i. Proof. apply (vol_i i). Qed.
Lemma cri0 : crit (S6 (RR (wi 0))). Proof. unfold wi. rewrite F0,RR_rC'. apply HA,sw_bx,HS. Qed.
Definition kl (i:nat) : list nat := map (fun j => lk (F j)) (seq 0 i).
Lemma ki_deb i : deb6 ki i = kl i. Proof. induction i as [|i IH]. reflexivity. unfold kl in *. rewrite seq_S,map_app. cbn [deb6 map]. now rewrite IH. Qed.
Lemma kl_t i : tous2 (kl i). Proof. intros k H. apply in_map_iff in H. destruct H as [j [<- _]]. apply ki2. Qed.
Definition ei (i:nat) : nat := tiers3 (fs (im3 ks) (kl i)).
Notation tt := (tt6 Ti).
Theorem capture_i : exists (q:mouvement) (Q:R->etat), q = mv 1 Q /\ (forall A B, sol 1 Q A B) /\ (forall l, JJ (Q (tt l)) = JJ (S6 (wi l))) /\ (forall t, ene (Q t) = -1) /\ solution_globale 1 1 1 q /\ tt 0%nat = 0 /\ (forall i, tt i<tt (S i)) /\
 (forall i, type (ei i) q (tt i)) /\ (forall t j, 0<=t -> type j q t -> exists i, tt i = t /\ ei i = j) /\ s_arrive q (deux3 (fs (im3 ks) [3%nat])) 0.
Proof. destruct (globale_i wi ki Ti tm t0m ki2 Ti1 vol_i cri0) as [G [G1 [G2 [G3 [G4 G7]]]]]. pose proof Ti1 as T1. assert (Bo: forall t, bon (G t)) by (intro t; apply (G1 (t-1) (t+1)); lra). set (Q := fun t => act ks (G t)). assert (QS: forall A B, sol 1 Q A B) by (intros A B; exact (act_sol ks _ _ _ (G1 A B))).
 assert (Qb: forall t, bon (Q t)) by (intro t; apply act_bon,Bo). exists (mv 1 Q),Q. assert (Sw: forall l, sain (wi l)) by (intro l; apply (vol_i l)).
 assert (E1: forall l, exists c a, c^2+a^2 = 1 /\ Q (tt l) = rot c a (act (ks++kl l) (S6 (wi l)))). { intro l. destruct (G3 l) as [c [a [cs E]]]. exists c,a. split; auto. unfold Q. rewrite E,Pm_act,ki_deb,act_rot,act_app. reflexivity. }
 assert (TL: forall l, tous2 (ks++kl l)) by (intros l x Hx; apply in_app_or in Hx; destruct Hx as [Hx|Hx]; [now apply Tk|now apply (kl_t l)]).
 assert (ty: forall l, typ (ei l) (Q (tt l))). { intro l. destruct (E1 l) as [c [a [cs E]]]. rewrite E. apply typ_rot; auto. destruct (Sw l) as [w1 [w2 w3]]. unfold ei. rewrite <- im3_app by (auto using kl_t). change (tiers3 (im3 (ks++kl l))) with (im (ks++kl l) 3). apply act_typ. apply TL. apply bon_S6; auto. now apply typ_S6. }
 destruct (Sw 0%nat) as [w1 [w2 w3]]. assert (En: forall t, ene (Q t) = -1). { intro t. pose proof (Rabs_pos t). pose proof (Rle_abs t). pose proof (Rle_abs (-t)). rewrite Rabs_Ropp in *. destruct (cons Q (-(Rabs t+1)) (Rabs t+1) (QS _ _) t 0) as [_ c2]; [lra|lra|]. rewrite c2. unfold Q. rewrite act_ene,G2 by apply Bo. now apply ene_S6. }
 split. reflexivity. split. exact QS. split. { intro l. destruct (E1 l) as [c [a [cs E]]]. now rewrite E,JJ_rot,JJ_act. } split. exact En.
 split. { apply globale_mv. exact QS. unfold Q. rewrite act_mom,G2 by apply Bo. apply mom_S6. apply En. }
 split. reflexivity. split. { intro i. change (tt (S i)) with (tt i+Ti i). pose proof (T1 i). lra. }
 split. { intro i. apply type_typ. lra. apply Qb. apply ty. }
 split. { intros t j Ht Hj. apply type_typ in Hj; [|lra|apply Qb]. assert (A: aire (G t) = 0) by (apply (act_aire ks); auto; apply Hj). destruct (tt_grand Ti tm t0m T1 t) as [n [_ Hn]]. destruct (decoupe_n tt t Ht (ex_intro _ n Hn)) as [l L].
   assert (E: tt l = t). { destruct L as [[a b]|b]; [|now symmetry]. destruct (Req_dec (tt l) t) as [e|e]; auto. exfalso. apply (G4 l t); auto. lra. } exists l. split. exact E. apply (typ_unique (Q t)); auto. rewrite <- E. apply ty. }
 intros t Ht. destruct (G7 t Ht) as [y [e1 e2]]. replace (0-t) with (-t) by ring. apply loin_dist; [|apply Qb]. assert (E: Q t = trv (rot (-1) 0 (act (ks++[3%nat]) y))) by (unfold Q; rewrite e1,<- trv_act,act_rot,act_app; reflexivity). rewrite E. apply loin_trv.
 assert (T3: tous2 (ks++[3%nat])) by (intros x Hx; apply in_app_or in Hx; destruct Hx as [Hx|[<-|[]]]; [now apply Tk|right; now right]). assert (E3: fs (im3 ks) [3%nat] = im3 (ks++[3%nat])) by (symmetry; apply im3_app; [exact Tk|intros x [<-|[]]; right; now right]). rewrite E3. unfold im3,deux3. apply loin_act; auto. ring. lra. Qed.
End Ch.
(* a partir d'un certain rang, des boites et des durees bornees : le mouvement reste borne *)
Lemma bornee_i Q (tt:nat->R) (N:nat) C0 TM : (forall A B, sol 1 Q A B) -> (forall t, ene (Q t) = -1) -> tt 0%nat = 0 -> (forall l, tt l<tt (S l)) -> (forall t, exists n, t<=tt n) -> 0<=TM -> (forall l, (N<=l)%nat -> JJ (Q (tt l))<=C0 /\ tt (S l)-tt l<=TM) ->
 exists M, forall t, 0<=t -> borne_par M (mv 1 Q) t.
Proof. intros SQ En t0 inc gr T0 HB. assert (mon: forall i j, (i<=j)%nat -> tt i<=tt j) by (induction 1 as [|j _ IH]; [lra|pose proof (inc j); lra]).
 assert (A: forall n, exists C, forall t, 0<=t<=tt n -> JJ (Q t)<=C). { induction n as [|n [C IH]]. exists (JJ (Q 0)). intros t Ht. replace t with 0 by lra. lra.
   exists (Rmax C (Rmax (JJ (Q (tt n))) (JJ (Q (tt (S n))))+6*(tt (S n)-tt n)^2)). intros t Ht. destruct (Rle_dec t (tt n)) as [q|q]. eapply Rle_trans; [apply IH; lra|apply Rmax_l]. eapply Rle_trans; [apply (bosse Q (tt n) (tt (S n)) t SQ En); lra|apply Rmax_r]. }
 destruct (A N) as [C HC]. exists (2*(1+Rmax C (C0+6*TM^2))). intros t Ht. apply borne_mv. destruct (Rle_dec t (tt N)) as [q|q]. eapply Rle_trans; [apply HC; lra|apply Rmax_l]. eapply Rle_trans; [|apply Rmax_r].
 destruct (decoupe_n tt t ltac:(lra) (gr t)) as [l L]. assert (NL: (N<=l)%nat). { destruct (Nat.le_gt_cases N l) as [h|h]; auto. exfalso. destruct L as [[a b]|b]. pose proof (mon (S l) N h). lra. pose proof (mon l N ltac:(lia)). lra. }
 destruct (HB l NL) as [b1 b2]. destruct L as [[a b]|b].
 - pose proof (HB (S l) ltac:(lia)) as [b3 _]. eapply Rle_trans. apply (bosse Q (tt l) (tt (S l)) t SQ En). lra. apply Rplus_le_compat. now apply Rmax_lub. apply Rmult_le_compat_l. lra. apply pow_incr. pose proof (inc l). lra.
 - rewrite b. assert (0<=TM^2) by apply pow2_ge_0. lra. Qed.
