(* Du premier au dernier instant : une chute renversee, une suite finie de vols, une chute. Liste exacte des alignements. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Sorted FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Miroir10 Boucle10 Reseau10 Frein13.
Require Import Queue ChaineG.
Import ListNotations. Open Scope R_scope.
Definition liste (G:R->etat) (Tf:R) (L:list (R*nat)) := StronglySorted av L /\ (forall u, In u L -> 0<=fst u<Tf /\ typ (snd u) (G (fst u)) /\ daire (G (fst u))<>0) /\ forall t, 0<=t<Tf -> aire (G t) = 0 -> In t (map fst L).
Definition perm (k:nat) (p:pa) : pa := match k with 1%nat => match p with A3 => A3 | A2 => A1 | A1 => A2 end | 2%nat => match p with A3 => A2 | A2 => A3 | A1 => A1 end | 3%nat => match p with A3 => A1 | A2 => A2 | A1 => A3 end | _ => p end.
Lemma pm_CG k y p : pm k y p CG = y (perm k p) CG. Proof. destruct k as [|[|[|[|k]]]]; destruct p; reflexivity. Qed.
Lemma act_CG ks : exists f:pa->pa, forall y p, act ks y p CG = y (f p) CG.
Proof. induction ks as [|k r [f F]]. exists (fun p => p). reflexivity. exists (fun p => f (perm k p)). intros y p. cbn [act]. now rewrite pm_CG,F. Qed.
Lemma pas6_123 k : lt2 k -> pas6 (1,2,3)%nat k = map3 (tau k) (1,2,3)%nat. Proof. intros [->|[->| ->]]; reflexivity. Qed.
Inductive sv (tm:R) : v4 -> list nat -> v4 -> Prop := sv0 : forall w, sv tm w [] w | svS : forall k ks w w1 w' T, vol tm k w w1 T -> sv tm w1 ks w' -> sv tm w (k::ks) w'.
Definition tombe (w:v4) (F:R->etat) (Ti dl:R) := 0<dl /\ 0<Ti /\ sol 1 F (-dl) Ti /\ F 0 = S6 w /\ (forall t, 0<t<Ti -> aire (F t)<>0) /\ chute F Ti.
Lemma remonte tm w ks w' : sv tm w ks w' -> sain w' -> (exists F Ti dl, tombe w' F Ti dl) -> sain w /\ exists G Tf d L, 0<d /\ 0<Tf /\ sol 1 G (-d) Tf /\ G 0 = S6 w /\ liste G Tf L /\ map snd L = 3%nat::lets (1,2,3)%nat ks /\ chute G Tf.
Proof. intros H Sw' HF. induction H as [w|k ks w w1 w' T V H IH].
 - split; auto. destruct HF as [F [Ti [dl [d0 [T0 [SF [F0 [NZ C]]]]]]]]. exists F,Ti,dl,[(0,3%nat)]. split; auto. split; auto. split; auto. split; auto. split; [|split; [reflexivity|exact C]].
   split. repeat constructor. split. + intros u [<-|[]]. cbn [fst snd]. split. lra. rewrite F0. split. apply typ_S6; apply Sw'. pose proof (daire_S6 w Sw'). lra. + intros t Ht A. left. cbn [fst]. destruct (Req_dec t 0) as [->|n]; auto. exfalso. apply (NZ t); auto. lra.
 - destruct (IH Sw' HF) as [Sw1 [G' [Tf' [d' [L' [dp' [T0' [SG [G0 [[SS [IL ZL]] [ML C]]]]]]]]]]]. destruct V as [Hk [Sw [_ [_ [T0 [f [d [c [s [d0 [Sf [F0 [cs [FT NZ]]]]]]]]]]]]]]. split; auto.
   set (g' := fun t => rot c s (pm k (G' (t-T)))). assert (Sg': sol 1 g' (T-d') (T+Tf')). { apply sol_rot; auto. apply (sol_pm k (fun t => G' (t-T))). pose proof (sol_dec 1 G' _ _ T SG) as Q. eapply sol_inc; [| |exact Q]; lra. }
   set (r := Rmin d d'). assert (R0: 0<r /\ r<=d /\ r<=d') by (unfold r; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]).
   set (G := fun t => if Rle_dec t T then f t else g' t). assert (EG: forall t, T<=t -> G t = g' t). { intros t Ht. unfold G. destruct (Rle_dec t T); auto. replace t with T by lra. unfold g'. replace (T-T) with 0 by ring. now rewrite G0,FT. }
   assert (EF: forall t, t<=T -> G t = f t). { intros t Ht. unfold G. destruct (Rle_dec t T); auto. lra. }
   exists G,(T+Tf'),d,((0,3%nat)::map (fun u => (fst u+T,tau k (snd u))) L'). split; auto. split. lra. split. { apply (colle_sol 1 f g' T (-d) (T+Tf') r); try lra. eapply sol_inc; [| |exact Sf]; lra. eapply sol_inc; [| |exact Sg']; lra. unfold g'. replace (T-T) with 0 by ring. now rewrite G0,FT. }
   split. rewrite EF by lra. exact F0. assert (BG: forall t, 0<=t<Tf' -> bon (G' t)) by (intros t Ht; apply (SG t); lra). split; [|split].
   + split; [|split].
     * constructor. change (fun u:R*nat => (fst u+T,tau k (snd u))) with (fun u => (fun v => (fst v+T,tau k (snd v))) u). clear -SS. induction SS as [|u L H IH F]; cbn [map]; constructor; auto. apply Forall_map. eapply Forall_impl; [|exact F]. intros v Hv. unfold av in *; cbn [fst]. lra.
       apply Forall_forall. intros v Hv. apply in_map_iff in Hv. destruct Hv as [u [<- Hu]]. destruct (IL u Hu) as [a _]. unfold av; cbn [fst]. lra.
     * intros u [<-|Hu]. { cbn [fst snd]. split. lra. rewrite EF,F0 by lra. split. apply typ_S6; apply Sw. pose proof (daire_S6 w Sw). lra. }
       apply in_map_iff in Hu. destruct Hu as [v [<- Hv]]. destruct (IL v Hv) as [a [b e]]. cbn [fst snd]. split. lra. rewrite EG by lra. unfold g'. replace (fst v+T-T) with (fst v) by ring. pose proof (BG (fst v) a) as Bv. split. apply typ_rot; auto. now apply typ_pm. rewrite daire_rot,daire_pm by auto. lra.
     * intros t Ht A. cbn [map fst]. destruct (Rlt_le_dec t T) as [q|q]. { left. destruct (Req_dec t 0) as [->|n]; auto. exfalso. rewrite EF in A by lra. apply (NZ t); auto. lra. }
       right. rewrite EG in A by lra. unfold g' in A. pose proof (BG (t-T) ltac:(lra)) as Bv. rewrite aire_rot,aire_pm in A by auto. pose proof (ZL (t-T) ltac:(lra) ltac:(lra)) as I. apply in_map_iff in I. destruct I as [v [e Hv]]. rewrite map_map. apply in_map_iff. exists v. cbn [fst]. split; auto. lra.
   + cbn [map snd]. rewrite map_map. cbn [snd]. rewrite <- (map_map snd (tau k)),ML. cbn [map lets]. rewrite (pas6_123 k Hk),(proj1 (lets_map3 (tau k) ks _)). reflexivity.
   + intros e He. destruct (C e He) as [eta [e0 K]]. exists (Rmin eta Tf'). split. now apply Rmin_pos. pose proof (Rmin_l eta Tf'). pose proof (Rmin_r eta Tf'). intros t Ht Ht' p q. rewrite EG by lra. unfold g'. cbn [rot]. rewrite !pm_CG. apply K; lra. Qed.
(* les deux bouts *)
Definition chuteG (F:R->etat) := forall e, 0<e -> exists eta, 0<eta /\ forall t, 0<t<eta -> forall p q, /F t p CG<e /\ Rabs (F t p CG/F t q CG-1)<e.
Definition chuteD (F:R->etat) (T:R) := forall e, 0<e -> exists eta, 0<eta /\ forall t, T-eta<t<T -> forall p q, /F t p CG<e /\ Rabs (F t p CG/F t q CG-1)<e.
Definition listeO (G:R->etat) (T:R) (L:list (R*nat)) := StronglySorted av L /\ (forall u, In u L -> 0<fst u<T /\ typ (snd u) (G (fst u)) /\ daire (G (fst u))<>0) /\ forall t, 0<t<T -> aire (G t) = 0 -> In t (map fst L).
Theorem deux_bouts tm w0 ks w' : sv tm (RR w0) ks w' -> sain w0 -> sain w' -> (exists F Ti dl, tombe w0 F Ti dl) -> (exists F Ti dl, tombe w' F Ti dl) ->
 exists Q T L, 0<T /\ sol 1 Q 0 T /\ (forall t, 0<t<T -> mom (Q t) = 0 /\ ene (Q t) = -1) /\ listeO Q T L /\ map snd L = 3%nat::lets (1,2,3)%nat ks /\ chuteG Q /\ chuteD Q T.
Proof. intros H Sw0 Sw' [Fl [TL [dl [d0 [T0 [SF [F0 [NZ C]]]]]]]] HR. destruct (remonte tm _ _ _ H Sw' HR) as [Sw [G [Tf [d [L [dp [Tf0 [SG [G0 [[SS [IL ZL]] [ML CG_]]]]]]]]]]].
 pose proof (sol_ren Fl _ _ SF) as SH. rewrite Ropp_involutive in SH. set (h := fun t => ren (Fl (-t))) in *. assert (h0: h 0 = S6 (RR w0)). { unfold h. rewrite Ropp_0,F0. apply ren_S6; apply Sw0. }
 set (r := Rmin d dl). assert (R0: 0<r /\ r<=d /\ r<=dl) by (unfold r; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]).
 set (P := fun t => if Rle_dec t 0 then h t else G t). assert (E1: forall t, 0<=t -> P t = G t). { intros t Ht. unfold P. destruct (Rle_dec t 0); auto. replace t with 0 by lra. now rewrite h0,G0. } assert (E2: forall t, t<=0 -> P t = h t). { intros t Ht. unfold P. destruct (Rle_dec t 0); auto. lra. }
 assert (SP: sol 1 P (-TL) Tf). { apply (colle_sol 1 h G 0 (-TL) Tf r); try lra. eapply sol_inc; [| |exact SH]; lra. eapply sol_inc; [| |exact SG]; lra. now rewrite h0,G0. }
 exists (fun t => P (t-TL)),(TL+Tf),(map (fun u => (fst u+TL,snd u)) L). assert (SQ: sol 1 (fun t => P (t-TL)) 0 (TL+Tf)). { pose proof (sol_dec 1 P _ _ TL SP) as Q. eapply sol_inc; [| |exact Q]; lra. }
 split. lra. split; auto. split. { intros t Ht. destruct (cons _ _ _ SQ t TL ltac:(lra) ltac:(lra)) as [a b]. cbv beta in a,b. rewrite a,b. replace (TL-TL) with 0 by ring. rewrite E1,G0 by lra. split. apply mom_S6. apply ene_S6; apply Sw. }
 split; [|split; [|split]].
 - split; [|split].
   + clear -SS. induction SS as [|u L H IH F]; cbn [map]; constructor; auto. apply Forall_map. eapply Forall_impl; [|exact F]. intros v Hv. unfold av in *; cbn [fst]. lra.
   + intros u Hu. apply in_map_iff in Hu. destruct Hu as [v [<- Hv]]. destruct (IL v Hv) as [a [b e]]. cbn [fst snd]. split. lra. replace (fst v+TL-TL) with (fst v) by ring. rewrite E1 by lra. auto.
   + intros t Ht A. rewrite map_map. cbn [fst]. destruct (Rlt_le_dec t TL) as [q|q]. { exfalso. rewrite E2 in A by lra. unfold h in A. rewrite aire_ren in A by (apply (SF (-(t-TL))); lra). apply (NZ (-(t-TL)) ltac:(lra)). lra. }
     rewrite E1 in A by lra. pose proof (ZL (t-TL) ltac:(lra) A) as I. apply in_map_iff in I. destruct I as [v [e Hv]]. apply in_map_iff. exists v. split; auto. lra.
 - rewrite map_map. exact ML.
 - intros e He. destruct (C e He) as [eta [e0 K]]. exists (Rmin eta TL). split. now apply Rmin_pos. pose proof (Rmin_l eta TL). pose proof (Rmin_r eta TL). intros t Ht p q. rewrite E2 by lra. unfold h.
   assert (ER: forall p, ren (Fl (-(t-TL))) p CG = Fl (-(t-TL)) (perm 3 p) CG) by (intros [| |]; reflexivity). rewrite !ER. apply K; lra.
 - intros e He. destruct (CG_ e He) as [eta [e0 K]]. exists (Rmin eta Tf). split. now apply Rmin_pos. pose proof (Rmin_l eta Tf). pose proof (Rmin_r eta Tf). intros t Ht p q. rewrite E1 by lra. apply K; lra. Qed.
