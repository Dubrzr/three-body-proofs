(* Theoreme pour un lien, puis avec l'astre gare, puis avec les bras. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 LienOk3 Controle ControleOk ControleOk2 Phys Passage.
Import ListNotations. Open Scope R_scope.
Definition defaut (G:list (list BigZ.t)) (F':repere) (y:list R) (xi:nat->R) (i:nat) := spg (nth i G []) (fun r => nth (3+r) y 0-pt F' xi r)/IZR (2^20).
(* f x : mouvement qui part du point x du repere F ; T : duree ; F' : repere d'arrivee.
   Le couple (x0,x1 ; xi2,xi3) se deduit de (xi0,xi1 ; x2,x3) par une application qui contracte dans le rapport 63/64. *)
Definition Passage (kb:BigZ.t) (I:bool) (W:BigZ.t) (T:R) (F F':repere) (G:list (list BigZ.t)) (f:(nat->R)->R->list R) : Prop :=
 (forall x, boite kb 4 x -> (forall r, (r<4)%nat -> nth (3+r) (f x 0) 0 = pt F x r) /\ exists dl, 0<dl /\ forall t, -dl<t<T+dl -> newton I (vr W) (f x) t) /\
 (forall i x xi, (i<4)%nat -> boite kb 4 x -> boite kb 4 xi -> Rabs (pi_ i x xi-defaut G F' (f x T) xi i)<=63/64*rho kb) /\
 (forall i x x' xi xi' M, (i<4)%nat -> boite kb 4 x -> boite kb 4 x' -> (forall k, (k<4)%nat -> Rabs (x k-x' k)<=M) -> (forall k, (k<4)%nat -> Rabs (xi k-xi' k)<=M) -> Rabs ((pi_ i x xi-defaut G F' (f x T) xi i)-(pi_ i x' xi'-defaut G F' (f x' T) xi' i))<=63/64*M) /\
 (forall y xi, (forall i, (i<4)%nat -> defaut G F' y xi i = 0) -> forall r, (r<4)%nat -> nth (3+r) y 0 = pt F' xi r).
Lemma etat0v I w F x : etat0 I w F x = etatv I w (pt F x 0) (pt F x 1) (pt F x 2) (pt F x 3). Proof. reflexivity. Qed.
Definition pasok kb I (l:list (pas_t*(etat_t->etat_t->bool))) (e0:etat_t) (f:(nat->R)->R->list R) := forall k, (k<length l)%nat -> forall t, tps l k<=t<=tps l (S k) ->
 exists ek tb, nth k (etats P Sc kb (carte I) outs (map fst l) e0) (e0,e0) = (ek,tb) /\ snd (nth k l dft) ek tb = true /\ inv P Sc kb outs 4 (fun x => f x (tps l k)) ek /\ encad P Sc kb outs 4 (fun x => f x t) tb /\ forall x, f x t = Y (carte I) outs (hp (fst (nth k l dft))) (f x (tps l k)) ((t-tps l k)/hp (fst (nth k l dft))).
Section Un.
Variables (kb:BigZ.t) (I:bool) (W:BigZ.t) (q0:pas_t*(etat_t->etat_t->bool)) (l:list (pas_t*(etat_t->etat_t->bool))) (F F':repere) (G:list (list BigZ.t)).
Hypotheses (HK:(0<=zz kb)%Z)(BF:bienb F = true)(BF':bienb F' = true)(DG:detb G = true)(OK:lien kb I W (q0::l) F F' G = true).
Theorem passage0 : exists f, Passage kb I W (tps (q0::l) (length (q0::l))) F F' G f /\ (forall x t, length (f x t) = 9%nat) /\ (forall x, f x 0 = etat0 I (vr W) F x) /\ pasok kb I (q0::l) (snd (depart kb I W F)) f /\
 inv P Sc kb outs 4 (fun x => f x (tps (q0::l) (length (q0::l)))) (snd (route P Sc kb (carte I) outs (q0::l) true (snd (depart kb I W F)))).
Proof. pose proof OK as O. unfold lien in O. pose proof (depart_ok kb HK I W F BF) as D. destruct (depart kb I W F) as [o e] eqn:ED. cbn [fst snd] in D. destruct (route P Sc kb (carte I) outs (q0::l) o e) as [o' e'] eqn:ER. apply andb_prop in O. destruct O as [-> B].
 assert (o = true). { destruct o; auto. pose proof (route_false P Sc kb (carte I) outs (q0::l) e) as RF. rewrite ER in RF. discriminate. } subst o. specialize (D eq_refl). assert (ER1: fst (route P Sc kb (carte I) outs (q0::l) true e) = true) by now rewrite ER. pose proof (f_equal snd ER) as ER2. cbn [snd] in ER2.
 destruct (route_ok P Sc kb HS HP HK (carte I) outs (carte_wf I) 4 l q0 _ e D ER1) as [f [F1 [F0 [F2 [F3 F4]]]]]. rewrite ER2 in F3. set (T:=tps (q0::l) (length (q0::l))) in *.
 assert (LI: forall i, (i<4)%nat -> ligne kb (eC e') (eS e') F' i (nth i G []) = true). { unfold bilan in B. apply andb_prop in B. destruct B as [B B3]. apply andb_prop in B. destruct B as [B B2]. apply andb_prop in B. destruct B as [B0 B1]. intros i Hi. destruct i as [|[|[|[|i]]]]; auto; lia. }
 exists f. split; [|split; [exact F0|split; [exact F1|split; [cbn [snd]; exact F4|cbn [snd]; rewrite ER; cbn [snd]; exact F3]]]].
 split; [|split; [|split]].
 - intros x Bx. split. intros r Hr. rewrite F1. destruct r as [|[|[|[|r]]]]; try reflexivity; lia. destruct (F2 x Bx) as [dl [D0 D1]]. exists dl. split; auto. intros t Ht.
   assert (T0: 0<=T) by (apply (tps_pos P Sc kb HS HP HK (carte I) outs (carte_wf I) 4 (q0::l) _ e D ER1)). 
   (* les lourdes ne sont pas touchees au depart *)
   assert (PP: 0<(pt F x 0-aa I (vr W))^2+pt F x 1^2 /\ 0<(pt F x 0+aa I (vr W))^2+pt F x 1^2).
   { pose proof (f_equal fst ED) as O1. cbn [fst] in O1. destruct (bien_ok F BF) as (L1&L2&L3). change (okg (plus Sc (gr kb F 0) (opp (ab I W))) (gr kb F 1) && okg (plus Sc (gr kb F 0) (ab I W)) (gr kb F 1) && okg (plus Sc (ex (cC F 0)) (opp (ab I W))) (ex (cC F 1)) && okg (plus Sc (ex (cC F 0)) (ab I W)) (ex (cC F 1)) = true) in O1.
     apply andb_prop in O1. destruct O1 as [O1 _]. apply andb_prop in O1. destruct O1 as [O1 _]. apply andb_prop in O1. destruct O1 as [A1 A2]. pose proof (ab_ok I W) as HA. pose proof (gr_ok kb HK F x 0 L2 Bx) as G0. pose proof (gr_ok kb HK F x 1 L2 Bx) as G1. split. eapply gb_ok; [|exact G1|exact A1]. now apply moins_ok. eapply gb_ok; [|exact G1|exact A2]. now apply (plus_ok P Sc HS HP). }
   destruct PP as [P1 P2]. apply (newton_ok I (vr W) (f x) (-dl) (T+dl) (pt F x 0) (pt F x 1) (pt F x 2) (pt F x 3)); auto. lra.
 - intros i x xi Hi Bx Bxi. exact (bil_reste kb HK (fun x => f x T) e' F' (nth i G []) i F3 BF' Hi (LI i Hi) x xi Bx Bxi).
 - intros i x x' xi xi' M Hi Bx Bx' H1 H2. exact (bil_contracte kb HK (fun x => f x T) e' F' (nth i G []) i F3 BF' Hi (LI i Hi) x x' xi xi' M Bx Bx' H1 H2).
 - intros y xi H r Hr. pose proof (detb_ok G (fun r => nth (3+r) y 0-pt F' xi r) DG) as K. assert (E: nth (3+r) y 0-pt F' xi r = 0). { apply (K); auto. intros i Hi. specialize (H i Hi). unfold defaut in H. assert (0<IZR (2^20)) by (apply IZR_lt; lia). unfold Rdiv in H. apply Rmult_integral in H. destruct H as [H|H]; auto. exfalso. pose proof (Rinv_0_lt_compat _ H0). lra. } lra. Qed.
Theorem passage : exists f, Passage kb I W (tps (q0::l) (length (q0::l))) F F' G f /\ (forall x t, length (f x t) = 9%nat) /\ (forall x, f x 0 = etat0 I (vr W) F x) /\ pasok kb I (q0::l) (snd (depart kb I W F)) f.
Proof. destruct passage0 as [f (A&B&C&D&_)]. exists f. auto. Qed.
End Un.
