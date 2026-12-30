(* L'astre gare, suivi sur les memes pas ; relation de position a chaque instant. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 Controle ControleOk.
Import ListNotations. Open Scope R_scope.
Definition etatv (I:bool) (w X Y U V:R) := [w;ee w;aa I w;X;Y;U;V;rr (X-aa I w) Y;rr (X+aa I w) Y].
Definition voisin (c:list BigZ.t) (X Y U V:R) := Rabs (X-vr (nth 0 c 0%bigZ))<=/2^36 /\ Rabs (Y-vr (nth 1 c 0%bigZ))<=/2^36 /\ Rabs (U-vr (nth 2 c 0%bigZ))<=/2^36 /\ Rabs (V-vr (nth 3 c 0%bigZ))<=/2^36.
Lemma vois1 X m : Rabs (X-vr m)<=/2^36 -> inb X (mk Sc m (BigZ.shiftl 1 (P-36))).
Proof. intro H. apply (mk_ok P Sc HS HP). fold u56. pose proof u0 as U. assert (E: IZR (zz m) = vr m*u56) by (unfold vr; field; lra). rewrite E. replace (X*u56-vr m*u56) with ((X-vr m)*u56) by ring. rewrite Rabs_mult,(Rabs_right u56) by lra. replace (IZR (zz (BigZ.shiftl 1 (P-36)))) with (/2^36*u56). apply Rmult_le_compat_r; lra.
 rewrite u56E. unfold UN. replace (IZR (zz (BigZ.shiftl 1 P))) with (2^36*IZR (zz (BigZ.shiftl 1 (P-36)))). field. rewrite pow_IZR,<- mult_IZR. f_equal. Qed.
Lemma boite0_ok I W c X Y U V : voisin c X Y U V -> fst (boite0 I W c) = true -> Forall2 inb (etatv I (vr W) X Y U V) (snd (boite0 I W c)).
Proof. intros (H0&H1&H2&H3) O. unfold boite0 in *. cbn [fst snd] in *. apply andb_prop in O. destruct O as [O1 O2]. pose proof (ab_ok I W) as HA. pose proof (vois1 _ _ H0) as A0. pose proof (vois1 _ _ H1) as A1. pose proof (vois1 _ _ H2) as A2. pose proof (vois1 _ _ H3) as A3.
 unfold etatv. repeat (apply Forall2_cons; [first [apply ex_ok|apply eb_ok|exact HA|exact A0|exact A1|exact A2|exact A3|idtac]|]); try apply Forall2_nil; apply gb_ok; auto. now apply moins_ok. now apply (plus_ok P Sc HS HP). Qed.
Notation etats0 I := (etats P Sc 0 (carte I) outs).
Notation route0 I := (route P Sc 0 (carte I) outs).
Lemma etape_vide I p C : eS (snd (fst (etape P Sc 0 (carte I) outs p (Et C [])))) = [].
Proof. destruct p as [a b N iM iD]. unfold etape. destruct (jet P Sc a b (carte I) outs N _) as [V W]. reflexivity. Qed.
Definition libre (l:list pas_t) : list (pas_t*(etat_t->etat_t->bool)) := map (fun p => (p,fun _ _ => true)) l.
Lemma gare_ok I l : forall ok C, let r := gare I l ok C in fst (route0 I (libre l) ok (Et C [])) = fst r /\ snd r = map (fun s => (eC (fst s),eC (snd s))) (etats0 I l (Et C [])).
Proof. induction l as [|p l IH]; intros ok C; cbn [gare libre map route etats]. now split. pose proof (etape_vide I p C) as V. destruct (etape P Sc 0 (carte I) outs p (Et C [])) as [[o e'] t] eqn:E. cbn [fst snd] in V. destruct e' as [C' S']. cbn [eS] in V. subst S'. cbn [eC].
 specialize (IH (ok && o)%bool C'). cbv zeta in IH. destruct (gare I l (ok && o) C') as [ok' L]. cbn [fst snd] in *. destruct IH as [I1 I2]. split. fold (libre l). rewrite Bool.andb_true_r. exact I1. cbn [map fst snd eC]. now rewrite I2. Qed.
Fixpoint tpsp (l:list pas_t) (k:nat) : R := match l,k with p::l,S k => hp p+tpsp l k | _,_ => 0 end.
Lemma tps_p l : forall k, tps l k = tpsp (map fst l) k. Proof. induction l as [|q l IH]; intros [|k]; cbn [tps tpsp map]; auto. now rewrite IH. Qed.
Lemma libre_fst l : map fst (libre l) = l. Proof. unfold libre. rewrite map_map. apply map_id. Qed.
Lemma etats_len kb Q l : forall e, length (etats P Sc kb Q outs l e) = length l. Proof. induction l as [|p l IH]; intro e; cbn [etats]; auto. destruct (etape P Sc kb Q outs p e) as [[? ?] ?]. cbn [length]. now rewrite IH. Qed.
(* la solution issue d'un etat voisin de l'astre gare *)
Theorem gare_sol I l p0 W c X1 Y1 U1 V1 : voisin c X1 Y1 U1 V1 -> fst (boite0 I W c) = true -> fst (gare I (p0::l) true (snd (boite0 I W c))) = true ->
 exists g, g 0 = etatv I (vr W) X1 Y1 U1 V1 /\ (forall t, length (g t) = 9%nat) /\ (exists dl, 0<dl /\ sol (carte I) outs g (-dl) (tpsp (p0::l) (length (p0::l))+dl)) /\
 forall k, (k<length (p0::l))%nat -> forall t, tpsp (p0::l) k<=t<=tpsp (p0::l) (S k) -> let K := nth k (snd (gare I (p0::l) true (snd (boite0 I W c)))) ([],[]) in
 length (g (tpsp (p0::l) k)) = 9%nat /\ Forall2 inb (g (tpsp (p0::l) k)) (fst K) /\ Forall2 inb (g t) (snd K) /\ g t = Y (carte I) outs (hp (nth k (p0::l) p0)) (g (tpsp (p0::l) k)) ((t-tpsp (p0::l) k)/hp (nth k (p0::l) p0)).
Proof. intros HV O G. pose proof (boite0_ok I W c X1 Y1 U1 V1 HV O) as B. set (C:=snd (boite0 I W c)) in *. destruct (gare_ok I (p0::l) true C) as [G1 G2]. rewrite G in G1.
 assert (IV: inv P Sc 0 outs 0 (fun _ => etatv I (vr W) X1 Y1 U1 V1) (Et C [])) by (split; [reflexivity|split; [reflexivity|split; [exact B|split; [reflexivity|intros j Hj; lia]]]]).
 change (libre (p0::l)) with ((p0,fun _ _:etat_t => true)::libre l) in G1. destruct (route_ok P Sc 0 HS HP (Z.le_refl _) (carte I) outs (carte_wf I) 0 (libre l) (p0,fun _ _ => true) _ _ IV G1) as [f [F1 [F0 [F2 [_ F4]]]]].
 change ((p0,fun _ _:etat_t => true)::libre l) with (libre (p0::l)) in *. set (x0:=fun _:nat => 0). assert (B0: boite 0 0 x0) by (intros j Hj; lia). exists (f x0). split; [apply F1|]. split; [intro t; apply F0|]. assert (LE: length (libre (p0::l)) = length (p0::l)) by (unfold libre; apply map_length). split.
 - destruct (F2 x0 B0) as [dl [D1 D2]]. exists dl. split; auto. rewrite tps_p,libre_fst,LE in D2. exact D2.
 - intros k Hk t Ht. rewrite LE in F4. destruct (F4 k Hk t) as [ek [tb [T1 [_ [T3 [T4 T5]]]]]]. rewrite !tps_p,libre_fst. exact Ht. rewrite tps_p,!libre_fst in *. cbv zeta. rewrite G2. rewrite (nth_indep _ ([],[]) ((fun s => (eC (fst s),eC (snd s))) (Et C [],Et C []))) by (rewrite map_length,etats_len; exact Hk). rewrite (map_nth (fun s => (eC (fst s),eC (snd s))) (etats0 I (p0::l) (Et C []))). rewrite T1. cbn [fst snd].
   destruct T3 as (L1&L2&L3&_). split; [apply L1|]. split. { rewrite (L2 x0 (fun _ => 0)) by (intros j Hj; lia). exact L3. } split. now apply T4. rewrite T5. assert (N: fst (nth k (libre (p0::l)) dft) = nth k (p0::l) p0). { rewrite <- (map_nth fst). rewrite libre_fst. apply nth_indep. exact Hk. } now rewrite N. Qed.
