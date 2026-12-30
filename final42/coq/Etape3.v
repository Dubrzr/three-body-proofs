(* Un pas, puis une suite de pas : la famille des solutions, encadree a chaque instant. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot. From Coq Require Import FunctionalExtensionality.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Etape Etape2.
Import ListNotations. Open Scope R_scope.
Lemma colle (f g:R->R) b l : f b = g b -> is_derive f b l -> is_derive g b l -> is_derive (fun t => if Rle_dec t b then f t else g t) b l.
Proof. intros E H K. apply is_derive_Reals in H. apply is_derive_Reals in K. apply is_derive_Reals. intros eps He. destruct (H eps He) as [d1 H1]. destruct (K eps He) as [d2 K1].
 assert (Hd: 0<Rmin d1 d2) by (apply Rmin_pos; [apply d1|apply d2]). exists (mkposreal _ Hd). intros x Hx Hx2. simpl in Hx2. pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2).
 destruct (Rle_dec b b) as [_|n]; [|lra]. destruct (Rle_dec (b+x) b). apply H1; lra. rewrite E. apply K1; lra. Qed.
Section Ok.
Variables P Sc kb : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z)(HK:(0<=zz kb)%Z).
Notation inb := (inb P Sc).
Variables (Q:list op) (outs:list nat). Notation d := (length outs). Hypothesis WF : wfo Q outs d = true.
Variable n:nat.
Notation inv := (inv P Sc kb outs n). Notation etape := (etape P Sc kb Q outs). Notation route := (route P Sc kb Q outs). Notation boite := (boite kb).
(* encadrement d'une famille d'etats f par un etat calcule t : valeurs et pentes *)
Definition encad (f:(nat->R)->list R) (t:etat_t) := (forall x, boite n x -> Forall2 inb (f x) (eC t)) /\
 forall j, (j<n)%nat -> forall x x', boite n x -> boite n x' -> (forall i, (i<n)%nat -> i<>j -> x i = x' i) -> x j <> x' j -> exists k, Forall2 inb k (nth j (eS t) []) /\ length k = d /\ forall i, nth i (f x) 0-nth i (f x') 0 = (x j-x' j)*nth i k 0.
Definition champ (y:list R) (i:nat) := nth (nth i outs 0%nat) (run Q y) 0.
Definition sol (f:R->list R) A B := forall t, A<t<B -> forall i, (i<d)%nat -> is_derive (fun s => nth i (f s) 0) t (champ (f t) i).
Theorem etape_ok z e p : inv z e -> let r := etape p e in fst (fst r) = true -> let h := hr (pa p) (pb p) in 0<h /\ inv (fun x => Y Q outs h (z x) 1) (snd (fst r)) /\
 (forall s, 0<=s<=1 -> encad (fun x => Y Q outs h (z x) s) (snd r)) /\ forall x, boite n x -> exists M, majo Q outs h (z x) M.
Proof. intros I. destruct p as [a b N iM iD]. unfold Etape.etape. set (F:=gros Sc kb (eC e) (eS e)). set (Z:=major iM a b Q outs (hauts P F)).
 assert (EV: fst (jet P Sc a b Q outs N F) = fst (jet P Sc a b Q outs N F)) by reflexivity. destruct (jet P Sc a b Q outs N F) as [V W] eqn:J. cbv zeta. cbn [fst snd pa pb]. intro K. clear EV.
 apply andb_prop in K. destruct K as [K Kb]. apply andb_prop in K. destruct K as [K Ka]. apply andb_prop in K. destruct K as [KM KD]. apply leb_le in Ka,Kb. change (zz 1%bigZ) with 1%Z in Ka. change (zz 0%bigZ) with 0%Z in Kb.
 assert (a0: (0<=zz a)%Z) by lia. assert (H0: 0<hr a b) by (apply Rmult_lt_0_compat; [apply IZR_lt; lia|apply Rinv_0_lt_compat,IZR_lt,p2; exact Kb]).
 assert (G: forall x, boite n x -> Forall2 inb (z x) F) by (intros x Hx; now apply (gros_ok P Sc kb HS HP HK outs n)).
 pose proof I as (L&Dm&C&NS&S). assert (M: forall x, boite n x -> majo Q outs (hr a b) (z x) (vz Z) /\ length Z = d) by (intros x Hx; apply (maj_ok P Sc HP Q outs a b a0 Kb (z x) F Z (L x) (G x Hx) KM)).
 assert (B0: boite n (fun _ => 0)) by (intros i _; pose proof (ro0 kb HK); lra). destruct (M _ B0) as [M0 LZ].
 set (one:=fun s => (Calc.okD a b Q outs Z (hauts P s) (majorD iD a b Q outs Z (hauts P s)),(fin1 P Sc (n1 N) (djet P Sc a b Q outs N (map (@rev bo) V) (map (@rev bo) W) s) (majorD iD a b Q outs Z (hauts P s)),tube P Sc s (majorD iD a b Q outs Z (hauts P s))))) in *.
 change (forallb fst (map one (eS e)) = true) in KD. rewrite forallb_forall in KD.
 assert (OD: forall j, (j<n)%nat -> Calc.okD a b Q outs Z (hauts P (nth j (eS e) [])) (majorD iD a b Q outs Z (hauts P (nth j (eS e) []))) = true). { intros j Hj. apply (KD (one (nth j (eS e) []))). apply in_map. apply nth_In. now rewrite NS. }
 assert (Nm: forall T (g:_->T) j dd, (j<n)%nat -> nth j (map g (map one (eS e))) dd = g (one (nth j (eS e) []))). { intros T g j dd Hj. rewrite map_map. rewrite (nth_indep _ dd (g (one []))) by (rewrite map_length; now rewrite NS). apply (map_nth (fun s => g (one s))). }
 split; [exact H0|]. split; [|split].
 - split; [|split; [|split; [|split]]].
   + intro x. rewrite Y_len. apply L.
   + intros x x' H. now rewrite (Dm x x' H).
   + cbn [eC]. apply (fin_val P Sc HS HP Q outs WF a b a0 Kb); auto.
   + cbn [eS]. now rewrite !map_length.
   + intros j Hj x x' Bx Bx' H T. destruct (S j Hj x x' Bx Bx' H T) as [k [K1 [K2 K3]]]. cbn [eS]. rewrite Nm by exact Hj. assert (T0: x j-x' j<>0) by lra.
     exists (pente Q outs a b (z x) (z x') (x j-x' j) 1). split; [|split; [apply pente_len|]].
     * unfold one. cbn [fst snd]. pose proof (pente_fin P Sc HS HP Q outs WF a b a0 Kb (z x) (z x') F Z _ k (nth j (eS e) []) _ N (L x) (L x') (G x Bx) (G x' Bx') KM T0 K3 K2 K1 (OD j Hj)) as R. rewrite J in R. exact R.
     * intro i. apply (pente_eq P Sc HP Q outs a b a0 Kb (z x) (z x') F Z _ k (nth j (eS e) []) _ (L x) (L x') (G x Bx) (G x' Bx') KM T0 K2 K1 (OD j Hj)). lra.
 - intros s Hs. split.
   + intros x Bx. cbn [eC]. apply (tube_val P Sc HS HP Q outs a b a0 Kb); auto. now apply M.
   + intros j Hj x x' Bx Bx' H T. destruct (S j Hj x x' Bx Bx' H T) as [k [K1 [K2 K3]]]. cbn [eS]. rewrite Nm by exact Hj. assert (T0: x j-x' j<>0) by lra.
     exists (pente Q outs a b (z x) (z x') (x j-x' j) s). split; [|split; [apply pente_len|]].
     * unfold one. cbn [fst snd]. apply (pente_tube P Sc HS HP Q outs a b a0 Kb (z x) (z x') F Z _ k (nth j (eS e) []) _ (L x) (L x') (G x Bx) (G x' Bx') KM T0 K3 K2 K1 (OD j Hj)). exact Hs.
     * intro i. apply (pente_eq P Sc HP Q outs a b a0 Kb (z x) (z x') F Z _ k (nth j (eS e) []) _ (L x) (L x') (G x Bx) (G x' Bx') KM T0 K2 K1 (OD j Hj)). exact Hs.
 - intros x Bx. exists (vz Z). now apply M. Qed.
(* la suite des etats de depart et des encadrements *)
Fixpoint etats (l:list pas_t) (e:etat_t) : list (etat_t*etat_t) := match l with [] => [] | p::l => let '(_,e',t) := etape p e in (e,t)::etats l e' end.
(* duree des k premiers pas *)
Definition hp (p:pas_t) := hr (pa p) (pb p).
Fixpoint tps (l:list (pas_t*(etat_t->etat_t->bool))) (k:nat) : R := match l,k with q::l,S k => hp (fst q)+tps l k | _,_ => 0 end.
Notation Tt l := (tps l (length l)).
Lemma is_derive_ext' (f:R->R) (x l l':R) : l = l' -> is_derive f x l -> is_derive f x l'. Proof. now intros ->. Qed.
Definition dft : pas_t*(etat_t->etat_t->bool) := (Pas 0 0 0 0 0,fun _ _ => false).
Lemma route_cons p c l ok e : route ((p,c)::l) ok e = let '(o,e',t) := etape p e in route l (ok && o && c e t) e'. Proof. reflexivity. Qed.
Lemma route_false l : forall e, fst (route l false e) = false. Proof. induction l as [|[p c] l IH]; intro e; cbn [Etape.route]; auto. destruct (etape p e) as [[o e'] t]. apply IH. Qed.
Lemma un_pas y h M : length y = d -> 0<h -> majo Q outs h y M -> sol (fun t => Y Q outs h y (t/h)) (-(8*h)) (8*h).
Proof. intros L H K t Ht i Hi. assert (S8: Rabs (t/h)<8). { unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/h)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). apply Rmult_lt_reg_r with h; auto. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. apply Rabs_def1; lra. }
 pose proof (ode Q outs h y (eq_sym L) (Rlt_le _ _ H) M K (t/h) i S8 ltac:(now rewrite L)) as D. unfold champ.
 assert (D2: is_derive (fun t:R => t/h) t (/h)) by (auto_derive; [auto|ring]).
 pose proof (is_derive_comp (fun s => nth i (Y Q outs h y s) 0) (fun t:R => t/h) t _ _ D D2) as E. eapply is_derive_ext'; [|exact E]. unfold scal. simpl. unfold mult. simpl. field. lra. Qed.
Lemma tps_pos l : forall z e, inv z e -> fst (route l true e) = true -> 0<=Tt l.
Proof. induction l as [|[p c] l IH]; intros z e I K. simpl. lra. cbn [Etape.route] in K. pose proof (etape_ok z e p I) as E. destruct (etape p e) as [[o e'] t]. cbn [fst snd] in E. cbv zeta in E. destruct o; [|cbn [andb] in K; rewrite route_false in K; discriminate]. destruct (E eq_refl) as [H0 [I' _]]. destruct (c e t); [|cbn [andb] in K; rewrite route_false in K; discriminate]. pose proof (IH _ _ I' K). cbn [length tps fst]. unfold hp. lra. Qed.
Lemma tps_pos' l : forall k z e, inv z e -> fst (route l true e) = true -> 0<=tps l k.
Proof. induction l as [|[p1 c1] l IHm]; intros [|k] z0 e0 I K; try (simpl; lra). rewrite route_cons in K. pose proof (etape_ok z0 e0 p1 I) as E. destruct (etape p1 e0) as [[o1 e1] t1]. cbn [fst snd] in E. cbv zeta in E. destruct o1; [|cbn [andb] in K; rewrite route_false in K; discriminate]. destruct (E eq_refl) as [H1 [I1 _]]. destruct (c1 e0 t1); [|cbn [andb] in K; rewrite route_false in K; discriminate]. pose proof (IHm k _ _ I1 K). cbn [tps fst]. unfold hp. lra. Qed.
Theorem route_ok l : forall p0 z e, inv z e -> fst (route (p0::l) true e) = true -> exists f : (nat->R)->R->list R, (forall x, f x 0 = z x) /\ (forall x t, length (f x t) = d) /\ (forall x, boite n x -> exists dl, 0<dl /\ sol (f x) (-dl) (Tt (p0::l)+dl)) /\
 inv (fun x => f x (Tt (p0::l))) (snd (route (p0::l) true e)) /\ forall k, (k<length (p0::l))%nat -> forall t, tps (p0::l) k<=t<=tps (p0::l) (S k) -> exists ek tb, nth k (etats (map fst (p0::l)) e) (e,e) = (ek,tb) /\ snd (nth k (p0::l) dft) ek tb = true /\ inv (fun x => f x (tps (p0::l) k)) ek /\ encad (fun x => f x t) tb /\ forall x, f x t = Y Q outs (hp (fst (nth k (p0::l) dft))) (f x (tps (p0::l) k)) ((t-tps (p0::l) k)/hp (fst (nth k (p0::l) dft))).
Proof. induction l as [|q l IH]; intros [p c] z e I K.
 - cbn [Etape.route] in *. pose proof (etape_ok z e p I) as E. destruct (etape p e) as [[o e'] t] eqn:Ee. cbn [fst snd] in E. cbv zeta in E. cbn [fst snd] in *. apply andb_prop in K. destruct K as [K C]. simpl in K. destruct (E K) as [H0 [I' [En Mj]]]. fold (hp p) in *. set (h:=hp p) in *.
   cbn [length tps fst]. fold h. exists (fun x t => Y Q outs h (z x) (t/h)). assert (E1: (h+0)/h = 1) by (field; lra). split; [|split; [|split; [|split]]].
   + intro x. unfold Rdiv. rewrite Rmult_0_l. apply Y_0.
   + intros x s. rewrite Y_len. apply I.
   + intros x Bx. destruct (Mj x Bx) as [M HM]. exists h. split; auto. intros s Hs. apply (un_pas (z x) h M); auto. apply I. lra.
   + rewrite E1. exact I'.
   + intros k Hk s Hs. assert (k = 0%nat) by lia. subst k. cbn [tps fst nth snd] in *. fold h. fold h in Hs. exists e,t. split; [cbn [map etats fst nth]; now rewrite Ee|]. split; [exact C|]. split; [|split; [|intro x; replace (0/h) with 0 by (unfold Rdiv; ring); rewrite Y_0,Rminus_0_r; reflexivity]]. replace (fun x => Y Q outs h (z x) (0/h)) with z. exact I. apply functional_extensionality. intro x. replace (0/h) with 0 by (unfold Rdiv; ring). symmetry. apply Y_0. apply En. split. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat; auto. apply Rmult_le_reg_r with h; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra.
 - rewrite route_cons in K. pose proof (etape_ok z e p I) as E. destruct (etape p e) as [[o e'] t] eqn:Ee. cbn [fst snd] in E. cbv zeta in E. destruct o; [|cbn [andb] in K; rewrite route_false in K; discriminate]. destruct (E eq_refl) as [H0 [I' [En Mj]]]. destruct (c e t) eqn:C; [|cbn [andb] in K; rewrite route_false in K; discriminate].
   fold (hp p) in *. set (h:=hp p) in *. destruct (IH q _ _ I' K) as [g [G1 [G0 [G2 [G3 G4]]]]]. pose proof (tps_pos (q::l) _ _ I' K) as TP. set (T1:=Tt (q::l)) in *.
   assert (ET: Tt ((p,c)::q::l) = h+T1) by reflexivity. rewrite ET. rewrite route_cons,Ee,C. change (true && true && true)%bool with true.
   exists (fun x t => if Rle_dec t h then Y Q outs h (z x) (t/h) else g x (t-h)). assert (E1: h/h = 1) by (field; lra).
   assert (Ag: forall x s, h<=s -> (if Rle_dec s h then Y Q outs h (z x) (s/h) else g x (s-h)) = g x (s-h)). { intros x s Hs. destruct (Rle_dec s h); auto. replace s with h by lra. now rewrite E1,Rminus_diag_eq,G1. }
   split; [|split; [|split; [|split]]].
   + intro x. destruct (Rle_dec 0 h); [|lra]. unfold Rdiv. rewrite Rmult_0_l. apply Y_0.
   + intros x s. destruct (Rle_dec s h). rewrite Y_len. apply I. apply G0.
   + intros x Bx. destruct (Mj x Bx) as [M HM]. destruct (G2 x Bx) as [dl [D0 D1]]. pose proof (un_pas (z x) h M ltac:(apply I) H0 HM) as U. set (dm:=Rmin dl h). assert (Dm: 0<dm /\ dm<=dl /\ dm<=h) by (split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]). exists dm. split; [apply Dm|]. intros s Hs i Hi.
     assert (Dg: -dl<s-h -> is_derive (fun s => nth i (g x (s-h)) 0) s (champ (g x (s-h)) i)). { intro B0. pose proof (D1 (s-h) ltac:(lra) i Hi) as D. assert (D2: is_derive (fun s:R => s-h) s 1) by (auto_derive; [auto|ring]). pose proof (is_derive_comp (fun u => nth i (g x u) 0) (fun s:R => s-h) s _ _ D D2) as E2. eapply is_derive_ext'; [|exact E2]. unfold scal. simpl. unfold mult. simpl. ring. }
     destruct (Rtotal_order s h) as [Hc|[Hc|Hc]].
     * apply (is_derive_ext_loc (fun s => nth i (Y Q outs h (z x) (s/h)) 0)). { exists (mkposreal (h-s) ltac:(lra)). intros u Hu. unfold ball in Hu. simpl in Hu. unfold AbsRing_ball,abs,minus,Hierarchy.plus,Hierarchy.opp in Hu. simpl in Hu. apply Rabs_def2 in Hu. destruct (Rle_dec u h); auto; lra. } destruct (Rle_dec s h); [|lra]. apply U; auto; lra.
     * rewrite Ag by lra. apply (is_derive_ext (fun s => if Rle_dec s h then nth i (Y Q outs h (z x) (s/h)) 0 else nth i (g x (s-h)) 0)). intro u. now destruct (Rle_dec u h). subst s. apply colle. rewrite E1,Rminus_diag_eq,G1 by auto. reflexivity.
       pose proof (U h ltac:(lra) i Hi) as U1. cbv beta in U1. rewrite Rminus_diag_eq,G1 by auto. rewrite E1 in U1. exact U1. apply Dg. lra.
     * rewrite Ag by lra. apply (is_derive_ext_loc (fun s => nth i (g x (s-h)) 0)). { exists (mkposreal (s-h) ltac:(lra)). intros u Hu. unfold ball in Hu. simpl in Hu. unfold AbsRing_ball,abs,minus,Hierarchy.plus,Hierarchy.opp in Hu. simpl in Hu. apply Rabs_def2 in Hu. destruct (Rle_dec u h); auto; lra. } apply Dg. lra.
   + replace (fun x => if Rle_dec (h+T1) h then Y Q outs h (z x) ((h+T1)/h) else g x (h+T1-h)) with (fun x => g x T1). exact G3. apply functional_extensionality. intro x. rewrite Ag by lra. f_equal. ring.
   + intros [|k] Hk s Hs.
     * cbn [tps fst nth snd] in *. fold h. fold h in Hs. exists e,t. split; [cbn [map etats fst]; rewrite Ee; reflexivity|]. split; [exact C|]. assert (Z0: forall x, (if Rle_dec 0 h then Y Q outs h (z x) (0/h) else g x (0-h)) = z x). { intro x. destruct (Rle_dec 0 h); [|lra]. replace (0/h) with 0 by (unfold Rdiv; ring). apply Y_0. } assert (S1: 0<=s/h<=1). { split. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat; auto. apply Rmult_le_reg_r with h; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
       split; [|split]. replace (fun x => if Rle_dec 0 h then Y Q outs h (z x) (0/h) else g x (0-h)) with z. exact I. apply functional_extensionality. intro x. symmetry. apply Z0. destruct (Rle_dec s h); [|lra]. exact (En _ S1). intro x. rewrite Z0,Rminus_0_r. destruct (Rle_dec s h); [reflexivity|lra].
     * change (tps ((p,c)::q::l) (S k)) with (h+tps (q::l) k) in Hs. change (tps ((p,c)::q::l) (S (S k))) with (h+tps (q::l) (S k)) in Hs. cbn [nth]. pose proof (tps_pos' (q::l) k _ _ I' K) as P0.
       destruct (G4 k ltac:(cbn [length] in *; lia) (s-h) ltac:(lra)) as [ek [tb [T1' [T2 [T4 [T3 T5]]]]]]. exists ek,tb. split. { change (map fst ((p,c)::q::l)) with (p::map fst (q::l)). cbn [etats]. rewrite Ee. cbn [nth]. rewrite <- T1'. apply nth_indep. assert (LL: forall l0 e0, length (etats l0 e0) = length l0) by (induction l0 as [|p2 l0 IL]; intro e2; cbn [etats]; auto; destruct (etape p2 e2) as [[? ?] ?]; cbn [length]; now rewrite IL). rewrite LL,map_length. cbn [length] in *. lia. } split; auto. change (tps ((p,c)::q::l) (S k)) with (h+tps (q::l) k). split; [|split; [|intro x; rewrite !Ag by lra; rewrite T5; f_equal; [f_equal; ring|f_equal; ring]]]. replace (fun x => if Rle_dec (h+tps (q::l) k) h then Y Q outs h (z x) ((h+tps (q::l) k)/h) else g x (h+tps (q::l) k-h)) with (fun x => g x (tps (q::l) k)). exact T4. apply functional_extensionality. intro x. rewrite Ag by lra. f_equal. ring. replace (fun x => if Rle_dec s h then Y Q outs h (z x) (s/h) else g x (s-h)) with (fun x => g x (s-h)). exact T3. apply functional_extensionality. intro x. rewrite Ag; auto. lra. Qed.
End Ok.
