(* Justesse de pas1, suite1 (valeurs) et de pas2, suite2 (valeurs, pentes, alignements). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num SuiteM FlotM CodeM JetsM PenteM DJetsM MajoM ArcM ValeurM.
Import ListNotations. Open Scope R_scope.
(* difference de deux solutions a l'instant s : combinaison des pentes *)
Lemma pente_s mu h y y' d1 d2 t1 t2 M W1 W2 s : 0<=h -> majo mu h y M -> majo mu h y' M -> majoD mu h d1 M W1 -> majoD mu h d2 M W2 -> (forall p c, y p c-y' p c = d1 p c*t1+d2 p c*t2) -> Rabs s<8 ->
 forall p c, Y mu h y s p c-Y mu h y' s p c = PSeries (dcoef mu h (coef mu h y) (coef mu h y') d1 p c) s*t1+PSeries (dcoef mu h (coef mu h y) (coef mu h y') d2 p c) s*t2.
Proof. intros h0 H H' D1 D2 E S p c. unfold Y,yy. set (F := coef mu h y). set (F' := coef mu h y'). set (K1 := dcoef mu h F F' d1). set (K2 := dcoef mu h F F' d2).
 assert (b1: borne (K1 p c) (W1 p c)) by (intro n; now apply (majoreD mu h h0 y y' d1 M W1 H H' D1)). assert (b2: borne (K2 p c) (W2 p c)) by (intro n; now apply (majoreD mu h h0 y y' d2 M W2 H H' D2)). assert (b0: borne (F' p c) (M p c)) by (intro n; now apply (majore mu h y' h0 M H')).
 rewrite (PSeries_ext (F p c) (fun k => (F' p c k+t1*K1 p c k)+t2*K2 p c k)).
 - erewrite ps_p; [|apply b_plus; [exact b0|apply b_scal; exact b1]|apply b_scal; exact b2|exact S]. erewrite ps_p; [|exact b0|apply b_scal; exact b1|exact S]. rewrite !ps_s. ring.
 - intro n. pose proof (pentes mu h y y' d1 d2 t1 t2 E n p c) as K. fold F F' K1 K2 in K. lra. Qed.
(* la trajectoire, pas a pas *)
Fixpoint iter mu (l:list (BigZ.t*BigZ.t)) (y:etat) := match l with [] => y | (a,b)::l => iter mu l (saut mu (hr a b) y) end.
Lemma iter_app mu l1 l2 y : iter mu (l1++l2) y = iter mu l2 (iter mu l1 y).
Proof. revert y. induction l1 as [|[a b] l IH]; intro y; simpl; auto. Qed.
Lemma hpos a b : BigZ.ltb 0 a = true -> BigZ.leb 0 b = true -> (0<zz a)%Z /\ (0<=zz b)%Z /\ 0<hr a b.
Proof. rewrite BigZ.spec_ltb,BigZ.spec_leb. change (zz 0%bigZ) with 0%Z. intros H K. apply Z.ltb_lt in H. apply Z.leb_le in K. repeat split; auto. unfold hr. apply Rmult_lt_0_compat. now apply IZR_lt. apply Rinv_0_lt_compat,IZR_lt,Z.pow_pos_nonneg; lia. Qed.
Section Ok.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation dans := (dans P Sc).
Variable mu:ms. Variable cz:pa->pa->BigZ.t. Hypothesis Hcz : presque mu cz.
Variable N:nat. Variable n1:BigZ.t. Hypothesis Hn : zz n1 = (3*Z.of_nat (S N))%Z.
Lemma b1_ok b : zz (b+1)%bigZ = (zz b+1)%Z. Proof. rewrite BigZ.spec_add. reflexivity. Qed.
(* valeurs seules *)
Lemma pas1_ok a b st st' y : pas1 P Sc cz N n1 (a,b) st = Some st' -> dans y st -> bon y -> dans (saut mu (hr a b) y) st' /\ bon (saut mu (hr a b) y).
Proof. unfold pas1. set (Z := major cz a b (hauts P st)). destruct (_ && _ && _) eqn:E; [|discriminate]. rewrite !andb_true_iff in E. destruct E as [[E1 E2] E3]. intro R. injection R as <-. intros H B. destruct (hpos a b E1 E2) as [a0 [b0 h0]].
 destruct (okM_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 y st Z H E3) as [HM Hg]. split.
 - apply (fin1_ok P Sc HS HP (coef mu (hr a b) y) Z _ N n1); auto. intros p c. apply (bF mu (hr a b) y _ (Rlt_le _ _ h0) HM). apply (jets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y st N H).
 - apply (reste_bon mu (hr a b) y _ (Rlt_le _ _ h0) HM B Hg 1). rewrite Rabs_R1. lra. Qed.
Lemma suite1_ok l : forall st st' y, suite1 P Sc cz N n1 l st = Some st' -> dans y st -> bon y -> dans (iter mu l y) st' /\ bon (iter mu l y).
Proof. induction l as [|[a b] l IH]; intros st st' y E H B; cbn [suite1 iter] in *. - injection E as <-. auto.
 - destruct (pas1 P Sc cz N n1 (a,b) st) as [s|] eqn:E1; [|discriminate]. destruct (pas1_ok a b st s y E1 H B) as [H1 B1]. now apply (IH s). Qed.
(* deux trajectoires voisines : valeurs dans la boite, difference controlee par les pentes *)
Definition paire (E:et2) (t1 t2:R) (y y':etat) := dans y (CodeM.ev E) /\ dans y' (CodeM.ev E) /\ bon y /\ bon y' /\ exists d1 d2, dans d1 (e1 E) /\ dans d2 (e2 E) /\ forall p c, y p c-y' p c = d1 p c*t1+d2 p c*t2.
Definition bonal (al:eb->eb->eb->option (list nat)) (Q:etat->list nat->list nat->Prop) := forall h y M st st1 T l, 0<h -> majo mu h y M -> bon y -> (forall p, M p CG<=2*y p CG) -> dans y st -> dans (Y mu h y 1) st1 -> (forall s, 0<=s<=1 -> dans (Y mu h y s) T) -> al st st1 T = Some l ->
  forall l', Q y l l' -> arc mu h y (Y mu h y 1) l' /\ aire (Y mu h y 1)<>0.
Lemma pas2_ok al Q a b E E' l t1 t2 y y' : bonal al Q -> pas2 P Sc cz al N n1 (a,b) E = Some (E',l) -> paire E t1 t2 y y' ->
  paire E' t1 t2 (saut mu (hr a b) y) (saut mu (hr a b) y') /\ (forall l', Q y l l' -> arc mu (hr a b) y (saut mu (hr a b) y) l' /\ aire (saut mu (hr a b) y)<>0).
Proof. intros Hal. unfold pas2. set (st := CodeM.ev E). set (Z := major cz a b (hauts P st)). set (W1 := majorD cz a b Z (hauts P (e1 E))). set (W2 := majorD cz a b Z (hauts P (e2 E))).
 destruct (_ && _ && _ && _ && _) eqn:K; [|discriminate]. rewrite !andb_true_iff in K. destruct K as [[[[K1 K2] K3] K4] K5]. destruct (hpos a b K1 K2) as [a0 [b0 h0]].
 set (J := jets P Sc cz a b (b+1)%bigZ st N). set (st1 := fin1 P Sc n1 (jc J) Z). destruct (al st st1 (tube P Sc st Z)) as [l0|] eqn:EA; [|discriminate]. intro R. injection R as <- <-.
 intros [Hy [Hy' [By [By' [d1 [d2 [H1 [H2 HD]]]]]]]]. fold st in Hy,Hy'.
 destruct (okM_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 y st Z Hy K3) as [HM Hg]. destruct (okM_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 y' st Z Hy' K3) as [HM' Hg'].
 assert (Zp: forall p c, 0<=vq (Z p c)) by (intros; apply HM).
 pose proof (okD_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 d1 (e1 E) Z W1 H1 Zp K4) as HW1. pose proof (okD_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 d2 (e2 E) Z W2 H2 Zp K5) as HW2.
 pose proof (jets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y st N Hy) as RJ. pose proof (jets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y' st N Hy') as RJ'. fold J in RJ,RJ'.
 pose proof (djets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y y' d1 J N RJ RJ' (e1 E) H1) as RD1. pose proof (djets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y y' d2 J N RJ RJ' (e2 E) H2) as RD2.
 assert (V: dans (saut mu (hr a b) y) st1). { apply (fin1_ok P Sc HS HP (coef mu (hr a b) y) Z _ N n1); auto. intros p c. apply (bF mu (hr a b) y _ (Rlt_le _ _ h0) HM). apply RJ. }
 assert (V': dans (saut mu (hr a b) y') st1). { apply (fin1_ok P Sc HS HP (coef mu (hr a b) y') Z _ N n1); auto. intros p c. apply (bF mu (hr a b) y' _ (Rlt_le _ _ h0) HM'). apply RJ'. }
 split.
 - split; [exact V|]. split; [exact V'|]. split; [|split]. apply (reste_bon mu (hr a b) y _ (Rlt_le _ _ h0) HM By Hg 1); rewrite Rabs_R1; lra. apply (reste_bon mu (hr a b) y' _ (Rlt_le _ _ h0) HM' By' Hg' 1); rewrite Rabs_R1; lra.
   exists (fun p c => PSeries (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d1 p c) 1),(fun p c => PSeries (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d2 p c) 1).
   split; [|split]. + apply (fin1_ok P Sc HS HP (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d1) W1 _ N n1); auto. intros p c n. apply (majoreD mu (hr a b) (Rlt_le _ _ h0) y y' d1 _ _ HM HM' HW1). apply RD1.
   + apply (fin1_ok P Sc HS HP (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d2) W2 _ N n1); auto. intros p c n. apply (majoreD mu (hr a b) (Rlt_le _ _ h0) y y' d2 _ _ HM HM' HW2). apply RD2.
   + intros p c. apply (pente_s mu (hr a b) y y' d1 d2 t1 t2 _ _ _ 1 (Rlt_le _ _ h0) HM HM' HW1 HW2 HD). rewrite Rabs_R1; lra.
 - intros l' Hl'. apply (Hal (hr a b) y _ st st1 (tube P Sc st Z) l0 h0 HM By Hg Hy V); auto. intros s Hs. apply (tube_ok P Sc HS HP mu (hr a b) y Z st h0 HM Hy s Hs). Qed.
Lemma bonal_B : bonal (alB P Sc) (fun _ l l' => l' = l).
Proof. intros h y M st st1 T l h0 HM By Hg H0 H1 HT E l' ->. exact (alB_ok P Sc HS HP mu h y M h0 HM By Hg st st1 T H0 H1 HT l E). Qed.
Lemma bonal_0 : bonal (al0 P Sc) (fun y l l' => exists k, typ k y /\ l' = k::l).
Proof. intros h y M st st1 T l h0 HM By Hg H0 H1 HT E l' [k [Tk ->]]. exact (al0_ok P Sc HS HP mu h y M h0 HM By Hg st st1 T HT l k E Tk). Qed.
Lemma suite2_ok t1 t2 z l : forall E k E' k' y y' T0, suite2 P Sc cz N n1 l E k = Some (E',k') -> paire E t1 t2 y y' -> arc mu T0 z y k -> aire y<>0 ->
  exists T', arc mu T' z (iter mu l y) k' /\ aire (iter mu l y)<>0 /\ paire E' t1 t2 (iter mu l y) (iter mu l y').
Proof. induction l as [|[a b] l IH]; intros E k E' k' y y' T0; cbn [suite2 iter].
 - intro H. injection H as <- <-. intros H A NZ. exists T0. auto.
 - destruct (pas2 P Sc cz (alB P Sc) N n1 (a,b) E) as [[E1 k1]|] eqn:E1'; [|discriminate]. intros H Hp A NZ. destruct (pas2_ok _ _ a b E E1 k1 t1 t2 y y' bonal_B E1' Hp) as [Hp1 HA]. destruct (HA k1 eq_refl) as [A1 NZ1].
   apply (IH E1 (k++k1) E' k' _ _ (T0+hr a b) H Hp1); auto. now apply arc_app with y. Qed.
End Ok.
