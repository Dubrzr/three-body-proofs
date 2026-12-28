(* Resultat VI : justesse du calcul d'un vol (passe centrale, quatre pentes sur une boite resserree, dernier pas a temps libre). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num SuiteM FlotM CodeM JetsM PenteM DJetsM MajoM ArcM ValeurM PassesM EtatM PointM BoutsM BoutsOkM FinOkM Code6M Depart6M.
Import ListNotations. Open Scope R_scope.
Definition bx (z:v4) := forall i, Rabs (z i)<=1.
Definition o4 : v4 := fun _ => 0.
Lemma bx0 : bx o4. Proof. intro i. unfold o4. rewrite Rabs_R0. lra. Qed.
Definition arr (k:nat) (y:etat) (i:i5) : R := match i with F1 => y (cote k K1) CG | F2 => y (cote k K2) CG | F3 => rv y (cote k K3) | F4 => rv y (cote k K4) | F5 => aire y end.
Definition drv (y y' D:etat) p := (D p CX*y p CU+y' p CX*D p CU)+(D p CY*y p CV+y' p CY*D p CV).
Definition darr (k:nat) (y y' D:etat) (i:i5) : R := match i with F1 => D (cote k K1) CG | F2 => D (cote k K2) CG | F3 => drv y y' D (cote k K3) | F4 => drv y y' D (cote k K4)
 | F5 => (D A3 CX*y A2 CY+y' A3 CX*D A2 CY)-(D A3 CY*y A2 CX+y' A3 CY*D A2 CX) end.
Lemma darr_ok k y y' D1 D2 t1 t2 : (forall p c, y p c-y' p c = D1 p c*t1+D2 p c*t2) -> forall i, arr k y i-arr k y' i = darr k y y' D1 i*t1+darr k y y' D2 i*t2.
Proof. intros H i. assert (E: forall p c, y p c = y' p c+(D1 p c*t1+D2 p c*t2)) by (intros p c; pose proof (H p c); lra).
 destruct i; unfold arr,darr,rv,drv,aire; [generalize (cote k K1)|generalize (cote k K2)|generalize (cote k K3)|generalize (cote k K4)|]; try (intro q); rewrite ?(E q CG),?(E q CX),?(E q CY),?(E q CU),?(E q CV),?(E A3 CX),?(E A3 CY),?(E A2 CX),?(E A2 CY); ring. Qed.
Section Ok.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation dans := (dans P Sc). Notation un := (un P).
Variable mu:ms. Variable cz:pa->pa->BigZ.t. Hypothesis Hcz : presque mu cz.
Variables iM iD : nat.
Lemma arrB_ok k y st i : dans y st -> inb (arr k y i) (arrB P Sc k st i).
Proof. intro H. unfold arrB. destruct i; cbn [tabF arr]; try apply H; try (apply rvB_ok; auto). now apply aire_ok. Qed.
Lemma darrB_ok k y y' D st DB i : dans y st -> dans y' st -> dans D DB -> inb (darr k y y' D i) (darrB P Sc k st DB i).
Proof. intros H H' K. unfold darrB. destruct i; cbn [tabF darr]; try apply K; unfold drv,drB; [apply plus_ok; auto|apply plus_ok; auto|apply moins_ok; auto]; apply plus_ok; auto; apply mul_ok; auto; first [apply H|apply H'|apply K]. Qed.
Lemma acc6_ok a b z st p c : (0<=zz a)%Z -> (0<=zz b)%Z -> dans z st -> inb (hr a b*champ mu z p c) (acc6 P Sc cz a b st p c).
Proof. intros a0 b0 H. unfold acc6. cbv zeta. rewrite tab_ok. destruct c; try (apply (accB_ok P Sc HS HP mu cz Hcz); auto; congruence).
 replace (hr a b*champ mu z p CG) with (-hr a b*((z p CG*z p CG*z p CG)*rv z p)/INR 1) by (unfold champ,rv; simpl; field). apply (lin2_ok P Sc HS HP a b a0 b0 _ _ 1%bigZ 0 eq_refl). apply mul_ok; auto; [|now apply rvB_ok]. repeat (apply mul_ok; auto); apply H. Qed.
(* un pas central *)
Variables (N0:nat) (n10 m90 d60:BigZ.t). Hypotheses (Hn0:zz n10 = (3*Z.of_nat (S N0))%Z)(H90:zz m90 = (9^Z.of_nat (S N0))%Z)(H60:zz d60 = (6*Z.of_nat (S N0))%Z).
Lemma pasc_ok a b st st' y : pasc P Sc cz iM N0 n10 (a,b) st = Some st' -> dans y st -> bon y -> dans (saut mu (hr a b) y) st' /\ bon (saut mu (hr a b) y).
Proof. unfold pasc. set (Z := maj cz iM a b (hauts P st)). destruct (_ && _ && _) eqn:E; [|discriminate]. rewrite !andb_true_iff in E. destruct E as [[E1 E2] E3]. intro R. injection R as <-. intros H B. destruct (hpos a b E1 E2) as [a0 [b0 h0]].
 destruct (okM_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 y st Z H E3) as [HM Hg]. split.
 - apply (fin1_ok P Sc HS HP (coef mu (hr a b) y) Z _ N0 n10); auto. intros p c. apply (bF mu (hr a b) y _ (Rlt_le _ _ h0) HM). apply (jets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y st N0 H).
 - apply (reste_bon mu (hr a b) y _ (Rlt_le _ _ h0) HM B Hg 1). rewrite Rabs_R1. lra. Qed.
Lemma finc_ok a b sB st f y s : finc P Sc cz iM N0 m90 d60 (a,b) sB st = Some f -> dans y st -> inb s sB -> dans (Y mu (hr a b) y s) f.
Proof. unfold finc. set (Z := maj cz iM a b (hauts P st)). destruct (_ && _ && _ && _) eqn:E; [|discriminate]. rewrite !andb_true_iff in E. destruct E as [[[E1 E2] E3] E4]. intro R. injection R as <-. intros H Hs. destruct (hpos a b E1 E2) as [a0 [b0 h0]].
 destruct (okM_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 y st Z H E3) as [HM Hg]. apply (evalB_ok P Sc HS HP N0 m90 d60 H90 H60 (coef mu (hr a b) y) Z); auto. intros p c. apply (bF mu (hr a b) y _ (Rlt_le _ _ h0) HM). apply (jets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y st N0 H). now apply (oks_ok P Sc HP N0 m90 d60 H90 H60 s sB). Qed.
(* les pentes *)
Variables (N:nat) (n1 m9 d6:BigZ.t). Hypotheses (Hn:zz n1 = (3*Z.of_nat (S N))%Z)(H9:zz m9 = (9^Z.of_nat (S N))%Z)(H6:zz d6 = (6*Z.of_nat (S N))%Z).
Section Pas.
Variables a b : BigZ.t. Hypotheses (a0:(0<zz a)%Z)(b0:(0<=zz b)%Z)(h0:0<hr a b).
Variables (st:eb) (Z:mz) (D1 D2:eb) (W1 W2:mz). Hypotheses (K3:okM P cz a b st (hauts P st) Z = true)(K4:okD cz a b Z (hauts P D1) W1 = true)(K5:okD cz a b Z (hauts P D2) W2 = true).
Notation J := (jets P Sc cz a b (b+1)%bigZ st N).
Notation Dj D := (dc (djets P Sc cz a b (b+1)%bigZ (direct J) D N)).
Variables (y y' d1 d2:etat) (t1 t2:R). Hypotheses (Hy:dans y st)(Hy':dans y' st)(By:bon y)(By':bon y')(H1:dans d1 D1)(H2:dans d2 D2)(HD:forall p c, y p c-y' p c = d1 p c*t1+d2 p c*t2).
Lemma pas_gen : exists e1 e2, dans e1 (fin1 P Sc n1 (Dj D1) W1) /\ dans e2 (fin1 P Sc n1 (Dj D2) W2) /\ forall p c, saut mu (hr a b) y p c-saut mu (hr a b) y' p c = e1 p c*t1+e2 p c*t2.
Proof. destruct (okM_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 y st Z Hy K3) as [HM Hg]. destruct (okM_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 y' st Z Hy' K3) as [HM' Hg'].
 assert (Zp: forall p c, 0<=vq (Z p c)) by (intros; apply HM).
 pose proof (okD_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 d1 D1 Z W1 H1 Zp K4) as HW1. pose proof (okD_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 d2 D2 Z W2 H2 Zp K5) as HW2.
 pose proof (jets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y st N Hy) as RJ. pose proof (jets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y' st N Hy') as RJ'.
 pose proof (djets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y y' d1 J N RJ RJ' D1 H1) as RD1. pose proof (djets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y y' d2 J N RJ RJ' D2 H2) as RD2.
 exists (fun p c => PSeries (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d1 p c) 1),(fun p c => PSeries (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d2 p c) 1). split; [|split].
 - apply (fin1_ok P Sc HS HP (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d1) W1 _ N n1); auto. intros p c n. apply (majoreD mu (hr a b) (Rlt_le _ _ h0) y y' d1 _ _ HM HM' HW1). apply RD1.
 - apply (fin1_ok P Sc HS HP (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d2) W2 _ N n1); auto. intros p c n. apply (majoreD mu (hr a b) (Rlt_le _ _ h0) y y' d2 _ _ HM HM' HW2). apply RD2.
 - intros p c. apply (pente_s mu (hr a b) y y' d1 d2 t1 t2 _ _ _ 1 (Rlt_le _ _ h0) HM HM' HW1 HW2 HD). rewrite Rabs_R1. lra. Qed.
(* arrivee a l'instant s, le meme pour les deux *)
Lemma fin_gen k s sB : inb s sB -> oks P sB = true -> let yB := evalB P Sc m9 d6 sB (jc J) Z in exists T1 T2:i5->R, (forall i, inb (T1 i) (darrB P Sc k yB (evalB P Sc m9 d6 sB (Dj D1) W1) i)) /\ (forall i, inb (T2 i) (darrB P Sc k yB (evalB P Sc m9 d6 sB (Dj D2) W2) i)) /\
  forall i, arr k (Y mu (hr a b) y s) i-arr k (Y mu (hr a b) y' s) i = T1 i*t1+T2 i*t2.
Proof. intros Hs Ks yB. pose proof (oks_ok P Sc HP N m9 d6 H9 H6 s sB Hs Ks) as s0. destruct (okM_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 y st Z Hy K3) as [HM Hg]. destruct (okM_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 y' st Z Hy' K3) as [HM' Hg'].
 assert (Zp: forall p c, 0<=vq (Z p c)) by (intros; apply HM).
 pose proof (okD_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 d1 D1 Z W1 H1 Zp K4) as HW1. pose proof (okD_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 d2 D2 Z W2 H2 Zp K5) as HW2.
 pose proof (jets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y st N Hy) as RJ. pose proof (jets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y' st N Hy') as RJ'.
 pose proof (djets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y y' d1 J N RJ RJ' D1 H1) as RD1. pose proof (djets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y y' d2 J N RJ RJ' D2 H2) as RD2.
 assert (V: dans (Y mu (hr a b) y s) yB). { apply (evalB_ok P Sc HS HP N m9 d6 H9 H6 (coef mu (hr a b) y) Z); auto. intros p c. apply (bF mu (hr a b) y _ (Rlt_le _ _ h0) HM). apply RJ. }
 assert (V': dans (Y mu (hr a b) y' s) yB). { apply (evalB_ok P Sc HS HP N m9 d6 H9 H6 (coef mu (hr a b) y') Z); auto. intros p c. apply (bF mu (hr a b) y' _ (Rlt_le _ _ h0) HM'). apply RJ'. }
 set (G1 := fun p c => PSeries (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d1 p c) s). set (G2 := fun p c => PSeries (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d2 p c) s).
 assert (HG1: dans G1 (evalB P Sc m9 d6 sB (Dj D1) W1)). { apply (evalB_ok P Sc HS HP N m9 d6 H9 H6 (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d1) W1); auto. intros p c n. apply (majoreD mu (hr a b) (Rlt_le _ _ h0) y y' d1 _ _ HM HM' HW1). apply RD1. }
 assert (HG2: dans G2 (evalB P Sc m9 d6 sB (Dj D2) W2)). { apply (evalB_ok P Sc HS HP N m9 d6 H9 H6 (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d2) W2); auto. intros p c n. apply (majoreD mu (hr a b) (Rlt_le _ _ h0) y y' d2 _ _ HM HM' HW2). apply RD2. }
 exists (darr k (Y mu (hr a b) y s) (Y mu (hr a b) y' s) G1),(darr k (Y mu (hr a b) y s) (Y mu (hr a b) y' s) G2). split; [|split].
 - intro i. now apply darrB_ok. - intro i. now apply darrB_ok.
 - apply darr_ok. intros p c. apply (pente_s mu (hr a b) y y' d1 d2 t1 t2 _ _ _ s (Rlt_le _ _ h0) HM HM' HW1 HW2 HD). rewrite Rabs_right; lra. Qed.
End Pas.
End Ok.
