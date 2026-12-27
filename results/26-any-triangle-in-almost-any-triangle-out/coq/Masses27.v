(* Trois masses quelconques : des vitesses relatives aux triangles. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Triangles Absolu Paire Fin26 Outil26 Kep Milieu Fam26 Vol27 Leg27 Fut27 Pas27 Base27 Joint27 Joint27b Chemin27b Chemin27c Angles27 Toutes27. Import ListNotations. Open Scope R_scope.
Lemma dist3_ouv T0 : dist3 T0 -> exists r, 0<r /\ forall T:vec, (forall i, (i<4)%nat -> Rabs (T i-T0 i)<=r) -> dist3 T.
Proof. intros [D1 [D2 D3]]. set (g := fun (k:nat) (z:nat->R) => match k with 0%nat => z 0%nat^2+z 1%nat^2 | 1%nat => z 2%nat^2+z 3%nat^2 | _ => (z 0%nat-z 2%nat)^2+(z 1%nat-z 3%nat)^2 end).
 assert (P: forall i, (i<4)%nat -> ct (fun z => z i) T0) by (intros; now apply ct_p). destruct (ct_tous g T0 2) as [r [r0 H]].
 { intros k Hk. destruct k as [|[|[|k]]]; [| | |lia]; split; auto; unfold g. apply ct_plus; apply (ct_sq (fun z => z _)); apply P; lia. apply ct_plus; apply (ct_sq (fun z => z _)); apply P; lia. apply ct_plus; [apply (ct_sq (fun z => z 0%nat-z 2%nat))|apply (ct_sq (fun z => z 1%nat-z 3%nat))]; apply ct_minus; apply P; lia. }
 exists r. split; auto. intros T HT. specialize (H T HT). split; [|split]. exact (H 0%nat ltac:(lia)). exact (H 1%nat ltac:(lia)). exact (H 2%nat ltac:(lia)). Qed.
Section VB.
Variables m1 m2 m3 h : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3) (Hh : 0<h).
Notation MM := (m1+m2+m3). Notation tri := Joint27b.tri.
(* des vitesses relatives aux vitesses *)
Definition abso (T:vec) : nat->point := fun i j => match i,j with
 | 0%nat,0%nat => sqrt (2*h)*(T 0%nat-(m1*T 0%nat+m3*T 2%nat)/MM) | 0%nat,_ => sqrt (2*h)*(T 1%nat-(m1*T 1%nat+m3*T 3%nat)/MM)
 | 1%nat,0%nat => sqrt (2*h)*(-(m1*T 0%nat+m3*T 2%nat)/MM) | 1%nat,_ => sqrt (2*h)*(-(m1*T 1%nat+m3*T 3%nat)/MM)
 | _,0%nat => sqrt (2*h)*(T 2%nat-(m1*T 0%nat+m3*T 2%nat)/MM) | _,_ => sqrt (2*h)*(T 3%nat-(m1*T 1%nat+m3*T 3%nat)/MM) end.
Lemma abso_t T : kT m1 m2 m3 T = 1 -> dist3 T -> triangle m1 m2 m3 h (abso T).
Proof. intros K [D1 [D2 D3]]. set (e := sqrt (2*h)). assert (e0: 0<e) by (apply sqrt_lt_R0; lra). assert (ee: e*e = 2*h) by (apply sqrt_sqrt; lra). split; [|split; [|split; [|split]]].
 - intros [|[|j]] Hj; [| |lia]; unfold abso; fold e; field; lra.
 - unfold square,abso. fold e. transitivity (e*e*kT m1 m2 m3 T/2). unfold kT,kin. field. lra. rewrite K,ee. field.
 - unfold dist,abso. fold e. apply sqrt_lt_R0. match goal with |- 0 < ?x => replace x with (e*e*(T 0%nat^2+T 1%nat^2)) by (field; lra) end. apply Rmult_lt_0_compat; auto. now apply Rmult_lt_0_compat.
 - unfold dist,abso. fold e. apply sqrt_lt_R0. match goal with |- 0 < ?x => replace x with (e*e*((T 0%nat-T 2%nat)^2+(T 1%nat-T 3%nat)^2)) by (field; lra) end. apply Rmult_lt_0_compat; auto. now apply Rmult_lt_0_compat.
 - unfold dist,abso. fold e. apply sqrt_lt_R0. match goal with |- 0 < ?x => replace x with (e*e*(T 2%nat^2+T 3%nat^2)) by (field; lra) end. apply Rmult_lt_0_compat; auto. now apply Rmult_lt_0_compat. Qed.
Lemma abso_tri B : triangle m1 m2 m3 h B -> forall i j, (i<3)%nat -> (j<2)%nat -> abso (tri h B) i j = B i j.
Proof. intros [T1 _] i j Hi Hj. set (e := sqrt (2*h)). assert (e0: 0<e) by (apply sqrt_lt_R0; lra). pose proof (T1 0%nat ltac:(lia)) as b0. pose proof (T1 1%nat ltac:(lia)) as b1.
 assert (Q: forall x y z, m1*x+m2*y+m3*z = 0 -> (m1*((x-y)/e)+m3*((z-y)/e))/MM = -y/e) by (intros x y z H; apply Rmult_eq_reg_r with (MM*e); [|assert (0<MM*e) by (apply Rmult_lt_0_compat; lra); lra]; replace ((m1*((x-y)/e)+m3*((z-y)/e))/MM*(MM*e)) with (m1*(x-y)+m3*(z-y)) by (field; lra); replace (-y/e*(MM*e)) with (-y*MM) by (field; lra); lra).
 unfold abso,tri. fold e. rewrite (Q _ _ _ b0),(Q _ _ _ b1) || idtac. destruct i as [|[|[|i]]]; [| | |lia]; (destruct j as [|[|j]]; [| |lia]); rewrite ?(Q _ _ _ b0),?(Q _ _ _ b1); try (unfold Rdiv; field; lra).
 - assert (E := Q _ _ _ b0). unfold Rdiv in *. replace (-(m1*((B 0%nat 0%nat-B 1%nat 0%nat)*/e)+m3*((B 2%nat 0%nat-B 1%nat 0%nat)*/e))*/MM) with (-((m1*((B 0%nat 0%nat-B 1%nat 0%nat)*/e)+m3*((B 2%nat 0%nat-B 1%nat 0%nat)*/e))*/MM)) by ring. rewrite E. field. lra.
 - assert (E := Q _ _ _ b1). unfold Rdiv in *. replace (-(m1*((B 0%nat 1%nat-B 1%nat 1%nat)*/e)+m3*((B 2%nat 1%nat-B 1%nat 1%nat)*/e))*/MM) with (-((m1*((B 0%nat 1%nat-B 1%nat 1%nat)*/e)+m3*((B 2%nat 1%nat-B 1%nat 1%nat)*/e))*/MM)) by ring. rewrite E. field. lra. Qed.
Lemma abso_pr T T' eta : 0<=eta -> (forall i, (i<4)%nat -> Rabs (T i-T' i)<=eta) -> forall i j, (i<3)%nat -> (j<2)%nat -> Rabs (abso T i j-abso T' i j)<=sqrt (2*h)*(2*eta).
Proof. intros He H i j Hi Hj. set (e := sqrt (2*h)). assert (e0: 0<e) by (apply sqrt_lt_R0; lra). pose proof (H 0%nat ltac:(lia)) as h0. pose proof (H 1%nat ltac:(lia)) as h1. pose proof (H 2%nat ltac:(lia)) as h2. pose proof (H 3%nat ltac:(lia)) as h3.
 assert (G: forall x x' z z', Rabs (x-x')<=eta -> Rabs (z-z')<=eta -> Rabs ((m1*x+m3*z)/MM-(m1*x'+m3*z')/MM)<=eta). { intros x x' z z' Hx Hz. replace ((m1*x+m3*z)/MM-(m1*x'+m3*z')/MM) with (m1/MM*(x-x')+m3/MM*(z-z')) by (field; lra). assert (p1: 0<m1/MM) by (apply Rdiv_lt_0_compat; lra). assert (p3: 0<m3/MM) by (apply Rdiv_lt_0_compat; lra). assert (p: m1/MM+m3/MM<=1) by (apply Rmult_le_reg_r with MM; [lra|]; replace ((m1/MM+m3/MM)*MM) with (m1+m3) by (field; lra); lra).
   apply Rle_trans with (m1/MM*eta+m3/MM*eta). apply ab2; apply abm; auto; rewrite Rabs_right; lra. rewrite <- Rmult_plus_distr_r. rewrite <- (Rmult_1_l eta) at 2. apply Rmult_le_compat_r; lra. }
 pose proof (G _ _ _ _ h0 h2) as g0. pose proof (G _ _ _ _ h1 h3) as g1.
 assert (F: forall x x' y y', Rabs (x-x')<=eta -> Rabs (y-y')<=eta -> Rabs (e*(x-y)-e*(x'-y'))<=e*(2*eta)). { intros x x' y y' Hx Hy. replace (e*(x-y)-e*(x'-y')) with (e*((x-x')+-(y-y'))) by ring. apply abm. rewrite Rabs_right; lra. replace (2*eta) with (eta+eta) by ring. apply ab2; auto. now rewrite Rabs_Ropp. }
 assert (Z: Rabs (0-0)<=eta) by (rewrite Rminus_diag_eq,Rabs_R0; auto).
 unfold abso. fold e. destruct i as [|[|[|i]]]; [| | |lia]; (destruct j as [|[|j]]; [| |lia]); try (apply F; assumption).
 - pose proof (F _ _ _ _ Z g0) as Q. replace (-(m1*T 0%nat+m3*T 2%nat)/MM) with (0-(m1*T 0%nat+m3*T 2%nat)/MM) by (field; lra). replace (-(m1*T' 0%nat+m3*T' 2%nat)/MM) with (0-(m1*T' 0%nat+m3*T' 2%nat)/MM) by (field; lra). exact Q.
 - pose proof (F _ _ _ _ Z g1) as Q. replace (-(m1*T 1%nat+m3*T 3%nat)/MM) with (0-(m1*T 1%nat+m3*T 3%nat)/MM) by (field; lra). replace (-(m1*T' 1%nat+m3*T' 3%nat)/MM) with (0-(m1*T' 1%nat+m3*T' 3%nat)/MM) by (field; lra). exact Q. Qed.
Theorem vers_but A B : triangle m1 m2 m3 h A -> triangle m1 m2 m3 h B ->
 (forall eta, 0<eta -> exists T2 d, kT m1 m2 m3 T2 = 1 /\ (forall i, (i<4)%nat -> Rabs (T2 i-tri h B i)<=eta) /\ 0<d /\ forall T', kT m1 m2 m3 T' = 1 -> (forall i, (i<4)%nat -> Rabs (T' i-T2 i)<=d) -> exists eps x, 0<eps /\ sep3 x /\ Arrive m3 m2 m1 eps (rev x) (revT (tri h A)) /\ Arrive m1 m2 m3 eps x T') ->
 forall eta, 0<eta -> exists B' d, triangle m1 m2 m3 h B' /\ close eta B' B /\ 0<d /\ forall C, triangle m1 m2 m3 h C -> close d C B' -> joined m1 m2 m3 h A C.
Proof. intros TA TB H eta He. set (e := sqrt (2*h)). assert (e0: 0<e) by (apply sqrt_lt_R0; lra). destruct (tri_k m1 m2 m3 M1 M2 M3 h B Hh TB) as [KB DB]. destruct (dist3_ouv _ DB) as [r [r0 Hr]].
 set (eta' := Rmin r (eta/(2*e))). assert (E': 0<eta' /\ eta'<=r /\ e*(2*eta')<=eta). { unfold eta'. pose proof (Rmin_l r (eta/(2*e))). pose proof (Rmin_r r (eta/(2*e))). split. apply Rmin_glb_lt; auto. apply Rdiv_lt_0_compat; lra. split; auto. apply Rle_trans with (e*(2*(eta/(2*e)))). apply Rmult_le_compat_l; lra. right. field. lra. } destruct E' as [e1 [e2 e3]].
 destruct (H eta' e1) as [T2 [d [K2 [N2 [d0 J]]]]]. assert (D2: dist3 T2) by (apply Hr; intros i Hi; specialize (N2 i Hi); lra).
 exists (abso T2),(d*e/2). split. now apply abso_t. split; [|split].
 - intros i j Hi Hj. rewrite <- (abso_tri B TB i j Hi Hj). eapply Rle_trans; [|exact e3]. apply abso_pr; auto. lra.
 - apply Rdiv_lt_0_compat; [now apply Rmult_lt_0_compat|lra].
 - intros C TC HC. destruct (tri_k m1 m2 m3 M1 M2 M3 h C Hh TC) as [KC _]. destruct (J (tri h C) KC) as [eps [x [x0 [Sx [A1 A2]]]]].
   { pose proof (HC 0%nat 0%nat ltac:(lia) ltac:(lia)) as c0. pose proof (HC 0%nat 1%nat ltac:(lia) ltac:(lia)) as c1. pose proof (HC 1%nat 0%nat ltac:(lia) ltac:(lia)) as c2. pose proof (HC 1%nat 1%nat ltac:(lia) ltac:(lia)) as c3. pose proof (HC 2%nat 0%nat ltac:(lia) ltac:(lia)) as c4. pose proof (HC 2%nat 1%nat ltac:(lia) ltac:(lia)) as c5.
     assert (F: forall x y x' y' t, x'-y' = e*t -> Rabs (x-x')<=d*e/2 -> Rabs (y-y')<=d*e/2 -> Rabs ((x-y)/e-t)<=d). { intros x y x' y' t Et Hx Hy. replace ((x-y)/e-t) with (((x-x')+-(y-y'))*/e). 2: { apply Rmult_eq_reg_r with e; [|lra]. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. replace (((x-y)/e-t)*e) with (x-y-e*t) by (field; lra). rewrite <- Et. ring. }
       apply Rle_trans with (d*e*/e). 2: { right. field. lra. } apply abm. replace (d*e) with (d*e/2+d*e/2) by field. apply ab2; auto. now rewrite Rabs_Ropp. rewrite Rabs_right. lra. apply Rle_ge,Rlt_le. now apply Rinv_0_lt_compat. }
     intros i Hi. destruct i as [|[|[|[|i]]]]; [| | | |lia]; unfold tri; fold e; [apply (F _ _ _ _ _) with (2:=c0) (3:=c2)|apply (F _ _ _ _ _) with (2:=c1) (3:=c3)|apply (F _ _ _ _ _) with (2:=c4) (3:=c2)|apply (F _ _ _ _ _) with (2:=c5) (3:=c3)]; unfold abso; fold e; field; lra. }
   exact (joint m1 m2 m3 M1 M2 M3 h A C eps x Hh x0 TA TC Sx A1 A2). Qed.
End VB.
