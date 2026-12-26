(* Assemblage : le mouvement calcule jusqu'a l'instant T_, puis l'evasion, puis le passe par symetrie. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Local Outils Fuite Fuite2 Fuite3 Newton19 Unic19 Pasok2. Import ListNotations. Open Scope R_scope.
Lemma arcB_sol x T y : arcB x T y -> exists f e, 0<e /\ 0<=T /\ solB f (-e) (T+e) /\ eq11 (f 0) x /\ eq11 (f T) y.
Proof. intros [P0_ [z [e [e0 [S [H0 HT]]]]]]. exists (fun t i => z t i false),e. split; auto. split; auto. split. exact (sol_comp z _ _ false S). split; intros i Hi. exact (H0 i false Hi). exact (HT i false Hi). Qed.
Lemma En_arc x T y : arcB x T y -> En y = En x.
Proof. intro A. destruct (arcB_sol _ _ _ A) as [f [e [e0 [T0 [S [F0 FT]]]]]]. assert (X: forall u v, eq11 u v -> En u = En v) by (intros u v H; unfold En,U1,V1; rewrite !H by lia; reflexivity). rewrite <- (X _ _ F0),<- (X _ _ FT).
 symmetry. apply Rle_antisym. - apply (croit (fun t => En (f t)) (fun _ => 0) 0 T); auto. intros t Ht. apply (d_En f (-e) (T+e) S). lra. intros; lra.
 - assert (Q: -En (f 0)<=-En (f T)). { apply (croit (fun t => -En (f t)) (fun _ => -0) 0 T); auto. intros t Ht. apply dopp,(d_En f (-e) (T+e) S). lra. intros; lra. } lra. Qed.
Lemma En_dep : En (full dep) = E0. Proof. unfold En,U1,V1,E0. rewrite !full_dep. field. Qed.
Section Tot.
Variables (x8:vec)(T_:R). Hypotheses (HA:arcB (full dep) T_ (full x8))(HN:net x8)(T1:62<=T_<=621/10)(HS:887/100<=Sx (full x8))(HW:271/100<=Wx (full x8))(HL:Lb (full x8)<=-(3355/10000))(HG:2/3<full x8 10%nat).
Lemma critique : crit (full x8).
Proof. split. apply (full_bon _ HN). split. rewrite (En_arc _ _ _ HA). apply En_dep. split. lra. split. lra. set (s := Sx (full x8)-5/6). assert (s0: 803/100<=s) by (unfold s; lra). split; [|split; auto].
 - assert (/s<=/(803/100)) by (apply Rinv_le_contravar; lra). assert ((271/100)^2<=Wx (full x8)^2) by (apply pow_incr; lra). lra.
 - assert (/s^2<=/((803/100)^2)) by (apply Rinv_le_contravar; [lra|apply pow_incr; lra]). lra. Qed.
Theorem total : exists R:R->vec, (forall A, solB R (-A) A) /\ eq11 (R 0) (full dep) /\ (forall t, bonG (R t)) /\ (forall t, eq11 (R (-t)) (trv (R t))) /\ forall t, 63<=t -> 2/3<R t 10%nat /\ 10+2*(t-63)<=Sx (R t).
Proof. destruct (arcB_sol _ _ _ HA) as [f [e [e0 [_ [Sf [F0 FT]]]]]].
 assert (H0: exists f0, solB f0 (-e) e /\ eq11 (f0 0) (full x8)). { exists (fun t => f (t- -T_)). split. eapply solB_inc; [| |exact (solB_dec f _ _ (-T_) Sf)]; lra. replace (0- -T_) with T_ by ring. exact FT. }
 destruct (pour_toujours (full x8) e e0 critique H0) as [SQ Q0]. set (Q := Qt (full x8) e) in *.
 set (P := fun t => if Rle_dec t T_ then f t else Q (t-T_)).
 assert (SP: forall A, solB P (-e) A). { intro A. set (B := Rmax A (T_+1)). assert (B1: A<=B) by apply Rmax_l. assert (B2: T_+1<=B) by apply Rmax_r. apply (solB_inc P (-e) B); try lra. apply (colleB f (fun t => Q (t-T_)) T_ (-e) B e); auto; try lra. eapply solB_inc; [| |exact (solB_dec Q _ _ T_ (SQ (B-T_)))]; lra.
   intros i Hi. rewrite Rminus_diag_eq by reflexivity. now rewrite FT,Q0. }
 assert (P0: eq11 (P 0) (full dep)) by (unfold P; destruct (Rle_dec 0 T_); [exact F0|lra]).
 assert (Rp: repos (P 0)) by (unfold repos; rewrite !P0 by lia; rewrite !full_dep; auto).
 set (R := fun t => if Rle_dec t 0 then trv (P (-t)) else P t).
 assert (SR: forall A, 0<A -> solB R (-A) A). { intros A A0. apply (miroir P A A0 Rp). intros t Ht i Hi. apply (SP A); auto. lra. }
 assert (R0_: eq11 (R 0) (full dep)). { unfold R. destruct (Rle_dec 0 0) as [_|n]; [|lra]. intros i Hi. rewrite Ropp_0,(trv_repos _ Rp i Hi). now apply P0. }
 exists R. split; [|split; [exact R0_|split; [|split]]].
 - intro A. apply (solB_inc R (-Rmax 1 A) (Rmax 1 A)); try (apply SR; pose proof (Rmax_l 1 A); lra); pose proof (Rmax_r 1 A); lra.
 - intro t. set (A := Rabs t+1). assert (A0: 0<A /\ -A<t<A). { unfold A. pose proof (Rabs_pos t). pose proof (Rle_abs t). pose proof (Rle_abs (-t)) as K. rewrite Rabs_Ropp in K. lra. } apply (bon_flot R (-A) A 0); [apply SR; lra|lra| |lra].
   assert (E: bonG (full dep)) by apply full_bon,net_dep. unfold bonG,bonp,r3,r2,r1,X1,Y1 in *. rewrite !R0_ by lia. exact E.
 - assert (TT_: forall v i, (i<11)%nat -> trv (trv v) i = v i) by (intros v i Hi; cas i 11%nat; try lia; cbn [trv]; ring).
   intros t i Hi. unfold R. destruct (Rle_dec (-t) 0) as [a|a],(Rle_dec t 0) as [b|b]; try lra. replace t with 0 by lra. now rewrite !Ropp_0,TT_,(trv_repos _ Rp i Hi). now rewrite Ropp_involutive. now rewrite TT_.
 - intros t Ht. unfold R. destruct (Rle_dec t 0) as [a|_]; [lra|]. unfold P. destruct (Rle_dec t T_) as [a|n].
   + lra.
   + set (s := t-T_). assert (s0: 0<s) by (unfold s; lra). assert (Cr: crit (Q 0)) by (apply (crit_ext (full x8)); [intros i Hi; symmetry; now apply Q0|apply critique]).
     destruct (loin_vite Q e (s+1) e0 ltac:(lra) (SQ (s+1)) Cr s ltac:(lra)) as [a [_ [b _]]]. split; auto. assert (E: Sx (Q 0) = Sx (full x8)) by (unfold Sx; rewrite !Q0 by lia; reflexivity). rewrite E in b. unfold s in *. lra. Qed.
End Tot.
