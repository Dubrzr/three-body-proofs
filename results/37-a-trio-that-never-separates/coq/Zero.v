(* Le trajet d'arrivee conduit exactement a la section : la distance des etoiles 1 et 2 y est stationnaire. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog2 Boule2 Champ2 Flot2 Flot3 Mat2 Pasok2 Long2 Orb2 Geo2 Inv2 Arr Arr2. Import ListNotations. Open Scope R_scope.
Lemma lin_zero (w c:R->R) A B t0 : (forall t, A<t<B -> is_derive w t (c t*w t) /\ continuous c t) -> A<t0<B -> w t0 = 0 -> forall t, A<t<B -> w t = 0.
Proof. intros H H0 E t Ht. set (a := Rmin t0 t). set (b := Rmax t0 t). assert (Hab: A<a /\ b<B /\ a<=b /\ a<=t0<=b /\ a<=t<=b) by (unfold a,b,Rmin,Rmax; destruct (Rle_dec t0 t); lra). destruct Hab as [Aa [Bb [ab [t0ab tab]]]].
 destruct (majf c a b ab) as [K [K0 HK]]. { intros z Hz. apply H. lra. }
 pose proof (gron (fun t => w t*w t) (fun t => 2*c t*(w t*w t)) (2*K) a b t0 t ltac:(lra) t0ab tab) as Q. cbv beta in Q.
 assert (P: w t*w t<=0). { apply Q. - intros z Hz. eapply dval. apply (dmul w w); apply H; lra. ring.
  - intros z Hz. pose proof (HK z Hz) as h1. assert (h2: 0<=w z*w z) by nra. rewrite !Rabs_mult,(Rabs_right 2) by lra. rewrite <- Rabs_mult,(Rabs_right (w z*w z)) by lra. apply Rmult_le_compat_r; auto. lra. - rewrite E. ring. } nra. Qed.
Section Z.
Variables (w:R->vec)(Y0:vec)(e':R).
Hypotheses (e0:0<e')(Sw:forall t, -e'<t<31/32+e' -> forall i, (i<13)%nat -> is_derive (fun t => w t i) t (cfin (w t) i))(H0:forall i, (i<13)%nat -> w 0 i = wi Y0 i)(P0:0<a1f Y0).
Notation I0 := (fun s => -e'<s<31/32+e').
Lemma dw s i : I0 s -> (i<11)%nat -> is_derive (fun s => w s i) s (-(w s 12%nat*w s 11%nat)*F (w s) i).
Proof. intros Is Hi. pose proof (Sw s Is i ltac:(lia)) as D. unfold cfin in D. replace (Nat.ltb i 11) with true in D by (symmetry; now apply Nat.ltb_lt). exact D. Qed.
Lemma da1 s : I0 s -> is_derive (fun s => a1f (w s)) s (-(w s 12%nat*w s 11%nat)*a2f (w s)).
Proof. intro Is. pose proof (fun i Hi => dw s i Is Hi) as D. unfold a1f. cbn [F]. unf. eapply dval. dv; apply D; lia. unfold a2f. cbn [F L]. unf. cbn [F]. unf. ring. Qed.
Lemma A12 s : I0 s -> w s 12%nat = w 0 12%nat.
Proof. intro Is. apply (const (fun s => w s 12%nat) (-e') (31/32+e')); try lra. intros t Ht. exact (Sw t Ht 12%nat ltac:(lia)). Qed.
Lemma k_inv s : I0 s -> w s 11%nat*a1f (w s) = 1.
Proof. intro Is. assert (Z: (fun s => w s 11%nat*a1f (w s)-1) s = 0); [|cbv beta in Z; lra]. apply (lin_zero (fun s => w s 11%nat*a1f (w s)-1) (fun s => w s 12%nat*(w s 11%nat*w s 11%nat)*a2f (w s)) (-e') (31/32+e') 0); auto; try lra.
 - intros t Ht. split. + eapply dval. apply dsub; [|apply dcst]. apply (dmul (fun s => w s 11%nat) (fun s => a1f (w s))). exact (Sw t Ht 11%nat ltac:(lia)). now apply da1. unfold cfin. cbn [Nat.ltb Nat.leb Nat.eqb]. ring.
  + assert (C: forall i, (i<13)%nat -> continuous (fun s => w s i) t) by (intros i Hi; eapply cont_der; now apply Sw). assert (E: exists d, is_derive (fun s => w s 12%nat*(w s 11%nat*w s 11%nat)*a2f (w s)) t d). { eexists. unfold a2f. cbn [F L]. unf. cbn [F]. unf. dv; apply Sw; auto; lia. } destruct E as [d E]. eapply cont_der; exact E.
 - rewrite (H0 11%nat) by lia. unfold wi. cbn [Nat.ltb Nat.leb Nat.eqb]. replace (a1f (w 0)) with (a1f Y0). pose proof (sqrt_lt_R0 _ P0) as S. pose proof (sqrt_sqrt _ (Rlt_le _ _ P0)) as Q. rewrite <- Q at 3. field. lra.
  assert (E: forall i, (i<11)%nat -> w 0 i = Y0 i) by (intros i Hi; rewrite H0 by lia; unfold wi; now replace (Nat.ltb i 11) with true by (symmetry; now apply Nat.ltb_lt)). unfold a1f. rewrite !(F_ext (w 0) Y0) by (auto; lia). rewrite !E by lia. reflexivity. Qed.
Theorem sg_fin : sgf (w (31/32)) = 0.
Proof. set (A := w 0 12%nat). assert (E: forall s, I0 s -> sgf (w s)+A*s = sgf (w 0)+A*0). { intros s Is. apply (const (fun s => sgf (w s)+A*s) (-e') (31/32+e')); try lra. intros t Ht. pose proof (fun i Hi => dw t i Ht Hi) as D. eapply dval. apply (dadd (fun s => sgf (w s)) (fun s => A*s)). unfold sgf. dv; apply D; lia. apply (dsca (fun s => s) A). apply (is_derive_id (K:=R_AbsRing)).
  unfold A. rewrite <- (A12 t Ht). change (one:R_AbsRing) with 1. pose proof (k_inv t Ht) as K. unfold a1f in K. cbn [F] in K |- *. transitivity (w t 12%nat*(1-w t 11%nat*(w t 6%nat*w t 6%nat+w t 7%nat*w t 7%nat+(w t 2%nat*Fb_ (w t 0%nat*G3 (w t)) (w t 2%nat*G2 (w t)) (X1 (w t)*G1 (w t))+w t 3%nat*Fb_ (w t 1%nat*G3 (w t)) (w t 3%nat*G2 (w t)) (Y1 (w t)*G1 (w t)))))). ring. rewrite K. ring. }
 specialize (E (31/32) ltac:(lra)). assert (A = 32*sgf Y0/31) by (unfold A; rewrite H0 by lia; reflexivity). assert (sgf (w 0) = sgf Y0) by (unfold sgf; rewrite !H0 by lia; reflexivity). lra. Qed.
End Z.
