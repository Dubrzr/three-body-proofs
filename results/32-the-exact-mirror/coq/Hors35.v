(* Le miroir exact, pour toutes les masses, pour un triangle qui n'est pas plat et un miroir qui ne contient aucun de ses sommets. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Triangles ExactMirror Mots35 Fin35. Open Scope R_scope.
Definition Concl m0 m1 m2 h (A:nat->point) phi := forall eta, 0<eta -> exists A' q, triangle m0 m1 m2 h A' /\ close eta A' A /\ vs m0 m1 m2 h (phi+PI/2) A' (fun i => image phi (A' i)) q.
(* la composante des vitesses le long de la droite des trois etoiles *)
Definition wl phi (a:point) := cos phi*a 1%nat-sin phi*a 0%nat.
Lemma cs_dem phi : cos (phi+PI/2) = -sin phi /\ sin (phi+PI/2) = cos phi. Proof. rewrite cos_plus,sin_plus,cos_PI2,sin_PI2. split; ring. Qed.
Lemma t2 (Q:nat->Prop) : Q 0%nat -> Q 1%nat -> forall j, (j<2)%nat -> Q j. Proof. intros a b j Hj. destruct j as [|[|j]]; auto. lia. Qed.
(* une isometrie envoie un triangle sur un triangle *)
Lemma tri_iso m0 m1 m2 h (f:point->point) A : (forall p p', dist (f p) (f p') = dist p p') -> (forall p, square (f p) = square p) -> (forall j, (j<2)%nat -> exists a b, forall p, f p j = a*p 0%nat+b*p 1%nat) -> triangle m0 m1 m2 h A -> triangle m0 m1 m2 h (fun i => f (A i)).
Proof. intros Hd Hs Hl [C [E [d1 [d2 d3]]]]. split; [|split; [|split; [|split]]]; try now rewrite Hd. intros j Hj. destruct (Hl j Hj) as [a [b L]]. rewrite !L. pose proof (C 0%nat ltac:(lia)) as c0. pose proof (C 1%nat ltac:(lia)) as c1. transitivity (a*(m0*A 0%nat 0%nat+m1*A 1%nat 0%nat+m2*A 2%nat 0%nat)+b*(m0*A 0%nat 1%nat+m1*A 1%nat 1%nat+m2*A 2%nat 1%nat)). ring. rewrite c0,c1. ring. now rewrite !Hs. Qed.
Lemma mir_dist p p' : dist (mir p) (mir p') = dist p p'. Proof. unfold dist,mir. f_equal. ring. Qed.
Lemma mir_sq p : square (mir p) = square p. Proof. unfold square,mir. ring. Qed.
Lemma tp_lin a j : (j<2)%nat -> exists x y, forall p, tp a p j = x*p 0%nat+y*p 1%nat. Proof. revert j. apply t2. exists (cos a),(-sin a). intro p. cbn [tp]. ring. exists (sin a),(cos a). intro p. cbn [tp]. ring. Qed.
Lemma mir_lin j : (j<2)%nat -> exists x y, forall p, mir p j = x*p 0%nat+y*p 1%nat. Proof. revert j. apply t2. exists (-1),0. intro p. cbn [mir]. ring. exists 0,1. intro p. cbn [mir]. ring. Qed.
Section C.
Variables m0 m1 m2 h : R. Hypotheses (M0 : 0<m0) (M1 : 0<m1) (M2 : 0<m2) (Hh : 0<h).
Theorem T1 A phi : triangle m0 m1 m2 h A -> ~ flat A -> 0<wl phi (A 0%nat) -> 0<wl phi (A 2%nat) -> Concl m0 m1 m2 h A phi.
Proof. intros TA Nf W0 W2 eta e0. set (psi := phi+PI/2). destruct (cs_dem phi) as [Cp Sp_]. fold psi in Cp,Sp_. pose proof (cs1_ phi) as cs. pose proof (cs1_ psi) as csp. set (c := cos phi) in *. set (s := sin phi) in *.
 set (B := fun i => mir (tp (-psi) (A i))). assert (B0: forall i, B i 0%nat = -wl phi (A i)) by (intro i; unfold B,wl; cbn [mir tp]; rewrite cos_neg,sin_neg,Cp,Sp_; fold c s; ring). assert (TB: triangle m0 m1 m2 h B). { unfold B. apply (tri_iso m0 m1 m2 h mir (fun i => tp (-psi) (A i))). apply mir_dist. apply mir_sq. apply mir_lin. apply (tri_iso m0 m1 m2 h (tp (-psi)) A); auto. apply tp_dist. apply tp_sq. apply tp_lin. }
 assert (NB: ~ flat B). { intro F. apply Nf. unfold flat in *. unfold B in F. cbn [mir tp] in F. rewrite cos_neg,sin_neg,Cp,Sp_ in F. set (a0 := A 0%nat 0%nat-A 1%nat 0%nat). set (a1 := A 0%nat 1%nat-A 1%nat 1%nat). set (b0 := A 2%nat 0%nat-A 1%nat 0%nat). set (b1 := A 2%nat 1%nat-A 1%nat 1%nat). assert (I: (c*c+s*s)*(a1*b0-a0*b1) = 0) by (unfold a0,a1,b0,b1; lra). rewrite cs in I. lra. }
 destruct (base m0 m1 m2 M0 M1 M2 h B Hh TB NB ltac:(rewrite B0; lra) ltac:(rewrite B0; lra) (eta/2) ltac:(lra)) as [B' [q [TB' [ClB Vq]]]]. destruct (vs_rot m0 m1 m2 h 0 psi _ _ q Vq) as [q' Vq']. rewrite Rplus_0_l in Vq'.
 exists (fun i => tp psi (mir (B' i))),q'. split; [|split].
 - apply (tri_iso m0 m1 m2 h (tp psi) (fun i => mir (B' i))). apply tp_dist. apply tp_sq. apply tp_lin. apply (tri_iso m0 m1 m2 h mir B'); auto. apply mir_dist. apply mir_sq. apply mir_lin.
 - (* A' est proche de A *)
   assert (EA: forall i j, (j<2)%nat -> A i j = tp psi (mir (B i)) j). { intro i. unfold B. apply t2; cbn [tp mir]; rewrite cos_neg,sin_neg. transitivity ((cos psi*cos psi+sin psi*sin psi)*A i 0%nat). rewrite csp. ring. ring. transitivity ((cos psi*cos psi+sin psi*sin psi)*A i 1%nat). rewrite csp. ring. ring. }
   intros i j Hi Hj. rewrite EA by auto. pose proof (ClB i 0%nat Hi ltac:(lia)) as d0. pose proof (ClB i 1%nat Hi ltac:(lia)) as d1. pose proof (COS_bound psi) as cb. pose proof (SIN_bound psi) as sb. assert (Q: forall k x e, -1<=k<=1 -> Rabs x<=e -> Rabs (k*x)<=e) by (intros k x e Hk Hx; rewrite Rabs_mult; assert (Rabs k<=1) by (apply Rabs_le; lra); pose proof (Rabs_pos x); pose proof (Rabs_pos k); apply Rle_trans with (1*Rabs x); [apply Rmult_le_compat_r; lra|lra]). revert j Hj. apply t2; cbn [tp mir].
   + replace (cos psi*-B' i 0%nat-sin psi*B' i 1%nat-(cos psi*-B i 0%nat-sin psi*B i 1%nat)) with (-(cos psi*(B' i 0%nat-B i 0%nat))+-(sin psi*(B' i 1%nat-B i 1%nat))) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_Ropp. pose proof (Q _ _ _ cb d0). pose proof (Q _ _ _ sb d1). lra.
   + replace (sin psi*-B' i 0%nat+cos psi*B' i 1%nat-(sin psi*-B i 0%nat+cos psi*B i 1%nat)) with (-(sin psi*(B' i 0%nat-B i 0%nat))+cos psi*(B' i 1%nat-B i 1%nat)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_Ropp. pose proof (Q _ _ _ sb d0). pose proof (Q _ _ _ cb d1). lra.
 - (* le depart est exactement l'image de l'arrivee *)
   eapply vs_ext; [|exact Vq']. intros i j Hi Hj. split; auto. revert j Hj. apply t2; unfold image; cbn [tp mir]; rewrite cos_2a,sin_2a,Cp,Sp_; fold c s.
   + transitivity ((c*c+s*s)*(-s*B' i 0%nat-c*B' i 1%nat)). rewrite cs. ring. ring. + transitivity ((c*c+s*s)*(c*B' i 0%nat+-s*B' i 1%nat)). rewrite cs. ring. ring. Qed.
Lemma demi_tour A phi : Concl m0 m1 m2 h A (phi+PI) -> Concl m0 m1 m2 h A phi.
Proof. intros H eta e0. destruct (H eta e0) as [A' [q [T [Cl V]]]]. exists A',q. split; auto. split; auto. assert (I: forall x p j, image (x+PI) p j = image x p j). { intros x p j. unfold image. replace (2*(x+PI)) with (2*x+2*PI) by ring. rewrite cos_plus,sin_plus,cos_2PI,sin_2PI. destruct j; ring. } destruct V as [N [C [E [DA [DB SY]]]]]. split; auto. split; auto. split; auto. split; auto. split.
 - intros i j Hi Hj eps ep. rewrite <- (I phi (A' i) j). now apply DB. - intros i t j Hi Hj. rewrite SY by auto. replace (phi+PI+PI/2) with (phi+PI/2+PI) by ring. apply I. Qed.
Lemma wl_pi phi a : wl (phi+PI) a = -wl phi a. Proof. unfold wl. rewrite neg_cos,neg_sin. ring. Qed.
End C.
Lemma tri_01 m0 m1 m2 h A : triangle m0 m1 m2 h A -> triangle m1 m0 m2 h (fun i => A (s01 i)).
Proof. intros [C [E [d1 [d2 d3]]]]. split; [|split; [|split; [|split]]]; cbn [s01]; auto. intros j Hj. pose proof (C j Hj). lra. lra. now rewrite dsy. Qed.
Lemma tri_12 m0 m1 m2 h A : triangle m0 m1 m2 h A -> triangle m0 m2 m1 h (fun i => A (s12 i)).
Proof. intros [C [E [d1 [d2 d3]]]]. split; [|split; [|split; [|split]]]; cbn [s12]; auto. intros j Hj. pose proof (C j Hj). lra. lra. now rewrite dsy. Qed.
Lemma Concl_ext m0 m1 m2 h A A2 phi : (forall i j, (i<3)%nat -> A i j = A2 i j) -> Concl m0 m1 m2 h A phi -> Concl m0 m1 m2 h A2 phi.
Proof. intros E H eta e0. destruct (H eta e0) as [A' [q [T [Cl V]]]]. exists A',q. split; auto. split; auto. intros i j Hi Hj. rewrite <- E by auto. now apply Cl. Qed.
Lemma C01 m0 m1 m2 h A phi : Concl m1 m0 m2 h (fun i => A (s01 i)) phi -> Concl m0 m1 m2 h A phi.
Proof. intros H eta e0. destruct (H eta e0) as [A' [q [T [Cl V]]]]. destruct (vs_01 _ _ _ _ _ _ _ q V) as [q' V']. exists (fun i => A' (s01 i)),q'. split. now apply tri_01. split; auto. intros i j Hi Hj. destruct (s3_ i Hi) as [a [_ [b _]]]. pose proof (Cl (s01 i) j a Hj) as c. cbv beta in c. now rewrite b in c. Qed.
Lemma C12 m0 m1 m2 h A phi : Concl m0 m2 m1 h (fun i => A (s12 i)) phi -> Concl m0 m1 m2 h A phi.
Proof. intros H eta e0. destruct (H eta e0) as [A' [q [T [Cl V]]]]. destruct (vs_12 _ _ _ _ _ _ _ q V) as [q' V']. exists (fun i => A' (s12 i)),q'. split. now apply tri_12. split; auto. intros i j Hi Hj. destruct (s3_ i Hi) as [_ [a [_ b]]]. pose proof (Cl (s12 i) j a Hj) as c. cbv beta in c. now rewrite b in c. Qed.
Lemma flat01 A : flat (fun i => A (s01 i)) -> flat A. Proof. unfold flat. cbn [s01]. lra. Qed.
Lemma flat12 A : flat (fun i => A (s12 i)) -> flat A. Proof. unfold flat. cbn [s12]. lra. Qed.
Theorem hors m0 m1 m2 h A phi : 0<m0 -> 0<m1 -> 0<m2 -> 0<h -> triangle m0 m1 m2 h A -> ~ flat A -> (forall i, (i<3)%nat -> wl phi (A i)<>0) -> Concl m0 m1 m2 h A phi.
Proof. intros M0 M1 M2 Hh TA Nf Nz.
 pose proof (Nz 0%nat ltac:(lia)) as z0. pose proof (Nz 1%nat ltac:(lia)) as z1. pose proof (Nz 2%nat ltac:(lia)) as z2. pose proof TA as [C _]. pose proof (C 0%nat ltac:(lia)) as c0. pose proof (C 1%nat ltac:(lia)) as c1.
   assert (S0: m0*wl phi (A 0%nat)+m1*wl phi (A 1%nat)+m2*wl phi (A 2%nat) = 0) by (unfold wl; transitivity (cos phi*(m0*A 0%nat 1%nat+m1*A 1%nat 1%nat+m2*A 2%nat 1%nat)-sin phi*(m0*A 0%nat 0%nat+m1*A 1%nat 0%nat+m2*A 2%nat 0%nat)); [ring|rewrite c0,c1; ring]).
   assert (P01: triangle m1 m0 m2 h (fun i => A (s01 i))) by now apply tri_01. assert (P12: triangle m0 m2 m1 h (fun i => A (s12 i))) by now apply tri_12. assert (F01: ~ flat (fun i => A (s01 i))) by (intro F; apply Nf; now apply flat01). assert (F12: ~ flat (fun i => A (s12 i))) by (intro F; apply Nf; now apply flat12).
   assert (Ps: forall m x, 0<m -> 0<x -> 0<m*x) by (intros; now apply Rmult_lt_0_compat). assert (Ng: forall m x, 0<m -> x<0 -> m*x<0) by (intros m x Hm Hx; pose proof (Ps m (-x) Hm ltac:(lra)); lra).
   destruct (Rlt_dec 0 (wl phi (A 0%nat))) as [a0|a0]; destruct (Rlt_dec 0 (wl phi (A 1%nat))) as [a1|a1]; destruct (Rlt_dec 0 (wl phi (A 2%nat))) as [a2|a2].
   - exfalso. pose proof (Ps _ _ M0 a0). pose proof (Ps _ _ M1 a1). pose proof (Ps _ _ M2 a2). lra.
   - (* 2 est seule, en dessous *) apply C12. apply T1; auto.
   - (* 1 est seule *) apply T1; auto.
   - (* 0 est seule, au-dessus *) apply demi_tour. apply C01. apply T1; auto; rewrite wl_pi; cbn [s01]; lra.
   - (* 0 est seule, en dessous *) apply C01. apply T1; auto.
   - (* 1 est seule, au-dessus *) apply demi_tour. apply T1; auto; rewrite wl_pi; lra.
   - (* 2 est seule, au-dessus *) apply demi_tour. apply C12. apply T1; auto; rewrite wl_pi; cbn [s12]; lra.
   - exfalso. pose proof (Ng m0 (wl phi (A 0%nat)) M0 ltac:(lra)). pose proof (Ng m1 (wl phi (A 1%nat)) M1 ltac:(lra)). pose proof (Ng m2 (wl phi (A 2%nat)) M2 ltac:(lra)). lra. Qed.
