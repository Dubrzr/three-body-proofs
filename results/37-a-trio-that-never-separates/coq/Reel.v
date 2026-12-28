(* Les changements de variables de la forme normale respectent le retournement du temps, et sont bilipschitziens pres de 0. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Subst Subst2 Etat Kam1 Kam2 An Germ Norm Mots Grando Etape Etape2 Lineaire Base Forme Forme2 Dev Uni Fin4 Kamap. Import ListNotations. Open Scope R_scope.
(* ---- retournement ---- *)
Lemma Cc_r c : snd c = 0 -> Cconj c = c. Proof. intro H. destruct c as [a b]. cbn in *. subst. unfold Cconj; cbn. f_equal. ring. Qed.
Lemma zz_mir X j : zz (mir X) j = Cconj (zz X j).
Proof. destruct j as [|[|[|j]]]; unfold zz,mir,sig,Cconj; cbn [Nat.ltb Nat.leb fst snd]; f_equal; ring. Qed.
Lemma mir_rv a b : rv (Cconj a) (Cconj b) = mir (rv a b).
Proof. apply functional_extensionality. intro i. destruct i as [|[|[|[|i]]]]; unfold rv,mir,sig,Cconj; cbn [Nat.ltb Nat.leb fst snd]; ring. Qed.
Lemma Ph_mir k F X : (forall j w, (j<2)%nat -> snd (F j w) = 0) -> Ph k F (mir X) = mir (Ph k F X).
Proof. intro H. unfold Ph. rewrite <- mir_rv. assert (E: forall j, (j<2)%nat -> (zz (mir X) j+pw k (F j) (zz (mir X)))%C = Cconj (zz X j+pw k (F j) (zz X))%C).
 { intros j Hj. rewrite Cc_plus,zz_mir. f_equal. rewrite (pw_conj k (F j) (zz X) (zz (mir X))) by (intros; apply zz_mir). apply pw_ext'. intro w. symmetry. apply Cc_r. now apply H. }
 rewrite !E by lia. reflexivity. Qed.
Lemma S0_mir v X : S0 v (mir X) = mir (S0 v X).
Proof. apply functional_extensionality. intro i. destruct i as [|[|[|[|i]]]]; unfold S0,mir,sig; cbn [Nat.ltb Nat.leb]; ring. Qed.
Lemma S1_mir v X : S1 v (mir X) = mir (S1 v X).
Proof. apply functional_extensionality. intro i. destruct i as [|[|[|[|i]]]]; unfold S1,mir,sig; cbn [Nat.ltb Nat.leb]; ring. Qed.
Lemma mir_mir X : mir (mir X) = X. Proof. apply functional_extensionality. intro i. unfold mir,sig. destruct (i<?2)%nat; ring. Qed.
Lemma Fs_r u c j w : (j<2)%nat -> snd (Fs u c j w) = 0. Proof. intro H. destruct j as [|[|j]]; try lia; reflexivity. Qed.
Lemma Gs_r u c j w : (j<2)%nat -> snd (Gs u c j w) = 0. Proof. intro H. destruct j as [|[|j]]; try lia; reflexivity. Qed.
Lemma F2_r v j w : (j<2)%nat -> snd (F2 v j w) = 0. Proof. intro H. destruct j as [|[|j]]; try lia; reflexivity. Qed.
Lemma G2_r v j w : (j<2)%nat -> snd (G2 v j w) = 0. Proof. intro H. destruct j as [|[|j]]; try lia; reflexivity. Qed.
Lemma op_r c : snd c = 0 -> snd (-c)%C = 0. Proof. destruct c as [a b]. cbn. intros ->. ring. Qed.
Theorem Phie_mir v e X : Phie v e (mir X) = mir (Phie v e X).
Proof. unfold Phie. rewrite Ph_mir by (intros; now apply Fs_r). rewrite Ph_mir by (intros; now apply Fs_r). rewrite Ph_mir by (intros; now apply F2_r). apply S0_mir. Qed.
Theorem Psie_mir v e X : Psie v e (mir X) = mir (Psie v e X).
Proof. unfold Psie. rewrite S1_mir. rewrite Ph_mir by (intros; apply op_r; now apply G2_r). rewrite Ph_mir by (intros; apply op_r; now apply Gs_r). apply Ph_mir. intros; apply op_r; now apply Gs_r. Qed.
(* ---- bilipschitzien ---- *)
Definition b4 (X:vec) (r:R) := forall i, (i<4)%nat -> Rabs (X i)<=r.
Definition e4 (d:R) (X Y:vec) := forall i, (i<4)%nat -> Rabs (X i-Y i)<=d.
Definition bili (f:vec->vec) := (forall i, (i<4)%nat -> f z0 i = 0) /\ exists K r, 0<K /\ 0<r /\ forall X Y d, b4 X r -> b4 Y r -> 0<=d -> (e4 d X Y -> e4 (K*d) (f X) (f Y)) /\ (e4 d (f X) (f Y) -> e4 (K*d) X Y).
Lemma b4_le X r r' : r<=r' -> b4 X r -> b4 X r'. Proof. intros H B i Hi. specialize (B i Hi). lra. Qed.
Lemma e4_le X Y r r' : r<=r' -> e4 r X Y -> e4 r' X Y. Proof. intros H B i Hi. specialize (B i Hi). lra. Qed.
Lemma b4_z r : 0<=r -> b4 z0 r. Proof. intros H i Hi. unfold z0. now rewrite Rabs_R0. Qed.
Lemma e4_z X r : b4 X r <-> e4 r X z0. Proof. split; intros H i Hi; specialize (H i Hi); unfold z0 in *; rewrite ?Rminus_0_r in *; auto. Qed.
Lemma bili_b f : bili f -> exists K r, 0<K /\ 0<r /\ (forall X Y d, b4 X r -> b4 Y r -> 0<=d -> (e4 d X Y -> e4 (K*d) (f X) (f Y)) /\ (e4 d (f X) (f Y) -> e4 (K*d) X Y)) /\ forall X t, 0<=t<=r -> b4 X t -> b4 (f X) (K*t).
Proof. intros [Z [K [r [K0 [r0 H]]]]]. exists K,r. repeat split; auto; try (now apply H). intros X t Ht B. destruct (H X z0 t (b4_le _ t r ltac:(lra) B) (b4_z r ltac:(lra)) ltac:(lra)) as [Q _]. specialize (Q (proj1 (e4_z X t) B)). intros i Hi. specialize (Q i Hi). rewrite (Z i Hi),Rminus_0_r in Q. exact Q. Qed.
Theorem bili_comp f g : (forall X Y, (forall i, (i<4)%nat -> X i = Y i) -> forall i, (i<4)%nat -> g X i = g Y i) -> bili f -> bili g -> bili (fun X => g (f X)).
Proof. intros G Hf Hg. destruct (bili_b f Hf) as [K [r [K0 [r0 [H B]]]]]. destruct Hf as [Zf _]. destruct Hg as [Zg [L [s [L0 [s0 Q]]]]]. split. intros i Hi. rewrite (G (f z0) z0); auto.
 exists (L*K),(Rmin r (s/K)). assert (P: 0<s/K) by (apply Rdiv_lt_0_compat; auto). split. now apply Rmult_lt_0_compat. split. now apply Rmin_glb_lt. intros X Y d BX BY d0. pose proof (Rmin_l r (s/K)) as l1. pose proof (Rmin_r r (s/K)) as l2. pose proof (Rmin_glb_lt _ _ _ r0 P) as l3. set (t := Rmin r (s/K)) in *.
 assert (KT: K*t<=s). { apply Rle_trans with (K*(s/K)). apply Rmult_le_compat_l; lra. right. field. lra. }
 assert (FX: b4 (f X) s) by (apply (b4_le _ (K*t)); auto; apply B; auto; lra). assert (FY: b4 (f Y) s) by (apply (b4_le _ (K*t)); auto; apply B; auto; lra). assert (BX': b4 X r) by (now apply (b4_le _ t)). assert (BY': b4 Y r) by (now apply (b4_le _ t)).
 split; intro E. - rewrite Rmult_assoc. apply (Q (f X) (f Y) (K*d)); auto. apply Rmult_le_pos; lra. now apply (H X Y d). - replace (L*K*d) with (K*(L*d)) by ring. apply (H X Y (L*d)); auto. apply Rmult_le_pos; lra. now apply (Q (f X) (f Y) d). Qed.
Lemma Ph_ext k F X Y : (forall i, (i<4)%nat -> X i = Y i) -> forall i, (i<4)%nat -> Ph k F X i = Ph k F Y i.
Proof. intros H i _. assert (E: forall j, zz X j = zz Y j) by (intro j; destruct j as [|[|[|j]]]; unfold zz; rewrite !H by lia; reflexivity). unfold Ph. rewrite !E. rewrite (pw_ext k (F 0%nat) (F 0%nat) (zz X) (zz Y)),(pw_ext k (F 1%nat) (F 1%nat) (zz X) (zz Y)) by auto. reflexivity. Qed.
Lemma mx4 X Y : exists D i, (i<4)%nat /\ D = Rabs (X i-Y i) /\ e4 D X Y.
Proof. assert (G: forall n, exists D i, (i<S n)%nat /\ D = Rabs (X i-Y i) /\ forall k, (k<S n)%nat -> Rabs (X k-Y k)<=D). { induction n as [|n [D [i [Hi [E H]]]]]. exists (Rabs (X 0%nat-Y 0%nat)),0%nat. repeat split; auto. intros k Hk. replace k with 0%nat by lia. lra.
  destruct (Rle_dec (Rabs (X (S n)-Y (S n))) D) as [l|l]. exists D,i. repeat split; auto; try lia. intros k Hk. destruct (Nat.eq_dec k (S n)) as [->|N]; auto. apply H. lia. exists (Rabs (X (S n)-Y (S n))),(S n). repeat split; auto. intros k Hk. destruct (Nat.eq_dec k (S n)) as [->|N]. lra. pose proof (H k ltac:(lia)). lra. }
 destruct (G 3%nat) as [D [i [Hi [E H]]]]. exists D,i. repeat split; auto. Qed.
Lemma proche (f:vec->vec) X Y d : 0<=d -> (forall D, 0<=D -> e4 D X Y -> forall i, (i<4)%nat -> Rabs ((f X i-f Y i)-(X i-Y i))<=D/2) -> (e4 d X Y -> e4 (2*d) (f X) (f Y)) /\ (e4 d (f X) (f Y) -> e4 (2*d) X Y).
Proof. intros d0 H. split; intro E.
 - intros i Hi. pose proof (H d d0 E i Hi) as h. pose proof (E i Hi) as e. replace (f X i-f Y i) with (((f X i-f Y i)-(X i-Y i))+(X i-Y i)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra.
 - destruct (mx4 X Y) as [D [i [Hi [ED B]]]]. assert (D0: 0<=D) by (subst D; apply Rabs_pos). pose proof (H D D0 B i Hi) as h. pose proof (E i Hi) as e. assert (D<=2*d). { rewrite Rabs_minus_sym in h. assert (Rabs (X i-Y i)<=Rabs ((X i-Y i)-(f X i-f Y i))+Rabs (f X i-f Y i)). { replace (X i-Y i) with (((X i-Y i)-(f X i-f Y i))+(f X i-f Y i)) at 1 by ring. apply Rabs_triang. } lra. } now apply (e4_le X Y D). Qed.
Lemma zz_b X t : b4 X t -> bz (zz X) (2*t).
Proof. intros B i Hi. pose proof (B 0%nat ltac:(lia)). pose proof (B 1%nat ltac:(lia)). pose proof (B 2%nat ltac:(lia)). pose proof (B 3%nat ltac:(lia)). destruct i as [|[|[|[|i]]]]; try lia; unfold zz; (eapply Rle_trans; [apply mod2|]); rewrite ?Rabs_Ropp; lra. Qed.
Lemma zz_e X Y d : e4 d X Y -> forall i, (i<4)%nat -> Cmod (zz X i-zz Y i)%C<=2*d.
Proof. intros B i Hi. pose proof (B 0%nat ltac:(lia)). pose proof (B 1%nat ltac:(lia)). pose proof (B 2%nat ltac:(lia)). pose proof (B 3%nat ltac:(lia)). destruct i as [|[|[|[|i]]]]; try lia; unfold zz,Cminus,Cplus,Copp; cbn [fst snd]; (eapply Rle_trans; [apply mod2|]).
 change (Rabs (X 0%nat-Y 0%nat)+Rabs (X 2%nat-Y 2%nat)<=2*d). lra. change (Rabs (X 1%nat-Y 1%nat)+Rabs (X 3%nat-Y 3%nat)<=2*d). lra.
 replace (-X 2%nat+--Y 2%nat) with (-(X 2%nat-Y 2%nat)) by ring. rewrite Rabs_Ropp. change (Rabs (X 0%nat-Y 0%nat)+Rabs (X 2%nat-Y 2%nat)<=2*d). lra. replace (-X 3%nat+--Y 3%nat) with (-(X 3%nat-Y 3%nat)) by ring. rewrite Rabs_Ropp. change (Rabs (X 1%nat-Y 1%nat)+Rabs (X 3%nat-Y 3%nat)<=2*d). lra. Qed.
Theorem bili_Ph k F : (2<=k)%nat -> bili (Ph k F).
Proof. intro Hk. split. { intros i Hi. unfold Ph. rewrite !pw_z0 by lia. destruct i as [|[|[|[|i]]]]; try lia; unfold rv,zz,z0; cbn [fst snd Cplus RtoC]; ring. }
 destruct k as [|[|k]]; try lia. destruct (pw_lip (S k) (F 0%nat)) as [M0 [m0 H0]]. destruct (pw_lip (S k) (F 1%nat)) as [M1 [m1 H1]]. set (M := M0+M1). assert (Mp: 0<8*(M+1)) by (unfold M; lra). exists 2,(Rmin (1/2) (/(8*(M+1)))). pose proof (Rinv_0_lt_compat _ Mp) as Ip. split. lra. split. apply Rmin_glb_lt; lra.
 intros X Y d BX BY d0. pose proof (Rmin_l (1/2) (/(8*(M+1)))) as l1. pose proof (Rmin_r (1/2) (/(8*(M+1)))) as l2. assert (r0: 0<Rmin (1/2) (/(8*(M+1)))) by (apply Rmin_glb_lt; lra). set (r := Rmin (1/2) (/(8*(M+1)))) in *.
 assert (T: M*((2*r)^S k)<=1/4). { assert (P: (2*r)^k<=1). { rewrite <- (pow1 k). apply pow_incr. lra. } assert (P0: 0<=(2*r)^k) by (apply pow_le; lra). cbn [pow]. apply Rle_trans with (M*(2*r*1)). apply Rmult_le_compat_l. unfold M; lra. apply Rmult_le_compat_l; lra. rewrite Rmult_1_r. apply Rle_trans with ((M+1)*(2*/(8*(M+1)))). apply Rmult_le_compat; unfold M in *; lra. right. field. unfold M; lra. }
 apply proche; auto. intros D D0 E i Hi. pose proof (zz_b X r BX) as ZX. pose proof (zz_b Y r BY) as ZY. pose proof (zz_e X Y D E) as ZE. pose proof (H0 (zz X) (zz Y) (2*r) (2*D) ltac:(lra) ltac:(lra) ZX ZY ZE) as K0. pose proof (H1 (zz X) (zz Y) (2*r) (2*D) ltac:(lra) ltac:(lra) ZX ZY ZE) as K1.
 assert (Tp: 0<=(2*r)^S k) by (apply pow_le; lra). assert (Q0: M0*((2*r)^S k*(2*D))<=D/2). { apply Rle_trans with (M*((2*r)^S k)*(2*D)). rewrite <- Rmult_assoc. apply Rmult_le_compat_r; [lra|]. apply Rmult_le_compat_r; auto. unfold M; lra. apply Rle_trans with (1/4*(2*D)). apply Rmult_le_compat_r; lra. lra. }
 assert (Q1: M1*((2*r)^S k*(2*D))<=D/2). { apply Rle_trans with (M*((2*r)^S k)*(2*D)). rewrite <- Rmult_assoc. apply Rmult_le_compat_r; [lra|]. apply Rmult_le_compat_r; auto. unfold M; lra. apply Rle_trans with (1/4*(2*D)). apply Rmult_le_compat_r; lra. lra. }
 unfold Ph. set (A := pw (S (S k)) (F 0%nat) (zz X)) in *. set (B := pw (S (S k)) (F 0%nat) (zz Y)) in *. set (A' := pw (S (S k)) (F 1%nat) (zz X)) in *. set (B' := pw (S (S k)) (F 1%nat) (zz Y)) in *.
 destruct (mod_fs (A-B)%C) as [a1 a2]. destruct (mod_fs (A'-B')%C) as [b1 b2]. cbn [fst snd Cminus Cplus Copp] in a1,a2,b1,b2.
 destruct i as [|[|[|[|i]]]]; try lia; unfold rv,zz; cbn [fst snd Cplus].
 - replace (X 0%nat+fst A-(Y 0%nat+fst B)-(X 0%nat-Y 0%nat)) with (fst A+-fst B) by ring. lra. - replace (X 1%nat+fst A'-(Y 1%nat+fst B')-(X 1%nat-Y 1%nat)) with (fst A'+-fst B') by ring. lra.
 - replace (X 2%nat+snd A-(Y 2%nat+snd B)-(X 2%nat-Y 2%nat)) with (snd A+-snd B) by ring. lra. - replace (X 3%nat+snd A'-(Y 3%nat+snd B')-(X 3%nat-Y 3%nat)) with (snd A'+-snd B') by ring. lra. Qed.
Lemma ab2 a b x y e : Rabs x<=e -> Rabs y<=e -> Rabs (a*x+b*y)<=(Rabs a+Rabs b)*e.
Proof. intros H K. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult. pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos a) H). pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos b) K). lra. Qed.
Lemma lin2 a b c d : a*d-b*c<>0 -> exists K, 0<K /\ forall x y e, 0<=e -> (Rabs x<=e -> Rabs y<=e -> Rabs (a*x+b*y)<=K*e /\ Rabs (c*x+d*y)<=K*e) /\ (Rabs (a*x+b*y)<=e -> Rabs (c*x+d*y)<=e -> Rabs x<=K*e /\ Rabs y<=K*e).
Proof. intro N. set (D := a*d-b*c) in *. set (N1 := Rabs a+Rabs b+Rabs c+Rabs d). pose proof (Rabs_pos a). pose proof (Rabs_pos b). pose proof (Rabs_pos c). pose proof (Rabs_pos d). assert (n1: 0<=N1) by (unfold N1; lra). assert (i0: 0<Rabs (/D)) by (apply Rabs_pos_lt,Rinv_neq_0_compat; exact N).
 exists (1+N1+N1*Rabs (/D)). assert (p: 0<=N1*Rabs (/D)) by (apply Rmult_le_pos; lra). split. lra. intros x y e e0. assert (q: 0<=N1*Rabs (/D)*e) by (apply Rmult_le_pos; auto). assert (q1: 0<=N1*e) by (apply Rmult_le_pos; auto). split; intros Hx Hy.
 - split. pose proof (ab2 a b x y e Hx Hy) as h. assert ((Rabs a+Rabs b)*e<=N1*e) by (apply Rmult_le_compat_r; auto; unfold N1; lra). lra. pose proof (ab2 c d x y e Hx Hy) as h. assert ((Rabs c+Rabs d)*e<=N1*e) by (apply Rmult_le_compat_r; auto; unfold N1; lra). lra.
 - set (u := a*x+b*y) in *. set (v := c*x+d*y) in *. assert (Ex: x = (d*u+(-b)*v)*/D) by (unfold u,v,D in *; field; exact N). assert (Ey: y = ((-c)*u+a*v)*/D) by (unfold u,v,D in *; field; exact N).
  assert (G: forall p q, Rabs p+Rabs q<=N1 -> Rabs ((p*u+q*v)*/D)<=(1+N1+N1*Rabs (/D))*e). { intros p' q' Hpq. rewrite Rabs_mult. pose proof (ab2 p' q' u v e Hx Hy) as h. assert ((Rabs p'+Rabs q')*e<=N1*e) by (apply Rmult_le_compat_r; auto). assert (Rabs (p'*u+q'*v)*Rabs (/D)<=N1*e*Rabs (/D)) by (apply Rmult_le_compat_r; lra). lra. }
  split; [rewrite Ex|rewrite Ey]; apply G; rewrite Rabs_Ropp; unfold N1; lra. Qed.
Definition bloc (a b c d a' b' c' d':R) (Y:vec) : vec := fun i => match i with 0%nat => a*Y 0%nat+b*Y 1%nat | 1%nat => c*Y 0%nat+d*Y 1%nat | 2%nat => a'*Y 2%nat+b'*Y 3%nat | 3%nat => c'*Y 2%nat+d'*Y 3%nat | _ => 0 end.
Theorem bili_bloc a b c d a' b' c' d' : a*d-b*c<>0 -> a'*d'-b'*c'<>0 -> bili (bloc a b c d a' b' c' d').
Proof. intros N N'. split. intros i Hi. destruct i as [|[|[|[|i]]]]; try lia; unfold bloc,z0; ring. destruct (lin2 a b c d N) as [K [K0 H]]. destruct (lin2 a' b' c' d' N') as [L [L0 G]]. exists (K+L),1. split. lra. split. lra.
 intros X Y e _ _ e0. assert (kl: K*e<=(K+L)*e) by (apply Rmult_le_compat_r; lra). assert (lk: L*e<=(K+L)*e) by (apply Rmult_le_compat_r; lra). destruct (H (X 0%nat-Y 0%nat) (X 1%nat-Y 1%nat) e e0) as [H1 H2]. destruct (G (X 2%nat-Y 2%nat) (X 3%nat-Y 3%nat) e e0) as [G1 G2].
 assert (E0: bloc a b c d a' b' c' d' X 0%nat-bloc a b c d a' b' c' d' Y 0%nat = a*(X 0%nat-Y 0%nat)+b*(X 1%nat-Y 1%nat)) by (unfold bloc; ring). assert (E1: bloc a b c d a' b' c' d' X 1%nat-bloc a b c d a' b' c' d' Y 1%nat = c*(X 0%nat-Y 0%nat)+d*(X 1%nat-Y 1%nat)) by (unfold bloc; ring).
 assert (E2: bloc a b c d a' b' c' d' X 2%nat-bloc a b c d a' b' c' d' Y 2%nat = a'*(X 2%nat-Y 2%nat)+b'*(X 3%nat-Y 3%nat)) by (unfold bloc; ring). assert (E3: bloc a b c d a' b' c' d' X 3%nat-bloc a b c d a' b' c' d' Y 3%nat = c'*(X 2%nat-Y 2%nat)+d'*(X 3%nat-Y 3%nat)) by (unfold bloc; ring).
 split; intros B i Hi; pose proof (B 0%nat ltac:(lia)) as b0; pose proof (B 1%nat ltac:(lia)) as b1; pose proof (B 2%nat ltac:(lia)) as b2; pose proof (B 3%nat ltac:(lia)) as b3.
 - destruct (H1 b0 b1) as [h0 h1]. destruct (G1 b2 b3) as [h2 h3]. destruct i as [|[|[|[|i]]]]; try lia; rewrite ?E0,?E1,?E2,?E3; lra.
 - rewrite E0 in b0. rewrite E1 in b1. rewrite E2 in b2. rewrite E3 in b3. destruct (H2 b0 b1) as [h0 h1]. destruct (G2 b2 b3) as [h2 h3]. destruct i as [|[|[|[|i]]]]; try lia; lra. Qed.
Lemma det_mm a b : det Rminus Rmult (mmr a b) = det Rminus Rmult a*det Rminus Rmult b. Proof. unfold det,mm. ring. Qed.
Lemma det_e2 a b : E2 a b -> det Rminus Rmult a = det Rminus Rmult b. Proof. intro H. unfold det. rewrite !H by lia. reflexivity. Qed.
Section B.
Variable v : nat->nat->nat->R.
Hypotheses (dA:detr (lA v)<>0)(dD:detr (lD v)<>0)(dAU:detr (mmr (lA v) (UU v))<>0)(dCU:detr (mmr (lC v) (UU v))<>0)(p1:0<L1 v)(p2:0<L2 v)(ps:0<=dsc Rplus Rminus Rmult IZR (gr v)).
Lemma dets : detr (UU v)<>0 /\ detr (VV v)<>0 /\ detr (Up v)<>0 /\ detr (Vp v)<>0.
Proof. destruct (cs1 v p1 p2) as [_ [_ [c1 c2]]]. pose proof (det_e2 _ _ (lin_A v dAU)) as EA. pose proof (det_e2 _ _ (lin_D v dD dCU p1 p2)) as ED. rewrite !det_mm in EA,ED. assert (K: detr (dgr (C1 v) (C2 v))<>0). { unfold det,dg. replace (C1 v*C2 v-0*0) with (C1 v*C2 v) by ring. apply Rmult_integral_contrapositive_currified; lra. }
 rewrite <- EA in K. assert (K': detr (Vp v)*detr (lD v)*detr (VV v)<>0). { rewrite ED. unfold det,dg. replace (C1 v*C2 v-0*0) with (C1 v*C2 v) by ring. apply Rmult_integral_contrapositive_currified; lra. }
 repeat split; intro Z; [apply K|apply K'|apply K|apply K']; rewrite Z; ring. Qed.
Theorem bili_S0 : bili (S0 v). Proof. destruct dets as [d1 [d2 _]]. exact (bili_bloc _ _ _ _ _ _ _ _ d1 d2). Qed.
Theorem bili_S1 : bili (S1 v). Proof. destruct dets as [_ [_ [d1 d2]]]. exact (bili_bloc _ _ _ _ _ _ _ _ d1 d2). Qed.
Lemma S0_ext X Y : (forall i, (i<4)%nat -> X i = Y i) -> forall i, (i<4)%nat -> S0 v X i = S0 v Y i. Proof. intros H i Hi. destruct i as [|[|[|[|i]]]]; try lia; unfold S0; now rewrite !H by lia. Qed.
Lemma S1_ext X Y : (forall i, (i<4)%nat -> X i = Y i) -> forall i, (i<4)%nat -> S1 v X i = S1 v Y i. Proof. intros H i Hi. destruct i as [|[|[|[|i]]]]; try lia; unfold S1; now rewrite !H by lia. Qed.
Theorem bili_Phie e : bili (Phie v e).
Proof. unfold Phie. apply (bili_comp (fun X => Ph 2 (F2 v) (Ph 3 (Fs (uR v) (d1R v)) (Ph 4 (Fs (uR v) e) X))) (S0 v)); [exact S0_ext| |exact bili_S0]. apply (bili_comp (fun X => Ph 3 (Fs (uR v) (d1R v)) (Ph 4 (Fs (uR v) e) X)) (Ph 2 (F2 v))); [apply Ph_ext| |apply bili_Ph; lia]. apply (bili_comp (Ph 4 _) (Ph 3 _)); [apply Ph_ext|apply bili_Ph; lia|apply bili_Ph; lia]. Qed.
Theorem bili_Psie e : bili (Psie v e).
Proof. unfold Psie. apply (bili_comp (fun W => Ph 3 _ (Ph 2 _ (S1 v W))) (Ph 4 _)); [apply Ph_ext| |apply bili_Ph; lia]. apply (bili_comp (fun W => Ph 2 _ (S1 v W)) (Ph 3 _)); [apply Ph_ext| |apply bili_Ph; lia]. apply (bili_comp (S1 v) (Ph 2 _)); [apply Ph_ext|exact bili_S1|apply bili_Ph; lia]. Qed.
End B.
