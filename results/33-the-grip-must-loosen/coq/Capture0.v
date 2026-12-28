(* Un visiteur assez lent est toujours arrete, quelle que soit sa masse dans [m1,2]. Sinon, des visiteurs de plus en plus lents, jamais arretes, s'accumuleraient sur un mouvement d'energie nulle qui ne redescend jamais. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Speciale Limite23 Famille Contin Depuis Faible Seuil Premier Serrage Etreinte Lent Zero. Open Scope R_scope.
(* valeur d'accumulation d'une grandeur bornee, le long d'ensembles d'indices de plus en plus petits *)
Lemma valeur (I:Type) (F:R->I->Prop) (s:I->R) c d : (forall a b i, 0<a -> a<=b -> F a i -> F b i) -> (forall a, 0<a -> exists i, F a i) -> (forall i, F 1 i -> c<=s i<=d) ->
 exists s0, forall a, 0<a -> exists i, F a i /\ Rabs (s i-s0)<a.
Proof. intros Mo Ne Bo. set (P := fun x => forall a, 0<a -> exists i, F a i /\ x<=s i). destruct (completeness P) as [p0 [V M]].
 { exists d. intros x Hx. destruct (Hx 1 Rlt_0_1) as [i [Fi Hi]]. pose proof (Bo i Fi). lra. }
 { exists c. intros a a0. pose proof (Rmin_l a 1). pose proof (Rmin_r a 1). assert (g0: 0<Rmin a 1) by (apply Rmin_pos; lra). destruct (Ne _ g0) as [i Fi]. exists i. split. now apply (Mo (Rmin a 1)). apply Bo. now apply (Mo (Rmin a 1)). }
 exists p0. intros a a0. assert (A: ~P (p0+a)) by (intro A; pose proof (V _ A); lra). apply not_all_ex_not in A as [a1 A]. apply imply_to_and in A as [a10 A].
 assert (B: exists x, P x /\ p0-a<x). { apply NNPP. intro B. assert (p0<=p0-a); [|lra]. apply M. intros x Hx. apply Rnot_lt_le. intro G. apply B. now exists x. } destruct B as [x [Px Hx]].
 pose proof (Rmin_l a a1). pose proof (Rmin_r a a1). assert (g0: 0<Rmin a a1) by (apply Rmin_pos; lra). destruct (Px _ g0) as [i [Fi Hi]]. exists i. split. now apply (Mo (Rmin a a1)).
 assert (s i<p0+a). { apply Rnot_le_lt. intro G. apply A. exists i. split; auto. now apply (Mo (Rmin a a1)). } apply Rabs_def1; lra. Qed.
Lemma lim0 x C : 0<=C -> (forall a, 0<a -> -(C*a)<=x) -> 0<=x.
Proof. intros C0 H. apply Rnot_lt_le. intro N. specialize (H (-x/(2*(C+1))) ltac:(apply Rdiv_lt_0_compat; lra)). assert (C*(-x/(2*(C+1)))<=(C+1)*(-x/(2*(C+1)))) by (apply Rmult_le_compat_r; [apply Rlt_le,Rdiv_lt_0_compat; lra|lra]). replace ((C+1)*(-x/(2*(C+1)))) with (-x/2) in * by (field; lra). lra. Qed.
Lemma sqrt_ab a b : 0<=a -> 0<=b -> 0<=sqrt (a+b)-sqrt a<=sqrt b.
Proof. intros A B. pose proof (sqrt_pos a) as p1. pose proof (sqrt_pos b) as p2. split. pose proof (sqrt_le_1_alt a (a+b) ltac:(lra)). lra. assert (sqrt (a+b)<=sqrt a+sqrt b); [|lra]. rewrite <- (sqrt_Rsqr (sqrt a+sqrt b)) by lra. apply sqrt_le_1_alt. unfold Rsqr. pose proof (sqrt_sqrt a A). pose proof (sqrt_sqrt b B). assert (0<=sqrt a*sqrt b) by (now apply Rmult_le_pos). lra. Qed.
(* a la hauteur -8, une paire presque circulaire laisse de la vitesse au visiteur, meme sans energie en plus *)
Lemma En8 p v m : 0<m<=2 -> Rabs p<=m/128 -> 0<=v<=m/64 -> 0<Limite23.En 0 (-8) p v m.
Proof. intros M P V. unfold Limite23.En. assert (r0: 0</(1+v)) by (apply Rinv_0_lt_compat; lra). assert (r1: /(1+v)<=1). { rewrite <- Rinv_1. apply Rinv_le_contravar; lra. } destruct (Kr_ (/(1+v)) (-8) r0) as [K0 K1]. set (k := Kr (/(1+v)) (-8)) in *. set (r := /(1+v)) in *.
 assert (K: 1/9<=k). { apply Rnot_lt_le. intro N. assert (k^2<(1/9)^2) by nra. assert (r^2<=1) by nra. assert (k^2*(r^2+(-8)^2)<=k^2*65) by (apply Rmult_le_compat_l; [apply pow2_ge_0|lra]). lra. }
 assert (p^2<=(m/128)^2) by (rewrite <- (pow2_abs p); apply pow_incr; split; [apply Rabs_pos|auto]). assert (v^2<=(m/64)^2) by (apply pow_incr; lra). assert (m*(1/9)<=m*k) by (apply Rmult_le_compat_l; lra). assert (m^2<=2*m) by nra. replace ((m/128)^2) with (m^2/16384) in * by field. replace ((m/64)^2) with (m^2/4096) in * by field. lra. Qed.
Theorem capture_lente m1 : 0<m1<=2 -> exists e1, 0<e1<=1/4 /\ forall e m, 0<e<e1 -> m1<=m<=2 -> capt e m.
Proof. intro M1. apply NNPP. intro N.
 set (F := fun a (i:R*R) => 0<fst i<a /\ fst i<1/4 /\ m1<=snd i<=2 /\ ~capt (fst i) (snd i)).
 assert (Mo: forall a b i, 0<a -> a<=b -> F a i -> F b i) by (intros a b i a0 ab [A B]; split; auto; lra).
 assert (Ne: forall a, 0<a -> exists i, F a i). { intros a a0. apply NNPP. intro A. apply N. exists (Rmin a (1/4)). pose proof (Rmin_l a (1/4)). pose proof (Rmin_r a (1/4)). split. split; [apply Rmin_pos|]; lra. intros e m He Hm. apply NNPP. intro C. apply A. exists (e,m). unfold F. cbn [fst snd]. repeat split; try lra. exact C. }
 (* bornes des departs *)
 assert (Bo: forall a i, F a i -> 0<fst i<1/2 /\ 0<snd i<=2 /\ Rabs (pl (fst i) (snd i))<=snd i/128 /\ 0<=vl (fst i) (snd i)<=snd i/64).
 { intros a i [A [B [C _]]]. assert (He: 0<fst i<1/2) by lra. assert (Hm: 0<snd i<=2) by lra. destruct (Y_ap (fst i) He (snd i) Hm) as [_ [P V]]. change (Y (fst i) (snd i) 1%nat) with (pl (fst i) (snd i)) in P. change (Y (fst i) (snd i) 4%nat) with (1+vl (fst i) (snd i)) in V. repeat split; try lra; auto. }
 destruct (valeur _ F (fun i => pl (fst i) (snd i)) (-1) 1 Mo Ne) as [p0 Hp]. { intros i Fi. destruct (Bo _ _ Fi) as [_ [B1 [B2 _]]]. apply Rabs_le_between in B2. lra. }
 set (F2 := fun a i => F a i /\ Rabs (pl (fst i) (snd i)-p0)<a). assert (Mo2: forall a b i, 0<a -> a<=b -> F2 a i -> F2 b i) by (intros a b i a0 ab [A B]; split; [now apply (Mo a)|lra]).
 destruct (valeur _ F2 (fun i => vl (fst i) (snd i)) (-1) 1 Mo2 Hp) as [v0 Hv]. { intros i [Fi _]. destruct (Bo _ _ Fi) as [_ [B1 [_ B2]]]. lra. }
 set (F3 := fun a i => F2 a i /\ Rabs (vl (fst i) (snd i)-v0)<a). assert (Mo3: forall a b i, 0<a -> a<=b -> F3 a i -> F3 b i) by (intros a b i a0 ab [A B]; split; [now apply (Mo2 a)|lra]).
 destruct (valeur _ F3 snd 0 2 Mo3 Hv) as [m' Hm]. { intros i [[Fi _] _]. destruct (Bo _ _ Fi) as [_ [B1 _]]. lra. }
 (* l'etat limite *)
 assert (Lm: m1<=m'). { assert (0<=m'-m1); [|lra]. apply (lim0 _ 1). lra. intros a a0. destruct (Hm a a0) as [i [[[[_ [_ [C _]]] _] _] D]]. apply Rabs_def2 in D. lra. }
 assert (Lm2: m'<=2). { assert (0<=2-m'); [|lra]. apply (lim0 _ 1). lra. intros a a0. destruct (Hm a a0) as [i [[[[_ [_ [C _]]] _] _] D]]. apply Rabs_def2 in D. lra. }
 assert (Lp: Rabs p0<=m'/128). { assert (Q: 0<=m'/128-p0 /\ 0<=m'/128+p0). { split; apply (lim0 _ 2); try lra; intros a a0; destruct (Hm a a0) as [i [[[Fi A] _] D]]; destruct (Bo _ _ Fi) as [_ [_ [B _]]]; apply Rabs_le_between in B; apply Rabs_def2 in A; apply Rabs_def2 in D; lra. } apply Rabs_le. lra. }
 assert (Lv: 0<=v0<=m'/64). { assert (Q: 0<=v0 /\ 0<=m'/64-v0). { split; apply (lim0 _ 2); try lra; intros a a0; destruct (Hm a a0) as [i [[[Fi _] A] D]]; destruct (Bo _ _ Fi) as [_ [_ [_ B]]]; apply Rabs_def2 in A; apply Rabs_def2 in D; lra. } lra. }
 assert (M': 0<m'<=2) by lra. pose proof (En8 p0 v0 m' M' Lp Lv) as E0. set (x0 := St 0 (-8) p0 v0 m'). assert (I0: Inv 0 x0) by (apply St_inv; lra). assert (He0: 0<=0<=1/4) by lra. assert (U0: InvU x0) by (exists 0; auto).
 (* son mouvement redescend un jour *)
 assert (Q: exists t0, mv x0 t0 3%nat<0).
 { apply NNPP. intro A. assert (w0: forall t, 0<=mv x0 t 3%nat) by (intro t; apply Rnot_lt_le; intro G; apply A; now exists t).
   apply (pas_zero m' _ _ _ _ _ _ 40 (proj1 M') (mvU_sys 0 x0 He0 I0) w0).
   - intro t. destruct (bornesU 0 (mv x0 t) He0 (mvU_I 0 x0 He0 I0 t)) as [_ [B _]]. lra.
   - intro t. pose proof (enU 0 (mv x0 t) (mvU_I 0 x0 He0 I0 t)) as B. rewrite (mvU_m 0 x0 He0 I0 t) in B. change (x0 6%nat) with m' in B. assert (0<=m'*mv x0 t 3%nat^2/(2*(2+m'))). { apply Rmult_le_pos. apply Rmult_le_pos; [lra|apply pow2_ge_0]. apply Rlt_le,Rinv_0_lt_compat. lra. } lra.
   - rewrite (mvU_0 x0 U0 2%nat) by lia. unfold x0. cbn [St]. lra.
   - rewrite (mvU_0 x0 U0 3%nat) by lia. unfold x0. cbn [St]. apply sqrt_lt_R0. apply Rmult_lt_0_compat; auto. pose proof (cm_ m' M'). lra. }
 destruct Q as [t0 W0]. set (T := Rabs t0+1). assert (Ht: -T<=t0<=T) by (unfold T; pose proof (Rle_abs t0); pose proof (Rle_abs (-t0)); rewrite Rabs_Ropp in *; lra). assert (T0: 0<T) by (unfold T; pose proof (Rabs_pos t0); lra).
 destruct (taille 8 x0) as [R0 [R00 HR]]. destruct (mvU_cont (R0+1) T ltac:(lra) T0) as [K [K0 HK]]. set (W := -mv x0 t0 3%nat) in *. assert (Wp: 0<W) by (unfold W; lra). set (D := Rmin 1 (W/(2*(K+1)))).
 assert (D0: 0<D /\ D<=1 /\ K*D<W). { assert (P: 0<W/(2*(K+1))) by (apply Rdiv_lt_0_compat; lra). unfold D. pose proof (Rmin_l 1 (W/(2*(K+1)))) as l1. pose proof (Rmin_r 1 (W/(2*(K+1)))) as l2. split. apply Rmin_pos; lra. split; auto. apply Rle_lt_trans with ((K+1)*(W/(2*(K+1)))). apply Rmult_le_compat; try lra. apply Rmin_glb; lra. replace ((K+1)*(W/(2*(K+1)))) with (W/2) by (field; lra). lra. }
 (* des departs assez proches de l'etat limite *)
 destruct (huit (fun j d => forall p v m, Rabs (p-p0)<d -> Rabs (v-v0)<d -> Rabs (m-m')<d -> Rabs (St 0 (-8) p v m j-x0 j)<D/2)) as [d [d0 Hd]].
 { intros j d d' dd H p v m A B C. apply H; lra. } { intros j Hj. apply (St_c 0 (-8) p0 v0 m' j ltac:(lra) (proj1 M') Hj (D/2) ltac:(lra)). }
 set (a := Rmin d (D^2*m1/32)). assert (a0: 0<a /\ a<=d /\ a<=D^2*m1/32). { unfold a. split. apply Rmin_pos; auto. assert (0<D^2) by (apply pow_lt; lra). assert (0<D^2*m1) by (apply Rmult_lt_0_compat; lra). lra. split; [apply Rmin_l|apply Rmin_r]. }
 destruct (Hm a (proj1 a0)) as [[e m] [[[Fi A1] A2] A3]]. pose proof (Bo _ _ Fi) as [He [Hm' [B1 B2]]]. destruct Fi as [[e0 e1] [e2 [e3 Nc]]]. cbn [fst snd] in *.
 assert (Cl: forall j, (j<8)%nat -> Rabs (Y e m j-x0 j)<=D).
 { intros j Hj. pose proof (Hd j Hj (pl e m) (vl e m) m ltac:(lra) ltac:(lra) ltac:(lra)) as P1. assert (P2: Rabs (Y e m j-St 0 (-8) (pl e m) (vl e m) m j)<=D/2).
   { destruct (Nat.eq_dec j 3) as [->|n3].
     - unfold Y. cbn [St]. set (C := 2*(2+m)/m). pose proof (cm_ m Hm') as C4. fold C in C4. pose proof (En8 (pl e m) (vl e m) m Hm' B1 B2) as E8. assert (Ee: C*Limite23.En e (-8) (pl e m) (vl e m) m = C*Limite23.En 0 (-8) (pl e m) (vl e m) m+C*e) by (unfold Limite23.En; ring). rewrite Ee.
       destruct (sqrt_ab (C*Limite23.En 0 (-8) (pl e m) (vl e m) m) (C*e)) as [S1 S2]; [apply Rmult_le_pos; lra|apply Rmult_le_pos; lra|]. rewrite Rabs_right by lra. eapply Rle_trans; [exact S2|]. rewrite <- (sqrt_Rsqr (D/2)) by lra. apply sqrt_le_1_alt. unfold Rsqr.
       apply Rabs_def2 in A3. assert (Mm: 0<m) by lra. assert (Cm: C*m<=8) by (unfold C; replace (2*(2+m)/m*m) with (2*(2+m)) by (field; lra); lra). apply Rmult_le_reg_r with m; auto. replace (C*e*m) with (C*m*e) by ring. apply Rle_trans with (8*e). apply Rmult_le_compat_r; lra. assert (D^2*m1<=D^2*m); [|lra]. apply Rmult_le_compat_l. apply pow2_ge_0. lra.
     - replace (Y e m j-St 0 (-8) (pl e m) (vl e m) m j) with 0. rewrite Rabs_R0. lra. symmetry. unfold Y. destruct j as [|[|[|[|j]]]]; try (cbn [St]; ring). contradiction. }
   replace (Y e m j-x0 j) with ((Y e m j-St 0 (-8) (pl e m) (vl e m) m j)+(St 0 (-8) (pl e m) (vl e m) m j-x0 j)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
 assert (Ue: InvU (Y e m)) by (exists e; split; [lra|now apply Y_inv]).
 assert (R1: forall j, (j<8)%nat -> Rabs (Y e m j)<=R0+1). { intros j Hj. pose proof (Cl j Hj). pose proof (HR j Hj). replace (Y e m j) with ((Y e m j-x0 j)+x0 j) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
 assert (R2: forall j, (j<8)%nat -> Rabs (x0 j)<=R0+1) by (intros j Hj; pose proof (HR j Hj); lra).
 pose proof (HK (Y e m) x0 D Ue U0 R1 R2 ltac:(lra) Cl t0 Ht 3%nat ltac:(lia)) as Z. apply Rabs_le_between in Z. assert (Wn: mv (Y e m) t0 3%nat<0) by (unfold W in *; lra).
 destruct (Rle_dec 0 t0) as [G|G]. apply Nc. exists t0. split; lra. destruct (passe e He m t0 Hm' ltac:(lra)) as [_ [P _]]. pose proof (sg0 e He). lra. Qed.
