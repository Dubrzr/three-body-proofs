(* Un visiteur assez lent est toujours arrete. Premiere partie : le mouvement quand la paire et le visiteur ont exactement l'energie de la paire seule (e = 0). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot Outils Topo1 ProgV Vis Appr Deux Speciale Limite23 Famille Contin Depuis Faible Seuil Premier Serrage Etreinte. Open Scope R_scope.
(* les mouvements d'energie 0 <= e <= 1/4 existent pour tous les temps et dependent continument de leur etat, energie comprise *)
Definition InvU (x:vec) := exists e, 0<=e<=1/4 /\ Inv e x.
Lemma enU e x : Inv e x -> (x 1%nat^2+(x 4%nat-1)^2)/2+x 6%nat*x 3%nat^2/(2*(2+x 6%nat)) = e+4*x 6%nat*x 5%nat.
Proof. intros [_ [_ [_ [_ [m0 I5]]]]]. unfold nrj in I5. apply Rmult_eq_reg_l with (2+x 6%nat); [|lra]. field_simplify; [|lra]. field_simplify in I5. lra. Qed.
Lemma bornesU e x : 0<=e<=1/4 -> Inv e x -> 1/40<=x 4%nat<=20 /\ 1/20<=x 0%nat<=40 /\ -20<=x 1%nat<=20 /\ 0<x 5%nat<=x 4%nat /\ x 5%nat*x 0%nat<=1 /\ Rabs (x 2%nat)*x 5%nat<=1.
Proof. intros He I. pose proof (enU e x I) as E. destruct I as [I1 [I2 [I3 [I4 [I6 I5]]]]]. clear I5. set (r := x 0%nat) in *. set (p := x 1%nat) in *. set (z := x 2%nat) in *. set (w := x 3%nat) in *. set (u := x 4%nat) in *. set (k := x 5%nat) in *. set (m := x 6%nat) in *.
 assert (U0: 0<u) by nra. pose proof (pow2_ge_0 (k*z)) as s1. pose proof (pow2_ge_0 (k*r)) as s2. assert (KR: k*r<=1). { assert ((k*r)^2<=1) by nra. assert (0<k*r) by nra. nra. }
 assert (KZ: Rabs z*k<=1). { assert ((Rabs z*k)^2<=1) by (replace ((Rabs z*k)^2) with ((k*z)^2) by (rewrite <- (pow2_abs (k*z)),Rabs_mult,(Rabs_right k) by lra; ring); nra). assert (0<=Rabs z*k) by (apply Rmult_le_pos; [apply Rabs_pos|lra]). nra. }
 assert (KU: k<=u). { apply Rmult_le_reg_r with r; auto. rewrite (Rmult_comm u r),I1. exact KR. } assert (W0: 0<=m*w^2/(2*(2+m))). { apply Rmult_le_pos. pose proof (pow2_ge_0 w). nra. apply Rlt_le,Rinv_0_lt_compat. lra. }
 pose proof (pow2_ge_0 p) as p2. assert (Mk: 4*m*k<=8*u) by nra. assert (Q: p^2+(u-1)^2<=2*e+16*u) by lra. pose proof (pow2_ge_0 (u-1)) as v2. assert (Ub: u<=20) by nra. assert (Lb: 1/40<=u) by nra.
 assert (R1: 1/20<=r). { apply Rmult_le_reg_r with 20. lra. replace (1/20*20) with (r*u) by lra. apply Rmult_le_compat_l; lra. }
 assert (R2: r<=40). { apply Rmult_le_reg_r with (1/40). lra. replace (40*(1/40)) with (r*u) by lra. apply Rmult_le_compat_l; lra. }
 split; [lra|]. split; [lra|]. split. { assert (p^2<=20^2) by nra. split; nra. } repeat split; auto. Qed.
Lemma dw_U e x : 0<=e<=1/4 -> Inv e x -> Rabs (df x 3%nat)<=6400.
Proof. intros He I. pose proof (bornesU e x He I) as [B1 [B2 [B3 [B4 [B5 B6]]]]]. destruct I as [_ [r0 [k0 [_ [[m0 m1] _]]]]]. cbn [df]. set (z := x 2%nat) in *. set (k := x 5%nat) in *. set (m := x 6%nat) in *.
 set (c := 4*(2+m)). assert (c0: 0<=c<=16) by (unfold c; lra). replace (-4*(2+m)*z*k^3) with (-(c*(z*k)*(k*k))) by (unfold c; ring). rewrite Rabs_Ropp,!Rabs_mult,(Rabs_right c),(Rabs_right k) by lra. replace 6400 with (16*1*(20*20)) by ring. pose proof (Rabs_pos z) as z0.
 assert (Q2: 0<=Rabs z*k<=1) by (split; [apply Rmult_le_pos; lra|exact B6]). assert (Q3: 0<=k*k<=20*20) by (split; [apply Rmult_le_pos; lra|apply Rmult_le_compat; lra]).
 apply Rmult_le_compat; [apply Rmult_le_pos; lra|lra| |lra]. apply Rmult_le_compat; lra. Qed.
Lemma APU : forall R0 T, 0<=R0 -> 0<T -> exists M, 0<=M /\ forall x, InvU x -> (forall i, (i<8)%nat -> Rabs (x i)<=R0) -> forall f A B, -T<=A -> A<0<B -> B<=T -> sv 8 p_vis op_ f A B -> eqd 8 (f 0) x -> forall t, A<t<B -> forall i, (i<8)%nat -> Rabs (f t i)<=M.
Proof. intros R0 T H0 T0. set (W := R0+6400*T). assert (W0: 0<=W) by (unfold W; nra). set (Z := R0+W*T). set (Y := R0+400*T). exists (W+Z+Y+40+20). split. unfold Z,Y. nra. intros x [e [He Ix]] Hx f A B HA H HB S E t Ht.
 assert (I0: Inv e (f 0)). { apply (Inv_e e x); auto. intros i Hi. symmetry. now apply E. } pose proof (inv_sol e f A B S H I0) as In. apply svp_1 in S. unfold derl in S.
 assert (L: forall i D t, (i<8)%nat -> A<t<B -> 0<=D -> (forall s, A<s<B -> Rabs (df (f s) i)<=D) -> Rabs (f t i)<=R0+D*T).
 { clear t Ht. intros i D t Hi Ht D0 Dm. pose proof (Hx i Hi) as X. rewrite <- (E i Hi) in X. destruct (MVT_gen (fun t => f t i) 0 t (fun s => df (f s) i)) as [c [Hc Ec]].
   intros s Hs. apply S; auto. unfold Rmin,Rmax in Hs. destruct (Rle_dec 0 t); lra. intros s Hs. apply continuity_pt_filterlim. apply (ex_derive_continuous (fun t => f t i)). eexists. apply S; auto. unfold Rmin,Rmax in Hs. destruct (Rle_dec 0 t); lra.
   assert (Hc': A<c<B) by (unfold Rmin,Rmax in Hc; destruct (Rle_dec 0 t); lra). replace (f t i) with (f 0 i+df (f c) i*(t-0)) by lra. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. apply Rabs_le. lra. }
 assert (Lw: forall s, A<s<B -> Rabs (f s 3%nat)<=W). { intros s Hs. apply L; [lia|auto|lra|]. intros a Ha. apply (dw_U e); auto. }
 assert (Lz: Rabs (f t 2%nat)<=Z). { apply L; [lia|auto|auto|]. intros s Hs. cbn [df]. now apply Lw. }
 assert (L7: Rabs (f t 7%nat)<=Y). { apply L; [lia|auto|lra|]. intros s Hs. pose proof (bornesU e (f s) He (In s Hs)) as [C1 _]. cbn [df]. apply Rabs_le. assert (0<=f s 4%nat^2<=20^2) by (split; [apply pow2_ge_0|apply pow_incr; lra]). lra. }
 pose proof (Lw t Ht) as Lw'. pose proof (bornesU e (f t) He (In t Ht)) as [B1 [B2 [B3 [B4 _]]]]. destruct (In t Ht) as [_ [_ [_ [_ [[m0 m1] _]]]]]. assert (0<=Z) by (unfold Z; nra). assert (0<=Y) by (unfold Y; nra).
 apply c8; first [lra|apply Rabs_le; lra]. Qed.
Lemma mvU_s x A B : InvU x -> svp (mv x) A B. Proof. intro I. exact (fl_sv 8 p_vis op_ Op_ Oo_ Pu_ InvU APU x A B I). Qed.
Lemma mvU_0 x : InvU x -> eqd 8 (mv x 0) x. Proof. intro I. exact (fl_0 8 p_vis op_ Op_ Oo_ Pu_ InvU APU x I). Qed.
Lemma mvU_cont R0 T : 0<=R0 -> 0<T -> exists K, 0<=K /\ forall x y D, InvU x -> InvU y -> (forall i, (i<8)%nat -> Rabs (x i)<=R0) -> (forall i, (i<8)%nat -> Rabs (y i)<=R0) -> 0<=D -> (forall i, (i<8)%nat -> Rabs (x i-y i)<=D) ->
 forall t, -T<=t<=T -> forall i, (i<8)%nat -> Rabs (mv x t i-mv y t i)<=K*D.
Proof. exact (fl_cont 8 p_vis op_ Op_ Oo_ Pu_ InvU APU R0 T). Qed.
Section X.
Variables (e:R)(x:vec). Hypotheses (He:0<=e<=1/4)(I:Inv e x).
Let U : InvU x := ex_intro _ e (conj He I).
Lemma mvU_I t : Inv e (mv x t).
Proof. set (T := Rabs t+1). assert (Ht: -T<t<T) by (unfold T; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra). apply (inv_sol e (mv x) (-T) T); auto. now apply mvU_s. lra. apply (Inv_e e x); auto. intros i Hi. symmetry. now apply mvU_0. Qed.
Lemma mvU_d t i : (i<8)%nat -> is_derive (fun t => mv x t i) t (df (mv x t) i).
Proof. intro Hi. pose proof (mvU_s x (t-1) (t+1) U) as S. apply svp_1 in S. apply S; auto. lra. Qed.
Lemma mvU_m t : mv x t 6%nat = x 6%nat.
Proof. rewrite <- (mvU_0 x U 6%nat) by lia. set (T := Rabs t+1). assert (Ht: -T<t<T) by (unfold T; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra). apply (cst0 (fun t => mv x t 6%nat) (-T) T); [lra| |exact Ht]. intros s _. exact (mvU_d s 6 ltac:(lia)). Qed.
Lemma mvU_sys : sys (x 6%nat) (fun t => mv x t 0%nat) (fun t => mv x t 1%nat) (fun t => mv x t 2%nat) (fun t => mv x t 3%nat) (fun t => mv x t 4%nat) (fun t => mv x t 5%nat).
Proof. split; intro t.
 - exact (mvU_d t 0 ltac:(lia)).
 - pose proof (mvU_d t 1 ltac:(lia)) as D. cbn [df] in D. rewrite mvU_m in D. exact D.
 - exact (mvU_d t 2 ltac:(lia)).
 - pose proof (mvU_d t 3 ltac:(lia)) as D. cbn [df] in D. rewrite mvU_m in D. exact D.
 - exact (mvU_d t 4 ltac:(lia)).
 - exact (mvU_d t 5 ltac:(lia)).
 - destruct (mvU_I t) as [A1 [A2 [A3 [A4 _]]]]. auto. Qed.
End X.
