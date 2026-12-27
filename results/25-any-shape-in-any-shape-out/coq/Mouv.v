(* Deux corps de masse 1 et un troisieme de masse m, probleme isocele dans l'espace, moment cinetique non nul, energie totale positive : e = 1/2 + energie.
   Le mouvement existe pour tous les temps, et depend continument du depart. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot ProgV Topo1 Vis. Import ListNotations. Open Scope R_scope.
Notation svp := (sv 8 p_vis op_).
Section E.
(* e : energie ; mm : majorant de la masse du troisieme corps *)
Variables e mm : R. Hypotheses (He : 1/2<e<=1) (Hmm : 0<mm).
Notation nrj := (Vis.nrj e).
Definition Inv (x:vec) := x 0%nat*x 4%nat = 1 /\ 0<x 0%nat /\ 0<x 5%nat /\ x 5%nat^2*(x 0%nat^2+x 2%nat^2) = 1 /\ 0<x 6%nat<=mm /\ nrj x = 0.
Lemma inv_sol f A B : svp f A B -> A<0<B -> Inv (f 0) -> forall t, A<t<B -> Inv (f t).
Proof. intros S H [I1 [I2 [I3 [I4 [I6 I5]]]]]. pose proof (svp_c f A B S) as C. apply svp_1 in S. unfold derl in S. assert (Ur: forall t, A<t<B -> f t 0%nat*f t 4%nat = 1).
 { intros t Ht. assert (Q: f t 0%nat*f t 4%nat-1 = 0); [|lra]. apply (lin0 (fun t => f t 0%nat*f t 4%nat-1) (fun t => -f t 1%nat*f t 4%nat) A B H); auto.
  - intros s Hs. specialize (S s Hs). der S 0%nat. der S 4%nat. exact (dU (fun t => f t 0%nat) (fun t => f t 1%nat) (fun t => f t 4%nat) s D D0).
  - intros s Hs. apply (continuous_mult (fun t => -f t 1%nat) (fun t => f t 4%nat)). apply (continuous_opp (V:=R_NormedModule) (fun t => f t 1%nat)). apply C; auto; lia. apply C; auto; lia. - cbv beta. lra. }
 assert (R0: forall t, A<t<B -> 0<f t 0%nat). { apply (signe (fun t => f t 0%nat) A B H); [intros s Hs; apply C; [exact Hs|lia]| |exact I2]. intros t Ht E. pose proof (Ur t Ht) as K. rewrite E in K. lra. }
 assert (Mc: forall t, A<t<B -> f t 6%nat = f 0 6%nat). { apply (cst0 (fun t => f t 6%nat) A B H). intros s Hs. specialize (S s Hs). der S 6%nat. exact D. }
 assert (Nk: forall t, A<t<B -> f t 5%nat^2*(f t 0%nat^2+f t 2%nat^2) = 1).
 { intros t Ht. assert (Q: f t 5%nat^2*(f t 0%nat^2+f t 2%nat^2)-1 = 0); [|lra]. apply (lin0 (fun t => f t 5%nat^2*(f t 0%nat^2+f t 2%nat^2)-1) (fun t => -2*f t 5%nat^2*(f t 0%nat*f t 1%nat+f t 2%nat*f t 3%nat)) A B H); auto.
  - intros s Hs. specialize (S s Hs). der S 0%nat. der S 2%nat. der S 5%nat. exact (dK (fun t => f t 0%nat) (fun t => f t 1%nat) (fun t => f t 2%nat) (fun t => f t 3%nat) (fun t => f t 5%nat) s D D0 D1).
  - intros s Hs. apply (cC2 (fun t => f t 0%nat) (fun t => f t 1%nat) (fun t => f t 2%nat) (fun t => f t 3%nat) (fun t => f t 5%nat)); eexists; apply S; auto; lia. - cbv beta. lra. }
 assert (K0: forall t, A<t<B -> 0<f t 5%nat). { apply (signe (fun t => f t 5%nat) A B H); [intros s Hs; apply C; [exact Hs|lia]| |exact I3]. intros t Ht E. pose proof (Nk t Ht) as K. rewrite E in K. lra. }
 intros t Ht. split; [now apply Ur|]. split; [now apply R0|]. split; [now apply K0|]. split; [now apply Nk|]. split. rewrite (Mc t Ht). exact I6. rewrite <- I5.
 apply (cst0 (fun t => nrj (f t)) A B H); auto. intros s Hs. specialize (S s Hs). der S 1%nat. der S 3%nat. der S 4%nat. der S 5%nat. der S 6%nat. exact (Vis.dJ e (fun t => f t 0%nat) (fun t => f t 1%nat) (fun t => f t 2%nat) (fun t => f t 3%nat) (fun t => f t 4%nat) (fun t => f t 5%nat) (fun t => f t 6%nat) s D D0 D1 D2 D3). Qed.
(* bornes *)
Definition Ub := 2*(1+4*mm)+2*e+1.
Lemma Ub0 : 4<=Ub. Proof. unfold Ub. lra. Qed.
Lemma en x : Inv x -> (x 1%nat^2+(x 4%nat-1)^2)/2+x 6%nat*x 3%nat^2/(2*(2+x 6%nat)) = e+4*x 6%nat*x 5%nat.
Proof. intros [_ [_ [_ [_ [m0 I5]]]]]. unfold Vis.nrj in I5. apply Rmult_eq_reg_l with (2+x 6%nat); [|lra]. field_simplify; [|lra]. field_simplify in I5. lra. Qed.
Lemma bornes x : Inv x -> 0<x 4%nat<=Ub /\ /Ub<=x 0%nat /\ -Ub<=x 1%nat<=Ub /\ 0<x 5%nat<=x 4%nat /\ x 5%nat*x 0%nat<=1 /\ Rabs (x 2%nat)*x 5%nat<=1.
Proof. intros I. pose proof (en x I) as E. destruct I as [I1 [I2 [I3 [I4 [I6 I5]]]]]. clear I5. set (r := x 0%nat) in *. set (p := x 1%nat) in *. set (z := x 2%nat) in *. set (w := x 3%nat) in *. set (u := x 4%nat) in *. set (k := x 5%nat) in *. set (m := x 6%nat) in *.
 assert (U0: 0<u) by nra. pose proof (pow2_ge_0 (k*z)) as s1. pose proof (pow2_ge_0 (k*r)) as s2. assert (KR: k*r<=1). { assert ((k*r)^2<=1) by nra. assert (0<k*r) by nra. nra. }
 assert (KZ: Rabs z*k<=1). { assert ((Rabs z*k)^2<=1) by (replace ((Rabs z*k)^2) with ((k*z)^2) by (rewrite <- (pow2_abs (k*z)),Rabs_mult,(Rabs_right k) by lra; ring); nra). assert (0<=Rabs z*k) by (apply Rmult_le_pos; [apply Rabs_pos|lra]). nra. }
 assert (KU: k<=u). { apply Rmult_le_reg_r with r; auto. rewrite (Rmult_comm u r),I1. exact KR. } assert (W0: 0<=m*w^2/(2*(2+m))). { apply Rmult_le_pos. pose proof (pow2_ge_0 w). nra. apply Rlt_le,Rinv_0_lt_compat. lra. }
 pose proof (pow2_ge_0 p) as p2. assert (Mk: m*k<=mm*u) by (apply Rmult_le_compat; lra). assert (Q: p^2+(u-1)^2<=2*e+8*(mm*u)) by lra. pose proof (pow2_ge_0 (u-1)) as v2. pose proof Ub0 as B4.
 assert (Ule: u<=Ub). { apply Rnot_lt_le. intro G. assert (Q1: u*u<=2*(1+4*mm)*u+2*e) by nra. assert (1<=u) by lra. assert (2*e<=2*e*u) by nra. assert (Ub*u<=u*u) by nra. unfold Ub in *. nra. }
 assert (iU: 0</Ub) by (apply Rinv_0_lt_compat; lra). split; [lra|]. split. { apply Rmult_le_reg_r with Ub. lra. rewrite Rinv_l by lra. rewrite <- I1. apply Rmult_le_compat_l; lra. }
 split. { assert (mm*u<=mm*Ub) by (apply Rmult_le_compat_l; lra). assert (p^2<=Ub^2). { unfold Ub in *. nra. } split; nra. } repeat split; auto. Qed.
Definition Wb := 4*(2+mm)*(Ub*Ub).
Lemma dw_b x : Inv x -> Rabs (df x 3%nat)<=Wb.
Proof. intro I. pose proof (bornes x I) as [B1 [B2 [B3 [B4 [B5 B6]]]]]. destruct I as [_ [r0 [k0 [_ [[m0 m1] _]]]]]. cbn [df]. set (z := x 2%nat) in *. set (k := x 5%nat) in *. set (m := x 6%nat) in *.
 set (c := 4*(2+m)). assert (c0: 0<=c<=4*(2+mm)) by (unfold c; lra). replace (-4*(2+m)*z*k^3) with (-(c*(z*k)*(k*k))) by (unfold c; ring). rewrite Rabs_Ropp,!Rabs_mult,(Rabs_right c),(Rabs_right k) by lra. unfold Wb. replace (4*(2+mm)*(Ub*Ub)) with (4*(2+mm)*1*(Ub*Ub)) by ring. pose proof (Rabs_pos z) as z0.
 assert (Q2: 0<=Rabs z*k<=1) by (split; [apply Rmult_le_pos; lra|exact B6]). assert (Q3: 0<=k*k<=Ub*Ub) by (split; [apply Rmult_le_pos; lra|apply Rmult_le_compat; lra]).
 apply Rmult_le_compat; [apply Rmult_le_pos; lra|lra| |lra]. apply Rmult_le_compat; lra. Qed.
Lemma AP_ : forall R0 T, 0<=R0 -> 0<T -> exists M, 0<=M /\ forall x, Inv x -> (forall i, (i<8)%nat -> Rabs (x i)<=R0) -> forall f A B, -T<=A -> A<0<B -> B<=T -> svp f A B -> eqd 8 (f 0) x -> forall t, A<t<B -> forall i, (i<8)%nat -> Rabs (f t i)<=M.
Proof. intros R0 T H0 T0. pose proof Ub0 as B4. assert (Wb0: 0<=Wb) by (unfold Wb; apply Rmult_le_pos; nra). set (W := R0+Wb*T). assert (W0: 0<=W) by (unfold W; nra). set (Z := R0+W*T). set (Y := R0+Ub*Ub*T). set (P := R0+Ub*T). assert (Z0: 0<=Z) by (unfold Z; nra). assert (Y0: 0<=Y) by (unfold Y; apply Rplus_le_le_0_compat; [auto|apply Rmult_le_pos; nra]). assert (P0: 0<=P) by (unfold P; nra).
 exists (W+Z+Y+P+Ub+mm). split. lra. intros x Ix Hx f A B HA H HB S E t Ht.
 assert (I0: Inv (f 0)). { unfold Inv,Vis.nrj in *. now rewrite !E by lia. } pose proof (inv_sol f A B S H I0) as In. apply svp_1 in S. unfold derl in S.
 assert (L: forall i D t, (i<8)%nat -> A<t<B -> 0<=D -> (forall s, A<s<B -> Rabs (df (f s) i)<=D) -> Rabs (f t i)<=R0+D*T).
 { clear t Ht. intros i D t Hi Ht D0 Dm. pose proof (Hx i Hi) as X. rewrite <- (E i Hi) in X. destruct (MVT_gen (fun t => f t i) 0 t (fun s => df (f s) i)) as [c [Hc Ec]].
   intros s Hs. apply S; auto. unfold Rmin,Rmax in Hs. destruct (Rle_dec 0 t); lra. intros s Hs. apply continuity_pt_filterlim. apply (ex_derive_continuous (fun t => f t i)). eexists. apply S; auto. unfold Rmin,Rmax in Hs. destruct (Rle_dec 0 t); lra.
   assert (Hc': A<c<B) by (unfold Rmin,Rmax in Hc; destruct (Rle_dec 0 t); lra). replace (f t i) with (f 0 i+df (f c) i*(t-0)) by lra. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. apply Rabs_le. lra. }
 assert (Lw: forall s, A<s<B -> Rabs (f s 3%nat)<=W). { intros s Hs. apply L; [lia|auto|lra|]. intros a Ha. apply dw_b. now apply In. }
 assert (Lz: Rabs (f t 2%nat)<=Z). { apply L; [lia|auto|auto|]. intros s Hs. cbn [df]. now apply Lw. }
 assert (Lr: Rabs (f t 0%nat)<=P). { apply L; [lia|auto|lra|]. intros s Hs. pose proof (bornes (f s) (In s Hs)) as [_ [_ [C1 _]]]. cbn [df]. apply Rabs_le. lra. }
 assert (L7: Rabs (f t 7%nat)<=Y). { apply L; [lia|auto|nra|]. intros s Hs. pose proof (bornes (f s) (In s Hs)) as [C1 _]. cbn [df]. apply Rabs_le. assert (0<=f s 4%nat^2<=Ub*Ub). { split; [apply pow2_ge_0|]. replace (f s 4%nat^2) with (f s 4%nat*f s 4%nat) by ring. apply Rmult_le_compat; lra. } lra. }
 pose proof (Lw t Ht) as Lw'. pose proof (bornes (f t) (In t Ht)) as [B1 [B2 [B3 [[k0 B4'] _]]]]. destruct (In t Ht) as [_ [_ [_ [_ [[m0 m1] _]]]]].
 apply c8; first [lra|apply Rabs_le; lra]. Qed.
(* le mouvement pour tous les temps *)
Definition mv := fl 8 p_vis op_.
Lemma mv_s x A B : Inv x -> svp (mv x) A B. Proof. intro I. exact (fl_sv 8 p_vis op_ Op_ Oo_ Pu_ Inv AP_ x A B I). Qed.
Lemma mv_0 x : Inv x -> eqd 8 (mv x 0) x. Proof. intro I. exact (fl_0 8 p_vis op_ Op_ Oo_ Pu_ Inv AP_ x I). Qed.
Lemma mv_u x f A B : Inv x -> svp f A B -> A<0<B -> eqd 8 (f 0) x -> forall t, A<t<B -> eqd 8 (mv x t) (f t). Proof. intro I. exact (fl_u 8 p_vis op_ Op_ Oo_ Pu_ Inv AP_ x f A B I). Qed.
Lemma Inv_e x y : eqd 8 x y -> Inv x -> Inv y. Proof. intros E I. unfold Inv,Vis.nrj in *. now rewrite <- !E by lia. Qed.
Lemma mv_I x t : Inv x -> Inv (mv x t).
Proof. intro I. set (T := Rabs t+1). assert (Ht: -T<t<T) by (unfold T; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra). apply (inv_sol (mv x) (-T) T); auto. now apply mv_s. lra. apply (Inv_e x); auto. intros i Hi. symmetry. now apply mv_0. Qed.
Lemma mv_d x t i : Inv x -> (i<8)%nat -> is_derive (fun t => mv x t i) t (df (mv x t) i).
Proof. intros I Hi. pose proof (mv_s x (t-1) (t+1) I) as S. apply svp_1 in S. apply S; auto. lra. Qed.
Lemma mv_c x t i : Inv x -> (i<8)%nat -> continuous (fun t => mv x t i) t.
Proof. intros I Hi. apply (ex_derive_continuous (fun t => mv x t i)). eexists. now apply mv_d. Qed.
Theorem mv_cont R0 T : 0<=R0 -> 0<T -> exists K, 0<=K /\ forall x y D, Inv x -> Inv y -> (forall i, (i<8)%nat -> Rabs (x i)<=R0) -> (forall i, (i<8)%nat -> Rabs (y i)<=R0) -> 0<=D -> (forall i, (i<8)%nat -> Rabs (x i-y i)<=D) ->
 forall t, -T<=t<=T -> forall i, (i<8)%nat -> Rabs (mv x t i-mv y t i)<=K*D.
Proof. exact (fl_cont 8 p_vis op_ Op_ Oo_ Pu_ Inv AP_ R0 T). Qed.
End E.
