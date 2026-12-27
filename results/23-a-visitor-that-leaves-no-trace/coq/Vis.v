(* Deux corps de masse 1 et un troisieme de masse m <= 2, probleme isocele dans l'espace, moment cinetique non nul. L'energie depasse de e celle de la paire circulaire.
   Le mouvement existe pour tous les temps, et depend continument du depart et de la masse. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot ProgV Topo1. Import ListNotations. Open Scope R_scope.
Notation vec := (nat->R).
Definition op_ := fun i => nth i o_vis 0%nat.
Lemma ok_v : okpb 8 p_vis = true /\ length o_vis = 8%nat /\ forallb (fun o => Nat.ltb o (length p_vis+8)) o_vis = true /\ forallb puro p_vis = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma Op_ : okp 8 p_vis. Proof. apply okpb_ok,ok_v. Qed.
Lemma Oo_ i : (i<8)%nat -> (op_ i<length p_vis+8)%nat. Proof. intro Hi. destruct ok_v as [_ [Lo [Oo _]]]. rewrite forallb_forall in Oo. apply Nat.ltb_lt,Oo,nth_In. lia. Qed.
Lemma Pu_ : forallb puro p_vis = true. Proof. apply ok_v. Qed.
Notation cp := (ch p_vis op_). Notation svp := (sv 8 p_vis op_).
Definition df (x:vec) : vec := fun i => match i with
 | 0%nat => x 1%nat | 1%nat => x 4%nat^3-x 4%nat^2-4*x 6%nat*x 0%nat*x 5%nat^3 | 2%nat => x 3%nat | 3%nat => -4*(2+x 6%nat)*x 2%nat*x 5%nat^3
 | 4%nat => -x 1%nat*x 4%nat^2 | 5%nat => -x 5%nat^3*(x 0%nat*x 1%nat+x 2%nat*x 3%nat) | 6%nat => 0 | 7%nat => x 4%nat^2 | _ => 0 end.
Lemma c8 (Q:nat->Prop) : Q 0%nat -> Q 1%nat -> Q 2%nat -> Q 3%nat -> Q 4%nat -> Q 5%nat -> Q 6%nat -> Q 7%nat -> forall i, (i<8)%nat -> Q i.
Proof. intros. do 8 (destruct i as [|i]; [assumption|]). lia. Qed.
Definition k3_ (x:vec) := x 5%nat*(x 5%nat*x 5%nat).
Definition F_ (x:vec) (i:nat) : R := match i with
 | 0%nat => facR 1 (x 1%nat) | 1%nat => x 4%nat*(x 4%nat*x 4%nat)-x 4%nat*x 4%nat-facR 4 (x 6%nat*(x 0%nat*k3_ x)) | 2%nat => facR 1 (x 3%nat) | 3%nat => facR (-4) (facR 2 (x 2%nat*k3_ x)+x 6%nat*(x 2%nat*k3_ x))
 | 4%nat => facR (-1) (x 1%nat*(x 4%nat*x 4%nat)) | 5%nat => facR (-1) (x 1%nat*(x 0%nat*k3_ x)+x 3%nat*(x 2%nat*k3_ x)) | 6%nat => x 6%nat-x 6%nat | 7%nat => facR 1 (x 4%nat*x 4%nat) | _ => 0 end.
Lemma cp_F x i : (i<8)%nat -> cp x i = F_ x i. Proof. revert i. apply c8; reflexivity. Qed.
Lemma cp_eq x i : (i<8)%nat -> cp x i = df x i.
Proof. intro Hi. rewrite cp_F by auto. revert i Hi. apply c8; unfold F_,df,k3_,facR; ring. Qed.
Definition derl (f:R->vec) A B := forall t, A<t<B -> forall i, (i<8)%nat -> is_derive (fun t => f t i) t (df (f t) i).
Lemma svp_1 f A B : svp f A B -> derl f A B. Proof. intros H t Ht i Hi. rewrite <- cp_eq by auto. now apply H. Qed.
Lemma svp_2 f A B : derl f A B -> svp f A B. Proof. intros H t Ht i Hi. rewrite cp_eq by auto. now apply H. Qed.
Ltac der H i := let D := fresh "D" in pose proof (H i ltac:(lia)) as D; cbn [df] in D.
Ltac dv := evar_last; [auto_derive; repeat split; try (eexists; eassumption); auto|repeat match goal with H: is_derive ?g ?t ?l |- _ => change (Derive (fun x => g x) t) with (Derive g t); rewrite (is_derive_unique g t l H); clear H end].
Lemma cst0 (g:R->R) A B : A<0<B -> (forall t, A<t<B -> is_derive g t 0) -> forall t, A<t<B -> g t = g 0.
Proof. intros H D t Ht. assert (M: forall g, (forall t, A<t<B -> is_derive g t 0) -> forall a b, A<a -> b<B -> a<=b -> g b<=g a). { intros h Dh a b Ha Hb ab. apply (mono_neg h (fun _ => 0)); auto. intros s Hs. apply Dh. lra. intros; lra. }
 assert (Dm: forall t, A<t<B -> is_derive (fun t => -g t) t 0). { intros s Hs. evar_last. apply (is_derive_opp g). now apply D. unfold opp; simpl. ring. }
 destruct (Rle_dec 0 t). pose proof (M g D 0 t). pose proof (M _ Dm 0 t). cbv beta in *. lra. pose proof (M g D t 0). pose proof (M _ Dm t 0). cbv beta in *. lra. Qed.
Lemma svp_c f A B : svp f A B -> forall t, A<t<B -> forall i, (i<8)%nat -> continuous (fun t => f t i) t.
Proof. intros S t Ht i Hi. apply (ex_derive_continuous (fun t => f t i)). eexists. now apply S. Qed.
Lemma cC2 (r p z w k:R->R) t : ex_derive r t -> ex_derive p t -> ex_derive z t -> ex_derive w t -> ex_derive k t -> continuous (fun t => -2*k t^2*(r t*p t+z t*w t)) t.
Proof. intros. apply (ex_derive_continuous (fun t => -2*k t^2*(r t*p t+z t*w t))). auto_derive. repeat split; auto. Qed.
Lemma lin0 (y c:R->R) A B : A<0<B -> (forall t, A<t<B -> is_derive y t (c t*y t)) -> (forall t, A<t<B -> continuous c t) -> y 0 = 0 -> forall t, A<t<B -> y t = 0.
Proof. intros H Dy Cc Y0 t1 Ht1. set (a := Rmin 0 t1). set (b := Rmax 0 t1). assert (Hab: A<a /\ b<B /\ a<=b /\ a<=0<=b /\ a<=t1<=b) by (unfold a,b,Rmin,Rmax; destruct (Rle_dec 0 t1); lra).
 destruct (majf (fun t => 2*c t) a b ltac:(lra)) as [M [M0 HM]]. { intros t Ht. apply (continuous_scal_r (V:=R_NormedModule) 2 c). apply Cc. lra. }
 assert (Z: y t1^2<=0). { apply (gron (fun t => y t^2) (fun t => (2*c t)*y t^2) M a b 0 t1); try lra.
  - intros t Ht. pose proof (Dy t ltac:(lra)) as D. dv. ring. - intros t Ht. rewrite Rabs_mult,(Rabs_right (y t^2)) by (apply Rle_ge,pow2_ge_0). apply Rmult_le_compat_r. apply pow2_ge_0. now apply HM. - rewrite Y0. ring. }
 pose proof (pow2_ge_0 (y t1)). nra. Qed.
Section E.
Variable e : R. Hypothesis He : 0<e<1/2.
Definition nrj (x:vec) := (2+x 6%nat)*((x 1%nat^2+(x 4%nat-1)^2)/2-e-4*x 6%nat*x 5%nat)+x 6%nat*x 3%nat^2/2.
Lemma dJ (r p z w u k m:R->R) t : is_derive p t (u t^3-u t^2-4*m t*r t*k t^3) -> is_derive w t (-4*(2+m t)*z t*k t^3) -> is_derive u t (-p t*u t^2) -> is_derive k t (-k t^3*(r t*p t+z t*w t)) -> is_derive m t 0 ->
 is_derive (fun t => (2+m t)*((p t^2+(u t-1)^2)/2-e-4*m t*k t)+m t*w t^2/2) t 0.
Proof. intros H1 H2 H3 H4 H5. dv. field. Qed.
Definition Inv (x:vec) := x 0%nat*x 4%nat = 1 /\ 0<x 0%nat /\ 0<x 5%nat /\ x 5%nat^2*(x 0%nat^2+x 2%nat^2) = 1 /\ 0<x 6%nat<=2 /\ nrj x = 0.
Lemma dU (r p u:R->R) t : is_derive r t (p t) -> is_derive u t (-p t*u t^2) -> is_derive (fun t => r t*u t-1) t (-p t*u t*(r t*u t-1)). Proof. intros H1 H2. dv. ring. Qed.
Lemma dK (r p z w k:R->R) t : is_derive r t (p t) -> is_derive z t (w t) -> is_derive k t (-k t^3*(r t*p t+z t*w t)) -> is_derive (fun t => k t^2*(r t^2+z t^2)-1) t (-2*k t^2*(r t*p t+z t*w t)*(k t^2*(r t^2+z t^2)-1)).
Proof. intros H1 H2 H3. dv. ring. Qed.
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
 apply (cst0 (fun t => nrj (f t)) A B H); auto. intros s Hs. specialize (S s Hs). der S 1%nat. der S 3%nat. der S 4%nat. der S 5%nat. der S 6%nat. exact (dJ (fun t => f t 0%nat) (fun t => f t 1%nat) (fun t => f t 2%nat) (fun t => f t 3%nat) (fun t => f t 4%nat) (fun t => f t 5%nat) (fun t => f t 6%nat) s D D0 D1 D2 D3). Qed.
(* bornes *)
Definition u_ := (1/2-e)/9.
Lemma u_0 : 0<u_<=1/10. Proof. unfold u_. lra. Qed.
Lemma en x : Inv x -> (x 1%nat^2+(x 4%nat-1)^2)/2+x 6%nat*x 3%nat^2/(2*(2+x 6%nat)) = e+4*x 6%nat*x 5%nat.
Proof. intros [_ [_ [_ [_ [m0 I5]]]]]. unfold nrj in I5. apply Rmult_eq_reg_l with (2+x 6%nat); [|lra]. field_simplify; [|lra]. field_simplify in I5. lra. Qed.
Lemma bornes x : Inv x -> u_<=x 4%nat<=20 /\ 1/20<=x 0%nat<=/u_ /\ -20<=x 1%nat<=20 /\ 0<x 5%nat<=x 4%nat /\ x 5%nat*x 0%nat<=1 /\ Rabs (x 2%nat)*x 5%nat<=1.
Proof. intros I. pose proof (en x I) as E. destruct I as [I1 [I2 [I3 [I4 [I6 I5]]]]]. clear I5. set (r := x 0%nat) in *. set (p := x 1%nat) in *. set (z := x 2%nat) in *. set (w := x 3%nat) in *. set (u := x 4%nat) in *. set (k := x 5%nat) in *. set (m := x 6%nat) in *.
 assert (U0: 0<u) by nra. pose proof (pow2_ge_0 (k*z)) as s1. pose proof (pow2_ge_0 (k*r)) as s2. assert (KR: k*r<=1). { assert ((k*r)^2<=1) by nra. assert (0<k*r) by nra. nra. }
 assert (KZ: Rabs z*k<=1). { assert ((Rabs z*k)^2<=1) by (replace ((Rabs z*k)^2) with ((k*z)^2) by (rewrite <- (pow2_abs (k*z)),Rabs_mult,(Rabs_right k) by lra; ring); nra). assert (0<=Rabs z*k) by (apply Rmult_le_pos; [apply Rabs_pos|lra]). nra. }
 assert (KU: k<=u). { apply Rmult_le_reg_r with r; auto. rewrite (Rmult_comm u r),I1. exact KR. } assert (W0: 0<=m*w^2/(2*(2+m))). { apply Rmult_le_pos. pose proof (pow2_ge_0 w). nra. apply Rlt_le,Rinv_0_lt_compat. lra. }
 pose proof (pow2_ge_0 p) as p2. assert (Mk: 4*m*k<=8*u) by nra. assert (Q: p^2+(u-1)^2<=2*e+16*u) by lra. pose proof (pow2_ge_0 (u-1)) as v2. assert (Ub: u<=20) by nra. assert (Lb: u_<=u). { unfold u_. nra. } pose proof u_0 as [e0 e1].
 assert (R1: 1/20<=r). { apply Rmult_le_reg_r with 20. lra. replace (1/20*20) with (r*u) by lra. apply Rmult_le_compat_l; lra. }
 assert (R2: r<=/u_). { apply Rmult_le_reg_r with u_; auto. rewrite Rinv_l by lra. rewrite <- I1. apply Rmult_le_compat_l; lra. }
 split; [lra|]. split; [lra|]. split. { assert (p^2<=20^2) by nra. split; nra. } repeat split; auto. Qed.
Lemma dw_b x : Inv x -> Rabs (df x 3%nat)<=6400.
Proof. intro I. pose proof (bornes x I) as [B1 [B2 [B3 [B4 [B5 B6]]]]]. destruct I as [_ [r0 [k0 [_ [[m0 m1] _]]]]]. cbn [df]. set (z := x 2%nat) in *. set (k := x 5%nat) in *. set (m := x 6%nat) in *.
 set (c := 4*(2+m)). assert (c0: 0<=c<=16) by (unfold c; lra). replace (-4*(2+m)*z*k^3) with (-(c*(z*k)*(k*k))) by (unfold c; ring). rewrite Rabs_Ropp,!Rabs_mult,(Rabs_right c),(Rabs_right k) by lra. replace 6400 with (16*1*(20*20)) by ring. pose proof (Rabs_pos z) as z0.
 assert (Q2: 0<=Rabs z*k<=1) by (split; [apply Rmult_le_pos; lra|exact B6]). assert (Q3: 0<=k*k<=20*20) by (split; [apply Rmult_le_pos; lra|apply Rmult_le_compat; lra]).
 apply Rmult_le_compat; [apply Rmult_le_pos; lra|lra| |lra]. apply Rmult_le_compat; lra. Qed.
Lemma AP_ : forall R0 T, 0<=R0 -> 0<T -> exists M, 0<=M /\ forall x, Inv x -> (forall i, (i<8)%nat -> Rabs (x i)<=R0) -> forall f A B, -T<=A -> A<0<B -> B<=T -> svp f A B -> eqd 8 (f 0) x -> forall t, A<t<B -> forall i, (i<8)%nat -> Rabs (f t i)<=M.
Proof. intros R0 T H0 T0. pose proof u_0 as [e0 e1]. set (ru := /u_). assert (ru0: 0<ru) by (now apply Rinv_0_lt_compat). set (W := R0+6400*T). assert (W0: 0<=W) by (unfold W; nra). set (Z := R0+W*T). set (Y := R0+400*T). exists (W+Z+Y+ru+20). split. unfold Z,Y. nra. intros x Ix Hx f A B HA H HB S E t Ht.
 assert (I0: Inv (f 0)). { unfold Inv,nrj in *. now rewrite !E by lia. } pose proof (inv_sol f A B S H I0) as In. apply svp_1 in S. unfold derl in S.
 assert (L: forall i D t, (i<8)%nat -> A<t<B -> 0<=D -> (forall s, A<s<B -> Rabs (df (f s) i)<=D) -> Rabs (f t i)<=R0+D*T).
 { clear t Ht. intros i D t Hi Ht D0 Dm. pose proof (Hx i Hi) as X. rewrite <- (E i Hi) in X. destruct (MVT_gen (fun t => f t i) 0 t (fun s => df (f s) i)) as [c [Hc Ec]].
   intros s Hs. apply S; auto. unfold Rmin,Rmax in Hs. destruct (Rle_dec 0 t); lra. intros s Hs. apply continuity_pt_filterlim. apply (ex_derive_continuous (fun t => f t i)). eexists. apply S; auto. unfold Rmin,Rmax in Hs. destruct (Rle_dec 0 t); lra.
   assert (Hc': A<c<B) by (unfold Rmin,Rmax in Hc; destruct (Rle_dec 0 t); lra). replace (f t i) with (f 0 i+df (f c) i*(t-0)) by lra. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. apply Rabs_le. lra. }
 assert (Lw: forall s, A<s<B -> Rabs (f s 3%nat)<=W). { intros s Hs. apply L; [lia|auto|lra|]. intros a Ha. apply dw_b. now apply In. }
 assert (Lz: Rabs (f t 2%nat)<=Z). { apply L; [lia|auto|auto|]. intros s Hs. cbn [df]. now apply Lw. }
 assert (L7: Rabs (f t 7%nat)<=Y). { apply L; [lia|auto|lra|]. intros s Hs. pose proof (bornes (f s) (In s Hs)) as [C1 _]. cbn [df]. apply Rabs_le. assert (0<=f s 4%nat^2<=20^2) by (split; [apply pow2_ge_0|apply pow_incr; lra]). lra. }
 pose proof (Lw t Ht) as Lw'. pose proof (bornes (f t) (In t Ht)) as [B1 [B2 [B3 [B4 _]]]]. fold ru in B2. destruct (In t Ht) as [_ [_ [_ [_ [[m0 m1] _]]]]]. assert (0<=Z) by (unfold Z; nra). assert (0<=Y) by (unfold Y; nra).
 apply c8; first [lra|apply Rabs_le; lra]. Qed.
(* le mouvement pour tous les temps *)
Definition mv := fl 8 p_vis op_.
Lemma mv_s x A B : Inv x -> svp (mv x) A B. Proof. intro I. exact (fl_sv 8 p_vis op_ Op_ Oo_ Pu_ Inv AP_ x A B I). Qed.
Lemma mv_0 x : Inv x -> eqd 8 (mv x 0) x. Proof. intro I. exact (fl_0 8 p_vis op_ Op_ Oo_ Pu_ Inv AP_ x I). Qed.
Lemma mv_u x f A B : Inv x -> svp f A B -> A<0<B -> eqd 8 (f 0) x -> forall t, A<t<B -> eqd 8 (mv x t) (f t). Proof. intro I. exact (fl_u 8 p_vis op_ Op_ Oo_ Pu_ Inv AP_ x f A B I). Qed.
Lemma Inv_e x y : eqd 8 x y -> Inv x -> Inv y. Proof. intros E I. unfold Inv,nrj in *. now rewrite <- !E by lia. Qed.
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
