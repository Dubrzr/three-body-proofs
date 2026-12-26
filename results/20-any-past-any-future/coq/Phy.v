(* Trois masses egales, probleme isocele, moment cinetique non nul, energie fixee : le mouvement existe pour tous les temps. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot ProgP Topo1. Import ListNotations. Open Scope R_scope.
Notation vec := (nat->R).
Definition op_ := fun i => nth i o_phy 0%nat.
Lemma ok_ph : okpb 8 p_phy = true /\ length o_phy = 8%nat /\ forallb (fun o => Nat.ltb o (length p_phy+8)) o_phy = true /\ forallb puro p_phy = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma Op_ : okp 8 p_phy. Proof. apply okpb_ok,ok_ph. Qed.
Lemma Oo_ i : (i<8)%nat -> (op_ i<length p_phy+8)%nat. Proof. intro Hi. destruct ok_ph as [_ [Lo [Oo _]]]. rewrite forallb_forall in Oo. apply Nat.ltb_lt,Oo,nth_In. lia. Qed.
Lemma Pu_ : forallb puro p_phy = true. Proof. apply ok_ph. Qed.
Notation cp := (ch p_phy op_). Notation svp := (sv 8 p_phy op_).
Definition df (x:vec) : vec := fun i => match i with
 | 0%nat => 2*x 0%nat*x 1%nat | 1%nat => 2*x 4%nat^2-2*x 4%nat-8*x 0%nat^2*x 5%nat^3 | 2%nat => 2*x 0%nat*x 3%nat | 3%nat => -24*x 0%nat*x 2%nat*x 5%nat^3
 | 4%nat => -2*x 1%nat*x 4%nat | 5%nat => -2*x 0%nat*x 5%nat^3*(x 0%nat*x 1%nat+x 2%nat*x 3%nat) | 6%nat => 2*x 4%nat | 7%nat => 4*x 0%nat | _ => 0 end.
Lemma c8 (Q:nat->Prop) : Q 0%nat -> Q 1%nat -> Q 2%nat -> Q 3%nat -> Q 4%nat -> Q 5%nat -> Q 6%nat -> Q 7%nat -> forall i, (i<8)%nat -> Q i.
Proof. intros. do 8 (destruct i as [|i]; [assumption|]). lia. Qed.
Definition k3_ (x:vec) := x 0%nat*x 5%nat*(x 5%nat*x 5%nat).
Definition F_ (x:vec) (i:nat) : R := match i with
 | 0%nat => facR 2 (x 0%nat*x 1%nat) | 1%nat => facR 2 (x 4%nat*x 4%nat-x 4%nat)-facR 8 (x 0%nat*k3_ x) | 2%nat => facR 2 (x 0%nat*x 3%nat) | 3%nat => facR (-24) (x 2%nat*k3_ x)
 | 4%nat => facR (-2) (x 1%nat*x 4%nat) | 5%nat => facR (-2) (k3_ x*(x 0%nat*x 1%nat+x 2%nat*x 3%nat)) | 6%nat => facR 2 (x 4%nat) | 7%nat => facR 4 (x 0%nat) | _ => 0 end.
Lemma cp_F x i : (i<8)%nat -> cp x i = F_ x i. Proof. revert i. apply c8; reflexivity. Qed.
Lemma cp_eq x i : (i<8)%nat -> cp x i = df x i.
Proof. intro Hi. rewrite cp_F by auto. revert i Hi. apply c8; unfold F_,df,k3_,facR; ring. Qed.
Lemma svp_i f A B : svp f A B <-> forall t, A<t<B -> forall i, (i<8)%nat -> is_derive (fun t => f t i) t (df (f t) i).
Proof. split; intros H t Ht i Hi. rewrite <- cp_eq by auto. now apply H. rewrite cp_eq by auto. now apply H. Qed.
Definition derl (f:R->vec) A B := forall t, A<t<B -> forall i, (i<8)%nat -> is_derive (fun t => f t i) t (df (f t) i).
Lemma svp_1 f A B : svp f A B -> derl f A B. Proof. exact (proj1 (svp_i f A B)). Qed.
Lemma svp_2 f A B : derl f A B -> svp f A B. Proof. exact (proj2 (svp_i f A B)). Qed.
(* les relations qui se conservent *)
Definition Inv (x:vec) := x 0%nat*x 4%nat = 1 /\ 0<x 0%nat /\ 0<x 5%nat /\ x 5%nat^2*(x 0%nat^2+x 2%nat^2) = 1 /\ x 1%nat^2/2+x 4%nat^2/2-x 4%nat+x 3%nat^2/6-4*x 5%nat = -1/8.
Lemma cst0 (g:R->R) A B : A<0<B -> (forall t, A<t<B -> is_derive g t 0) -> forall t, A<t<B -> g t = g 0.
Proof. intros H D t Ht. assert (M: forall g, (forall t, A<t<B -> is_derive g t 0) -> forall a b, A<a -> b<B -> a<=b -> g b<=g a). { intros h Dh a b Ha Hb ab. apply (mono_neg h (fun _ => 0)); auto. intros s Hs. apply Dh. lra. intros; lra. }
 assert (Dm: forall t, A<t<B -> is_derive (fun t => -g t) t 0). { intros s Hs. evar_last. apply (is_derive_opp g). now apply D. unfold opp; simpl. ring. }
 destruct (Rle_dec 0 t). pose proof (M g D 0 t). pose proof (M _ Dm 0 t). cbv beta in *. lra. pose proof (M g D t 0). pose proof (M _ Dm t 0). cbv beta in *. lra. Qed.
Lemma svp_c f A B : svp f A B -> forall t, A<t<B -> forall i, (i<8)%nat -> continuous (fun t => f t i) t.
Proof. intros S t Ht i Hi. apply (ex_derive_continuous (fun t => f t i)). eexists. now apply S. Qed.
Ltac der H i := let D := fresh "D" in pose proof (H i ltac:(lia)) as D; cbn [df] in D.
Ltac dv := evar_last; [auto_derive; repeat split; try (eexists; eassumption); auto|repeat match goal with H: is_derive ?g ?t ?l |- _ => change (Derive (fun x => g x) t) with (Derive g t); rewrite (is_derive_unique g t l H); clear H end].
Lemma dN (r p z w k:R->R) t : is_derive r t (2*r t*p t) -> is_derive z t (2*r t*w t) -> is_derive k t (-2*r t*k t^3*(r t*p t+z t*w t)) -> is_derive (fun t => (1-k t^2*(r t^2+z t^2))^2) t ((-8*r t*k t^2*(r t*p t+z t*w t))*(1-k t^2*(r t^2+z t^2))^2).
Proof. intros H1 H2 H3. dv. ring. Qed.
Lemma cC (r p z w k:R->R) t : ex_derive r t -> ex_derive p t -> ex_derive z t -> ex_derive w t -> ex_derive k t -> continuous (fun t => -8*r t*k t^2*(r t*p t+z t*w t)) t.
Proof. intros. apply (ex_derive_continuous (fun t => -8*r t*k t^2*(r t*p t+z t*w t))). auto_derive. repeat split; auto. Qed.
Lemma dJ (r p z w u k:R->R) t : is_derive p t (2*u t^2-2*u t-8*r t^2*k t^3) -> is_derive w t (-24*r t*z t*k t^3) -> is_derive u t (-2*p t*u t) -> is_derive k t (-2*r t*k t^3*(r t*p t+z t*w t)) -> is_derive (fun t => p t^2/2+u t^2/2-u t+w t^2/6-4*k t) t 0.
Proof. intros H1 H2 H3 H4. dv. field. Qed.
Lemma inv_sol f A B : svp f A B -> A<0<B -> Inv (f 0) -> forall t, A<t<B -> Inv (f t).
Proof. intros S H [I1 [I2 [I3 [I4 I5]]]]. pose proof (svp_c f A B S) as C. apply svp_1 in S. unfold derl in S. assert (Ur: forall t, A<t<B -> f t 0%nat*f t 4%nat = 1).
 { intros t Ht. rewrite <- I1. apply (cst0 (fun t => f t 0%nat*f t 4%nat) A B H); auto. intros s Hs. specialize (S s Hs). der S 0%nat. der S 4%nat. evar_last. apply (is_derive_mult _ _ _ _ _ D D0). intros; apply Rmult_comm. unfold plus,mult; simpl. ring. }
 assert (R0: forall t, A<t<B -> 0<f t 0%nat). { apply (signe (fun t => f t 0%nat) A B H); [intros s Hs; apply C; [exact Hs|lia]| |exact I2]. intros t Ht E. pose proof (Ur t Ht) as K. rewrite E in K. lra. }
 assert (Nk: forall t, A<t<B -> f t 5%nat^2*(f t 0%nat^2+f t 2%nat^2) = 1).
 { intros t1 Ht1. set (y := fun t => 1-f t 5%nat^2*(f t 0%nat^2+f t 2%nat^2)). set (c := fun t => -8*f t 0%nat*f t 5%nat^2*(f t 0%nat*f t 1%nat+f t 2%nat*f t 3%nat)).
   assert (Dy: forall t, A<t<B -> is_derive (fun t => y t^2) t (c t*y t^2)).
   { intros t Ht. specialize (S t Ht). der S 0%nat. der S 2%nat. der S 5%nat. exact (dN (fun t => f t 0%nat) (fun t => f t 1%nat) (fun t => f t 2%nat) (fun t => f t 3%nat) (fun t => f t 5%nat) t D D0 D1). }
   assert (Cc: forall t, A<t<B -> continuous c t). { intros t Ht. apply (cC (fun t => f t 0%nat) (fun t => f t 1%nat) (fun t => f t 2%nat) (fun t => f t 3%nat) (fun t => f t 5%nat)); eexists; apply S; auto; lia. }
   set (a := Rmin 0 t1). set (b := Rmax 0 t1). assert (Hab: A<a /\ b<B /\ a<=b /\ a<=0<=b /\ a<=t1<=b) by (unfold a,b,Rmin,Rmax; destruct (Rle_dec 0 t1); lra).
   destruct (majf c a b ltac:(lra)) as [M [M0 HM]]. intros t Ht. apply Cc. lra.
   assert (Z: y t1^2<=0). { apply (gron (fun t => y t^2) (fun t => c t*y t^2) M a b 0 t1); try lra. intros t Ht. apply Dy. lra. intros t Ht. rewrite Rabs_mult,(Rabs_right (y t^2)) by (apply Rle_ge,pow2_ge_0). apply Rmult_le_compat_r. apply pow2_ge_0. now apply HM. unfold y. rewrite I4. ring. }
   assert (y t1 = 0) by nra. unfold y in H0. lra. }
 assert (K0: forall t, A<t<B -> 0<f t 5%nat). { apply (signe (fun t => f t 5%nat) A B H); [intros s Hs; apply C; [exact Hs|lia]| |exact I3]. intros t Ht E. pose proof (Nk t Ht) as K. rewrite E in K. lra. }
 intros t Ht. repeat split; auto. rewrite <- I5. apply (cst0 (fun t => f t 1%nat^2/2+f t 4%nat^2/2-f t 4%nat+f t 3%nat^2/6-4*f t 5%nat) A B H); auto. intros s Hs. specialize (S s Hs). der S 1%nat. der S 3%nat. der S 4%nat. der S 5%nat. exact (dJ (fun t => f t 0%nat) (fun t => f t 1%nat) (fun t => f t 2%nat) (fun t => f t 3%nat) (fun t => f t 4%nat) (fun t => f t 5%nat) s D D0 D1 D2). Qed.
(* bornes *)
Lemma bornes x : Inv x -> 1/40<=x 4%nat<=10 /\ 1/10<=x 0%nat<=40 /\ -5<=x 1%nat<=5 /\ -9<=x 3%nat<=9 /\ 0<x 5%nat<=x 4%nat.
Proof. intros [I1 [I2 [I3 [I4 I5]]]]. set (r := x 0%nat) in *. set (p := x 1%nat) in *. set (z := x 2%nat) in *. set (w := x 3%nat) in *. set (u := x 4%nat) in *. set (k := x 5%nat) in *. assert (U0: 0<u) by nra.
 assert (KR: k*r<=1). { assert ((k*r)^2<=1) by (pose proof (pow2_ge_0 (k*z)); nra). assert (0<k*r) by nra. nra. } assert (KU: k<=u). { apply Rmult_le_reg_r with r; auto. rewrite (Rmult_comm u r),I1. exact KR. }
 pose proof (pow2_ge_0 p). pose proof (pow2_ge_0 w). assert (Q: (u-5)^2+p^2+w^2/3<=99/4) by lra. assert (Uh: (u-5)^2<=99/4) by lra. assert (Ub: 1/40<=u<=10) by (split; nra).
 assert (R1: r*u<=r*10) by (apply Rmult_le_compat_l; lra). assert (R2: r*(1/40)<=r*u) by (apply Rmult_le_compat_l; lra). assert (P2: p^2<=5^2) by (pose proof (pow2_ge_0 (u-5)); lra). assert (W2: w^2<=9^2) by (pose proof (pow2_ge_0 (u-5)); lra).
 assert (Q2: forall a b, 0<=b -> a^2<=b^2 -> -b<=a<=b) by (intros a b B0 AB; split; nra). pose proof (Q2 p 5 ltac:(lra) P2). pose proof (Q2 w 9 ltac:(lra) W2). repeat split; lra. Qed.
Lemma AP_ : forall R0 T, 0<=R0 -> 0<T -> exists M, 0<=M /\ forall x, Inv x -> (forall i, (i<8)%nat -> Rabs (x i)<=R0) -> forall f A B, -T<=A -> A<0<B -> B<=T -> svp f A B -> eqd 8 (f 0) x -> forall t, A<t<B -> forall i, (i<8)%nat -> Rabs (f t i)<=M.
Proof. intros R0 T H0 T0. exists (R0+720*T+40). split. nra. intros x Ix Hx f A B HA H HB S E t Ht. assert (I0: Inv (f 0)). { unfold Inv in *. now rewrite !E by lia. } pose proof (inv_sol f A B S H I0) as In. apply svp_1 in S. unfold derl in S.
 assert (L: forall i, (i<8)%nat -> (forall s, A<s<B -> Rabs (df (f s) i)<=720) -> Rabs (f t i)<=R0+720*T).
 { intros i Hi Dm. pose proof (Hx i Hi) as X. rewrite <- (E i Hi) in X. destruct (MVT_gen (fun t => f t i) 0 t (fun s => df (f s) i)) as [c [Hc Ec]].
   intros s Hs. apply S; auto. unfold Rmin,Rmax in Hs. destruct (Rle_dec 0 t); lra. intros s Hs. apply continuity_pt_filterlim. apply (ex_derive_continuous (fun t => f t i)). eexists. apply S; auto. unfold Rmin,Rmax in Hs. destruct (Rle_dec 0 t); lra.
   assert (Hc': A<c<B) by (unfold Rmin,Rmax in Hc; destruct (Rle_dec 0 t); lra). replace (f t i) with (f 0 i+df (f c) i*(t-0)) by lra. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. apply Rabs_le. lra. }
 pose proof (bornes (f t) (In t Ht)) as [B1 [B2 [B3 [B4 B5]]]]. assert (T720: 0<=720*T) by lra.
 assert (Z2: Rabs (f t 2%nat)<=R0+720*T). { apply L; [lia|]. intros s Hs. pose proof (bornes (f s) (In s Hs)) as [C1 [C2 [C3 [C4 C5]]]]. cbn [df]. rewrite !Rabs_mult,(Rabs_right 2) by lra. replace 720 with (2*40*9) by ring. apply Rmult_le_compat; [apply Rmult_le_pos; [lra|apply Rabs_pos]|apply Rabs_pos|apply Rmult_le_compat_l; [lra|apply Rabs_le; lra]|apply Rabs_le; lra]. }
 assert (Z6: Rabs (f t 6%nat)<=R0+720*T). { apply L; [lia|]. intros s Hs. pose proof (bornes (f s) (In s Hs)) as [C1 [C2 [C3 [C4 C5]]]]. cbn [df]. apply Rabs_le. lra. }
 assert (Z7: Rabs (f t 7%nat)<=R0+720*T). { apply L; [lia|]. intros s Hs. pose proof (bornes (f s) (In s Hs)) as [C1 [C2 [C3 [C4 C5]]]]. cbn [df]. apply Rabs_le. lra. }
 apply c8.
 all: first [apply Rabs_le; lra|lra]. Qed.
(* le mouvement pour tous les temps *)
Definition mv := fl 8 p_phy op_.
Lemma mv_s x A B : Inv x -> svp (mv x) A B. Proof. intro I. exact (fl_sv 8 p_phy op_ Op_ Oo_ Pu_ Inv AP_ x A B I). Qed.
Lemma mv_0 x : Inv x -> eqd 8 (mv x 0) x. Proof. intro I. exact (fl_0 8 p_phy op_ Op_ Oo_ Pu_ Inv AP_ x I). Qed.
Lemma mv_u x f A B : Inv x -> svp f A B -> A<0<B -> eqd 8 (f 0) x -> forall t, A<t<B -> eqd 8 (mv x t) (f t). Proof. intro I. exact (fl_u 8 p_phy op_ Op_ Oo_ Pu_ Inv AP_ x f A B I). Qed.
Lemma mv_I x t : Inv x -> Inv (mv x t).
Proof. intro I. set (T := Rabs t+1). assert (Ht: -T<t<T) by (unfold T; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra). apply (inv_sol (mv x) (-T) T); auto. now apply mv_s. lra. pose proof (mv_0 x I) as E. unfold Inv in *. now rewrite !E by lia. Qed.
Lemma mv_d x t i : Inv x -> (i<8)%nat -> is_derive (fun t => mv x t i) t (df (mv x t) i).
Proof. intros I Hi. pose proof (mv_s x (t-1) (t+1) I) as S. apply svp_1 in S. apply S; auto. lra. Qed.
Lemma mv_c x t i : Inv x -> (i<8)%nat -> continuous (fun t => mv x t i) t.
Proof. intros I Hi. apply (ex_derive_continuous (fun t => mv x t i)). eexists. now apply mv_d. Qed.
Theorem mv_cont R0 T : 0<=R0 -> 0<T -> exists K, 0<=K /\ forall x y D, Inv x -> Inv y -> (forall i, (i<8)%nat -> Rabs (x i)<=R0) -> (forall i, (i<8)%nat -> Rabs (y i)<=R0) -> 0<=D -> (forall i, (i<8)%nat -> Rabs (x i-y i)<=D) ->
 forall t, -T<=t<=T -> forall i, (i<8)%nat -> Rabs (mv x t i-mv y t i)<=K*D.
Proof. exact (fl_cont 8 p_phy op_ Op_ Oo_ Pu_ Inv AP_ R0 T). Qed.
