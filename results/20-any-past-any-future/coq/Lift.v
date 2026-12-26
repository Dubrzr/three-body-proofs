(* Le mouvement physique, ecrit dans les variables du calcul. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot Prog6 ModPas ModSol Topo1 Phy. Import ListNotations. Open Scope R_scope.
Definition r1_ (x:vec) := x 0%nat*x 5%nat+x 1%nat*x 6%nat. Definition q2_ (x:vec) := x 1%nat*x 5%nat-x 0%nat*x 6%nat. Definition rk_ (x:vec) := facR 4 (x 4%nat)+r1_ x*x 4%nat.
Definition g_ (x:vec) := facR 8 (x 7%nat)+facR 2 (r1_ x*x 7%nat)-facR 4 (rk_ x*(rk_ x*rk_ x)). Definition kk_ (x:vec) := rk_ x*(x 4%nat*x 4%nat).
Definition Fi (x:vec) (i:nat) : R := match i with
 | 0%nat => facR (-4) (x 6%nat*g_ x) | 1%nat => facR 4 (x 5%nat*g_ x) | 2%nat => facR 12 (facR 4 (x 3%nat)+r1_ x*x 3%nat) | 3%nat => facR (-4) (x 2%nat*kk_ x)
 | 4%nat => facR (-1) (kk_ x*(q2_ x+facR 12 (x 2%nat*x 3%nat))) | 5%nat => facR (-1) (x 6%nat) | 6%nat => x 5%nat | 7%nat => facR (-4) (kk_ x*q2_ x) | _ => 0 end.
Lemma ci_F (x:vec) i s : (i<8)%nat -> champ p_iso (oo o_iso) (fun i _ => x i) i s = Fi x i. Proof. revert i. apply c8; reflexivity. Qed.
Definition lift (m:R->vec) (t:R) : vec := fun i => match i with
 | 0%nat => (m t 0%nat-4)*cos t-2*m t 0%nat*m t 1%nat*sin t | 1%nat => (m t 0%nat-4)*sin t+2*m t 0%nat*m t 1%nat*cos t | 2%nat => m t 2%nat | 3%nat => m t 3%nat/6
 | 4%nat => m t 5%nat | 5%nat => cos t | 6%nat => sin t | 7%nat => m t 1%nat^2/2+m t 4%nat^2/2-m t 4%nat+1/8 | _ => 0 end.
Lemma sc1 t : cos t*cos t+sin t*sin t = 1. Proof. pose proof (sin2_cos2 t) as H. unfold Rsqr in H. lra. Qed.
Lemma l_r1 m t : r1_ (lift m t) = m t 0%nat-4. Proof. unfold r1_,lift. transitivity ((m t 0%nat-4)*(cos t*cos t+sin t*sin t)). ring. rewrite sc1. ring. Qed.
Lemma l_q2 m t : q2_ (lift m t) = 2*m t 0%nat*m t 1%nat. Proof. unfold q2_,lift. transitivity (2*m t 0%nat*m t 1%nat*(cos t*cos t+sin t*sin t)). ring. rewrite sc1. ring. Qed.
Lemma l_rk m t : rk_ (lift m t) = m t 0%nat*m t 5%nat. Proof. unfold rk_. rewrite l_r1. unfold lift,facR. ring. Qed.
Lemma l_g m t : g_ (lift m t) = 2*m t 0%nat*(m t 1%nat^2/2+m t 4%nat^2/2-m t 4%nat+1/8)-4*(m t 0%nat*m t 5%nat)^3. Proof. unfold g_. rewrite l_r1,l_rk. unfold lift,facR. field. Qed.
Lemma l_kk m t : kk_ (lift m t) = m t 0%nat*m t 5%nat^3. Proof. unfold kk_. rewrite l_rk. unfold lift. ring. Qed.
Lemma is_derive_cos_ t : is_derive (fun t => cos t) t (-sin t). Proof. auto_derive; auto. ring. Qed.
Lemma is_derive_sin_ t : is_derive (fun t => sin t) t (cos t). Proof. auto_derive; auto. ring. Qed.
Section Un.
Variables r p z w u k : R->R. Variable t:R.
Hypothesis Dr : is_derive r t (2*r t*p t). Hypothesis Dp : is_derive p t (2*u t^2-2*u t-8*r t^2*k t^3). Hypothesis Dz : is_derive z t (2*r t*w t).
Hypothesis Dw : is_derive w t (-24*r t*z t*k t^3). Hypothesis Du : is_derive u t (-2*p t*u t). Hypothesis Dk : is_derive k t (-2*r t*k t^3*(r t*p t+z t*w t)).
Hypothesis E : r t*u t = 1.
Lemma l0_ : is_derive (fun t => (r t-4)*cos t-2*r t*p t*sin t) t (-4*(sin t*(2*r t*(p t^2/2+u t^2/2-u t+1/8)-4*(r t*k t)^3))).
Proof. dv. apply Rminus_diag_uniq. match goal with |- ?X = 0 => replace X with (-4*sin t*(r t*u t-1)) by field end. rewrite E. ring. Qed.
Lemma l1_ : is_derive (fun t => (r t-4)*sin t+2*r t*p t*cos t) t (4*(cos t*(2*r t*(p t^2/2+u t^2/2-u t+1/8)-4*(r t*k t)^3))).
Proof. dv. apply Rminus_diag_uniq. match goal with |- ?X = 0 => replace X with (4*cos t*(r t*u t-1)) by field end. rewrite E. ring. Qed.
Lemma l7_ : is_derive (fun t => p t^2/2+u t^2/2-u t+1/8) t (-4*(r t*k t^3*(2*r t*p t))).
Proof. dv. field. Qed.
Lemma l3_ : is_derive (fun t => w t/6) t (-4*(z t*(r t*k t^3))). Proof. dv. field. Qed.
End Un.
Theorem lift_sol m A B : derl m A B -> (forall t, A<t<B -> m t 0%nat*m t 4%nat = 1) -> solK (lift m) A B.
Proof. intros D E t Ht i s Hi. rewrite ci_F by auto. specialize (D t Ht). specialize (E t Ht). der D 0%nat. der D 1%nat. der D 2%nat. der D 3%nat. der D 4%nat. der D 5%nat. revert i Hi. apply c8.
 - evar_last. exact (l0_ (fun t => m t 0%nat) (fun t => m t 1%nat) (fun t => m t 4%nat) (fun t => m t 5%nat) t D0 D1 E). cbn [Fi]. rewrite l_g. cbn [lift]. unfold facR. ring.
 - evar_last. exact (l1_ (fun t => m t 0%nat) (fun t => m t 1%nat) (fun t => m t 4%nat) (fun t => m t 5%nat) t D0 D1 E). cbn [Fi]. rewrite l_g. cbn [lift]. unfold facR. ring.
 - evar_last. exact D2. cbn [Fi]. rewrite l_r1. cbn [lift]. unfold facR. field.
 - evar_last. exact (l3_ (fun t => m t 0%nat) (fun t => m t 2%nat) (fun t => m t 3%nat) (fun t => m t 5%nat) t D3). cbn [Fi]. rewrite l_kk. cbn [lift]. unfold facR. ring.
 - evar_last. exact D5. cbn [Fi]. rewrite l_kk,l_q2. cbn [lift]. unfold facR. field.
 - evar_last. apply is_derive_cos_. cbn [Fi lift]. unfold facR. ring.
 - evar_last. apply is_derive_sin_. cbn [Fi lift]. reflexivity.
 - evar_last. exact (l7_ (fun t => m t 0%nat) (fun t => m t 1%nat) (fun t => m t 4%nat) (fun t => m t 5%nat) t D1 D4). cbn [Fi]. rewrite l_kk,l_q2. unfold facR. ring. Qed.
