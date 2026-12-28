(* Question 7 : un mouvement non aligne qui s'effondre finit equilateral et homothetique.
   Tout se lit sur trois fonctions monotones : F = v^2+2hr, z = aire/W, et ln W. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Champ Flot Bloc4 Lien2 Aire Mono Ricc Croit. Import ListNotations. Open Scope R_scope.
Definition Ts (y:nat->R) := T6y y/6-W1y y*W1y y/(24*Wy y).
Lemma Ts_ge y : cotes y -> 0<=Ts y.
Proof. intro C. pose proof (Wpos y C) as W0. pose proof (cauchy y) as K. unfold Ts. apply Rmult_le_reg_r with (24*Wy y). lra. unfold Rminus. rewrite Rmult_plus_distr_r. replace (-(W1y y*W1y y/(24*Wy y))*(24*Wy y)) with (-(W1y y*W1y y)) by (field; lra). nra. Qed.
Lemma aire_b y : Rabs (Dy y)<=Wy y/2.
Proof. unfold Dy,Wy. apply Rabs_le. pose proof (Rle_0_sqr (y 0%nat-y 3%nat)). pose proof (Rle_0_sqr (y 0%nat+y 3%nat)). pose proof (Rle_0_sqr (y 1%nat-y 2%nat)). pose proof (Rle_0_sqr (y 1%nat+y 2%nat)). pose proof (Rle_0_sqr (y 0%nat+y 2%nat)). pose proof (Rle_0_sqr (y 1%nat+y 3%nat)). unfold Rsqr in *. split; lra. Qed.
(* energie : V - r Ts = F/2 *)
Lemma en_VF y h : cotes y -> T6y y = 6*(Uy y-h) -> Vy y-ry y*Ts y = (v2y y+2*(h*ry y))/2.
Proof. intros C E. pose proof (ry_p y C) as r0. pose proof (ry2 y C) as r2. unfold Vy,Ts,v2y. rewrite E. rewrite <- r2. field. lra. Qed.
Section A.
Variables (y:R->nat->R)(h a T:R).
Notation W := (fun t => Wy (y t)). Notation W1 := (fun t => W1y (y t)). Notation D := (fun t => Dy (y t)). Notation r := (fun t => ry (y t)).
Hypotheses (h0:0<=h)(aT:a<T)(M:forall b, a<=b<T -> Mv7 y h a b)(Co:forall e, 0<e -> exists d, a<=d<T /\ forall t, d<=t<T -> W t<e)(NA:forall t, a<=t<T -> D t<>0).
Lemma aD t : a<=t<T -> forall i, (i<11)%nat -> is_derive (fun t => y t i) t (Gn 1 (y t) i). Proof. intros H. apply (M t H t). lra. Qed.
Lemma aC t : a<=t<T -> cotes (y t). Proof. intros H. apply (M t H t). lra. Qed.
Lemma aJ t : a<=t<T -> J3y (y t) = 0. Proof. intros H. apply (M t H t). lra. Qed.
Lemma aE t : a<=t<T -> T6y (y t) = 6*(Uy (y t)-h). Proof. intros H. apply (M t H t). lra. Qed.
Lemma aW t : a<=t<T -> 0<W t. Proof. intro H. apply Wpos. now apply aC. Qed.
Lemma ar t : a<=t<T -> 0<r t /\ 3*(r t*r t) = W t. Proof. intro H. split. apply ry_p; now apply aC. apply ry2; now apply aC. Qed.
(* signe de l'aire *)
Lemma signe_aire : exists s, (s = 1 \/ s = -1) /\ forall t, a<=t<T -> 0<s*D t.
Proof. assert (C: forall t, a<=t<T -> continuous D t) by (intros t Ht; apply (ex_derive_continuous D); exists (D1y (y t)); apply dDy; now apply aD). assert (Ha: a<=a<T) by lra. destruct (Rlt_dec 0 (D a)) as [P|P].
 - exists 1. split; auto. intros t Ht. rewrite Rmult_1_l. apply Rnot_le_lt. intro N. destruct (premier (fun t => -D t) a t 0) as [u [Hu [Eu _]]]; try lra. intros s Hs. apply (continuous_opp D). apply C. lra. apply (NA u ltac:(lra)). lra.
 - assert (P': D a<0) by (pose proof (NA a Ha); lra). exists (-1). split; auto. intros t Ht. apply Rnot_le_lt. intro N. destruct (premier D a t 0) as [u [Hu [Eu _]]]; try lra. intros s Hs. apply C. lra. now apply (NA u ltac:(lra)). Qed.
(* pres de l'effondrement : petite taille, et W decroit *)
Lemma debut t0 : a<=t0<T -> exists b, t0<=b<T /\ forall t, b<=t<T -> h*r t<=3/100 /\ W1 t<0.
Proof. intro H0. set (e := 3*(3/100/(h+1))*(3/100/(h+1))). assert (p0: 0<3/100/(h+1)) by (apply Rdiv_lt_0_compat; lra). assert (e0: 0<e) by (unfold e; repeat apply Rmult_lt_0_compat; lra). destruct (Co e e0) as [d [Hd Kd]]. set (b := Rmax t0 d). assert (B: t0<=b<T /\ d<=b) by (unfold b; split; [split; [apply Rmax_l|apply Rmax_lub_lt; lra]|apply Rmax_r]).
 assert (H: forall t, b<=t<T -> h*r t<=3/100). { intros t Ht. destruct (ar t ltac:(lra)) as [r0 r2]. pose proof (Kd t ltac:(lra)) as K. cbv beta in *. assert (L: ry (y t)<3/100/(h+1)) by (apply Rnot_le_lt; intro N; assert (3/100/(h+1)*(3/100/(h+1))<=ry (y t)*ry (y t)) by (apply Rmult_le_compat; lra); unfold e in K; lra).
   apply Rle_trans with (h*(3/100/(h+1))). apply Rmult_le_compat_l; lra. apply Rmult_le_reg_r with (h+1). lra. replace (h*(3/100/(h+1))*(h+1)) with (3/100*h) by (field; lra). lra. }
 exists b. split. tauto. intros t Ht. split. now apply H. apply Rnot_le_lt. intro N.
 assert (G: forall u, t<=u<T -> W t<=W u). { intros u Hu. apply (mono W W1). lra. intros s Hs. apply dWy. apply aD. lra. intros s Hs. apply Rle_trans with (W1 t); auto. apply (mono W1 (fun t => 2*T6y (y t)-6*Uy (y t))). lra. intros w Hw. apply dW1y. apply aD. lra. apply aC. lra.
   intros w Hw. apply (W2p y h a w w (M w ltac:(lra)) ltac:(lra)). apply H. lra. }
 pose proof (aW t ltac:(lra)) as Wt. destruct (Co (W t) Wt) as [d' [Hd' Kd']]. set (u := Rmax t d'). assert (t<=u<T /\ d'<=u) by (unfold u; split; [split; [apply Rmax_l|apply Rmax_lub_lt; lra]|apply Rmax_r]). pose proof (G u ltac:(lra)). pose proof (Kd' u ltac:(lra)). lra. Qed.
(* ln W tend vers -infini *)
Lemma lnW X t0 : a<=t0<T -> exists t, t0<=t<T /\ ln (W t)<X.
Proof. intro H0. destruct (Co (exp X) (exp_pos X)) as [d [Hd Kd]]. set (u := Rmax t0 d). assert (B: t0<=u<T /\ d<=u) by (unfold u; split; [split; [apply Rmax_l|apply Rmax_lub_lt; lra]|apply Rmax_r]). exists u. split. tauto. rewrite <- (ln_exp X). apply ln_increasing. apply aW. lra. apply Kd. lra. Qed.
Lemma dlnW t : a<=t<T -> is_derive (fun t => ln (W t)) t (W1 t/W t).
Proof. intro Ht. pose proof (aW t Ht) as W0. eapply dval. apply (is_derive_comp ln W t (/W t) (W1 t)). apply is_derive_Reals. now apply derivable_pt_lim_ln. apply dWy. now apply aD. unfold scal; simpl; unfold mult; simpl. cbv beta. field. cbv beta in *. lra. Qed.
Section B.
Variable b : R. Hypotheses (Hb:a<=b<T)(Hh:forall t, b<=t<T -> h*r t<=3/100 /\ W1 t<0).
Definition Fy t := v2y (y t)+2*(h*r t).
Lemma F_pos t : b<=t<T -> 0<=Fy t.
Proof. intro Ht. destruct (ar t ltac:(lra)) as [r0 _]. unfold Fy,v2y. cbv beta in *. apply Rplus_le_le_0_compat. apply Rmult_le_pos. apply Rle_0_sqr. apply Rlt_le,Rinv_0_lt_compat. lra. assert (0<=h*ry (y t)) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma dFy t : b<=t<T -> is_derive Fy t (r t*Ts (y t)*(W1 t/W t)).
Proof. intro Ht. destruct (ar t ltac:(lra)) as [r0 r2]. pose proof (aW t ltac:(lra)) as W0. eapply dval. apply (dF y h a t t (M t ltac:(lra))). lra. cbv beta in *. unfold Ts. rewrite <- r2. field. lra. Qed.
Lemma F_dec s t : b<=s<=t -> t<T -> Fy t<=Fy s.
Proof. intros Hs Ht. apply (monoi Fy (fun t => r t*Ts (y t)*(W1 t/W t))). lra. intros; apply dFy; lra. intros u Hu. pose proof (Ts_ge (y u) (aC u ltac:(lra))). destruct (ar u ltac:(lra)) as [r0 _]. pose proof (aW u ltac:(lra)). destruct (Hh u ltac:(lra)) as [_ N]. cbv beta in *. assert (0<=ry (y u)*Ts (y u)) by (apply Rmult_le_pos; lra). assert (0< -(W1y (y u)/Wy (y u))) by (replace (-(W1y (y u)/Wy (y u))) with (-W1y (y u)/Wy (y u)) by (field; lra); apply Rdiv_lt_0_compat; lra). nra. Qed.
(* r Ts devient petit *)
Lemma Ts_petit e t0 : 0<e -> b<=t0<T -> exists t, t0<=t<T /\ r t*Ts (y t)<e.
Proof. intros e0 H0. apply NNPP. intro N. assert (K: forall t, t0<=t<T -> e<=r t*Ts (y t)) by (intros t Ht; apply Rnot_lt_le; intro L; apply N; exists t; auto).
 destruct (lnW (ln (W t0)-(Fy t0+1)/e) t0 ltac:(lra)) as [t [Ht L]]. assert (G: Fy t-e*ln (W t)<=Fy t0-e*ln (W t0)).
 { apply (monoi (fun t => Fy t-e*ln (W t)) (fun t => r t*Ts (y t)*(W1 t/W t)-e*(W1 t/W t))). lra. intros u Hu. apply (dsub Fy (fun t => e*ln (W t))). apply dFy. lra. eapply dval. apply (dmul (fun _ => e) (fun t => ln (W t))). apply dcst. apply dlnW. lra. ring.
   intros u Hu. pose proof (K u ltac:(lra)) as Ku. pose proof (aW u ltac:(lra)). destruct (Hh u ltac:(lra)) as [_ Nu]. cbv beta in *. assert (0< -(W1y (y u)/Wy (y u))) by (replace (-(W1y (y u)/Wy (y u))) with (-W1y (y u)/Wy (y u)) by (field; lra); apply Rdiv_lt_0_compat; lra). nra. }
 pose proof (F_pos t ltac:(lra)) as Fp. assert (e*ln (W t)<e*(ln (W t0)-(Fy t0+1)/e)) by (apply Rmult_lt_compat_l; auto). assert (e*((Fy t0+1)/e) = Fy t0+1) by (field; lra). lra. Qed.
(* W1 est borne et tend vers 0 *)
Lemma r_dec s t : b<=s<=t -> t<T -> W t<=W s.
Proof. intros Hs Ht. apply (monoi W W1). lra. intros u Hu. apply dWy. apply aD. lra. intros u Hu. destruct (Hh u ltac:(lra)) as [_ N]. cbv beta in *. lra. Qed.
Lemma W1_carre t : b<=t<T -> W1 t*W1 t<=36*r t*Fy b.
Proof. intro Ht. destruct (ar t ltac:(lra)) as [r0 _]. pose proof (F_dec b t ltac:(lra) ltac:(lra)) as K. unfold Fy at 1 in K. unfold v2y in K. cbv beta in *. assert (0<=h*ry (y t)) by (apply Rmult_le_pos; lra). assert (Q: W1y (y t)*W1y (y t)/(36*ry (y t))<=Fy b) by lra. apply Rmult_le_compat_r with (r := 36*ry (y t)) in Q; [|lra]. unfold Rdiv in Q. rewrite Rmult_assoc,Rinv_l in Q by lra. lra. Qed.
Lemma W1_nul e t0 : 0<e -> b<=t0<T -> exists t, t0<=t<T /\ -e<W1 t.
Proof. intros e0 H0. pose proof (F_pos b ltac:(lra)) as Fb. set (p := e*e/(36*(Fy b+1))). assert (p0: 0<p) by (apply Rdiv_lt_0_compat; [now apply Rmult_lt_0_compat|lra]). assert (Ep: 36*p*(Fy b+1) = e*e) by (unfold p; field; lra). destruct (Co (3*(p*p))) as [d [Hd Kd]]. nra. set (u := Rmax t0 d). assert (B: t0<=u<T /\ d<=u) by (unfold u; split; [split; [apply Rmax_l|apply Rmax_lub_lt; lra]|apply Rmax_r]).
 exists u. split. tauto. pose proof (Kd u ltac:(lra)) as K. destruct (ar u ltac:(lra)) as [r0 r2]. cbv beta in *. assert (L: ry (y u)<p) by (apply Rnot_le_lt; intro N; assert (p*p<=ry (y u)*ry (y u)) by (apply Rmult_le_compat; lra); lra). pose proof (W1_carre u ltac:(lra)) as Q. cbv beta in Q. apply Rnot_le_lt. intro N. assert (e*e<=W1y (y u)*W1y (y u)) by nra. assert (36*ry (y u)*Fy b<=36*p*Fy b) by (apply Rmult_le_compat_r; lra). nra. Qed.
Variable s : R. Hypotheses (Es:s = 1 \/ s = -1)(Ps:forall t, a<=t<T -> 0<s*D t).
Definition zz t := s*D t/W t.
Definition qq t := s*(D1y (y t)-D t*(W1 t/W t)).
Lemma dzz t : b<=t<T -> is_derive zz t (qq t/W t).
Proof. intro Ht. pose proof (aW t ltac:(lra)) as W0. unfold zz. eapply dval. apply (dmul (fun t => s*D t) (fun t => /W t)). apply (dmul (fun _ => s) D). apply dcst. apply dDy. apply aD. lra. apply (dinv W). apply dWy. apply aD. lra. cbv beta in *. lra. unfold qq. cbv beta in *. field. lra. Qed.
Lemma dqq t : b<=t<T -> is_derive qq t (-zz t*(24*Ts (y t)+6/r t*(Sy (y t)-Vy (y t)))).
Proof. intro Ht. destruct (ar t ltac:(lra)) as [r0 r2]. pose proof (aW t ltac:(lra)) as W0. pose proof (id_aire (y t) (aJ t ltac:(lra))) as Ia. unfold qq. eapply dval. apply (dmul (fun _ => s) (fun t => D1y (y t)-D t*(W1 t/W t))). apply dcst.
 apply (dsub (fun t => D1y (y t)) (fun t => D t*(W1 t/W t))). apply dD1y. apply aD. lra. apply (dmul D (fun t => W1 t/W t)). apply dDy. apply aD. lra. apply (dmul W1 (fun t => /W t)). apply dW1y. apply aD. lra. apply aC. lra. apply (dinv W). apply dWy. apply aD. lra. cbv beta in *. lra.
 cbv beta in *. unfold zz,Ts,Sy,Vy. set (k := vp (y t)*vs (y t)-vq (y t)*vr (y t)) in *. assert (Ek: k = (W1y (y t)*D1y (y t)-2*T6y (y t)*Dy (y t))/(2*Wy (y t))). { apply Rmult_eq_reg_l with (2*Wy (y t)). rewrite Ia. field. lra. lra. } rewrite Ek. rewrite <- r2. field. lra. Qed.
Lemma SV t : b<=t<T -> Vy (y t)*(Vy (y t)*Vy (y t)-9)<=9*(Sy (y t)-Vy (y t)) /\ 3<=Vy (y t).
Proof. intro Ht. destruct (VS (y t) (aC t ltac:(lra))) as [V3 [_ S2]]. split; lra. Qed.
Lemma zz_b t : b<=t<T -> 0<zz t<=1/2.
Proof. intro Ht. pose proof (aW t ltac:(lra)) as W0. pose proof (Ps t ltac:(lra)) as P0. pose proof (aire_b (y t)) as Q. unfold zz. cbv beta in *. split. now apply Rdiv_lt_0_compat. apply Rmult_le_reg_r with (Wy (y t)); auto. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l by lra. apply Rabs_le_between in Q. destruct Es as [E|E]; rewrite E in *; lra. Qed.
Lemma qq_dec u t : b<=u<=t -> t<T -> qq t<=qq u.
Proof. intros Hu Ht. apply (monoi qq (fun t => -zz t*(24*Ts (y t)+6/r t*(Sy (y t)-Vy (y t))))). lra. intros; apply dqq; lra. intros w Hw. pose proof (zz_b w ltac:(lra)) as Z. destruct (SV w ltac:(lra)) as [S1 V3]. destruct (ar w ltac:(lra)) as [r0 _]. pose proof (Ts_ge (y w) (aC w ltac:(lra))) as T0. cbv beta in *. assert (0<=Sy (y w)-Vy (y w)) by nra. assert (0<6/ry (y w)) by (apply Rdiv_lt_0_compat; lra). assert (0<=6/ry (y w)*(Sy (y w)-Vy (y w))) by (apply Rmult_le_pos; lra). nra. Qed.
Lemma dNeg u : b<=u<T -> 0< -(W1 u/W u).
Proof. intro Hu. pose proof (aW u ltac:(lra)). destruct (Hh u ltac:(lra)) as [_ Nu]. cbv beta in *. replace (-(W1y (y u)/Wy (y u))) with (-W1y (y u)/Wy (y u)) by (field; lra). apply Rdiv_lt_0_compat; lra. Qed.
Lemma qq_pos t : b<=t<T -> 0<=qq t.
Proof. intro Ht. apply Rnot_lt_le. intro N. set (c := -qq t). assert (c0: 0<c) by (unfold c; lra). pose proof (F_pos b ltac:(lra)) as Fb. destruct (ar b ltac:(lra)) as [rb _]. set (C1 := 36*r b*Fy b+1). assert (C0: 0<C1). { unfold C1. cbv beta in *. assert (0<=36*ry (y b)*Fy b) by (apply Rmult_le_pos; lra). lra. }
 assert (BW: forall u, b<=u<T -> -W1 u<=C1). { intros u Hu. pose proof (W1_carre u Hu) as Q. destruct (ar u ltac:(lra)) as [r0 r2]. destruct (ar b ltac:(lra)) as [_ rb2]. pose proof (r_dec b u ltac:(lra) ltac:(lra)) as K. cbv beta in *. assert (ry (y u)<=ry (y b)) by nra. assert (36*ry (y u)*Fy b<=36*ry (y b)*Fy b) by (apply Rmult_le_compat_r; lra). unfold C1. nra. }
 destruct (lnW (ln (W t)-(zz t+1)/(c/C1)) t ltac:(lra)) as [u [Hu L]]. assert (cc: 0<c/C1) by now apply Rdiv_lt_0_compat.
 assert (G: zz u-c/C1*ln (W u)<=zz t-c/C1*ln (W t)).
 { apply (monoi (fun t => zz t-c/C1*ln (W t)) (fun t => qq t/W t-c/C1*(W1 t/W t))). lra. intros w Hw. apply (dsub zz (fun t => c/C1*ln (W t))). apply dzz. lra. eapply dval. apply (dmul (fun _ => c/C1) (fun t => ln (W t))). apply dcst. apply dlnW. lra. ring.
   intros w Hw. pose proof (aW w ltac:(lra)) as W0. pose proof (qq_dec t w ltac:(lra) ltac:(lra)) as Q. pose proof (BW w ltac:(lra)) as B1. cbv beta in *. replace (qq w/Wy (y w)-c/C1*(W1y (y w)/Wy (y w))) with ((qq w+c/C1*(-W1y (y w)))/Wy (y w)) by (field; lra). apply Rmult_le_reg_r with (Wy (y w)); auto. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l by lra. assert (c/C1*(-W1y (y w))<=c/C1*C1) by (apply Rmult_le_compat_l; lra). assert (c/C1*C1 = c) by (field; lra). unfold c in *. lra. }
 pose proof (zz_b u ltac:(lra)) as Z. assert (c/C1*ln (W u)<c/C1*(ln (W t)-(zz t+1)/(c/C1))) by (apply Rmult_lt_compat_l; auto). assert (c/C1*((zz t+1)/(c/C1)) = zz t+1) by (field; split; lra). lra. Qed.
Lemma F_lim k t0 : 0<k -> b<=t0<T -> exists t, t0<=t<T /\ Fy t<6+2*k.
Proof. intros k0 H0. apply NNPP. intro N. assert (K: forall t, t0<=t<T -> 6+2*k<=Fy t) by (intros t Ht; apply Rnot_lt_le; intro L; apply N; exists t; auto).
 assert (KV: forall t, t0<=t<T -> 3+k<=Vy (y t)). { intros t Ht. pose proof (K t Ht) as K1. pose proof (en_VF (y t) h (aC t ltac:(lra)) (aE t ltac:(lra))) as E. unfold Fy in K1. pose proof (Ts_ge (y t) (aC t ltac:(lra))). destruct (ar t ltac:(lra)) as [r0 _]. cbv beta in *. assert (0<=ry (y t)*Ts (y t)) by (apply Rmult_le_pos; lra). lra. }
 pose proof (zz_b t0 ltac:(lra)) as Z0. set (c := 2*k/3*zz t0). assert (c0: 0<c) by (unfold c; apply Rmult_lt_0_compat; lra).
 assert (ZG: forall t, t0<=t<T -> zz t0<=zz t). { intros t Ht. apply (mono zz (fun t => qq t/W t)). lra. intros; apply dzz; lra. intros w Hw. apply Rmult_le_pos. apply qq_pos. lra. apply Rlt_le,Rinv_0_lt_compat. apply aW. lra. }
 assert (QG: forall u t, t0<=u<=t -> t<T -> qq t+c*W1 t<=qq u+c*W1 u).
 { intros u t Hu Ht. apply (monoi (fun t => qq t+c*W1 t) (fun t => -zz t*(24*Ts (y t)+6/r t*(Sy (y t)-Vy (y t)))+c*(2*T6y (y t)-6*Uy (y t)))). lra.
   - intros w Hw. apply (dadd qq (fun t => c*W1 t)). apply dqq. lra. eapply dval. apply (dmul (fun _ => c) W1). apply dcst. apply dW1y. apply aD. lra. apply aC. lra. ring.
   - intros w Hw. pose proof (ZG w ltac:(lra)) as Z. destruct (SV w ltac:(lra)) as [S1 V3]. pose proof (KV w ltac:(lra)) as V4. destruct (ar w ltac:(lra)) as [r0 _]. pose proof (Ts_ge (y w) (aC w ltac:(lra))) as Tp. rewrite (aE w ltac:(lra)). cbv beta in *. set (V := Vy (y w)) in *. assert (S5: 6*k<=V*V-9) by nra. assert (S6: V*(6*k)<=V*(V*V-9)) by (apply Rmult_le_compat_l; lra). assert (S3': 2*k/3*V<=Sy (y w)-V) by lra. assert (EU: Uy (y w) = V/ry (y w)) by (unfold V,Vy; field; lra). rewrite EU. assert (ir: 0</ry (y w)) by now apply Rinv_0_lt_compat.
     assert (A1: 6*(2*k/3)*(V*/ry (y w))<=6/ry (y w)*(Sy (y w)-V)). { replace (6*(2*k/3)*(V*/ry (y w))) with (6/ry (y w)*(2*k/3*V)) by (field; lra). apply Rmult_le_compat_l; auto. apply Rlt_le,Rdiv_lt_0_compat; lra. }
     assert (P0: 0<=V*/ry (y w)) by (apply Rmult_le_pos; lra). set (X := V*/ry (y w)) in *. change (V/ry (y w)) with X. assert (B1: zz t0*(6*(2*k/3)*X)<=zz w*(24*Ts (y w)+6/ry (y w)*(Sy (y w)-V))). { apply Rmult_le_compat; try lra. apply Rmult_le_pos; lra. } assert (c*(2*(6*(X-h))-6*X)<=c*(6*X)) by (apply Rmult_le_compat_l; lra). unfold c in *. lra. }
 assert (QP: forall t, t0<=t<T -> 0<=qq t+c*W1 t). { intros t Ht. apply Rnot_lt_le. intro L. set (e := -(qq t+c*W1 t)) in *. destruct (W1_nul (e/c) t) as [u [Hu Lu]]. apply Rdiv_lt_0_compat; auto. unfold e. lra. lra. pose proof (QG t u ltac:(lra) ltac:(lra)) as Q. pose proof (qq_pos u ltac:(lra)) as q0. cbv beta in *. assert (c*(-(e/c))<c*W1y (y u)) by (apply Rmult_lt_compat_l; auto). assert (c*(-(e/c)) = -e) by (field; lra). unfold e in *. lra. }
 destruct (lnW (ln (W t0)-1/c) t0 ltac:(lra)) as [t [Ht L]]. assert (G: zz t0+c*ln (W t0)<=zz t+c*ln (W t)).
 { apply (mono (fun t => zz t+c*ln (W t)) (fun t => qq t/W t+c*(W1 t/W t))). lra. intros w Hw. apply (dadd zz (fun t => c*ln (W t))). apply dzz. lra. eapply dval. apply (dmul (fun _ => c) (fun t => ln (W t))). apply dcst. apply dlnW. lra. ring.
   intros w Hw. pose proof (QP w ltac:(lra)) as Q. pose proof (aW w ltac:(lra)) as W0. cbv beta in *. replace (qq w/Wy (y w)+c*(W1y (y w)/Wy (y w))) with ((qq w+c*W1y (y w))/Wy (y w)) by (field; lra). apply Rmult_le_pos; auto. now apply Rlt_le,Rinv_0_lt_compat. }
 pose proof (zz_b t ltac:(lra)) as Z. assert (c*ln (W t)<c*(ln (W t0)-1/c)) by (apply Rmult_lt_compat_l; auto). assert (c*(1/c) = 1) by (field; lra). lra. Qed.
End B.
Theorem approche e t0 : 0<e -> a<=t0<T -> exists t, t0<=t<T /\ W1 t<0 /\ Vy (y t)<=3+e /\ r t*Ts (y t)<=e /\ W t<=e.
Proof. intros e0 H0. destruct signe_aire as [s [Es Ps]]. destruct (debut t0 H0) as [b [Hb Hh]]. destruct (Co e e0) as [d [Hd Kd]]. set (b1 := Rmax b d). assert (B1: b<=b1<T /\ d<=b1) by (unfold b1; split; [split; [apply Rmax_l|apply Rmax_lub_lt; lra]|apply Rmax_r]).
 destruct (F_lim b ltac:(lra) Hh s Es Ps (e/2) b1 ltac:(lra) ltac:(lra)) as [t1 [H1 F1]]. destruct (Ts_petit b ltac:(lra) Hh (e/2) t1 ltac:(lra) ltac:(lra)) as [t [Ht T1]]. exists t. split. lra. split. apply Hh. lra. pose proof (F_dec b ltac:(lra) Hh t1 t ltac:(lra) ltac:(lra)) as F2. pose proof (en_VF (y t) h (aC t ltac:(lra)) (aE t ltac:(lra))) as E. unfold Fy in F1,F2. cbv beta in *. split. lra. split. lra. apply Rlt_le,Kd. lra. Qed.
End A.
