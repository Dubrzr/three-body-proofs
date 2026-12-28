(* Rayons dont les frequences sont diophantiennes : les petits diviseurs sont controles, avec leur variation. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Init. Import ListNotations. Open Scope R_scope.
Section D.
Variables (al:R*R)(b:nat->nat->R)(s gam:R)(t1:nat).
Hypotheses (Hs:0<s<=1)(Hg:0<gam)(H1:(1<=t1)%nat).
Definition DD (z:R*R) : Prop := (1<=fst z<=2 /\ 1<=snd z<=2) /\ forall k:Z*Z, k<>(0,0)%Z -> gam*(s*s)<=nf k^t1*Rabs (sin (ph k (om al b s z)/2)).
Lemma HDD z : DD z -> 1<=fst z<=2 /\ 1<=snd z<=2. Proof. now intros [H _]. Qed.
Definition Gg := /gam+2*Bb b*(/gam*/gam). Definition Gm := Gg*/(s*s). Definition tau := (2*t1+1)%nat.
Notation L := (Lam DD). Notation omL := (omL al b s DD).
Lemma ss0 : 0<s*s. Proof. nra. Qed.
Lemma sinD k (l:L) : k<>(0,0)%Z -> 0<Rabs (sin (ph k (omL l)/2)) /\ /Rabs (sin (ph k (omL l)/2))<=nf k^t1*(/gam*/(s*s)) /\ 1<=nf k.
Proof. intro Hk. assert (n1: 1<=nf k). { destruct (kz k) eqn:E. apply kz_t in E. contradiction. now apply kz_f in E. } destruct (proj2_sig l) as [_ H]. specialize (H k Hk). change (om al b s (proj1_sig l)) with (omL l) in H. set (S := Rabs (sin (ph k (omL l)/2))) in *. pose proof ss0 as s2. assert (g2: 0<gam*(s*s)) by now apply Rmult_lt_0_compat. assert (p1: 0<nf k^t1) by (apply pow_lt; lra).
 assert (S0: 0<S). { apply Rnot_le_lt. intro Q. assert (nf k^t1*S<=0). { replace 0 with (nf k^t1*0) by ring. apply Rmult_le_compat_l; lra. } lra. } split; auto. split; auto.
 apply Rmult_le_reg_l with (S*(gam*(s*s))). now apply Rmult_lt_0_compat. replace (S*(gam*(s*s))*/S) with (gam*(s*s)) by (field; lra). replace (S*(gam*(s*s))*(nf k^t1*(/gam*/(s*s)))) with (nf k^t1*S) by (field; lra). exact H. Qed.
Lemma sin0D k (l:L) : k<>(0,0)%Z -> sin (ph k (omL l)/2)<>0. Proof. intros Hk E. destruct (sinD k l Hk) as [H _]. rewrite E,Rabs_R0 in H. lra. Qed.
Lemma ph_dif k (l l':L) : Rabs (ph k (omL l)/2-ph k (omL l')/2)<=nf k*(2*(s*s)*Bb b*dist DD l l').
Proof. replace (ph k (omL l)/2-ph k (omL l')/2) with (/2*(IZR (fst k)*(co 0 (omL l)-co 0 (omL l'))+IZR (snd k)*(co 1 (omL l)-co 1 (omL l')))) by (unfold ph,co; field). rewrite Rabs_mult,(Rabs_right (/2)) by lra. pose proof (om_l al b s DD HDD 0 l l') as Q0. pose proof (om_l al b s DD HDD 1 l l') as Q1. set (E := 4*(s*s)*Bb b*dist DD l l') in *.
 replace (nf k*(2*(s*s)*Bb b*dist DD l l')) with (/2*(nf k*E)) by (unfold E; field). apply Rmult_le_compat_l. lra. eapply Rle_trans. apply Rabs_triang. rewrite !Rabs_mult. unfold nf. rewrite plus_IZR,!abs_IZR,Rmult_plus_distr_r. apply Rplus_le_compat; apply Rmult_le_compat_l; auto; apply Rabs_pos. Qed.
Lemma cot_l u v : sin u<>0 -> sin v<>0 -> Rabs (cos u/sin u-cos v/sin v)<=Rabs (u-v)*(/Rabs (sin u)*/Rabs (sin v)).
Proof. intros H K. replace (cos u/sin u-cos v/sin v) with (sin (v-u)*(/sin u*/sin v)) by (rewrite sin_minus; field; auto). rewrite !Rabs_mult,!Rabs_inv. apply Rmult_le_compat_r. apply Rmult_le_pos; apply Rlt_le,Rinv_0_lt_compat,Rabs_pos_lt; auto. rewrite (Rabs_minus_sym u v). pose proof (sin_l (v-u) 0) as Q. now rewrite sin_0,!Rminus_0_r in Q. Qed.
Theorem cotD k : k<>(0,0)%Z -> Init.cb DD (ct omL k) (Gm*nf k^tau).
Proof. intro Hk. pose proof ss0 as s2. pose proof (Bb0 b) as bb. assert (g1: 0</gam) by now apply Rinv_0_lt_compat. assert (s1: 0</(s*s)) by now apply Rinv_0_lt_compat.
 destruct (Classical_Prop.classic (exists l:L, True)) as [[l0 _]|N]. 2:{ split; [|split; intros l; exfalso; apply N; now exists l]. apply Rmult_le_pos. unfold Gm,Gg. apply Rmult_le_pos; [|lra]. apply Rplus_le_le_0_compat. lra. repeat apply Rmult_le_pos; lra. apply pow_le,nf0. }
 destruct (sinD k l0 Hk) as [_ [_ n1]]. set (N1 := nf k^t1). assert (p1: 1<=N1) by (unfold N1; now apply pow_R1_Rle).
 assert (E: Gm*nf k^tau = /gam*/(s*s)*nf k^tau+2*Bb b*(/gam*/gam)*/(s*s)*nf k^tau) by (unfold Gm,Gg; ring). assert (T: nf k^tau = N1*N1*nf k) by (unfold N1,tau; replace (2*t1+1)%nat with (t1+t1+1)%nat by lia; rewrite !pow_add; ring).
 rewrite E. apply cbi.
 - intro l. destruct (sinD k l Hk) as [S0 [S1 _]]. unfold ct,Rdiv. rewrite Rabs_mult,Rabs_inv. apply Rle_trans with (1*(N1*(/gam*/(s*s)))). apply Rmult_le_compat; auto. apply Rabs_pos. apply Rlt_le. now apply Rinv_0_lt_compat. apply Rabs_le; apply COS_bound. rewrite T,Rmult_1_l. replace (/gam*/(s*s)*(N1*N1*nf k)) with (N1*(/gam*/(s*s))*(N1*nf k)) by ring. rewrite <- (Rmult_1_r (N1*(/gam*/(s*s)))) at 1. apply Rmult_le_compat_l. repeat apply Rmult_le_pos; lra. rewrite <- (Rmult_1_r 1). apply Rmult_le_compat; lra.
 - rewrite T. repeat apply Rmult_le_pos; try lra; apply nf0.
 - intros l l'. destruct (sinD k l Hk) as [S0 [S1 _]]. destruct (sinD k l' Hk) as [S0' [S1' _]]. unfold ct. eapply Rle_trans. apply cot_l; now apply sin0D. pose proof (ph_dif k l l') as Q. pose proof (dist0 DD l l') as d0. rewrite T.
   replace (2*Bb b*(/gam*/gam)*/(s*s)*(N1*N1*nf k)*dist DD l l') with (nf k*(2*(s*s)*Bb b*dist DD l l')*(N1*(/gam*/(s*s))*(N1*(/gam*/(s*s))))) by (field; lra). apply Rmult_le_compat; auto. apply Rabs_pos. apply Rmult_le_pos; apply Rlt_le; now apply Rinv_0_lt_compat. apply Rmult_le_compat; auto; apply Rlt_le; now apply Rinv_0_lt_compat.
 - apply Rmult_le_pos. apply Rmult_le_pos; lra. apply pow_le,nf0. Qed.
End D.
