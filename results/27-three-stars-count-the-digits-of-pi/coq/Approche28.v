(* Au debut du trajet, avant la rencontre, le mouvement suit la ligne droite d'aussi pres que l'on veut : il passe donc tout pres de l'astre vise, et la rencontre du groupe n'est pas finie. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot Prog26 Outil26 Kep Demi Flot26 FlotH Fam26 Cote2 Leg27 Vol27 Rebond27 Pas27. Import ListNotations. Open Scope R_scope.
Section LT.
Variables (d:nat)(p:list op)(out:nat->nat).
Hypothesis Op : okp d p. Hypothesis Oo : forall i, (i<d)%nat -> (out i<length p+d)%nat.
Notation sv_ := (sv d p out). Notation ch_ := (ch p out).
Theorem lip_T M T : 0<=M -> 0<T -> exists K, 0<=K /\ forall t1 f g A B D, 0<=t1<=T -> A<0 -> t1<B -> sv_ f A B -> sv_ g A B -> (forall t, 0<=t<=t1 -> forall i, (i<d)%nat -> Rabs (f t i)<=M /\ Rabs (g t i)<=M) -> 0<=D -> (forall i, (i<d)%nat -> Rabs (f 0 i-g 0 i)<=D) ->
 forall i, (i<d)%nat -> Rabs (f t1 i-g t1 i)<=K*D.
Proof. intros M0 T0. destruct (ev_lip p d M Op M0) as [M' [K [_ [Kp L]]]]. set (K' := INR d*(2*K)). assert (K'0: 0<=K') by (unfold K'; apply Rmult_le_pos; [apply pos_INR|lra]).
 exists (sqrt (INR d*exp (K'*T))). split. apply sqrt_pos. intros t1 f g A B D Ht1 HA HB Sf Sg Bd D0 Hd.
 set (di := fun t i => f t i-g t i). set (dc := fun t i => ch_ (f t) i-ch_ (g t) i). set (En := fun t => som d (fun i => di t i^2)). set (dE := fun t => som d (fun i => 2*di t i*dc t i)).
 assert (P0: forall t i, 0<=di t i^2) by (intros; apply pow2_ge_0). assert (E1: forall t, 0<=En t) by (intro t; apply som_pos; intros; apply P0). assert (Un: forall t i, (i<d)%nat -> di t i^2<=En t) by (intros t i Hi; apply (som_un d (fun i => di t i^2)); auto).
 assert (DE: forall t, 0<=t<=t1 -> is_derive En t (dE t)). { intros t Ht. apply (som_der d (fun t i => di t i^2)). intros i Hi. assert (Q: is_derive (fun t => di t i) t (dc t i)) by (apply (is_derive_minus (fun t => f t i) (fun t => g t i)); [apply Sf|apply Sg]; auto; lra). evar_last. apply (is_derive_pow _ 2 t _ Q). simpl. ring. }
 assert (BD: forall t, 0<=t<=t1 -> Rabs (dE t)<=K'*En t).
 { intros t Ht. set (N := sqrt (En t)). assert (N0: 0<=N) by apply sqrt_pos. assert (DD: N*N = En t) by (apply sqrt_sqrt; auto).
   assert (Pd: forall i, (i<d)%nat -> Rabs (di t i)<=N). { intros i Hi. unfold N. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. pose proof (Un t i Hi). simpl in *. lra. }
   assert (Lc: forall i, (i<d)%nat -> Rabs (dc t i)<=K*N). { intros i Hi. apply (L (fun i _ => f t i) (fun i _ => g t i) N N0); auto. intros j r Hj. now apply Bd. intros j r Hj. now apply Bd. intros j r Hj. now apply Pd. }
   unfold dE. eapply Rle_trans; [apply som_abs|]. eapply Rle_trans; [apply (som_le d _ (fun _ => 2*K*En t))|rewrite som_cst; unfold K'; right; ring]. intros i Hi.
   rewrite !Rabs_mult,(Rabs_right 2) by lra. rewrite <- DD. replace (2*K*(N*N)) with (2*N*(K*N)) by ring. apply Rmult_le_compat; auto using Rabs_pos. apply Rmult_le_pos; [lra|apply Rabs_pos]. apply Rmult_le_compat_l; [lra|]. now apply Pd. }
 intros i Hi. pose proof (gron2 En dE K' 0 t1 0 t1 K'0 ltac:(lra) ltac:(lra) DE BD) as G. assert (I0: En 0<=INR d*(D*D)). { unfold En. rewrite <- (som_cst d (D*D)). apply som_le. intros j Hj. unfold di. pose proof (Hd j Hj) as H. rewrite <- (Rabs_right D) in H by lra. apply Rsqr_le_abs_1 in H. unfold Rsqr in H. simpl. lra. }
 assert (Ex: exp (K'*Rabs (t1-0))<=exp (K'*T)). { destruct (Req_dec (K'*Rabs (t1-0)) (K'*T)) as [->|n]. lra. apply Rlt_le,exp_increasing. assert (K'*Rabs (t1-0)<=K'*T); [|lra]. apply Rmult_le_compat_l; auto. apply Rabs_le. lra. }
 set (Q := INR d*exp (K'*T)). assert (Q0: 0<=Q) by (unfold Q; apply Rmult_le_pos; [apply pos_INR|apply Rlt_le,exp_pos]). change (Rabs (di t1 i)<=sqrt Q*D). rewrite <- (sqrt_square D D0) at 1. rewrite <- sqrt_mult by nra. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. pose proof (Un t1 i Hi) as H. simpl in H.
 assert (En 0*exp (K'*Rabs (t1-0))<=(INR d*(D*D))*exp (K'*T)) by (apply Rmult_le_compat; auto; apply Rlt_le,exp_pos). unfold Q. lra. Qed.
End LT.
(* continuite en un point, pour les fonctions de n nombres *)
Definition cn (n:nat) (g:(nat->R)->R) (z:nat->R) := forall h, 0<h -> exists r, 0<r /\ forall z', (forall i, (i<n)%nat -> Rabs (z' i-z i)<=r) -> Rabs (g z'-g z)<=h.
Lemma cn_c n c z : cn n (fun _ => c) z. Proof. intros h Hh. exists 1. split. lra. intros. rewrite Rminus_diag_eq,Rabs_R0 by auto. lra. Qed.
Lemma cn_p n i z : (i<n)%nat -> cn n (fun z => z i) z. Proof. intros Hi h Hh. exists h. split; auto. Qed.
Lemma cn_two n f g z a b : 0<a -> 0<b -> cn n f z -> cn n g z -> exists r, 0<r /\ forall z', (forall i, (i<n)%nat -> Rabs (z' i-z i)<=r) -> Rabs (f z'-f z)<=a /\ Rabs (g z'-g z)<=b.
Proof. intros Ha Hb F G. destruct (F a Ha) as [r1 [R1 H1]]. destruct (G b Hb) as [r2 [R2 H2]]. exists (Rmin r1 r2). split. now apply Rmin_glb_lt. intros z' Hz. pose proof (Rmin_l r1 r2). pose proof (Rmin_r r1 r2). split; [apply H1|apply H2]; intros i Hi; specialize (Hz i Hi); lra. Qed.
Lemma cn_plus n f g z : cn n f z -> cn n g z -> cn n (fun z => f z+g z) z.
Proof. intros F G h Hh. destruct (cn_two n f g z (h/2) (h/2) ltac:(lra) ltac:(lra) F G) as [r [r0 H]]. exists r. split; auto. intros z' Hz. destruct (H z' Hz). replace (f z'+g z'-(f z+g z)) with ((f z'-f z)+(g z'-g z)) by ring. replace h with (h/2+h/2) by field. now apply ab2. Qed.
Lemma cn_mult n f g z : cn n f z -> cn n g z -> cn n (fun z => f z*g z) z.
Proof. intros F G h Hh. pose proof (Rabs_pos (f z)) as Fp. pose proof (Rabs_pos (g z)) as Gp. set (a := Rmin 1 (h/2/(Rabs (g z)+1))). assert (A1: 0<h/2/(Rabs (g z)+1)) by (apply Rdiv_lt_0_compat; lra). assert (a0: 0<a) by (apply Rmin_glb_lt; lra). assert (b0: 0<h/2/(Rabs (f z)+1)) by (apply Rdiv_lt_0_compat; lra).
 destruct (cn_two n f g z a (h/2/(Rabs (f z)+1)) a0 b0 F G) as [r [r0 H]]. exists r. split; auto. intros z' Hz. destruct (H z' Hz) as [H1 H2]. pose proof (Rmin_l 1 (h/2/(Rabs (g z)+1))) as m1. pose proof (Rmin_r 1 (h/2/(Rabs (g z)+1))) as m2. fold a in m1,m2.
 replace (f z'*g z'-f z*g z) with ((f z'-f z)*g z+f z'*(g z'-g z)) by ring. assert (Fz: Rabs (f z')<=Rabs (f z)+1). { replace (f z') with (f z+(f z'-f z)) by ring. eapply Rle_trans. apply Rabs_triang. lra. }
 replace h with (h/2+h/2) by field. apply ab2. apply Rle_trans with (h/2/(Rabs (g z)+1)*(Rabs (g z)+1)). apply abm; lra. right. field. lra. apply Rle_trans with ((Rabs (f z)+1)*(h/2/(Rabs (f z)+1))). now apply abm. right. field. lra. Qed.
Lemma cn_ext n f g z : (forall z, f z = g z) -> cn n f z -> cn n g z. Proof. intros E F h Hh. destruct (F h Hh) as [r [r0 H]]. exists r. split; auto. intros z' Hz. rewrite <- !E. auto. Qed.
Lemma cn_minus n f g z : cn n f z -> cn n g z -> cn n (fun z => f z-g z) z. Proof. intros F G. apply (cn_ext n (fun z => f z+-1*g z)). intro; ring. apply cn_plus; auto. apply cn_mult; auto. apply cn_c. Qed.
Lemma cn_sq n f z : cn n f z -> cn n (fun z => f z^2) z. Proof. intro F. apply (cn_ext n (fun z => f z*f z)). intro; ring. now apply cn_mult. Qed.
Lemma cn_pos n f z : cn n f z -> 0<f z -> exists r, 0<r /\ forall z', (forall i, (i<n)%nat -> Rabs (z' i-z i)<=r) -> 0<f z'.
Proof. intros F P. destruct (F (f z/2) ltac:(lra)) as [r [r0 H]]. exists r. split; auto. intros z' Hz. specialize (H z' Hz). apply ab_ in H. lra. Qed.
(* le mouvement en ligne droite *)
Section Li.
Variables m1 m2 m3 Y1 Y2 Q1 Q2 : R. Hypotheses (Hc : cr Y1 Y2 Q1 Q2<>0).
Definition dro (t:R) : vec := fun i => match i with 0%nat => Y1*(1+t) | 1%nat => Y2*(1+t) | 2%nat => -Q1*(1-t) | 3%nat => -Q2*(1-t) | 4%nat => Y1 | 5%nat => Y2 | 6%nat => Q1 | _ => Q2 end.
Definition li0 t : vec := x14 0 m1 m2 m3 (dro t).
Lemma Yq0 : 0<Y1^2+Y2^2 /\ 0<Q1^2+Q2^2.
Proof. unfold cr in Hc. split. destruct (Rle_or_lt (Y1^2+Y2^2) 0); auto. exfalso. apply Hc. assert (Y1 = 0) by nra. assert (Y2 = 0) by nra. subst. ring. destruct (Rle_or_lt (Q1^2+Q2^2) 0); auto. exfalso. apply Hc. assert (Q1 = 0) by nra. assert (Q2 = 0) by nra. subst. ring. Qed.
Lemma dro_sep t : -1<t<1 -> sep3 (dro t).
Proof. intro Ht. destruct Yq0 as [y0 q0]. unfold sep3. cbn [dro]. split; [|split]; apply nr_p.
 - replace ((Y1*(1+t))^2+(Y2*(1+t))^2) with ((1+t)^2*(Y1^2+Y2^2)) by ring. apply Rmult_lt_0_compat; auto. apply pow_lt; lra.
 - replace ((-Q1*(1-t))^2+(-Q2*(1-t))^2) with ((1-t)^2*(Q1^2+Q2^2)) by ring. apply Rmult_lt_0_compat; auto. apply pow_lt; lra.
 - set (u := Y1*(1+t)--Q1*(1-t)). set (w := Y2*(1+t)--Q2*(1-t)). destruct (Rle_or_lt (u^2+w^2) 0) as [L|L]; auto. exfalso. assert (u0: u = 0) by nra. assert (w0: w = 0) by nra. apply Hc. unfold cr. apply Rmult_eq_reg_l with (1-t); [|lra]. transitivity (Y1*w-Y2*u). unfold u,w. ring. rewrite u0,w0. ring. Qed.
Lemma li0_sv : svq li0 (-1) 1.
Proof. apply svq_2. intros t Ht. destruct (dro_sep t Ht) as [s1 [s2 s3]]. cbn [dro] in s1,s2,s3.
 assert (Iv: forall x y x' y', is_derive x t x' -> is_derive y t y' -> 0<nr (x t) (y t) -> is_derive (fun t => /nr (x t) (y t)) t (-(/nr (x t) (y t))^3*(x t*x'+y t*y'))). { intros x y x' y' Dx Dy N. eapply is_derive_ext; [|evar_last; [apply (dinr x y 1 t x' y' Dx Dy N)|]]. intro s. cbv beta. unfold Rdiv. eqR. ring. field. lra. }
 apply c14; unfold li0; cbn [x14 dro dq]; try (auto_derive; auto; ring).
 - evar_last. apply (Iv (fun t => Y1*(1+t)) (fun t => Y2*(1+t)) Y1 Y2); auto; auto_derive; auto; ring. ring.
 - evar_last. apply (Iv (fun t => -Q1*(1-t)) (fun t => -Q2*(1-t)) Q1 Q2); auto; auto_derive; auto; ring. ring.
 - evar_last. apply (Iv (fun t => Y1*(1+t)--Q1*(1-t)) (fun t => Y2*(1+t)--Q2*(1-t)) (Y1-Q1) (Y2-Q2)); auto; auto_derive; auto; ring. ring. Qed.
Lemma li0_b T1 : 0<T1<1 -> exists M, 0<=M /\ forall t i, 0<=t<=T1 -> (i<14)%nat -> Rabs (li0 t i)<=M.
Proof. intro HT. assert (G: forall n, (n<=14)%nat -> exists M, 0<=M /\ forall t i, 0<=t<=T1 -> (i<n)%nat -> Rabs (li0 t i)<=M).
 { induction n as [|n IH]; intro Hn. exists 0. split. lra. intros; lia. destruct (IH ltac:(lia)) as [M [M0 HM]]. destruct (majf (fun t => li0 t n) 0 T1 ltac:(lra)) as [M' [M0' HM']]. { intros t Ht. eapply cont_d. apply (svq_1 li0 _ _ li0_sv t ltac:(lra) n). lia. }
   exists (Rmax M M'). pose proof (Rmax_l M M'). pose proof (Rmax_r M M'). split. lra. intros t i Ht Hi. destruct (Nat.eq_dec i n) as [->|N]. specialize (HM' t Ht). cbv beta in HM'. lra. specialize (HM t i Ht ltac:(lia)). lra. }
 exact (G 14%nat (le_n _)). Qed.
Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Lemma depart D : 0<D -> exists rho eps0, 0<rho /\ 0<eps0 /\ forall x eps, pres rho x (ide Y1 Y2 Q1 Q2) -> 0<=eps<=eps0 -> forall i, (i<14)%nat -> Rabs (x14 eps m1 m2 m3 x i-li0 0 i)<=D.
Proof. intro HD. destruct (dro_sep 0 ltac:(lra)) as [s1 [s2 s3]]. set (c := Rmin (nr (dro 0 0%nat) (dro 0 1%nat)) (Rmin (nr (dro 0 2%nat) (dro 0 3%nat)) (nr (dro 0 0%nat-dro 0 2%nat) (dro 0 1%nat-dro 0 3%nat)))/2).
 assert (Hc': 0<c /\ 2*c<=nr (dro 0 0%nat) (dro 0 1%nat) /\ 2*c<=nr (dro 0 2%nat) (dro 0 3%nat) /\ 2*c<=nr (dro 0 0%nat-dro 0 2%nat) (dro 0 1%nat-dro 0 3%nat)).
 { unfold c. set (n1 := nr (dro 0 0%nat) (dro 0 1%nat)) in *. set (n2 := nr (dro 0 2%nat) (dro 0 3%nat)) in *. set (n3 := nr (dro 0 0%nat-dro 0 2%nat) (dro 0 1%nat-dro 0 3%nat)) in *. pose proof (Rmin_l n1 (Rmin n2 n3)). pose proof (Rmin_r n1 (Rmin n2 n3)). pose proof (Rmin_l n2 n3). pose proof (Rmin_r n2 n3). assert (0<Rmin n1 (Rmin n2 n3)) by (repeat apply Rmin_glb_lt; auto). lra. }
 destruct Hc' as [c0 [n1 [n2 n3]]]. clearbody c. assert (cc: 0<c*c) by now apply Rmult_lt_0_compat. set (rho := Rmin D (Rmin (c/4) (D*(c*c)/4))). assert (Dc: 0<D*(c*c)) by now apply Rmult_lt_0_compat.
 assert (Rh: 0<rho /\ rho<=D /\ rho<=c/4 /\ rho<=D*(c*c)/4). { unfold rho. pose proof (Rmin_l D (Rmin (c/4) (D*(c*c)/4))). pose proof (Rmin_r D (Rmin (c/4) (D*(c*c)/4))). pose proof (Rmin_l (c/4) (D*(c*c)/4)). pose proof (Rmin_r (c/4) (D*(c*c)/4)). split. repeat apply Rmin_glb_lt; lra. lra. } destruct Rh as [r0 [r1 [r2 r3]]]. clearbody rho.
 exists rho,(D/(m1+m2+m3)). split; auto. split. apply Rdiv_lt_0_compat; lra. intros x eps Px He.
 assert (Id: forall i, (i<8)%nat -> ide Y1 Y2 Q1 Q2 i = dro 0 i) by (apply c8; cbn [ide dro]; ring).
 assert (Px': forall i, (i<8)%nat -> Rabs (x i-dro 0 i)<=rho) by (intros i Hi; rewrite <- Id by auto; now apply Px).
 assert (Iv: forall a b a' b' u, 0<=u -> 4*u<=2*c -> 2*c<=nr a' b' -> Rabs (a-a')<=u -> Rabs (b-b')<=u -> Rabs (/nr a b-/nr a' b')<=2*u/(c*c)).
 { intros a b a' b' u u0 u1 N A1 A2. pose proof (nr_ec a b a' b') as E. pose proof (nr_s (a-a') (b-b')) as F. assert (E': Rabs (nr a b-nr a' b')<=2*u) by lra. assert (N': c<=nr a b) by (apply ab_ in E'; lra). replace (/nr a b-/nr a' b') with (-(nr a b-nr a' b')*(/nr a b*/nr a' b')) by (field; lra). replace (2*u/(c*c)) with (2*u*(/c*/c)) by (field; lra).
   assert (ic: forall r, c<=r -> Rabs (/r)<=/c) by (intros r Hr; rewrite Rabs_right; [apply Rinv_le_contravar; auto|apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra]). apply abm. now rewrite Rabs_Ropp. apply abm; apply ic; lra. }
 assert (K1: 2*rho/(c*c)<=D) by (apply Rmult_le_reg_r with (c*c); auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l; lra). assert (K2: 2*(2*rho)/(c*c)<=D) by (apply Rmult_le_reg_r with (c*c); auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l; lra).
 pose proof (Px' 0%nat ltac:(lia)) as p0. pose proof (Px' 1%nat ltac:(lia)) as p1. pose proof (Px' 2%nat ltac:(lia)) as p2. pose proof (Px' 3%nat ltac:(lia)) as p3.
 assert (Me: forall mi, 0<mi -> mi<=m1+m2+m3 -> Rabs (eps*mi-0*mi)<=D). { intros mi H0 H1. replace (eps*mi-0*mi) with (eps*mi) by ring. rewrite Rabs_right by (apply Rle_ge,Rmult_le_pos; lra). apply Rle_trans with (D/(m1+m2+m3)*(m1+m2+m3)). apply Rmult_le_compat; lra. right. field. lra. }
 intros i Hi. unfold li0. destruct (Nat.lt_ge_cases i 8) as [L|L]. rewrite !x14_8 by auto. specialize (Px' i L). lra.
 assert (i=8\/i=9\/i=10\/i=11\/i=12\/i=13)%nat as [->|[->|[->|[->|[->| ->]]]]] by lia; cbn [x14]; try (apply Me; lra).
 - eapply Rle_trans; [|exact K1]. apply Iv; auto; lra. - eapply Rle_trans; [|exact K1]. apply Iv; auto; lra.
 - eapply Rle_trans; [|exact K2]. apply Iv; auto; try lra. replace (x 0%nat-x 2%nat-(dro 0 0%nat-dro 0 2%nat)) with ((x 0%nat-dro 0 0%nat)+-(x 2%nat-dro 0 2%nat)) by ring. replace (2*rho) with (rho+rho) by ring. apply ab2; auto. now rewrite Rabs_Ropp. replace (x 1%nat-x 3%nat-(dro 0 1%nat-dro 0 3%nat)) with ((x 1%nat-dro 0 1%nat)+-(x 3%nat-dro 0 3%nat)) by ring. replace (2*rho) with (rho+rho) by ring. apply ab2; auto. now rewrite Rabs_Ropp. Qed.
Theorem pres_dro T e : 0<T<1 -> 0<e -> exists rho eps0, 0<rho /\ 0<eps0 /\ forall x eps f h B, pres rho x (ide Y1 Y2 Q1 Q2) -> 0<=eps<=eps0 -> 0<h -> T<B -> svq f (-h) B -> eqd 14 (f 0) (x14 eps m1 m2 m3 x) -> forall i, (i<14)%nat -> Rabs (f T i-li0 T i)<=e.
Proof. intros HT He. set (T1 := (T+1)/2). assert (HT1: T<T1<1) by (unfold T1; lra). destruct (li0_b T1 ltac:(lra)) as [M0 [M00 HM0]]. destruct (lip_T 14 p_pl oq_ Oq_ Oqo (M0+1) T1 ltac:(lra) ltac:(lra)) as [K [K0 HK]].
 set (D := Rmin (1/6) e/(K+1)). assert (q: 0<Rmin (1/6) e) by (apply Rmin_glb_lt; lra). assert (D0: 0<D) by (apply Rdiv_lt_0_compat; lra). assert (KD: K*D<=Rmin (1/6) e). { apply Rle_trans with ((K+1)*D). apply Rmult_le_compat_r; lra. unfold D. right. field. lra. } assert (D1: D<=1/6). { apply Rle_trans with ((K+1)*D). rewrite <- (Rmult_1_l D) at 1. apply Rmult_le_compat_r; lra. replace ((K+1)*D) with (Rmin (1/6) e) by (unfold D; field; lra). apply Rmin_l. } pose proof (Rmin_l (1/6) e) as q1. pose proof (Rmin_r (1/6) e) as q2.
 destruct (depart D D0) as [rho [eps0 [rho0 [eps00 HD]]]]. exists rho,eps0. split; auto. split; auto. intros x eps f h B Px Heps Hh HB Sf Ef.
 set (h' := Rmin h 1). set (B' := Rmin B T1). assert (h'0: 0<h' /\ h'<=h /\ h'<=1) by (unfold h'; split; [apply Rmin_glb_lt; lra|split; [apply Rmin_l|apply Rmin_r]]). assert (B'0: T<B' /\ B'<=B /\ B'<=T1) by (unfold B'; split; [apply Rmin_glb_lt; lra|split; [apply Rmin_l|apply Rmin_r]]).
 assert (Sf': svq f (-h') B') by (eapply sv_inc; [| |exact Sf]; lra). assert (Sg: svq li0 (-h') B') by (eapply sv_inc; [| |exact li0_sv]; lra).
 assert (Di: forall i, (i<14)%nat -> Rabs (f 0 i-li0 0 i)<=D) by (intros i Hi; rewrite Ef by auto; now apply HD).
 set (H := fun t => 1-som 14 (fun i => (f t i-li0 t i)^2)).
 assert (Pt: forall t a, 0<=a -> a<=1/6 -> (forall i, (i<14)%nat -> Rabs (f t i-li0 t i)<=a) -> 0<H t). { intros t a a0 a1 Ha. unfold H. assert (som 14 (fun i => (f t i-li0 t i)^2)<=som 14 (fun _ => 1/36)). { apply som_le. intros i Hi. specialize (Ha i Hi). rewrite <- pow2_abs. pose proof (Rabs_pos (f t i-li0 t i)). nra. } rewrite som_cst in H0. simpl INR in H0. lra. }
 assert (Bo: forall t, 0<=H t -> forall i, (i<14)%nat -> Rabs (f t i-li0 t i)<=1). { intros t Ht i Hi. unfold H in Ht. pose proof (som_un 14 (fun i => (f t i-li0 t i)^2) i (fun j _ => pow2_ge_0 _) Hi) as Q. cbv beta in Q. rewrite <- (Rabs_right 1) by lra. apply Rsqr_le_abs_0. rewrite !Rsqr_pow2. lra. }
 assert (Lo: forall t, 0<=t<B' -> (forall s, 0<=s<=t -> 0<=H s) -> forall i, (i<14)%nat -> Rabs (f t i-li0 t i)<=K*D).
 { intros t Ht Hs i Hi. apply (HK t f li0 (-h') B' D); auto; try lra. intros s Hs' j Hj. pose proof (HM0 s j ltac:(lra) Hj) as G1. pose proof (Bo s (Hs s Hs') j Hj) as G2. split; [|lra]. replace (f s j) with (li0 s j+(f s j-li0 s j)) by ring. eapply Rle_trans. apply Rabs_triang. lra. }
 assert (Hp: forall t, 0<=t<B' -> 0<H t). { apply tantque1.
   - intros t Ht. unfold H. apply (continuous_minus (V:=R_NormedModule) (fun _ => 1)). apply continuous_const. eapply cont_d. apply (som_der 14 (fun t i => (f t i-li0 t i)^2)). intros i Hi. pose proof (svq_1 f _ _ Sf' t ltac:(lra) i Hi) as F1. pose proof (svq_1 li0 _ _ Sg t ltac:(lra) i Hi) as F2. apply (is_derive_pow (fun t => f t i-li0 t i) 2). apply (is_derive_minus (fun t => f t i) (fun t => li0 t i)); eassumption.
   - apply (Pt 0 D); auto; lra. - intros t Ht Hs. apply (Pt t (K*D)). apply Rmult_le_pos; lra. lra. now apply Lo. }
 intros i Hi. eapply Rle_trans. apply (Lo T); auto. lra. intros s Hs. apply Rlt_le,Hp. lra. lra. Qed.
End Li.
