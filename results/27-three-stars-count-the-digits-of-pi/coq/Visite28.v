(* Une visite : l'astre 2 passe tout pres de l'astre 3, pendant la rencontre du groupe. Et la suite des visites, l'une apres l'autre, d'un cote puis de l'autre. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot Prog26 Outil26 Kep Demi Flot26 FlotH Fam26 Cote2 Leg27 Vol27 Rebond27 Pas27 Fut27 Approche28. Import ListNotations. Open Scope R_scope.
Definition kpo (m1 m2 m3 a1 a2 b1 b2 w1 w2 u1 u2:R) := let MM := m1+m2+m3 in
 m1*((a1-(m1*a1+m3*b1)/MM)*(w1-(m1*w1+m3*u1)/MM)+(a2-(m1*a2+m3*b2)/MM)*(w2-(m1*w2+m3*u2)/MM))+m2*((m1*a1+m3*b1)/MM*((m1*w1+m3*u1)/MM)+(m1*a2+m3*b2)/MM*((m1*w2+m3*u2)/MM))+m3*((b1-(m1*a1+m3*b1)/MM)*(u1-(m1*w1+m3*u1)/MM)+(b2-(m1*a2+m3*b2)/MM)*(u2-(m1*w2+m3*u2)/MM)).
Definition V3 (m1 m2 m3 eps eta:R) (y:vec) := y 2%nat^2+y 3%nat^2<=eta^2*((y 0%nat-y 2%nat)^2+(y 1%nat-y 3%nat)^2) /\
 kpo m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat) (y 4%nat) (y 5%nat) (y 6%nat) (y 7%nat)^2<kin m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat)*Hq m1 m2 m3 eps y.
Section Ap.
Variables m1 m2 m3 Y1 Y2 Q1 Q2 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3) (Hc : cr Y1 Y2 Q1 Q2<>0).
Theorem approche eta : 0<eta -> exists T rho eps0, 0<T<1 /\ 0<rho /\ 0<eps0 /\ forall x eps f h B, pres rho x (ide Y1 Y2 Q1 Q2) -> 0<=eps<=eps0 -> 0<h -> T<B -> svq f (-h) B -> eqd 14 (f 0) (x14 eps m1 m2 m3 x) -> V3 m1 m2 m3 eps eta (f T).
Proof. intro He. destruct (Yq0 Y1 Y2 Q1 Q2 Hc) as [y0 q0]. assert (HM: 0<m1+m2+m3) by lra. set (n := nr Y1 Y2). set (q := nr Q1 Q2). assert (n0: 0<n) by now apply nr_p. assert (qq0: 0<q) by now apply nr_p. assert (nn: n*n = Y1^2+Y2^2) by apply nr2. assert (qq: q*q = Q1^2+Q2^2) by apply nr2.
 set (de := Rmin (1/2) (Rmin (n/(n+q)) (eta*n/(2*(q+1))))). assert (en: 0<eta*n) by now apply Rmult_lt_0_compat.
 assert (Hde: 0<de /\ de<=1/2 /\ de*(n+q)<=n /\ de*q<eta*n).
 { unfold de. pose proof (Rmin_l (1/2) (Rmin (n/(n+q)) (eta*n/(2*(q+1))))) as a1. pose proof (Rmin_r (1/2) (Rmin (n/(n+q)) (eta*n/(2*(q+1))))) as a2. pose proof (Rmin_l (n/(n+q)) (eta*n/(2*(q+1)))) as a3. pose proof (Rmin_r (n/(n+q)) (eta*n/(2*(q+1)))) as a4. set (dd := Rmin (1/2) (Rmin (n/(n+q)) (eta*n/(2*(q+1))))) in *. assert (d0: 0<dd) by (unfold dd; repeat apply Rmin_glb_lt; try lra; apply Rdiv_lt_0_compat; lra). split; auto. split; auto. split.
   - apply Rle_trans with (n/(n+q)*(n+q)). apply Rmult_le_compat_r; lra. right. field. lra.
   - apply Rlt_le_trans with (dd*(2*(q+1))). apply Rmult_lt_compat_l; lra. apply Rle_trans with (eta*n/(2*(q+1))*(2*(q+1))). apply Rmult_le_compat_r; lra. right. field. lra. }
 destruct Hde as [d0 [d1 [d2 d3]]]. clearbody de. set (T := 1-de).
 set (F1 := fun y:vec => eta^2*((y 0%nat-y 2%nat)^2+(y 1%nat-y 3%nat)^2)-(y 2%nat^2+y 3%nat^2)).
 set (F2 := fun y:vec => kin m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat)*(kin m1 m2 m3 (y 4%nat) (y 5%nat) (y 6%nat) (y 7%nat)-2*(m2*(y 11%nat*y 8%nat)+m3*(y 12%nat*y 9%nat)+m3*(y 11%nat*y 10%nat)))-kpo m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat) (y 4%nat) (y 5%nat) (y 6%nat) (y 7%nat)^2).
 set (z := li0 m1 m2 m3 Y1 Y2 Q1 Q2 T).
 assert (C1: cn 14 F1 z). { unfold F1. repeat first [apply cn_c|apply cn_p; lia|apply cn_sq|apply cn_minus|apply cn_plus|apply cn_mult]. }
 assert (C2: cn 14 F2 z). { unfold F2,kin,kpo,Rdiv. cbv zeta. repeat first [apply cn_c|apply cn_p; lia|apply cn_sq|apply cn_minus|apply cn_plus|apply cn_mult]. }
 assert (P1: 0<F1 z).
 { unfold F1,z,li0. cbn [x14 dro]. unfold T. set (u := Y1*(1+(1-de))--Q1*(1-(1-de))). set (w := Y2*(1+(1-de))--Q2*(1-(1-de))).
   assert (N: n<=nr u w). { pose proof (nr_ec u w (2*Y1) (2*Y2)) as E. replace (u-2*Y1) with (de*(Q1-Y1)) in E by (unfold u; ring). replace (w-2*Y2) with (de*(Q2-Y2)) in E by (unfold w; ring). assert (G: nr (de*(Q1-Y1)) (de*(Q2-Y2))<=de*(n+q)). { apply nr_haut. apply Rmult_le_pos; lra. replace ((de*(Q1-Y1))^2+(de*(Q2-Y2))^2) with (de^2*((Q1-Y1)^2+(Q2-Y2)^2)) by ring. rewrite Rpow_mult_distr. apply Rmult_le_compat_l. apply pow2_ge_0. pose proof (nr_cs Y1 Y2 Q1 Q2) as Cs. fold n q in Cs. apply ab_ in Cs. lra. }
     assert (E2: nr (2*Y1) (2*Y2) = 2*n). { unfold n,nr. replace ((2*Y1)^2+(2*Y2)^2) with (2^2*(Y1^2+Y2^2)) by ring. rewrite sqrt_mult by lra. rewrite sqrt_pow2; lra. } rewrite E2 in E. apply ab_ in E. lra. }
   assert (N2: n*n<=u^2+w^2). { rewrite <- nr2. apply Rmult_le_compat; lra. } replace ((-Q1*(1-(1-de)))^2+(-Q2*(1-(1-de)))^2) with ((de*q)*(de*q)) by (replace ((de*q)*(de*q)) with (de^2*(q*q)) by ring; rewrite qq; ring).
   assert (S1: (de*q)*(de*q)<(eta*n)*(eta*n)). { assert (0<de*q) by now apply Rmult_lt_0_compat. apply Rmult_le_0_lt_compat; lra. } assert (S2: eta^2*(n*n)<=eta^2*(u^2+w^2)) by (apply Rmult_le_compat_l; auto; apply pow2_ge_0). lra. }
 assert (P2: 0<F2 z).
 { unfold F2,z,li0. cbn [x14 dro]. replace (kin m1 m2 m3 Y1 Y2 Q1 Q2-2*(m2*(0*m1*/nr (Y1*(1+T)) (Y2*(1+T)))+m3*(0*m2*/nr (-Q1*(1-T)) (-Q2*(1-T)))+m3*(0*m1*/nr (Y1*(1+T)--Q1*(1-T)) (Y2*(1+T)--Q2*(1-T))))) with (kin m1 m2 m3 Y1 Y2 Q1 Q2) by ring.
   replace (kin m1 m2 m3 (Y1*(1+T)) (Y2*(1+T)) (-Q1*(1-T)) (-Q2*(1-T))*kin m1 m2 m3 Y1 Y2 Q1 Q2-kpo m1 m2 m3 (Y1*(1+T)) (Y2*(1+T)) (-Q1*(1-T)) (-Q2*(1-T)) Y1 Y2 Q1 Q2^2) with (4*(m1*m3)/(m1+m2+m3)^2*(m2*(m1+m2+m3)*((Y1^2+Y2^2)*(Q1^2+Q2^2))+m1*m3*(Y1*Q2-Y2*Q1)^2)) by (unfold kin,kpo; field; lra).
   apply Rmult_lt_0_compat. apply Rdiv_lt_0_compat. repeat apply Rmult_lt_0_compat; lra. now apply pow_lt. apply Rplus_lt_le_0_compat. repeat apply Rmult_lt_0_compat; auto. apply Rmult_le_pos. apply Rmult_le_pos; lra. apply pow2_ge_0. }
 destruct (cn_pos 14 F1 z C1 P1) as [r1 [R1 H1]]. destruct (cn_pos 14 F2 z C2 P2) as [r2 [R2 H2]]. destruct (pres_dro m1 m2 m3 Y1 Y2 Q1 Q2 Hc M1 M2 M3 T (Rmin r1 r2) ltac:(unfold T; lra) ltac:(now apply Rmin_glb_lt)) as [rho [eps0 [rho0 [eps00 HP]]]].
 exists T,rho,eps0. split. unfold T; lra. split; auto. split; auto. intros x eps f h B Px Heps Hh HB Sf Ef. pose proof (HP x eps f h B Px Heps Hh HB Sf Ef) as Cl. pose proof (Rmin_l r1 r2). pose proof (Rmin_r r1 r2).
 assert (G1: 0<F1 (f T)) by (apply H1; intros i Hi; specialize (Cl i Hi); unfold z; lra). assert (G2: 0<F2 (f T)) by (apply H2; intros i Hi; specialize (Cl i Hi); unfold z; lra).
 assert (T0: 0<T<1) by (unfold T; lra). assert (e1: f T 11%nat = eps*m1) by (rewrite (mst f (-h) B Sf ltac:(lra) T 11%nat ltac:(lra) ltac:(lia)); now rewrite Ef by lia). assert (e2: f T 12%nat = eps*m2) by (rewrite (mst f (-h) B Sf ltac:(lra) T 12%nat ltac:(lra) ltac:(lia)); now rewrite Ef by lia).
 split. unfold F1 in G1. lra. unfold F2 in G2. rewrite e1,e2 in G2. unfold Hq. match goal with |- _<_*?X => match type of G2 with 0<_*?Y-_ => replace X with Y by ring end end. lra. Qed.
End Ap.
(* la suite des visites, a partir de l'instant t0 *)
Fixpoint Vis (n:nat) (m1 m2 m3 eps eta t0:R) (f:R->vec) {struct n} : Prop := exists t, t0<t /\ V3 m1 m2 m3 eps eta (f t) /\ match n with O => True | S k => Vis k m3 m2 m1 eps eta t (fun t => ech 1 (f t)) end.
Lemma V3_ext m1 m2 m3 eps eta y y' : (forall i, (i<14)%nat -> y i = y' i) -> V3 m1 m2 m3 eps eta y -> V3 m1 m2 m3 eps eta y'.
Proof. intros E H. unfold V3,Hq in *. rewrite <- (E 0%nat),<- (E 1%nat),<- (E 2%nat),<- (E 3%nat),<- (E 4%nat),<- (E 5%nat),<- (E 6%nat),<- (E 7%nat),<- (E 8%nat),<- (E 9%nat),<- (E 10%nat) by lia. exact H. Qed.
Lemma ech_e rr y y' : (forall i, (i<14)%nat -> y i = y' i) -> forall i, (i<14)%nat -> ech rr y i = ech rr y' i.
Proof. intros E. apply c14; cbn [ech]; rewrite E by lia; reflexivity. Qed.
Lemma Vis_ext n : forall m1 m2 m3 eps eta t0 t0' f f', t0'<=t0 -> (forall t, t0<t -> forall i, (i<14)%nat -> f t i = f' t i) -> Vis n m1 m2 m3 eps eta t0 f -> Vis n m1 m2 m3 eps eta t0' f'.
Proof. induction n as [|n IH]; intros m1 m2 m3 eps eta t0 t0' f f' Ht E [t [T0 [V W]]]; exists t; (split; [lra|]); (split; [apply (V3_ext _ _ _ _ _ (f t)); auto|]). auto.
 apply (IH _ _ _ _ _ t t (fun t => ech 1 (f t))); auto. lra. intros s Hs. apply ech_e. apply E. lra. Qed.
(* changer l'unite de temps *)
Definition gr (rr:R) (y:vec) : vec := fun i => match i with 4%nat => rr*y 4%nat | 5%nat => rr*y 5%nat | 6%nat => rr*y 6%nat | 7%nat => rr*y 7%nat | 11%nat => rr^2*y 11%nat | 12%nat => rr^2*y 12%nat | 13%nat => rr^2*y 13%nat | _ => y i end.
Lemma gr_ech rr y : forall i, (i<14)%nat -> ech 1 (gr rr y) i = gr rr (ech 1 y) i. Proof. apply c14; cbn [ech gr]; ring. Qed.
Lemma ech_gr rr y : forall i, (i<14)%nat -> ech 1 (ech rr y) i = gr rr y i. Proof. apply c14; cbn [ech gr]; ring. Qed.
Lemma V3_gr m1 m2 m3 eps eta rr y : 0<m1 -> 0<m2 -> 0<m3 -> 0<rr -> V3 m1 m2 m3 (eps/rr^2) eta y -> V3 m1 m2 m3 eps eta (gr rr y).
Proof. intros M1 M2 M3 Hr [H1 H2]. assert (r2: 0<rr^2) by now apply pow_lt. unfold V3. cbn [gr]. split; auto.
 replace (kpo m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat) (rr*y 4%nat) (rr*y 5%nat) (rr*y 6%nat) (rr*y 7%nat)^2) with (rr^2*kpo m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat) (y 4%nat) (y 5%nat) (y 6%nat) (y 7%nat)^2) by (unfold kpo; field; lra).
 replace (kin m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat)*Hq m1 m2 m3 eps (gr rr y)) with (rr^2*(kin m1 m2 m3 (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat)*Hq m1 m2 m3 (eps/rr^2) y)). now apply Rmult_lt_compat_l. unfold Hq. cbn [gr]. unfold kin. field. split; lra. Qed.
Lemma Vis_gr n : forall m1 m2 m3 eps eta rr T t0 g, 0<m1 -> 0<m2 -> 0<m3 -> 0<rr -> Vis n m1 m2 m3 (eps/rr^2) eta t0 g -> Vis n m1 m2 m3 eps eta (T+t0/rr) (fun t => gr rr (g (rr*(t-T)))).
Proof. induction n as [|n IH]; intros m1 m2 m3 eps eta rr T t0 g M1 M2 M3 Hr [t [T0 [V W]]]; exists (T+t/rr); (split; [apply Rplus_lt_compat_l; unfold Rdiv; apply Rmult_lt_compat_r; auto; now apply Rinv_0_lt_compat|]); (split; [replace (rr*(T+t/rr-T)) with t by (field; lra); now apply V3_gr|]). auto.
 apply (IH m3 m2 m1 eps eta rr T t _ M3 M2 M1 Hr) in W. revert W. apply Vis_ext. lra. intros s _ i Hi. symmetry. now apply gr_ech. Qed.
(* l'arrivee, avec les visites en chemin *)
Definition ArrF (m1 m2 m3 eps:R) (x T:vec) (h:R) (f:R->vec) := 0<h /\ (forall B, svq f (-h) B) /\ eqd 14 (f 0) (x14 eps m1 m2 m3 x) /\ exists r c s, (0<r /\ c^2+s^2 = 1) /\
 forall i, (i<4)%nat -> Va (fun t => f t (4+i)%nat) (tour r c s T i) /\ Va (fun t => f t i/t) (tour r c s T i).
Lemma arrF m1 m2 m3 eps x T : Arrive m1 m2 m3 eps x T -> exists h f, ArrF m1 m2 m3 eps x T h f.
Proof. intros [h [f [r [c [s [H1 [H2 [H3 [H4 H5]]]]]]]]]. exists h,f. split; auto. split; auto. split; auto. now exists r,c,s. Qed.
Definition ArriveV (n:nat) (eta m1 m2 m3 eps:R) (x T:vec) := exists h f, ArrF m1 m2 m3 eps x T h f /\ Vis n m1 m2 m3 eps eta 0 f.
Definition FutV (n:nat) (eta m1 m2 m3 Y1 Y2 Q1 Q2 lc:R) (T:vec) (phi:vec->R) := exists S rho k, 0<rho /\ 0<k /\ UC Y1 Y2 Q1 Q2 rho phi /\ forall err, 0<err -> exists ka d eps0, 0<ka /\ 0<d /\ 0<eps0 /\
 forall eps T', 0<eps<=eps0 -> (forall i, (i<4)%nat -> Rabs (T' i-T i)<=d) -> kT m1 m2 m3 T' = 1 -> exists F3 F4:vec->R, let D := Dom Y1 Y2 Q1 Q2 lc S rho k ka eps in
 cs D F3 /\ cs D F4 /\ forall x, D x -> (k/2<=momb x/eps+S-lc -> 0<F3 x) /\ (momb x/eps+S-lc<=-(k/2) -> F3 x<0) /\ Rabs (F4 x-phi x)<=err /\ (F3 x = 0 -> F4 x = 0 -> ArriveV n eta m1 m2 m3 eps x T').
(* la derniere rencontre : une visite *)
Theorem fut_0 m1 m2 m3 Y1 Y2 Q1 Q2 lc T phi eta : 0<m1 -> 0<m2 -> 0<m3 -> cr Y1 Y2 Q1 Q2<>0 -> 0<eta -> Fut m1 m2 m3 Y1 Y2 Q1 Q2 lc T phi -> FutV 0 eta m1 m2 m3 Y1 Y2 Q1 Q2 lc T phi.
Proof. intros M1 M2 M3 Hc He [S [rho [k [rho0 [k0 [UCp HF]]]]]]. destruct (approche m1 m2 m3 Y1 Y2 Q1 Q2 M1 M2 M3 Hc eta He) as [tv [rv [ev [tv0 [rv0 [ev0 AP]]]]]]. set (r := Rmin rho rv). assert (r0: 0<r /\ r<=rho /\ r<=rv) by (unfold r; split; [now apply Rmin_glb_lt|split; [apply Rmin_l|apply Rmin_r]]).
 assert (Pm: forall r' x, r<=r' -> pres r x (ide Y1 Y2 Q1 Q2) -> pres r' x (ide Y1 Y2 Q1 Q2)) by (intros r' x H P i Hi; specialize (P i Hi); lra).
 exists S,r,k. split. lra. split; auto. split. { intros e e0. destruct (UCp e e0) as [d [d0 Hd]]. exists d. split; auto. intros x y Px Py. apply Hd; apply (Pm rho); auto; lra. }
 intros err Herr. destruct (HF err Herr) as [ka [d [eps0 [ka0 [d0 [eps00 H]]]]]]. exists ka,d,(Rmin eps0 ev). split; auto. split; auto. split. now apply Rmin_glb_lt. pose proof (Rmin_l eps0 ev). pose proof (Rmin_r eps0 ev). intros eps T' Heps HT KT. destruct (H eps T' ltac:(lra) HT KT) as [F3 [F4 HD]]. cbv zeta in HD. destruct HD as [C3 [C4 PR]].
 assert (Dm: forall x, Dom Y1 Y2 Q1 Q2 lc S r k ka eps x -> Dom Y1 Y2 Q1 Q2 lc S rho k ka eps x) by (intros x [Px D]; split; auto; apply (Pm rho); auto; lra).
 assert (Cs: forall F, cs (Dom Y1 Y2 Q1 Q2 lc S rho k ka eps) F -> cs (Dom Y1 Y2 Q1 Q2 lc S r k ka eps) F). { intros F CF x Dx h Hh. destruct (CF x (Dm x Dx) h Hh) as [r1 [R1 HR]]. exists r1. split; auto. }
 exists F3,F4. cbv zeta. split; auto. split; auto. intros x Dx. destruct (PR x (Dm x Dx)) as [P1 [P2 [P3 P4]]]. split; auto. split; auto. split; auto. intros Z3 Z4. destruct (arrF _ _ _ _ _ _ (P4 Z3 Z4)) as [h [f AF]]. exists h,f. split; auto. destruct AF as [Hh [Sf [Ef _]]]. exists tv. split. lra. split; auto. apply (AP x eps f h 1); auto; try lra. apply (Pm rv); [lra|apply Dx]. Qed.
