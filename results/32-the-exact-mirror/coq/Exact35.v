(* Le theoreme : le miroir exact, pour toutes les masses, tous les triangles et tous les miroirs.
   Si le triangle est plat, ou si l'un de ses sommets est sur le miroir, on le deplace d'abord un tout petit peu, sans changer son energie. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Triangles ExactMirror Mots35 Fin35 Hors35. Open Scope R_scope.
Lemma approche m0 m1 m2 h A phi : (forall d, 0<d -> exists A2, triangle m0 m1 m2 h A2 /\ close d A2 A /\ Concl m0 m1 m2 h A2 phi) -> Concl m0 m1 m2 h A phi.
Proof. intros H eta e0. destruct (H (eta/2) ltac:(lra)) as [A2 [_ [C2 G]]]. destruct (G (eta/2) ltac:(lra)) as [A' [q [T [Cl V]]]]. exists A',q. split; auto. split; auto. intros i j Hi Hj. pose proof (C2 i j Hi Hj) as a. pose proof (Cl i j Hi Hj) as b. apply Rabs_le_between in a. apply Rabs_le_between in b. apply Rabs_le. lra. Qed.
(* une petite rotation deplace peu *)
Lemma cos_pres t : 0<=t<=1 -> 1-t<=cos t<=1. Proof. intro H. split; [|apply COS_bound]. assert (0<=sin (t/2)<=t/2). { split. apply sin_ge_0; pose proof PI2_3_2; pose proof PI2_RGT_0; lra. destruct (Req_dec t 0) as [E|N]. rewrite E. replace (0/2) with 0 by field. rewrite sin_0. lra. pose proof (sin_lt_x (t/2) ltac:(lra)). lra. } replace t with (2*(t/2)) at 2 by field. rewrite cos_2a_sin. assert (sin (t/2)*sin (t/2)<=t/2*(t/2)) by (apply Rmult_le_compat; lra). assert (t*t<=t*1) by (apply Rmult_le_compat_l; lra). lra. Qed.
Lemma sin_pres t : 0<t<=1 -> 0<sin t<=t. Proof. intro H. split. apply sin_gt_0. lra. pose proof PI2_3_2. lra. pose proof (sin_lt_x t ltac:(lra)). lra. Qed.
Lemma tp_pres t (p:point) j : (j<2)%nat -> 0<t<=1 -> Rabs (tp t p j-p j)<=t*(Rabs (p 0%nat)+Rabs (p 1%nat)).
Proof. intros Hj Ht. pose proof (cos_pres t ltac:(lra)) as c. pose proof (sin_pres t Ht) as s. pose proof (Rabs_pos (p 0%nat)) as a0. pose proof (Rabs_pos (p 1%nat)) as a1.
 assert (Q: forall k x, Rabs k<=t -> Rabs (k*x)<=t*Rabs x) by (intros k x Hk; rewrite Rabs_mult; apply Rmult_le_compat_r; [apply Rabs_pos|auto]). assert (kc: Rabs (cos t-1)<=t) by (apply Rabs_le; lra). assert (ks: Rabs (sin t)<=t) by (apply Rabs_le; lra). assert (kn: Rabs (-sin t)<=t) by (rewrite Rabs_Ropp; auto).
 revert j Hj. apply t2; cbn [tp].
 - replace (cos t*p 0%nat-sin t*p 1%nat-p 0%nat) with ((cos t-1)*p 0%nat+(-sin t)*p 1%nat) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (Q _ (p 0%nat) kc). pose proof (Q _ (p 1%nat) kn). lra.
 - replace (sin t*p 0%nat+cos t*p 1%nat-p 1%nat) with (sin t*p 0%nat+(cos t-1)*p 1%nat) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (Q _ (p 0%nat) ks). pose proof (Q _ (p 1%nat) kc). lra. Qed.
Section D.
Variables m0 m1 m2 h : R. Hypotheses (M0 : 0<m0) (M1 : 0<m1) (M2 : 0<m2) (Hh : 0<h).
Definition gr (A:nat->point) := Rabs (A 0%nat 0%nat)+Rabs (A 0%nat 1%nat)+(Rabs (A 1%nat 0%nat)+Rabs (A 1%nat 1%nat))+(Rabs (A 2%nat 0%nat)+Rabs (A 2%nat 1%nat)).
Lemma gr_i A i : (i<3)%nat -> 0<=Rabs (A i 0%nat)+Rabs (A i 1%nat)<=gr A.
Proof. intro Hi. unfold gr. pose proof (Rabs_pos (A 0%nat 0%nat)). pose proof (Rabs_pos (A 0%nat 1%nat)). pose proof (Rabs_pos (A 1%nat 0%nat)). pose proof (Rabs_pos (A 1%nat 1%nat)). pose proof (Rabs_pos (A 2%nat 0%nat)). pose proof (Rabs_pos (A 2%nat 1%nat)). destruct i as [|[|[|i]]]; try lia; lra. Qed.
(* un triangle qui n'est pas plat : on le tourne un peu, pour qu'aucun sommet ne soit sur le miroir *)
Theorem pas_plat A phi : triangle m0 m1 m2 h A -> ~ flat A -> Concl m0 m1 m2 h A phi.
Proof. intros TA Nf. apply approche. intros d d0. pose proof TA as [C _]. pose proof (C 0%nat ltac:(lia)) as c0. pose proof (C 1%nat ltac:(lia)) as c1.
 assert (Nz: forall i, (i<3)%nat -> ~ (A i 0%nat = 0 /\ A i 1%nat = 0)). { intros i Hi [e0 e1]. apply Nf. unfold flat. destruct i as [|[|[|i]]]; try lia; rewrite ?e0,?e1 in *.
   - assert (x0: A 1%nat 0%nat = -(m2/m1)*A 2%nat 0%nat) by (apply (Rmult_eq_reg_l m1); [field_simplify; lra|lra]). assert (x1: A 1%nat 1%nat = -(m2/m1)*A 2%nat 1%nat) by (apply (Rmult_eq_reg_l m1); [field_simplify; lra|lra]). rewrite x0,x1. ring.
   - assert (x0: A 0%nat 0%nat = -(m2/m0)*A 2%nat 0%nat) by (apply (Rmult_eq_reg_l m0); [field_simplify; lra|lra]). assert (x1: A 0%nat 1%nat = -(m2/m0)*A 2%nat 1%nat) by (apply (Rmult_eq_reg_l m0); [field_simplify; lra|lra]). rewrite x0,x1. ring.
   - assert (x0: A 0%nat 0%nat = -(m1/m0)*A 1%nat 0%nat) by (apply (Rmult_eq_reg_l m0); [field_simplify; lra|lra]). assert (x1: A 0%nat 1%nat = -(m1/m0)*A 1%nat 1%nat) by (apply (Rmult_eq_reg_l m0); [field_simplify; lra|lra]). rewrite x0,x1. ring. }
 set (b := fun i => cos phi*A i 0%nat+sin phi*A i 1%nat). assert (Ab: forall i, (i<3)%nat -> exists u, 0<u<=1 /\ forall t, 0<t<=u -> wl phi (tp t (A i))<>0).
 { intros i Hi. assert (W: forall t, wl phi (tp t (A i)) = cos t*wl phi (A i)+sin t*b i) by (intro t; unfold wl,b; cbn [tp]; ring). destruct (Req_dec (wl phi (A i)) 0) as [E|N].
   - assert (bn: b i<>0). { intro F. apply (Nz i Hi). pose proof (cs1_ phi) as cs. unfold wl,b in *. split. transitivity ((cos phi*cos phi+sin phi*sin phi)*A i 0%nat). rewrite cs. ring. transitivity (cos phi*(cos phi*A i 0%nat+sin phi*A i 1%nat)-sin phi*(cos phi*A i 1%nat-sin phi*A i 0%nat)). ring. rewrite E,F. ring. transitivity ((cos phi*cos phi+sin phi*sin phi)*A i 1%nat). rewrite cs. ring. transitivity (sin phi*(cos phi*A i 0%nat+sin phi*A i 1%nat)+cos phi*(cos phi*A i 1%nat-sin phi*A i 0%nat)). ring. rewrite E,F. ring. }
     exists 1. split. lra. intros t Ht. rewrite W,E. pose proof (sin_pres t Ht) as s. rewrite Rmult_0_r,Rplus_0_l. apply Rmult_integral_contrapositive_currified; lra.
   - pose proof (Rabs_pos_lt _ N) as p. pose proof (Rabs_pos (b i)) as q. set (u := Rmin (1/2) (Rabs (wl phi (A i))/(4*(Rabs (b i)+1)))). assert (u0: 0<u) by (apply Rmin_glb_lt; [lra|apply Rdiv_lt_0_compat; lra]). exists u. split. split; auto. apply Rle_trans with (1/2). apply Rmin_l. lra. intros t Ht K. rewrite W in K.
     assert (t1: t<=1/2) by (apply Rle_trans with u; [lra|apply Rmin_l]). assert (tb: t*(4*(Rabs (b i)+1))<=Rabs (wl phi (A i))) by (apply Rle_trans with (Rabs (wl phi (A i))/(4*(Rabs (b i)+1))*(4*(Rabs (b i)+1))); [apply Rmult_le_compat_r; [lra|apply Rle_trans with u; [lra|apply Rmin_r]]|right; field; lra]).
     pose proof (cos_pres t ltac:(lra)) as c. pose proof (sin_pres t ltac:(lra)) as s. assert (K1: Rabs (cos t*wl phi (A i)) = Rabs (sin t*b i)) by (replace (cos t*wl phi (A i)) with (-(sin t*b i)) by lra; apply Rabs_Ropp). rewrite !Rabs_mult,(Rabs_pos_eq (cos t)),(Rabs_pos_eq (sin t)) in K1 by lra. assert (g1: 1/2*Rabs (wl phi (A i))<=cos t*Rabs (wl phi (A i))) by (apply Rmult_le_compat_r; lra). assert (g2: sin t*Rabs (b i)<=t*Rabs (b i)) by (apply Rmult_le_compat_r; lra). lra. }
 destruct (Ab 0%nat ltac:(lia)) as [u0 [U0 K0]]. destruct (Ab 1%nat ltac:(lia)) as [u1 [U1 K1]]. destruct (Ab 2%nat ltac:(lia)) as [u2 [U2 K2]]. pose proof (gr_i A 0 ltac:(lia)) as g0.
 set (t := Rmin (Rmin u0 u1) (Rmin u2 (d/(gr A+1)))). assert (dg: 0<d/(gr A+1)) by (apply Rdiv_lt_0_compat; lra). assert (t0: 0<t) by (apply Rmin_glb_lt; apply Rmin_glb_lt; lra). assert (l0: t<=u0) by (eapply Rle_trans; [apply Rmin_l|apply Rmin_l]). assert (l1: t<=u1) by (eapply Rle_trans; [apply Rmin_l|apply Rmin_r]). assert (l2: t<=u2) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_l]). assert (l3: t<=d/(gr A+1)) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_r]).
 assert (tg: t*(gr A+1)<=d) by (apply Rle_trans with (d/(gr A+1)*(gr A+1)); [apply Rmult_le_compat_r; lra|right; field; lra]).
 assert (TT: triangle m0 m1 m2 h (fun i => tp t (A i))) by (apply (tri_iso m0 m1 m2 h (tp t) A); auto; [apply tp_dist|apply tp_sq|apply tp_lin]). exists (fun i => tp t (A i)). split; auto. split.
 - intros i j Hi Hj. eapply Rle_trans; [apply tp_pres; auto; lra|]. pose proof (gr_i A i Hi) as g. assert (t*(Rabs (A i 0%nat)+Rabs (A i 1%nat))<=t*gr A) by (apply Rmult_le_compat_l; lra). lra.
 - apply hors; auto. intro F. apply Nf. unfold flat in *. cbn [tp] in F. pose proof (cs1_ t) as cs. set (a0 := A 0%nat 0%nat-A 1%nat 0%nat) in *. set (a1 := A 0%nat 1%nat-A 1%nat 1%nat) in *. set (b0 := A 2%nat 0%nat-A 1%nat 0%nat) in *. set (b1 := A 2%nat 1%nat-A 1%nat 1%nat) in *. assert (I: (cos t*cos t+sin t*sin t)*(a0*b1-a1*b0) = 0) by (unfold a0,a1,b0,b1; lra). rewrite cs in I. lra.
   intros i Hi. destruct i as [|[|[|i]]]; try lia. apply K0; lra. apply K1; lra. apply K2; lra. Qed.
Lemma dpos (a b:point) : ~ (a 0%nat = b 0%nat /\ a 1%nat = b 1%nat) -> 0<dist a b.
Proof. intro N. unfold dist. apply sqrt_lt_R0. pose proof (pow2_ge_0 (a 0%nat-b 0%nat)) as p. pose proof (pow2_ge_0 (a 1%nat-b 1%nat)) as q. destruct (Req_dec (a 0%nat) (b 0%nat)) as [e|n]. assert (n1: a 1%nat-b 1%nat<>0) by (intro K; apply N; split; lra). pose proof (pow2_gt_0 _ n1). lra. assert (n0: a 0%nat-b 0%nat<>0) by lra. pose proof (pow2_gt_0 _ n0). lra. Qed.
(* un triangle plat dont l'etoile 2 n'est pas arretee : on tourne un peu la vitesse de l'etoile 2, et les deux autres reculent ensemble *)
Theorem plat A phi : triangle m0 m1 m2 h A -> flat A -> ~ (A 2%nat 0%nat = 0 /\ A 2%nat 1%nat = 0) -> Concl m0 m1 m2 h A phi.
Proof. intros TA Fl N2. apply approche. intros d d0. pose proof TA as [C [E [D01 [D02 D12]]]]. pose proof (C 0%nat ltac:(lia)) as c0. pose proof (C 1%nat ltac:(lia)) as c1. set (k := m2/(m0+m1)). assert (k0: 0<k) by (apply Rdiv_lt_0_compat; lra). assert (kv: k*(m0+m1) = m2) by (unfold k; field; lra).
 pose proof (gr_i A 2 ltac:(lia)) as g2. set (t := Rmin 1 (d/((1+k)*(gr A+1)))). assert (dg: 0<d/((1+k)*(gr A+1))) by (apply Rdiv_lt_0_compat; [lra|apply Rmult_lt_0_compat; lra]). assert (t0: 0<t<=1) by (split; [apply Rmin_glb_lt; lra|apply Rmin_l]). pose proof (sin_pres t t0) as st.
 assert (tg: t*((1+k)*(gr A+1))<=d) by (apply Rle_trans with (d/((1+k)*(gr A+1))*((1+k)*(gr A+1))); [apply Rmult_le_compat_r; [apply Rlt_le,Rmult_lt_0_compat; lra|apply Rmin_r]|right; field; split; lra]).
 set (D := fun j => tp t (A 2%nat) j-A 2%nat j). set (A2 := fun i j => match i with 2%nat => tp t (A 2%nat) j | _ => A i j-k*D j end). assert (cs: cos t*cos t+sin t*sin t = 1) by apply cs1_.
 assert (Dp: forall j, (j<2)%nat -> Rabs (D j)<=t*gr A) by (intros j Hj; unfold D; eapply Rle_trans; [apply tp_pres; auto|apply Rmult_le_compat_l; lra]).
 assert (Nf: ~ flat A2). { intro F. unfold flat in F. cbn [A2] in F. unfold flat in Fl.
   (* la place des deux premieres, par rapport a la troisieme *)
   assert (a0: A 1%nat 0%nat = -k*A 2%nat 0%nat-m0/(m0+m1)*(A 0%nat 0%nat-A 1%nat 0%nat)) by (apply (Rmult_eq_reg_l (m0+m1)); [|lra]; transitivity (-(k*(m0+m1))*A 2%nat 0%nat-m0*(A 0%nat 0%nat-A 1%nat 0%nat)); [rewrite kv; lra|field; lra]).
   assert (a1: A 1%nat 1%nat = -k*A 2%nat 1%nat-m0/(m0+m1)*(A 0%nat 1%nat-A 1%nat 1%nat)) by (apply (Rmult_eq_reg_l (m0+m1)); [|lra]; transitivity (-(k*(m0+m1))*A 2%nat 1%nat-m0*(A 0%nat 1%nat-A 1%nat 1%nat)); [rewrite kv; lra|field; lra]).
   set (x0 := A 0%nat 0%nat-A 1%nat 0%nat) in *. set (x1 := A 0%nat 1%nat-A 1%nat 1%nat) in *. set (p0 := A 2%nat 0%nat) in *. set (p1 := A 2%nat 1%nat) in *.
   assert (W: x0*p1-x1*p0 = 0). { rewrite a0,a1 in Fl. assert (K: (1+k)*(x0*p1-x1*p0) = 0) by (transitivity (x0*(p1-(-k*p1-m0/(m0+m1)*x1))-x1*(p0-(-k*p0-m0/(m0+m1)*x0))); [ring|lra]). apply Rmult_integral in K. destruct K; [lra|auto]. }
   assert (V: x0*p0+x1*p1<>0). { intro K. assert (Z: (x0*x0+x1*x1)*(p0*p0+p1*p1) = 0) by (transitivity ((x0*p1-x1*p0)*(x0*p1-x1*p0)+(x0*p0+x1*p1)*(x0*p0+x1*p1)); [ring|rewrite W,K; ring]). apply Rmult_integral in Z. pose proof (Rle_0_sqr x0) as s0. pose proof (Rle_0_sqr x1) as s1. pose proof (Rle_0_sqr p0) as s2. pose proof (Rle_0_sqr p1) as s3. unfold Rsqr in *. destruct Z as [Z|Z].
     - assert (e0: x0 = 0) by (apply Rsqr_0_uniq; unfold Rsqr; lra). assert (e1: x1 = 0) by (apply Rsqr_0_uniq; unfold Rsqr; lra). unfold dist in D01. replace ((A 0%nat 0%nat-A 1%nat 0%nat)^2+(A 0%nat 1%nat-A 1%nat 1%nat)^2) with (x0*x0+x1*x1) in D01 by (unfold x0,x1; ring). rewrite Z,sqrt_0 in D01. lra.
     - apply N2. split; apply Rsqr_0_uniq; unfold Rsqr; lra. }
   assert (Z: (1+k)*(sin t*(x0*p0+x1*p1)) = 0). { transitivity ((1+k)*(cos t*(x0*p1-x1*p0)+sin t*(x0*p0+x1*p1))). rewrite W. ring. unfold D in F. cbn [tp] in F. fold p0 p1 in F.
     replace (A 0%nat 0%nat-k*(cos t*p0-sin t*p1-p0)-(A 1%nat 0%nat-k*(cos t*p0-sin t*p1-p0))) with x0 in F by (unfold x0; ring). replace (A 0%nat 1%nat-k*(sin t*p0+cos t*p1-p1)-(A 1%nat 1%nat-k*(sin t*p0+cos t*p1-p1))) with x1 in F by (unfold x1; ring). rewrite a0,a1 in F.
     transitivity (x0*(sin t*p0+cos t*p1-(-k*p1-m0/(m0+m1)*x1-k*(sin t*p0+cos t*p1-p1)))-x1*(cos t*p0-sin t*p1-(-k*p0-m0/(m0+m1)*x0-k*(cos t*p0-sin t*p1-p0)))). ring. lra. }
   apply Rmult_integral in Z. destruct Z as [Z|Z]. lra. apply Rmult_integral in Z. destruct Z as [Z|Z]; [lra|auto]. }
 assert (T2: triangle m0 m1 m2 h A2). { split; [|split; [|split; [|split]]].
   - intros j Hj. pose proof (C j Hj) as c. unfold A2. transitivity (m0*A 0%nat j+m1*A 1%nat j-(k*(m0+m1))*D j+m2*(A 2%nat j+D j)). unfold D. ring. rewrite kv. lra.
   - rewrite <- E. unfold A2,square. set (p0 := A 2%nat 0%nat) in *. set (p1 := A 2%nat 1%nat) in *. set (q0 := D 0%nat) in *. set (q1 := D 1%nat) in *. assert (n: (tp t (A 2%nat) 0%nat)^2+(tp t (A 2%nat) 1%nat)^2 = p0^2+p1^2). { cbn [tp]. fold p0 p1. transitivity ((cos t*cos t+sin t*sin t)*(p0^2+p1^2)). ring. rewrite cs. ring. } assert (n0: (p0+q0)^2+(p1+q1)^2 = p0^2+p1^2) by (rewrite <- n; unfold q0,q1,D,p0,p1; ring). rewrite n.
     assert (e0: m0*A 0%nat 0%nat+m1*A 1%nat 0%nat = -(m2*p0)) by lra. assert (e1: m0*A 0%nat 1%nat+m1*A 1%nat 1%nat = -(m2*p1)) by lra.
     assert (I: m0*((A 0%nat 0%nat-k*q0)^2+(A 0%nat 1%nat-k*q1)^2)+m1*((A 1%nat 0%nat-k*q0)^2+(A 1%nat 1%nat-k*q1)^2) = m0*(A 0%nat 0%nat^2+A 0%nat 1%nat^2)+m1*(A 1%nat 0%nat^2+A 1%nat 1%nat^2)+k*m2*(((p0+q0)^2+(p1+q1)^2)-(p0^2+p1^2))).
     { transitivity (m0*(A 0%nat 0%nat^2+A 0%nat 1%nat^2)+m1*(A 1%nat 0%nat^2+A 1%nat 1%nat^2)-2*k*q0*(m0*A 0%nat 0%nat+m1*A 1%nat 0%nat)-2*k*q1*(m0*A 0%nat 1%nat+m1*A 1%nat 1%nat)+k*(k*(m0+m1))*(q0^2+q1^2)). ring. rewrite e0,e1,kv. ring. }
     rewrite n0 in I. lra.
   - apply dpos. intros [a b]. apply Nf. unfold flat. rewrite a,b. ring.
   - apply dpos. intros [a b]. apply Nf. unfold flat. rewrite a,b. ring.
   - apply dpos. intros [a b]. apply Nf. unfold flat. rewrite a,b. ring. }
 exists A2. split; auto. split; [|now apply pas_plat]. pose proof (gr_i A 0 ltac:(lia)) as g0. assert (tG: 0<=t*gr A) by (apply Rmult_le_pos; lra). assert (tk: 0<=k*(t*gr A)) by (apply Rmult_le_pos; lra). assert (e: t*((1+k)*(gr A+1)) = t*gr A+k*(t*gr A)+t*(1+k)) by ring. assert (t3: 0<=t*(1+k)) by (apply Rmult_le_pos; lra).
 assert (B2: forall i j, (j<2)%nat -> Rabs (A i j-k*D j-A i j)<=d). { intros i j Hj. replace (A i j-k*D j-A i j) with (-(k*D j)) by ring. rewrite Rabs_Ropp,Rabs_mult,(Rabs_pos_eq k) by lra. assert (k*Rabs (D j)<=k*(t*gr A)) by (apply Rmult_le_compat_l; [lra|now apply Dp]). lra. }
 intros i j Hi Hj. unfold A2. destruct i as [|[|[|i]]]; try lia. now apply (B2 0%nat). now apply (B2 1%nat). pose proof (Dp j Hj) as q. unfold D in q. lra. Qed.
Theorem partout (A:nat->point) : triangle m0 m1 m2 h A -> flat A -> (exists i, (i=1 \/ i=2)%nat /\ ~ (A i 0%nat = 0 /\ A i 1%nat = 0)).
Proof. intros [_ [_ [_ [_ D12]]]] _. destruct (classic (A 2%nat 0%nat = 0 /\ A 2%nat 1%nat = 0)) as [[a b]|N]; [|exists 2%nat; auto]. exists 1%nat. split; auto. intros [c d]. unfold dist in D12. rewrite a,b,c,d in D12. replace ((0-0)^2+(0-0)^2) with 0 in D12 by ring. rewrite sqrt_0 in D12. lra. Qed.
End D.
Theorem exact_mirror : exact_mirror_statement.
Proof. intros m0 m1 m2 h M0 M1 M2 Hh A TA phi eta e0.
 assert (G: Concl m0 m1 m2 h A phi). { destruct (classic (flat A)) as [F|N]; [|now apply pas_plat]. destruct (partout m0 m1 m2 h A TA F) as [i [[Ei|Ei] N]]; subst i; [|now apply plat].
   apply C12. apply plat; auto. now apply tri_12. unfold flat in *. cbn [s12]. lra. }
 destruct (G eta e0) as [A' [q [T [Cl [N [C [E [DA [DB SY]]]]]]]]]. exists A',q. repeat (split; auto). Qed.
Print Assumptions exact_mirror.
