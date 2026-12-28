(* Le demi-rebond : si les etoiles 1 et 2 partent tres pres l'une de l'autre, moment cinetique et vitesse radiale du couple au bout du demi-creux. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Choix30 Lc30 Lcb30 Paire30 Corde30 Bornes30 Creux30 Rebond30 Cout35 Corde35 Demic35 Demi35. Open Scope R_scope.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation be1 := (be1 m1 m2). Notation mr := (mr m1 m2). Notation Mr := (Mr m1 m2 m3). Notation ZZ1 := (ZZ1 m1 m2). Notation ZZ2 := (ZZ2 m1 m2). Notation W12 := (W12 m1 m2 m3). Notation Re := (Re m1 m2 m3). Notation Fx := (Fx m3). Notation Fy := (Fy m3). Notation GG1 := (GG1 m1 m2 m3). Notation GG2 := (GG2 m1 m2 m3). Notation Dn := (Dn m1 m2 m3). Notation qk := (qk m1 m2). Notation kp := (kp m1 m2).
Section D.
Variables (h sg Tm Bm K0:R). Hypotheses (h0 : 0<h) (s0 : 0<sg) (K01 : 1<=K0).
Hypothesis BB : forall dl f A B T S, 0<dl<=1 -> Dn h sg Tm Bm dl f A B T S -> forall t, 0<=t<=T -> ns 0 (f t)<=sg/4 ->
 (3*sg/4<=ns 1 (f t) /\ 3*sg/4<=ns 2 (f t)) /\ (Rabs (ZZ1 (vt (f t)))<=K0 /\ Rabs (ZZ2 (vt (f t)))<=K0) /\ Rabs (Re h dl (f t))<=K0 /\ (Rabs (Fx dl (f t))<=K0 /\ Rabs (Fy dl (f t))<=K0) /\ (Rabs (GG1 dl (f t))<=K0 /\ Rabs (GG2 dl (f t))<=K0).
Notation c1 := (c1 sg). Notation y0 := (y0 m1 m2 sg K0). Notation C1_ := (C1_ m1 m2 m3 h sg K0). Notation C2_ := (C2_ m1 m2). Notation ze := (ze m1 m2 K0).
Notation mm := (m1+m2).
Notation La := (Rebond30.La m1 m2 m3). Notation Ca2 := (Rebond30.Ca2 m1 m2 K0). Notation Ca := (Rebond30.Ca m1 m2 K0). Notation Cb := (Rebond30.Cb m1 m2 K0). Notation Cd := (Rebond30.Cd m1 m2 K0). Notation sm := (Rebond30.sm m1 m2). Notation csts := (Rebond30.csts m1 m2 m3 M1 M2 M3 h sg K0 h0 s0 K01).
Section F.
Variables (dl:R) (f:R->vec) (A B T:R) (S:R->R) (ta tb y td:R). Hypotheses (Hd : 0<dl<=1) (H : Dn h sg Tm Bm dl f A B T S) (Hy : 0<y<=y0) (Hc : demi f T ta tb (y^2)) (Ht : ta<=td<=tb) (Hr : ns 0 (f td)<=y^6) (Hl : dl<=y^6) (Hs : 2*Cd*y<=mm).
Notation rr t := (ns 0 (f t)).
Let tI := tI m1 m2 m3 h sg Tm Bm dl f A B T S ta tb y H Hc.
Let bI := bI m1 m2 m3 M1 M2 h sg Tm Bm K0 s0 K01 BB dl f A B T S ta tb y Hd H Hy Hc.
Lemma yb : 0<y<=1 /\ 0<y^2<=y /\ 0<y^3<=y^2 /\ 0<y^4<=y^2 /\ 0<y^6<=y^4 /\ y^6 = y^3*y^3.
Proof. destruct (y2_ m1 m2 M1 M2 sg K0 s0 K01 y Hy) as [a [b _]]. split; auto. split; auto. assert (Q: forall u, 0<u -> 0<u*y^2<=u). { intros u u0. split. apply Rmult_lt_0_compat; lra. rewrite <- (Rmult_1_r u) at 2. apply Rmult_le_compat_l; lra. } assert (Q': forall u, 0<u -> 0<u*y<=u). { intros u u0. split. apply Rmult_lt_0_compat; lra. rewrite <- (Rmult_1_r u) at 2. apply Rmult_le_compat_l; lra. }
 split. replace (y^3) with (y^2*y) by ring. apply Q'; lra. split. replace (y^4) with (y^2*y^2) by ring. apply Q; lra. split. replace (y^6) with (y^4*y^2) by ring. apply Q. apply pow_lt; lra. ring. Qed.
Lemma mil : Rabs (qq f td)<=Ca*y^3 /\ Rabs (cc f td)<=Ca*y^3.
Proof. destruct yb as [y1 [y2 [y3 [y4 [y6 e6]]]]]. destruct csts as [q0 [r0 [_ [_ [a2 [[a0 aa] _]]]]]]. destruct (bI td Ht) as [[rp _] [_ [_ [re _]]]]. pose proof H as [Hm [_ [_ [En _]]]]. pose proof (qc2 m1 m2 m3 M1 M2 M3 h dl f A B Hm En td (proj1 (tI td Ht))) as Q. set (r := rr td) in *. apply Rabs_le_between in re.
 assert (r2: r*r<=y^6). { apply Rle_trans with (y^6*1); [|lra]. apply Rmult_le_compat; lra. } assert (rr0: 0<r*r) by now apply Rmult_lt_0_compat. assert (U: 2/mr*(r*r)*Re h dl (f td)<=2*K0/mr*y^6). { replace (2*K0/mr*y^6) with (2/mr*(y^6*K0)) by (field; lra). rewrite Rmult_assoc. apply Rmult_le_compat_l. apply Rlt_le,Rdiv_lt_0_compat; lra. apply Rle_trans with (r*r*K0). apply Rmult_le_compat_l; lra. apply Rmult_le_compat_r; lra. }
 assert (V: qq f td^2+cc f td^2<=(Ca*y^3)^2). { replace ((Ca*y^3)^2) with ((Ca*Ca)*y^6) by ring. rewrite aa. unfold Rebond30.Ca2. rewrite Q. assert (2*mm*r<=2*mm*y^6) by (apply Rmult_le_compat_l; lra). assert (2*mm*dl<=2*mm*y^6) by (apply Rmult_le_compat_l; lra). lra. }
 pose proof (pow2_ge_0 (qq f td)). pose proof (pow2_ge_0 (cc f td)). assert (0<=Ca*y^3) by (apply Rmult_le_pos; lra). split; apply car_i; auto; lra. Qed.
Lemma cc_b t : ta<=t<=tb -> Rabs (cc f t)<=Cb*y^3.
Proof. intro Ht'. destruct yb as [y1 [y2 [y3 [y4 [y6 e6]]]]]. destruct csts as [q0 _]. destruct mil as [_ c]. pose proof H as [Hm _]. pose proof (duree_c m1 m2 m3 M1 M2 M3 h sg Tm Bm K0 s0 K01 BB dl f A B T S ta tb y Hd H Hy Hc) as du.
 assert (Bd: forall s, ta<=s<=tb -> Rabs (f s 0%nat*Fy dl (f s)-f s 1%nat*Fx dl (f s))<=2*K0). { intros s Hs'. destruct (bI s Hs') as [[r0 r1] [_ [_ [_ [[fx fy] _]]]]]. destruct (a_b m1 m2 m3 M1 M2 h sg Tm Bm K0 s0 K01 BB dl f A B T S ta tb y Hd H Hy Hc s Hs') as [a0 a1]. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp,!Rabs_mult. assert (Rabs (f s 0%nat)*Rabs (Fy dl (f s))<=1*K0) by (apply Rmult_le_compat; auto using Rabs_pos; lra). assert (Rabs (f s 1%nat)*Rabs (Fx dl (f s))<=1*K0) by (apply Rmult_le_compat; auto using Rabs_pos; lra). lra. }
 assert (G: Rabs (cc f t-cc f td)<=2*K0*(tb-ta)). { destruct (Rle_dec td t).
   - eapply Rle_trans. apply (mvt (cc f) (fun s => f s 0%nat*Fy dl (f s)-f s 1%nat*Fx dl (f s)) td t (2*K0)). lra. intros s Hs'. apply (dcc m1 m2 m3 dl f A B Hm). apply tI. lra. intros; apply Bd; lra. apply Rmult_le_compat_l; lra.
   - rewrite Rabs_minus_sym. eapply Rle_trans. apply (mvt (cc f) (fun s => f s 0%nat*Fy dl (f s)-f s 1%nat*Fx dl (f s)) t td (2*K0)). lra. intros s Hs'. apply (dcc m1 m2 m3 dl f A B Hm). apply tI. lra. intros; apply Bd; lra. apply Rmult_le_compat_l; lra. }
 assert (2*K0*(tb-ta)<=2*K0*(2*qk*y^3)) by (apply Rmult_le_compat_l; lra). replace (cc f t) with ((cc f t-cc f td)+cc f td) by ring. eapply Rle_trans; [apply Rabs_triang|]. unfold Rebond30.Cb. lra. Qed.
Lemma qq2 t : ta<=t<=tb -> rr t = y^2 -> Rabs (qq f t^2-2*mm*y^2)<=Cd*y^4.
Proof. intros Ht' E. destruct yb as [y1 [y2 [y3 [y4 [y6 e6]]]]]. destruct csts as [q0 [r0 [_ [_ [a2 [_ [b0 _]]]]]]]. destruct (bI t Ht') as [_ [_ [_ [re _]]]]. pose proof H as [Hm [_ [_ [En _]]]]. pose proof (qc2 m1 m2 m3 M1 M2 M3 h dl f A B Hm En t (proj1 (tI t Ht'))) as Q. rewrite E in Q. pose proof (cc_b t Ht') as c. assert (c2: 0<=cc f t^2<=Cb^2*y^6). { split. apply pow2_ge_0. rewrite <- pow2_abs. replace (Cb^2*y^6) with ((Cb*y^3)^2) by ring. apply pow_incr. split; [apply Rabs_pos|auto]. }
 assert (c3: Cb^2*y^6<=Cb^2*y^4) by (apply Rmult_le_compat_l; [apply pow2_ge_0|lra]). assert (R1: Rabs (2/mr*(y^2*y^2)*Re h dl (f t))<=2*K0/mr*y^4). { assert (0<2/mr) by (apply Rdiv_lt_0_compat; lra). assert (0<2/mr*(y^2*y^2)) by (repeat apply Rmult_lt_0_compat; lra). rewrite Rabs_mult,(Rabs_right (2/mr*(y^2*y^2))) by lra. replace (2*K0/mr*y^4) with (2/mr*(y^2*y^2)*K0) by (field; lra). apply Rmult_le_compat_l; lra. }
 apply Rabs_le_between in R1. assert (d1: 0<=2*mm*dl<=2*mm*y^4) by (split; [apply Rmult_le_pos; lra|apply Rmult_le_compat_l; lra]). apply Rabs_le. unfold Rebond30.Cd. rewrite !Rmult_plus_distr_r. lra. Qed.
(* la vitesse, dans le plan des racines, est presque perpendiculaire a la droite *)
End F.
End D.
End C.
