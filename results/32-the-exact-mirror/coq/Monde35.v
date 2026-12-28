(* Un mouvement de Newton qui sort d'un choc triple (R -> 0 quand t -> 0) avec un cout borne : moment cinetique nul, croissance, borne inferieure du cout. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Euler30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Pastriple30 Choix30 Vol30. Open Scope R_scope.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation ac := (acc m1 m2 m3 0). Notation Rr := (Rr m1 m2 m3). Notation Uu := (Uu m1 m2 m3). Notation u0 := (u0 m1 m2 m3).
Lemma W0U x : W 0 x = Uu x. Proof. unfold Base30.W,Donnee30.Uu,tr. ring. Qed.
Lemma ac_x x : (forall e, (e<3)%nat -> 0<ns e x) -> Dq (ac x) x = -Uu x.
Proof. intro P. rewrite (Dacc m1 m2 m3 M1 M2 M3). unfold dW,Donnee30.Uu,tr,phi. pose proof (P 0%nat ltac:(lia)) as p0. pose proof (P 1%nat ltac:(lia)) as p1. pose proof (P 2%nat ltac:(lia)) as p2. pose proof (ns2 0 x) as q0. pose proof (ns2 1 x) as q1. pose proof (ns2 2 x) as q2.
 assert (Q: forall e n, 0<n -> n*n = s1 e x^2+s2 e x^2 -> (/n^3+2*0*/n^4)*(s1 e x*s1 e x+s2 e x*s2 e x) = /n). { intros e n Hn He. replace (s1 e x*s1 e x+s2 e x*s2 e x) with (n*n) by (rewrite He; ring). field. lra. }
 rewrite (Q 0%nat _ p0 q0),(Q 1%nat _ p1 q1),(Q 2%nat _ p2 q2). ring. Qed.
Lemma cs_K x y : Dq x y^2<=2*Kq y*Rr x. Proof. unfold Taille30.Rr. pose proof (cs_Dq m1 m2 m3 M1 M2 M3 x y). lra. Qed.
Section W.
Variables (h T0:R) (x v:R->vec) (S:R->R). Hypotheses (h0 : 0<h) (T00 : 0<T0).
Hypothesis N : forall t, 0<t<=T0 -> (forall i, (i<4)%nat -> is_derive (fun t => x t i) t (v t i)) /\ (forall i, (i<4)%nat -> is_derive (fun t => v t i) t (ac (x t) i)) /\ forall e, (e<3)%nat -> 0<ns e (x t).
Hypothesis En : forall t, 0<t<=T0 -> Kq (v t) = Uu (x t)+h.
Hypothesis DS : forall t, 0<t<=T0 -> is_derive S t (2*Kq (v t)).
Variable Cb : R. Hypothesis BS : forall s t, 0<s<=t -> t<=T0 -> S t-S s<=Cb.
Hypothesis R0 : forall eps, 0<eps -> exists d, 0<d<=T0 /\ forall t, 0<t<=d -> Rr (x t)<=eps.
Definition Rt t := Rr (x t). Definition Qt t := Dq (x t) (v t). Definition Kt t := Kq (v t).
Lemma Rp t : 0<t<=T0 -> 0<Rt t.
Proof. intro Ht. destruct (N t Ht) as [_ [_ P]]. unfold Rt,Taille30.Rr. pose proof (Kq_s m1 m2 m3 M1 M2 M3 0 (x t) ltac:(lia)) as k. rewrite <- ns2 in k. pose proof (P 0%nat ltac:(lia)) as p0. pose proof (mu0 m1 m2 m3 M1 M2 M3 0) as mp. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. assert (0<mu 0*(ns 0 (x t)*ns 0 (x t))) by (repeat apply Rmult_lt_0_compat; auto). apply Rnot_le_lt. intro L. assert (Ms*Kq (x t)<=0) by (apply Rmult_le_0_l; lra). lra. Qed.
Lemma dRt t : 0<t<=T0 -> is_derive Rt t (2*Qt t).
Proof. intro Ht. destruct (N t Ht) as [D _]. unfold Rt,Taille30.Rr,Qt. apply is_derive_scal. now apply (dK_ m1 m2 m3 M1 M2 M3 x (v t) t). Qed.
Lemma dQt t : 0<t<=T0 -> is_derive Qt t (Uu (x t)+2*h).
Proof. intro Ht. destruct (N t Ht) as [D [D' P]]. unfold Qt. evar_last. apply (dDq m1 m2 m3 M1 M2 M3 x v (v t) (ac (x t)) t); auto. rewrite (Dq_xx m1 m2 m3 M1 M2 M3),En by auto. rewrite (Dq_sy m1 m2 m3 M1 M2 M3 (x t)),ac_x by auto. ring. Qed.
Lemma Up t : 0<t<=T0 -> 0<Uu (x t).
Proof. intro Ht. destruct (N t Ht) as [_ [_ P]]. unfold Donnee30.Uu,tr. assert (Q: forall e, (e<3)%nat -> 0<mu e*/ns e (x t)) by (intros e He; apply Rmult_lt_0_compat; [now apply mu0|apply Rinv_0_lt_compat; auto]). pose proof (Q 0%nat ltac:(lia)). pose proof (Q 1%nat ltac:(lia)). pose proof (Q 2%nat ltac:(lia)). lra. Qed.
Lemma Kp t : 0<t<=T0 -> h<Kt t. Proof. intro Ht. unfold Kt. rewrite En by auto. pose proof (Up t Ht). lra. Qed.
Lemma Q_inc s t : 0<s<=t -> t<=T0 -> Qt s<=Qt t.
Proof. intros Hs Ht. apply (mono_d Qt (fun t => Uu (x t)+2*h)). lra. intros u Hu. apply dQt. lra. intros u Hu. cbv beta. pose proof (Up u ltac:(lra)). lra. Qed.
Theorem Qp t : 0<t<=T0 -> 0<Qt t.
Proof. intro Ht. apply Rnot_le_lt. intro L. pose proof (Rp t Ht) as r. destruct (R0 (Rt t/2) ltac:(lra)) as [d [d0 Hd]]. set (s := Rmin d (t/2)). pose proof (Rmin_l d (t/2)) as s1. pose proof (Rmin_r d (t/2)) as s2. fold s in s1,s2. assert (s0: 0<s) by (apply Rmin_glb_lt; lra). pose proof (Hd s ltac:(lra)) as b. change (Rr (x s)) with (Rt s) in b.
 assert (Rt t-Rt s<=0*(t-s)); [|lra]. apply (Outil26.acc Rt (fun u => 2*Qt u)). lra. intros u Hu. apply dRt. lra. intros u Hu. cbv beta. pose proof (Q_inc u t ltac:(lra) ltac:(lra)). lra. Qed.
Lemma R_inc s t : 0<s<=t -> t<=T0 -> Rt s<=Rt t.
Proof. intros Hs Ht. apply (mono_d Rt (fun t => 2*Qt t)). lra. intros u Hu. apply dRt. lra. intros u Hu. cbv beta. pose proof (Qp u ltac:(lra)). lra. Qed.
(* si K R restait minore, le cout serait infini *)
Theorem KR_petit j t1 : 0<j -> 0<t1<=T0 -> (forall t, 0<t<=t1 -> j*j<=2*Kt t*Rt t) -> False.
Proof. intros j0 Ht1 H. assert (L: forall s, 0<s<=t1 -> ln (Rt t1)-ln (Rt s)<=2/j*(S t1-S s)). { intros s Hs. assert (Q: 0*(t1-s)<=(2/j*S t1-ln (Rt t1))-(2/j*S s-ln (Rt s))); [|lra]. apply (accb (fun t => 2/j*S t-ln (Rt t)) (fun t => 2/j*(2*Kt t)-2*Qt t/Rt t)). lra.
  - intros u Hu. apply dmo. apply is_derive_scal. apply DS. lra. apply dln. apply dRt. lra. apply Rp. lra.
  - intros u Hu. cbv beta. pose proof (Rp u ltac:(lra)) as r. pose proof (H u ltac:(lra)) as k. pose proof (Kp u ltac:(lra)) as kp. pose proof (Qp u ltac:(lra)) as q. pose proof (cs_K (x u) (v u)) as c. change (Dq (x u) (v u)) with (Qt u) in c. change (Kq (v u)) with (Kt u) in c. change (Rr (x u)) with (Rt u) in c.
    assert (q2: Qt u*j<=2*Kt u*Rt u). { apply Rnot_lt_le. intro L. assert (a0: 0<2*Kt u*Rt u) by (apply Rmult_lt_0_compat; [lra|exact r]). assert (a: (2*Kt u*Rt u)*(2*Kt u*Rt u)<(Qt u*j)*(Qt u*j)) by (apply Rmult_le_0_lt_compat; lra). assert (b: (Qt u*j)*(Qt u*j)<=(2*Kt u*Rt u)*(2*Kt u*Rt u)) by (replace ((Qt u*j)*(Qt u*j)) with (Qt u^2*(j*j)) by ring; apply Rmult_le_compat; try lra; [apply pow2_ge_0|apply Rlt_le; now apply Rmult_lt_0_compat]). lra. }
    apply (Rmult_le_reg_r (j*Rt u)). now apply Rmult_lt_0_compat. replace ((2/j*(2*Kt u)-2*Qt u/Rt u)*(j*Rt u)) with (2*(2*Kt u*Rt u-Qt u*j)) by (field; lra). lra. }
 pose proof (Rp t1 Ht1) as r1. set (e := Rt t1*exp (-(2/j*Cb+1))). assert (e0: 0<e) by (apply Rmult_lt_0_compat; [auto|apply exp_pos]). destruct (R0 e e0) as [d [d0 Hd]]. set (s := Rmin d (t1/2)). pose proof (Rmin_l d (t1/2)) as a1. pose proof (Rmin_r d (t1/2)) as a2. fold s in a1,a2. assert (s0: 0<s) by (apply Rmin_glb_lt; lra). pose proof (Hd s ltac:(lra)) as b. change (Rr (x s)) with (Rt s) in b. pose proof (Rp s ltac:(lra)) as rs.
 pose proof (L s ltac:(lra)) as l. pose proof (BS s t1 ltac:(lra) ltac:(lra)) as c. assert (l2: ln (Rt s)<=ln e) by (apply Choix30.ln_le; auto). unfold e in l2. rewrite ln_mult,ln_exp in l2 by (auto; apply exp_pos). assert (0<2/j) by (apply Rdiv_lt_0_compat; lra). assert (2/j*(S t1-S s)<=2/j*Cb) by (apply Rmult_le_compat_l; lra). lra. Qed.
(* le moment cinetique est nul *)
Definition Jq (a b:vec) := tr (fun e => mu e*(s1 e a*s2 e b-s2 e a*s1 e b))/Ms.
Definition jr (b:vec) : vec := fun i => match i with 0%nat => b 1%nat | 1%nat => -b 0%nat | 2%nat => b 3%nat | _ => -b 2%nat end.
Lemma Jq_D a b : Jq a b = Dq a (jr b). Proof. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. unfold Jq,Base30.Dq,tr,jr. cbn [s1 s2]. field. lra. Qed.
Lemma Kq_jr b : Kq (jr b) = Kq b. Proof. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. unfold Base30.Kq,tr,jr. cbn [s1 s2]. field. lra. Qed.
Lemma J_cs a b : Jq a b^2<=2*Kq b*Rr a. Proof. rewrite Jq_D,<- (Kq_jr b). apply cs_K. Qed.
Lemma dJ t : 0<t<=T0 -> is_derive (fun t => Jq (x t) (v t)) t 0.
Proof. intro Ht. destruct (N t Ht) as [D [D' P]]. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. apply (is_derive_ext (fun t => Dq (x t) (jr (v t)))). intro u. symmetry. apply Jq_D. evar_last. apply (dDq m1 m2 m3 M1 M2 M3 x (fun t => jr (v t)) (v t) (jr (ac (x t))) t); auto.
 { apply q4; cbn [jr]. exact (D' 1%nat ltac:(lia)). exact (is_derive_opp (V:=R_NormedModule) _ _ _ (D' 0%nat ltac:(lia))). exact (D' 3%nat ltac:(lia)). exact (is_derive_opp (V:=R_NormedModule) _ _ _ (D' 2%nat ltac:(lia))). }
 eqR. unfold Base30.Dq,tr,jr. cbn [s1 s2 acc Base30.mu]. unfold Base30.Ms in *. field. lra. Qed.
Theorem J_nul t : 0<t<=T0 -> Jq (x t) (v t) = 0.
Proof. intro Ht. apply NNPP. intro Nz. set (j := Jq (x t) (v t)) in *. assert (jp: 0<Rabs j) by now apply Rabs_pos_lt. apply (KR_petit (Rabs j) t jp Ht). intros s Hs. assert (E: Jq (x s) (v s) = j). { unfold j. apply Rle_antisym. - assert (0*(t-s)<=Jq (x t) (v t)-Jq (x s) (v s)); [|lra]. apply (accb (fun t => Jq (x t) (v t)) (fun _ => 0)). lra. intros; apply dJ; lra. intros; lra. - assert (Jq (x t) (v t)-Jq (x s) (v s)<=0*(t-s)); [|lra]. apply (Outil26.acc (fun t => Jq (x t) (v t)) (fun _ => 0)). lra. intros; apply dJ; lra. intros; lra. }
 pose proof (J_cs (x s) (v s)) as c. rewrite E in c. replace (Rabs j*Rabs j) with (j^2). exact c. rewrite <- Rabs_mult. rewrite Rabs_right. ring. apply Rle_ge. replace (j*j) with (j^2) by ring. apply pow2_ge_0. Qed.
End W.
End C.
