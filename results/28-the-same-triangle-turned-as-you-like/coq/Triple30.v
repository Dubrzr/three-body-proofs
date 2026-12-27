(* Pas de choc triple : si le triangle devenait trop petit, un autre chemin (suivre la moitie la moins chere en tournant, puis revenir sur ses pas) couterait moins. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Euler30 Exis30 Flot30 Conv30 Etat30 Rot30 Donnee30 Taille30. Open Scope R_scope.
Lemma ctm (f g:R->R) t : continuous f t -> continuous g t -> continuous (fun t => f t*g t) t. Proof. apply (continuous_mult (K:=R_AbsRing)). Qed.
Lemma ctp (f g:R->R) t : continuous f t -> continuous g t -> continuous (fun t => f t+g t) t. Proof. apply (continuous_plus (V:=R_NormedModule)). Qed.
Lemma ctn (f g:R->R) t : continuous f t -> continuous g t -> continuous (fun t => f t-g t) t. Proof. apply (continuous_minus (V:=R_NormedModule)). Qed.
Lemma cti (f:R->R) t : f t<>0 -> continuous f t -> continuous (fun t => /f t) t. Proof. intros N C. apply (continuous_comp f Rinv); auto. eapply cont_d. auto_derive; auto. Qed.
Lemma ctq (f:R->R) t : continuous f t -> continuous (fun t => sqrt (f t)) t. Proof. intro C. apply (continuous_comp f sqrt); auto. apply continuous_sqrt. Qed.
Lemma primAB (g:R->R) a b : a<b -> (forall t, a<=t<=b -> continuous g t) -> exists G, forall t, a<=t<=b -> is_derive G t (g t).
Proof. intros ab C. destruct (primL (fun u => g (a+u)) (b-a) ltac:(lra)) as [G DG]. { intros t Ht. apply (continuous_comp (fun u => a+u) g). eapply cont_d. auto_derive; auto. apply C. lra. } exists (fun t => G (t-a)). intros t Ht. pose proof (DG (t-a) ltac:(lra)) as D. cbv beta in D. replace (a+(t-a)) with t in D by ring. evar_last. apply (is_derive_comp G (fun t => t-a)). exact D. auto_derive; auto. unfold scal; simpl; unfold mult; simpl. eqR. ring. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation atteint := (atteint m1 m2 m3). Notation mv := (mv m1 m2 m3). Notation Uu := (Uu m1 m2 m3). Notation Dl := (Dl m1 m2 m3). Notation Rr := (Rr m1 m2 m3). Notation Pp := (Pp m1 m2 m3). Notation Kk := (Kk m1 m2 m3). Notation u0 := (u0 m1 m2 m3). Notation Mi := (Mi m1 m2 m3).
Lemma atteint_ab dl h a b (p p':R->vec) (lam G G':R->R) : 0<=dl -> 0<=h -> a<b -> (forall u, a<=u<=b -> forall i, (i<4)%nat -> is_derive (fun u => p u i) u (p' u i)) -> (forall u, a<=u<=b -> forall i, (i<4)%nat -> continuous (fun u => p' u i) u) -> (forall u, a<=u<=b -> forall i, (i<10)%nat -> continuous (fun u => p u i) u) -> (forall u, a<=u<=b -> rel (p u)) ->
 (forall u, a<=u<=b -> 0<lam u) -> (forall u, a<=u<=b -> continuous lam u) -> (forall u, a<=u<=b -> is_derive G u (G' u)) -> (forall u, a<=u<=b -> Kq (p' u)/lam u+lam u*(W dl (p u)+h)<=G' u) -> atteint dl h (p a) (p b) (G b-G a).
Proof. intros H0 Hh ab Dp Cp' Cp Rp Lp Lc DG HG. assert (Sh: forall (g:R->R) t l, is_derive g (a+t) l -> is_derive (fun t => g (a+t)) t l). { intros g t l D. evar_last. apply (is_derive_comp g (fun t => a+t)). exact D. auto_derive; auto. unfold scal; simpl; unfold mult; simpl. eqR. ring. } assert (Shc: forall (g:R->R) t, continuous g (a+t) -> continuous (fun t => g (a+t)) t). { intros g t D. apply (continuous_comp (fun t => a+t) g); auto. eapply cont_d. auto_derive; auto. }
 pose proof (atteint_maj m1 m2 m3 M1 M2 M3 dl h (b-a) (fun u => p (a+u)) (fun u => p' (a+u)) (fun u => lam (a+u)) (fun u => G (a+u)) (fun u => G' (a+u)) H0 Hh ltac:(lra)) as Q. cbv beta in Q. replace (a+(b-a)) with b in Q by ring. rewrite Rplus_0_r in Q. apply Q; intros u Hu; intros; try (apply Rp; lra); try (apply Lp; lra); try (apply HG; lra).
 - apply (Sh (fun u => p u i)). apply Dp; auto. lra. - apply (Shc (fun u => p' u i)). apply Cp'; auto. lra. - apply (Shc (fun u => p u i)). apply Cp; auto. lra. - apply Shc. apply Lc. lra. - apply Sh. apply DG. lra. Qed.
Lemma atteint_rot dl h a X Y c : atteint dl h X Y c -> atteint dl h (rot a X) (rot a Y) c.
Proof. intros [T0 [t0 K]]. exists T0. split; auto. intros eta e0. destruct (K eta e0) as [z [z0 Kz]]. exists z. split; auto. intros tau n A B. destruct (Kz tau n A B) as [Z [[C1 C2] [H2 [H3 H4]]]]. exists (fun j => rot a (Z j)). split; [split|split; [|split]].
 - intros j Hj. apply rot_rel. now apply C1.
 - intros j e Hj He. destruct (rot_l e a (Z j) He) as [-> ->]. destruct (rot_l e a (Z (S j)) He) as [-> ->]. pose proof (C2 j e Hj He) as P. pose proof (cs1 (a/2)) as Q. match goal with |- 0 <= ?x => replace x with ((cos (a/2)*cos (a/2)+sin (a/2)*sin (a/2))*(l1 e (Z j)*l1 e (Z (S j))+l2 e (Z j)*l2 e (Z (S j)))) by ring end. rewrite Q. lra.
 - now apply rot_ext. - now apply rot_ext.
 - eapply Rle_trans; [|exact H4]. right. unfold Chaine30.Cst. apply som_ext. intros j Hj. rewrite W_rot. f_equal. f_equal. rewrite <- (Kq_rot m1 m2 m3 a (dfr (Z j) (Z (S j)))). apply Kq_ext. intros i Hi. revert i Hi. apply q4; unfold dfr; cbn [rot]; ring. Qed.
Section M.
Variables (z1:vec) (Th n dl:R) (f:R->vec) (A B T:R) (S:R->R). Hypotheses (R1 : rel z1) (Hn : 1<=n) (Hd : 0<dl<=1) (H : Mi z1 Th n dl f A B T S).
Notation h := (Kq z1).
Variables (ts:R) (E:R->R) (ep:R). Hypotheses (Hts : 0<ts<T) (Pts : Pp (f ts) = 0) (DE : forall t, 0<=t<=T -> is_derive E t (Dl dl (f t))) (Eep : E T-E 0<=ep).
Notation Cc := (Cc S ts). Notation La := (La m1 m2 m3 f).
Section F.
Variables t1 tm ka C0 e1 pl ls w sg : R.
Hypotheses (T1 : 0<t1<tm) (T2 : tm<ts) (ka0 : 0<ka) (PC : forall t, t1<=t<=tm -> Pp (f t)<=ka*Cc t) (E1 : 0<e1<PI/4) (C01 : C0 = Cc t1*sin e1) (C02 : C0 = Cc tm*cos e1)
 (pl0 : 0<pl) (PL : forall t, t1<=t<=tm -> pl<=Pp (f t)) (LS : cos e1/sin e1*(2*(La t1-La tm)+2*ep/pl)<=ls) (w0 : 0<w) (WW : w<=(PI/2-2*e1)/ka-ls) (SG : sg*sg = 1) (TH : Th/2 = sg*w) (CH : S ts-S 0<=S T-S ts).
Lemma rgf t : t1<=t<=tm -> A<t<B. Proof. pose proof (ABT m1 m2 m3 z1 Th n dl f A B T S H). lra. Qed.
Lemma cse : 0<sin e1 /\ 0<cos e1<1. Proof. pose proof PI_RGT_0. split. apply sin_gt_0; lra. split. apply cos_gt_0; lra. rewrite <- cos_0. apply cos_decreasing_1; lra. Qed.
Lemma cCc t : t1<=t<=tm -> 0<Cc tm /\ Cc tm<=Cc t<=Cc t1.
Proof. intro Ht. pose proof (C_pos m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S R1 Hd H ts Hts tm ltac:(lra)) as c0. pose proof (C_dec m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S Hd H ts t1 t ltac:(lra) ltac:(lra)) as c1. pose proof (C_dec m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S Hd H ts t tm ltac:(lra) ltac:(lra)) as c2. pose proof (hp m1 m2 m3 M1 M2 M3 z1 R1). assert (0<=2*h*(t-t1)) by (apply pm3'; lra). assert (0<=2*h*(tm-t)) by (apply pm3'; lra). lra. Qed.
Definition q t := sqrt (Cc t*Cc t-C0*C0).
Lemma q_f t : t1<=t<=tm -> 0<C0 /\ C0<Cc t /\ Cc tm*sin e1<=q t /\ 0<q t /\ q t*q t = Cc t*Cc t-C0*C0.
Proof. intro Ht. destruct (cCc t Ht) as [c0 [c1 c2]]. destruct cse as [s0 [k0 k1]]. assert (C0p: 0<C0) by (rewrite C02; now apply Rmult_lt_0_compat). assert (C0m: C0<Cc tm) by (rewrite C02; rewrite <- (Rmult_1_r (Cc tm)) at 2; now apply Rmult_lt_compat_l). split; auto. split. lra. pose proof (cs1 e1) as cs.
 assert (Q: (Cc tm*sin e1)*(Cc tm*sin e1)<=Cc t*Cc t-C0*C0). { rewrite C02. replace ((Cc tm*sin e1)*(Cc tm*sin e1)) with (Cc tm*Cc tm*(sin e1*sin e1)) by ring. replace (sin e1*sin e1) with (1-cos e1*cos e1) by lra. assert (Cc tm*Cc tm<=Cc t*Cc t) by (apply Rmult_le_compat; lra). lra. }
 assert (sp: 0<Cc tm*sin e1) by now apply Rmult_lt_0_compat. assert (L: Cc tm*sin e1<=q t) by (unfold q; rewrite <- (sqrt_square (Cc tm*sin e1)) by lra; now apply sqrt_le_1_alt). split; auto. split. lra. apply sqrt_sqrt. assert (0<(Cc tm*sin e1)*(Cc tm*sin e1)) by now apply Rmult_lt_0_compat. lra. Qed.
Lemma dCc t : t1<=t<=tm -> is_derive Cc t (-(2*Kk (f t))). Proof. intro Ht. evar_last. unfold Taille30.Cc. apply dmo. apply dcst. apply (dSs m1 m2 m3 z1 Th n dl f A B T S H t (rgf t Ht)). ring. Qed.
Lemma dq t : t1<=t<=tm -> is_derive q t (-(2*Kk (f t)*Cc t/q t)).
Proof. intro Ht. destruct (q_f t Ht) as [a [b [c [d e]]]]. unfold q at 1. evar_last. apply dsq. apply dmo. apply dpr; now apply dCc. apply (dcst (C0*C0)). rewrite <- e. now apply Rmult_lt_0_compat. eqR. cbv beta. change (sqrt (Cc t*Cc t-C0*C0)) with (q t). field. lra. Qed.
Definition g t := C0/(ka*Cc t*q t).
Lemma dang t : t1<=t<=tm -> is_derive (fun t => atan (q t*/C0)) t (-(2*Kk (f t)*(ka*g t))).
Proof. intro Ht. destruct (q_f t Ht) as [a [b [c [d e]]]]. evar_last. apply dat. apply dpr. now apply dq. apply dcst. unfold g. assert (N: 1+(q t*/C0)^2 = Cc t*Cc t/(C0*C0)). { replace ((q t*/C0)^2) with (q t*q t/(C0*C0)) by (field; lra). rewrite e. field. lra. } rewrite N. field. repeat split; lra. Qed.
Lemma ang1 : atan (q t1*/C0) = PI/2-e1.
Proof. destruct (cCc t1 ltac:(lra)) as [c0 [c1 c2]]. destruct cse as [s0 [k0 k1]]. pose proof (cs1 e1) as cs. assert (Q: q t1 = Cc t1*cos e1). { unfold q. rewrite C01. replace (Cc t1*Cc t1-Cc t1*sin e1*(Cc t1*sin e1)) with ((Cc t1*cos e1)*(Cc t1*cos e1)). apply sqrt_square. apply Rmult_le_pos; lra. replace ((Cc t1*cos e1)*(Cc t1*cos e1)) with (Cc t1*Cc t1*(cos e1*cos e1)) by ring. replace (cos e1*cos e1) with (1-sin e1*sin e1) by lra. ring. }
 rewrite Q,C01. replace (Cc t1*cos e1*/(Cc t1*sin e1)) with (tan (PI/2-e1)). apply atan_tan. lra. unfold tan. rewrite sin_shift,cos_shift. field. split; lra. Qed.
Lemma angm : atan (q tm*/C0) = e1.
Proof. destruct (cCc tm ltac:(lra)) as [c0 [c1 c2]]. destruct cse as [s0 [k0 k1]]. pose proof (cs1 e1) as cs. assert (Q: q tm = Cc tm*sin e1). { unfold q. rewrite C02. replace (Cc tm*Cc tm-Cc tm*cos e1*(Cc tm*cos e1)) with ((Cc tm*sin e1)*(Cc tm*sin e1)). apply sqrt_square. apply Rmult_le_pos; lra. replace ((Cc tm*sin e1)*(Cc tm*sin e1)) with (Cc tm*Cc tm*(sin e1*sin e1)) by ring. replace (sin e1*sin e1) with (1-cos e1*cos e1) by lra. ring. }
 rewrite Q,C02. replace (Cc tm*sin e1*/(Cc tm*cos e1)) with (tan e1) by (unfold tan; field; split; lra). apply atan_tan. lra. Qed.
Definition nu0 t := g t*(Pp (f t)*Pp (f t)*/Rr (f t)).
Lemma cont_ t : t1<=t<=tm -> continuous Cc t /\ continuous q t /\ continuous g t /\ continuous nu0 t /\ continuous (fun t => Rr (f t)) t /\ continuous (fun t => Kk (f t)) t.
Proof. intro Ht. pose proof (rgf t Ht) as r. destruct (q_f t Ht) as [a [b [c [d e]]]]. pose proof (cont_d _ _ _ (dCc t Ht)) as C1. pose proof (cont_d _ _ _ (dq t Ht)) as C2. pose proof (cont_d _ _ _ (dPp m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S H t r)) as C3. pose proof (cont_d _ _ _ (dRr m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S H t r)) as C4.
 pose proof (Rr0 m1 m2 m3 M1 M2 M3 _ (relf m1 m2 m3 z1 Th n dl f A B T S H t r)) as r0. assert (C5: continuous (fun t => Kk (f t)) t) by (eapply cont_d; apply (mv_K m1 m2 m3 dl M1 M2 M3 f A B t (proj1 H) r)). assert (Cg: continuous g t). { unfold g. apply ctm. apply continuous_const. apply cti. apply Rmult_integral_contrapositive. split; [|lra]. apply Rmult_integral_contrapositive. split; lra. apply ctm; auto. apply ctm; auto. apply continuous_const. }
 repeat (split; auto). unfold nu0. apply ctm; auto. apply ctm. now apply ctm. apply cti; auto. lra. Qed.
Lemma gP t : t1<=t<=tm -> 0<g t /\ g t*Pp (f t)<=C0/q t /\ C0/q t<=cos e1/sin e1.
Proof. intro Ht. destruct (q_f t Ht) as [a [b [c [d e]]]]. destruct (cCc t Ht) as [c0 [c1 c2]]. destruct cse as [s0 [k0 k1]]. pose proof (PC t Ht) as pc. pose proof (PL t Ht) as pl_. split; [|split].
 - unfold g. apply Rdiv_lt_0_compat; auto. repeat apply Rmult_lt_0_compat; lra.
 - unfold g. apply (Rmult_le_reg_r (ka*Cc t*q t)). repeat apply Rmult_lt_0_compat; lra. replace (C0/(ka*Cc t*q t)*Pp (f t)*(ka*Cc t*q t)) with (C0*Pp (f t)) by (field; repeat split; lra). replace (C0/q t*(ka*Cc t*q t)) with (C0*(ka*Cc t)) by (field; lra). apply Rmult_le_compat_l; lra.
 - apply (Rmult_le_reg_r (q t*sin e1)). now apply Rmult_lt_0_compat. replace (C0/q t*(q t*sin e1)) with (C0*sin e1) by (field; lra). replace (cos e1/sin e1*(q t*sin e1)) with (q t*cos e1) by (field; lra). rewrite C02. replace (Cc tm*cos e1*sin e1) with (Cc tm*sin e1*cos e1) by ring. apply Rmult_le_compat_r; lra. Qed.
Theorem fenetre : False.
Proof. pose proof (ABT m1 m2 m3 z1 Th n dl f A B T S H) as AB. destruct cse as [s0 [k0 k1]]. pose proof (hp m1 m2 m3 M1 M2 M3 z1 R1) as h0. destruct (primAB nu0 t1 tm ltac:(lra)) as [X0 DX]. { intros t Ht. now apply cont_. }
 set (ct := cos e1/sin e1). assert (ct0: 0<ct) by now apply Rdiv_lt_0_compat. set (om := X0 tm-X0 t1).
 (* l'angle obtenu *)
 assert (Om: w<=om).
 { assert (Q: (-/ka*atan (q tm*/C0)-X0 tm-ct*(-2*La tm+2/pl*E tm))-(-/ka*atan (q t1*/C0)-X0 t1-ct*(-2*La t1+2/pl*E t1))<=0*(tm-t1)).
   { apply (Outil26.acc (fun t => -/ka*atan (q t*/C0)-X0 t-ct*(-2*La t+2/pl*E t)) (fun t => -/ka*(-(2*Kk (f t)*(ka*g t)))-nu0 t-ct*(-2*(-(Uu (f t)+2*h)/Pp (f t)-/4*(-(2*Pp (f t))/Rr (f t)))+2/pl*Dl dl (f t)))). lra.
     - intros t Ht. apply dmo. apply dmo. apply dsc. now apply dang. now apply DX. apply dsc. apply dso. apply dsc. apply (dLa m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S R1 H ts Hts Pts). lra. apply dsc. apply DE. lra.
     - intros t Ht. cbv beta. destruct (gP t Ht) as [g0 [g1 g2]]. pose proof (PL t Ht) as p1. pose proof (cro m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S R1 H ts Hts Pts t ltac:(lra)) as [b0 b1]. pose proof (D0 m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S Hd H t (rgf t Ht)) as d0. pose proof (Rr0 m1 m2 m3 M1 M2 M3 _ (relf m1 m2 m3 z1 Th n dl f A B T S H t (rgf t Ht))) as r0.
       set (p := Pp (f t)) in *. set (r := Rr (f t)) in *. set (k := Kk (f t)) in *. set (d := Dl dl (f t)) in *. set (L' := -(Uu (f t)+2*h)/p-/4*(-(2*p)/r)) in *. set (br := (2*k-p^2/r)/p) in *. assert (E3: -/ka*(-(2*k*(ka*g t)))-nu0 t = g t*p*br) by (unfold nu0,br; fold p; fold r; field; repeat split; lra). rewrite E3.
       assert (dp: d/p<=/pl*d). { unfold Rdiv. rewrite (Rmult_comm d). apply Rmult_le_compat_r; auto. now apply Rinv_le_contravar. } assert (I: g t*p*br<=ct*br) by (apply Rmult_le_compat_r; auto; unfold ct; lra). assert (I2: ct*br<=ct*(-2*L'+2/pl*d)) by (apply Rmult_le_compat_l; [lra|unfold Rdiv at 1; lra]). lra. }
   rewrite ang1,angm in Q. pose proof (E_mono m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S Hd H E ep DE Eep t1 tm ltac:(lra) ltac:(lra)) as Em. assert (J: ct*(2/pl*(E tm-E t1))<=ct*(2*ep/pl)). { apply Rmult_le_compat_l. lra. replace (2*ep/pl) with (2/pl*ep) by (field; lra). apply Rmult_le_compat_l. apply Rlt_le,Rdiv_lt_0_compat; lra. lra. } fold ct in LS. replace ((PI/2-2*e1)/ka) with (/ka*(PI/2-e1)-/ka*e1) in WW by (field; lra). unfold om. lra. }
 set (th := w/om). assert (th0: 0<th) by (apply Rdiv_lt_0_compat; lra). assert (th1: th<=1). { unfold th. apply (Rmult_le_reg_r om). lra. replace (w/om*om) with w by (field; lra). lra. }
 set (ch := fun t => sg*th*(X0 t-X0 t1)). set (nu := fun t => sg*th*nu0 t). assert (Dch: forall t, t1<=t<=tm -> is_derive ch t (nu t)). { intros t Ht. unfold ch,nu. evar_last. apply (dsc (sg*th) (fun t => X0 t-X0 t1)). apply dmo. now apply DX. apply dcst. ring. }
 assert (ch1: ch t1 = 0) by (unfold ch; ring). assert (chm: ch tm = Th/2) by (unfold ch; fold om; rewrite TH; unfold th; field; lra).
 set (lam := fun t => sqrt (1+Rr (f t)*(nu t*nu t)*/(2*Kk (f t)))). assert (Kp: forall t, t1<=t<=tm -> 0<Kk (f t)). { intros t Ht. rewrite (eK m1 m2 m3 z1 Th n dl f A B T S H t (rgf t Ht)). pose proof (U0 m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S H t (rgf t Ht)). pose proof (D0 m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S Hd H t (rgf t Ht)). lra. }
 assert (Rp: forall t, t1<=t<=tm -> 0<Rr (f t)) by (intros t Ht; apply Rr0; auto; apply (relf m1 m2 m3 z1 Th n dl f A B T S H t (rgf t Ht))).
 assert (L2: forall t, t1<=t<=tm -> 1<=lam t /\ lam t*lam t = 1+Rr (f t)*(nu t*nu t)*/(2*Kk (f t)) /\ lam t<=Cc t/q t).
 { intros t Ht. pose proof (Kp t Ht) as kp. pose proof (Rp t Ht) as rp. assert (n2: 0<=nu t*nu t) by nra. assert (i0: 0</(2*Kk (f t))) by (apply Rinv_0_lt_compat; lra). assert (a0: 0<=Rr (f t)*(nu t*nu t)*/(2*Kk (f t))) by (apply Rmult_le_pos; [apply Rmult_le_pos; lra|lra]). split; [|split].
   - unfold lam. rewrite <- sqrt_1 at 1. apply sqrt_le_1_alt. lra.
   - apply sqrt_sqrt. lra.
   - destruct (gP t Ht) as [g0 [g1 _]]. destruct (q_f t Ht) as [a [b [c [d e]]]]. pose proof (PL t Ht) as p1. assert (cq0: 0<=Cc t/q t) by (apply Rlt_le,Rdiv_lt_0_compat; lra). unfold lam. rewrite <- (sqrt_square (Cc t/q t)) by auto. apply sqrt_le_1_alt. replace (Cc t/q t*(Cc t/q t)) with ((Cc t*Cc t)/(q t*q t)) by (field; lra). replace (Cc t*Cc t) with (q t*q t+C0*C0) by lra. replace ((q t*q t+C0*C0)/(q t*q t)) with (1+(C0/q t)*(C0/q t)) by (field; lra). apply Rplus_le_compat_l.
     assert (N: nu t*nu t<=nu0 t*nu0 t). { unfold nu. replace (sg*th*nu0 t*(sg*th*nu0 t)) with ((sg*sg)*(th*th)*(nu0 t*nu0 t)) by ring. rewrite SG,Rmult_1_l. rewrite <- (Rmult_1_l (nu0 t*nu0 t)) at 2. apply Rmult_le_compat_r. nra. nra. }
     apply Rle_trans with (Rr (f t)*(nu0 t*nu0 t)*/(2*Kk (f t))). apply Rmult_le_compat_r. lra. apply Rmult_le_compat_l; lra. pose proof (csP m1 m2 m3 M1 M2 M3 f t) as cs. set (p := Pp (f t)) in *. set (r := Rr (f t)) in *. set (k := Kk (f t)) in *. unfold nu0. fold p. fold r. replace (r*(g t*(p*p*/r)*(g t*(p*p*/r)))*/(2*k)) with ((g t*p)*(g t*p)*(p^2/(2*k*r))) by (field; split; lra).
     assert (I1: p^2/(2*k*r)<=1). { assert (0<2*k*r) by (apply pm3; lra). apply (Rmult_le_reg_r (2*k*r)); auto. replace (p^2/(2*k*r)*(2*k*r)) with (p^2) by (field; split; lra). lra. } assert (I0: 0<=p^2/(2*k*r)) by (apply Rmult_le_pos; [apply pow2_ge_0|apply Rlt_le,Rinv_0_lt_compat; apply pm3; lra]). assert (gp0: 0<=g t*p) by (apply Rmult_le_pos; lra). assert (gg: (g t*p)*(g t*p)<=C0/q t*(C0/q t)) by (apply Rmult_le_compat; lra). assert (0<=(g t*p)*(g t*p)) by nra. rewrite <- (Rmult_1_r (C0/q t*(C0/q t))). apply Rmult_le_compat; auto. }
 set (J := fun t => Dq (vt (f t)) (Jx (f t))). assert (CJ: forall t, t1<=t<=tm -> continuous J t). { intros t Ht. unfold J. eapply cont_d. apply (dDq m1 m2 m3 M1 M2 M3 (fun t => vt (f t)) (fun t => Jx (f t)) (acc m1 m2 m3 dl (f t)) (Jx (vt (f t)))). intros i Hi. apply (mv_v m1 m2 m3 dl f A B (proj1 H)); auto. now apply rgf. pose proof (fun i Hi => mv_x m1 m2 m3 dl f A B (proj1 H) t i (rgf t Ht) Hi) as Dx. apply q4; cbn [Jx]; [apply (is_derive_opp (fun t => f t 1%nat)); apply Dx; lia|apply Dx; lia|apply (is_derive_opp (fun t => f t 3%nat)); apply Dx; lia|apply Dx; lia]. }
 assert (Cnu: forall t, t1<=t<=tm -> continuous nu t) by (intros t Ht; unfold nu; apply ctm; [apply continuous_const|now apply cont_]).
 assert (Cl: forall t, t1<=t<=tm -> continuous lam t). { intros t Ht. unfold lam. destruct (cont_ t Ht) as [_ [_ [_ [_ [c5 c6]]]]]. pose proof (Kp t Ht). apply ctq. apply ctp. apply continuous_const. apply ctm. apply ctm; auto. apply ctm; auto. apply cti. lra. apply ctm; auto. apply continuous_const. }
 destruct (primAB (fun t => nu t*J t*/lam t) t1 tm ltac:(lra)) as [HH DH]. { intros t Ht. apply ctm. apply ctm; auto. apply cti; auto. destruct (L2 t Ht). lra. }
 assert (Cvt: forall t i, t1<=t<=tm -> (i<4)%nat -> continuous (fun t => vt (f t) i) t) by (intros t i Ht Hi; apply (mv_c m1 m2 m3 dl f A B (proj1 H) t (10+i)%nat (rgf t Ht)); lia).
 assert (Cft: forall t i, t1<=t<=tm -> (i<10)%nat -> continuous (fun t => f t i) t) by (intros t i Ht Hi; apply (mv_c m1 m2 m3 dl f A B (proj1 H) t i (rgf t Ht)); lia).
 assert (En: forall t, t1<=t<=tm -> W dl (f t)+h = Kk (f t)) by (intros t Ht; destruct H as [_ [_ [_ [_ [e _]]]]]; unfold Taille30.Kk; rewrite e; auto; now apply rgf).
 (* les deux passages en tournant *)
 assert (Pass: forall (a:R->R) (s:R), s*s = 1 -> (forall t, t1<=t<=tm -> is_derive a t (s*nu t)) -> atteint dl h (rot (a t1) (f t1)) (rot (a tm) (f tm)) ((s*HH tm-q tm)-(s*HH t1-q t1))).
 { intros a s ss Da. apply (atteint_ab dl h t1 tm (fun t => rot (a t) (f t)) (fun t => tourne (a t) (s*nu t) (f t) (vt (f t))) lam (fun t => s*HH t-q t) (fun t => s*(nu t*J t*/lam t)- -(2*Kk (f t)*Cc t/q t))); try lra.
   - intros t Ht. apply tourne_d. now apply Da. intros i Hi. apply (mv_x m1 m2 m3 dl f A B (proj1 H)); auto. now apply rgf.
   - intros t Ht. apply (tourne_c a (fun t => s*nu t) f (fun t => vt (f t))). eapply cont_d. now apply Da. apply ctm; auto. apply continuous_const. intros i Hi. apply Cft; auto. lia. intros i Hi. now apply Cvt.
   - intros t Ht. apply rot_c. eapply cont_d. now apply Da. intros; now apply Cft.
   - intros t Ht. apply rot_rel. apply (relf m1 m2 m3 z1 Th n dl f A B T S H). now apply rgf.
   - intros t Ht. destruct (L2 t Ht). lra. - exact Cl.
   - intros t Ht. apply dmo. apply dsc. now apply DH. now apply dq.
   - intros t Ht. rewrite Kq_tourne,W_rot by auto. rewrite En by auto. fold (Kk (f t)). fold (J t). destruct (L2 t Ht) as [l1_ [l2_ l3_]]. pose proof (Kp t Ht) as kp. pose proof (Rp t Ht) as rp. destruct (q_f t Ht) as [_ [_ [_ [qp _]]]]. assert (Kr: Kq (f t) = Rr (f t)/2) by (unfold Taille30.Rr; field). rewrite Kr.
     assert (X: Kk (f t)+(s*nu t)^2*(Rr (f t)/2) = Kk (f t)*(lam t*lam t)). { rewrite l2_. replace ((s*nu t)^2) with ((s*s)*(nu t*nu t)) by ring. rewrite ss. field. lra. }
     replace ((Kk (f t)+s*nu t*J t+(s*nu t)^2*(Rr (f t)/2))/lam t) with ((Kk (f t)+(s*nu t)^2*(Rr (f t)/2))/lam t+s*(nu t*J t*/lam t)) by (field; lra). rewrite X. replace (Kk (f t)*(lam t*lam t)/lam t) with (Kk (f t)*lam t) by (field; lra). assert (2*Kk (f t)*lam t<=2*Kk (f t)*Cc t/q t). { replace (2*Kk (f t)*Cc t/q t) with (2*Kk (f t)*(Cc t/q t)) by (unfold Rdiv; ring). apply Rmult_le_compat_l; [lra|exact l3_]. } lra. }
 pose proof (Pass ch 1 ltac:(ring) ltac:(intros t Ht; rewrite Rmult_1_l; now apply Dch)) as A2. pose proof (Pass (fun t => Th-ch t) (-1) ltac:(ring) ltac:(intros t Ht; evar_last; [apply dmo; [apply dcst|now apply Dch]|ring])) as A3. cbv beta in A3. rewrite ch1,chm in A2,A3. replace (Th-Th/2) with (Th/2) in A3 by field. rewrite Rminus_0_r in A3.
 assert (Rf: forall t, 0<=t<=T -> rel (f t)) by (intros t Ht; apply (relf m1 m2 m3 z1 Th n dl f A B T S H); lra).
 pose proof (morceau m1 m2 m3 M1 M2 M3 z1 Th n dl f A B T S R1 H dl 0 t1 S ltac:(lra) ltac:(lra) ltac:(lra) ltac:(intros t Ht; destruct H as [_ [_ [_ [_ [e [ds _]]]]]]; rewrite <- e by lra; replace (Kq (vt (f t))+Kq (vt (f t))) with (2*Kq (vt (f t))) by ring; apply ds; lra)) as A1.
 pose proof (atteint_rot dl h Th _ _ _ A1) as A4. apply (atteint_rev m1 m2 m3 M1 M2 M3) in A4; [|lra|apply rot_rel,Rf; lra]. apply (atteint_rev m1 m2 m3 M1 M2 M3) in A3; [|lra|apply rot_rel,Rf; lra].
 apply (atteint_ext _ _ _ dl h _ _ _ _ _ (rot_0 _) (fun i _ => eq_refl)) in A2. pose proof (atteint_tr m1 m2 m3 dl h _ _ _ _ _ A1 (atteint_tr m1 m2 m3 dl h _ _ _ _ _ A2 (atteint_tr m1 m2 m3 dl h _ _ _ _ _ A3 A4))) as Fin.
 pose proof H as [_ [_ [E0 [_ [_ [_ Mn]]]]]]. apply (atteint_ext _ _ _ dl h _ _ _ _ _ E0 (rot_ext Th _ _ E0)) in Fin. apply Mn in Fin. destruct (q_f t1 ltac:(lra)) as [a1 [a2 [a3 [a4 a5]]]]. destruct (q_f tm ltac:(lra)) as [b1 [b2 [b3 [b4 b5]]]]. assert (Ct1: Cc t1 = S ts-S t1) by reflexivity. assert (q t1<Cc t1) by nra. lra. Qed.
End F.
End M.
End C.
