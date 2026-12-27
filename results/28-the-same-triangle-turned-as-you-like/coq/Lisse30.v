(* Un chemin derivable, sans collision, parcouru avec un temps t(u) de derivee lam > 0, est un concurrent de cout S(L)-S(0). *)
From Coq Require Import Reals Lra Lia Psatz Classical Ranalysis5. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30. Open Scope R_scope.
Lemma heine (f:R->R) a b : (forall x, a<=x<=b -> continuous f x) -> forall e, 0<e -> exists d, 0<d /\ forall x y, a<=x<=b -> a<=y<=b -> Rabs (x-y)<d -> Rabs (f x-f y)<e.
Proof. intros H e e0. destruct (@Heine_cor2 f a b) with (eps:=mkposreal e e0) as [d Hd]. intros x Hx. apply continuity_pt_filterlim. now apply H. exists d. split. apply cond_pos. exact Hd. Qed.
Lemma minpos (f:R->R) a b : a<=b -> (forall x, a<=x<=b -> continuous f x) -> (forall x, a<=x<=b -> 0<f x) -> exists m, 0<m /\ forall x, a<=x<=b -> m<=f x.
Proof. intros ab C P. destruct (continuity_ab_min f a b ab) as [c [Hc H]]. intros x Hx. apply continuity_pt_filterlim. now apply C. exists (f c). split; auto. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Cst := (Cst m1 m2 m3). Notation atteint := (atteint m1 m2 m3).
Variables dl h L : R. Variables p p' : R->nat->R. Variables lam t S : R->R.
Hypotheses (Hdl : 0<=dl) (Hh : 0<=h) (HL : 0<L).
Hypothesis Dp : forall u, 0<=u<=L -> forall i, (i<4)%nat -> is_derive (fun u => p u i) u (p' u i).
Hypothesis Cp : forall u, 0<=u<=L -> forall i, (i<10)%nat -> continuous (fun u => p u i) u.
Hypothesis Rp : forall u, 0<=u<=L -> rel (p u).
Hypothesis Lp : forall u, 0<=u<=L -> 0<lam u. Hypothesis Lc : forall u, 0<=u<=L -> continuous lam u.
Hypothesis Dt : forall u, 0<=u<=L -> is_derive t u (lam u).
Hypothesis DS : forall u, 0<=u<=L -> is_derive S u (Kq (p' u)/lam u+lam u*(W dl (p u)+h)).
Lemma Cw u : 0<=u<=L -> continuous (fun u => W dl (p u)) u.
Proof. intro Hu. eapply cont_d. apply (dW_ m1 m2 m3 dl p (p' u) u). intros i Hi. now apply Dp. apply rel_n. now apply Rp. Qed.
Lemma t_inc u v : 0<=u<=v -> v<=L -> t u<=t v. Proof. intros H K. assert (0*(v-u)<=t v-t u); [|lra]. apply (accb t lam); try lra. intros w Hw. apply Dt; lra. intros w Hw. apply Rlt_le,Lp. lra. Qed.
Lemma loc_ u u' e1 : 0<=u<=u' -> u'<=L -> (forall v, u<=v<=u' -> Rabs (W dl (p v)-W dl (p u))<=e1) -> Kq (dfr (p u) (p u'))<=(t u'-t u)*(S u'-S u+(t u'-t u)*(e1-(W dl (p u)+h))).
Proof. intros H H' E. set (w0 := W dl (p u)) in *. set (G := S u'-S u+(t u'-t u)*(e1-(w0+h))). set (a := t u'-t u). pose proof (Kq0 m1 m2 m3 M1 M2 M3 (dfr (p u) (p u'))) as K0. assert (a0: 0<=a) by (unfold a; pose proof (t_inc u u' H H'); lra).
 assert (T: forall th, 0<th -> Kq (dfr (p u) (p u'))<=(a+th)*G).
 { intros th th0. set (A := fun v => t v-t u+th). set (Psi := fun v => S v-S u+(t v-t u)*(e1-(w0+h))-Kq (dfr (p u) (p v))/A v).
   assert (A0: forall v, u<=v<=u' -> 0<A v) by (intros v Hv; unfold A; pose proof (t_inc u v ltac:(lra) ltac:(lra)); lra).
   assert (DA: forall v, u<=v<=u' -> is_derive A v (lam v)). { intros v Hv. unfold A. apply dpc. evar_last. apply (is_derive_minus t (fun _ => t u)). apply Dt; lra. apply dcst. unfold minus,plus,opp; simpl. eqR. ring. }
   assert (DP: forall v, u<=v<=u' -> is_derive Psi v ((Kq (p' v)/lam v+lam v*(W dl (p v)+h))+lam v*(e1-(w0+h))-(Dq (dfr (p u) (p v)) (p' v)*A v-Kq (dfr (p u) (p v))*lam v)/A v^2)).
   { intros v Hv. unfold Psi. apply (is_derive_minus (V:=R_NormedModule)). apply (is_derive_plus (V:=R_NormedModule)). evar_last. apply (is_derive_minus S (fun _ => S u)). apply DS; lra. apply dcst. unfold minus,plus,opp; simpl. eqR. ring.
     evar_last. apply (is_derive_mult (fun v => t v-t u) (fun _ => e1-(w0+h)) v (lam v) 0). evar_last. apply (is_derive_minus t (fun _ => t u)). apply Dt; lra. apply dcst. unfold minus,plus,opp; simpl. eqR. ring. apply dcst. intros; apply Rmult_comm. unfold plus,mult; simpl. eqR. ring.
     evar_last. apply (is_derive_div (fun v => Kq (dfr (p u) (p v))) A v). apply (dK_ m1 m2 m3 M1 M2 M3 (fun v => dfr (p u) (p v)) (p' v)). intros i Hi. unfold dfr. evar_last. apply (is_derive_minus (fun v => p v i) (fun _ => p u i)). apply Dp; auto; lra. apply dcst. unfold minus,plus,opp; simpl. eqR. ring. apply DA; auto. pose proof (A0 v Hv). lra. reflexivity. }
   assert (Q: 0*(u'-u)<=Psi u'-Psi u). { eapply accb. lra. exact DP. intros v Hv. cbv beta. pose proof (A0 v Hv) as av. pose proof (Lp v ltac:(lra)) as lv. set (Dl := dfr (p u) (p v)) in *. pose proof (Dq_am m1 m2 m3 M1 M2 M3 (A v/lam v) Dl (p' v) ltac:(now apply Rdiv_lt_0_compat)) as Am. pose proof (E v Hv) as Ev. apply Rabs_le_between in Ev.
     assert (X: 0<=lam v*(W dl (p v)-w0+e1)) by (apply Rmult_le_pos; lra). assert (Y: 0<=lam v/(A v)^2) by (apply Rlt_le,Rdiv_lt_0_compat; auto; nra). apply (Rmult_le_compat_l _ _ _ Y) in Am.
     replace (lam v/A v^2*(A v/lam v*Dq Dl (p' v))) with (Dq Dl (p' v)/A v) in Am by (field; lra). replace (lam v/A v^2*(Kq Dl+(A v/lam v)^2*Kq (p' v))) with (lam v*Kq Dl/A v^2+Kq (p' v)/lam v) in Am by (field; lra).
     replace ((Dq Dl (p' v)*A v-Kq Dl*lam v)/A v^2) with (Dq Dl (p' v)/A v-lam v*Kq Dl/A v^2) by (field; lra). lra. }
   assert (P0: Psi u = 0). { unfold Psi. rewrite (Kq_nul m1 m2 m3 M1 M2 M3 (dfr (p u) (p u))) by (intros i _; unfold dfr; ring). unfold A. field. lra. } assert (P1: 0<=Psi u') by lra. pose proof (A0 u' ltac:(lra)) as au. unfold Psi in P1. fold a in P1. fold G in P1. change (A u') with (a+th) in P1,au.
   apply (Rmult_le_reg_r (/(a+th))). now apply Rinv_0_lt_compat. replace ((a+th)*G*/(a+th)) with G by (field; lra). unfold Rdiv in P1. unfold G. fold a. lra. }
 assert (G0: 0<=G). { pose proof (T 1 ltac:(lra)) as T1. apply Rnot_lt_le. intro N. assert (0<(a+1)*(-G)) by (apply Rmult_lt_0_compat; lra). lra. } apply Rnot_lt_le. intro N. assert (N': a*G<Kq (dfr (p u) (p u'))) by exact N. set (g := Kq (dfr (p u) (p u'))-a*G). assert (g0: 0<g) by (unfold g; lra). pose proof (T (g/(2*(G+1))) ltac:(apply Rdiv_lt_0_compat; lra)) as T1.
 assert (g/(2*(G+1))*G<=g/2). { replace (g/2) with (g/(2*(G+1))*(G+1)) by (field; lra). apply Rmult_le_compat_l; [|lra]. apply Rlt_le,Rdiv_lt_0_compat; lra. } assert (Kq (dfr (p u) (p u')) = g+a*G) by (unfold g; ring). lra. Qed.
Theorem atteint_lisse : atteint dl h (p 0) (p L) (S L-S 0).
Proof. destruct (minpos lam 0 L ltac:(lra) Lc Lp) as [lm [lm0 Hlm]]. assert (St: forall u v, 0<=u<=v -> v<=L -> lm*(v-u)<=t v-t u) by (intros u v H K; apply (accb t lam); try lra; intros w Hw; [apply Dt|apply Hlm]; lra).
 assert (T00: 0<t L-t 0) by (pose proof (St 0 L ltac:(lra) ltac:(lra)); nra). set (T0 := t L-t 0) in *. exists T0. split; auto. intros eta e0.
 assert (S0: 0<=S L-S 0). { assert (0*(L-0)<=S L-S 0); [|lra]. eapply accb. lra. intros u Hu. now apply DS. intros u Hu. cbv beta. pose proof (Lp u Hu) as l0. pose proof (Kq0 m1 m2 m3 M1 M2 M3 (p' u)) as k0. destruct (W0 m1 m2 m3 M1 M2 M3 dl (p u) Hdl (rel_n _ (Rp u Hu)) 0%nat ltac:(lia)) as [A [B _]].
   apply Rplus_le_le_0_compat. apply Rmult_le_pos; auto. now apply Rlt_le,Rinv_0_lt_compat. apply Rmult_le_pos; lra. } set (C0 := S L-S 0) in *.
 set (e1 := eta/(4*T0)). assert (e10: 0<e1) by (apply Rdiv_lt_0_compat; lra). destruct (heine (fun u => W dl (p u)) 0 L Cw e1 e10) as [d1 [d10 H1]].
 assert (Mn: exists m, 0<m /\ forall u, 0<=u<=L -> forall e, (e<3)%nat -> m<=ns e (p u)).
 { assert (Q: forall e, (e<3)%nat -> exists m, 0<m /\ forall u, 0<=u<=L -> m<=ns e (p u)). { intros e He. apply minpos. lra. intros u Hu. destruct (dns p (p' u) e u (Dp u Hu)) as [A B]. eapply cont_d. apply (dnr _ _ u _ _ A B). now apply (rel_n _ (Rp u Hu) e). intros u Hu. now apply (rel_n _ (Rp u Hu)). }
   destruct (Q 0%nat ltac:(lia)) as [a [a0 Ha]]. destruct (Q 1%nat ltac:(lia)) as [b [b0 Hb]]. destruct (Q 2%nat ltac:(lia)) as [c [c0 Hc]]. exists (Rmin a (Rmin b c)). pose proof (Rmin_l a (Rmin b c)). pose proof (Rmin_r a (Rmin b c)). pose proof (Rmin_l b c). pose proof (Rmin_r b c). split. repeat apply Rmin_glb_lt; auto. intros u Hu. specialize (Ha u Hu). specialize (Hb u Hu). specialize (Hc u Hu). apply t3; lra. }
 destruct Mn as [m [m0 Hm]]. set (k := Rmin 1 (m/2)). assert (k0: 0<k) by (apply Rmin_glb_lt; lra). assert (k1: k<=1) by apply Rmin_l. assert (k2: k<=m/2) by apply Rmin_r.
 assert (Hl: exists d, 0<d /\ forall u v, 0<=u<=L -> 0<=v<=L -> Rabs (u-v)<d -> forall i, (i<10)%nat -> Rabs (p u i-p v i)<k).
 { assert (Q: forall n, (n<=10)%nat -> exists d, 0<d /\ forall u v, 0<=u<=L -> 0<=v<=L -> Rabs (u-v)<d -> forall i, (i<n)%nat -> Rabs (p u i-p v i)<k). { induction n as [|n IH]; intro Hn. exists 1. split. lra. intros; lia. destruct IH as [d [d0 Hd]]. lia. destruct (heine (fun u => p u n) 0 L (fun u Hu => Cp u Hu n ltac:(lia)) k k0) as [d' [d'0 Hd']]. exists (Rmin d d'). pose proof (Rmin_l d d'). pose proof (Rmin_r d d'). split. now apply Rmin_glb_lt. intros u v Hu Hv K i Hi. destruct (Nat.eq_dec i n) as [->|N]. apply Hd'; auto; lra. apply Hd; auto. lra. lia. } now apply Q. }
 destruct Hl as [d2 [d20 H2]]. set (dm := Rmin d1 d2). assert (dm0: 0<dm) by now apply Rmin_glb_lt. assert (dm1: dm<=d1) by apply Rmin_l. assert (dm2: dm<=d2) by apply Rmin_r.
 set (q := Rmin 1 (eta/(4*(C0+eta)))). assert (q0: 0<q) by (apply Rmin_glb_lt; [lra|apply Rdiv_lt_0_compat; lra]). assert (q1: q<=1) by apply Rmin_l. assert (q2: q*(C0+eta)<=eta/4). { assert (H: q<=eta/(4*(C0+eta))) by apply Rmin_r. apply (Rmult_le_compat_r (C0+eta)) in H; [|lra]. replace (eta/(4*(C0+eta))*(C0+eta)) with (eta/4) in H by (field; lra). exact H. }
 set (z := Rmin (q*T0/2) (lm*dm/4)). assert (z0: 0<z) by (apply Rmin_glb_lt; [|]; nra). assert (z1: z<=q*T0/2) by apply Rmin_l. assert (z2: z<=lm*dm/4) by apply Rmin_r. exists z. split; auto. intros tau n [tu0 tu1] B. apply Rabs_le_between in B. set (Tn := INR n*tau) in *. assert (Tn0: T0/2<=Tn) by nra.
 assert (n0: 0<INR n). { apply Rnot_le_lt. intro. unfold Tn in Tn0. nra. } set (sg := T0/INR n). assert (sg0: 0<sg) by now apply Rdiv_lt_0_compat. assert (nsg: INR n*sg = T0) by (unfold sg; field; lra). assert (sgz: sg<=2*tau). { apply (Rmult_le_reg_l (INR n)); auto. rewrite nsg. replace (INR n*(2*tau)) with (2*Tn) by (unfold Tn; ring). lra. }
 destruct (choix (fun j u => 0<=u<=L /\ t u = t 0+INR j*sg) n) as [U HU]. { intros j Hj. pose proof (le_INR _ _ Hj). pose proof (pos_INR j). destruct (f_interv_is_interv t 0 L (t 0+INR j*sg)) as [u [Hu E]]; auto. assert (INR j*sg<=INR n*sg) by (apply Rmult_le_compat_r; lra). assert (0<=INR j*sg) by nra. unfold T0 in nsg. lra. intros x Hx. apply continuity_pt_filterlim. eapply cont_d. now apply Dt. exists u. split; auto. }
 assert (Mo: forall j, (j<n)%nat -> U j<=U (Datatypes.S j) /\ U (Datatypes.S j)-U j<dm). { intros j Hj. destruct (HU j ltac:(lia)) as [A1 A2]. destruct (HU (Datatypes.S j) ltac:(lia)) as [B1 B2]. rewrite S_INR in B2. assert (E: t (U (Datatypes.S j))-t (U j) = sg) by (rewrite A2,B2; ring). assert (O: U j<=U (Datatypes.S j)) by (apply Rnot_lt_le; intro N; pose proof (t_inc (U (Datatypes.S j)) (U j) ltac:(lra) ltac:(lra)); lra). split; auto. pose proof (St (U j) (U (Datatypes.S j)) ltac:(lra) ltac:(lra)) as V. rewrite E in V. apply (Rmult_lt_reg_l lm); auto. nra. }
 assert (Bo: U 0%nat = 0 /\ U n = L). { destruct (HU 0%nat ltac:(lia)) as [A1 A2]. destruct (HU n ltac:(lia)) as [B1 B2]. simpl INR in A2. rewrite nsg in B2. split. pose proof (St 0 (U 0%nat) ltac:(lra) ltac:(lra)). nra. pose proof (St (U n) L ltac:(lra) ltac:(lra)). unfold T0 in B2. nra. } destruct Bo as [Bo0 Bo1].
 exists (fun j => p (U j)). split; [split|split; [|split]].
 - intros j Hj. apply Rp. now apply HU.
 - intros j e Hj He. destruct (Mo j Hj) as [A1 A2]. pose proof (proj1 (HU j ltac:(lia))) as I1. pose proof (proj1 (HU (Datatypes.S j) ltac:(lia))) as I2. assert (Q: forall i, (i<10)%nat -> Rabs (p (U j) i-p (U (Datatypes.S j)) i)<k) by (apply H2; auto; rewrite Rabs_left1 by lra; lra).
   pose proof (Q (4+2*e)%nat ltac:(lia)) as q3. pose proof (Q (5+2*e)%nat ltac:(lia)) as q4_. fold (l1 e (p (U j))) in q3. fold (l1 e (p (U (Datatypes.S j)))) in q3. fold (l2 e (p (U j))) in q4_. fold (l2 e (p (U (Datatypes.S j)))) in q4_. apply Rabs_lt_between in q3. apply Rabs_lt_between in q4_.
   assert (N: forall u, 0<=u<=L -> l1 e (p u)^2+l2 e (p u)^2 = ns e (p u)). { intros u Hu. destruct (Rp u Hu e He) as [R1 [R2 R3]]. pose proof (ns2 e (p u)) as K. rewrite <- R1,<- R2 in K. apply (Rsqr_inj); [nra|apply ns0|unfold Rsqr; nra]. }
   pose proof (N _ I1) as N1. pose proof (N _ I2) as N2. pose proof (Hm _ I1 e He) as h1. pose proof (Hm _ I2 e He) as h2. set (a1 := l1 e (p (U j))) in *. set (a2 := l2 e (p (U j))) in *. set (b1 := l1 e (p (U (Datatypes.S j)))) in *. set (b2 := l2 e (p (U (Datatypes.S j)))) in *.
   assert ((a1-b1)^2<=k) by nra. assert ((a2-b2)^2<=k) by nra. nra.
 - rewrite Bo0. intros i _. reflexivity.
 - rewrite Bo1. intros i _. reflexivity.
 - unfold Chaine30.Cst. apply Rle_trans with (som n (fun j => (1+q)*((S (U (Datatypes.S j))-S (U j))+e1*sg))).
   2:{ rewrite som_scal. assert (P: forall f k, som k (fun j => f j+e1*sg) = som k f+INR k*(e1*sg)) by (intros f k'; induction k' as [|k' IH]; [simpl; ring|rewrite S_INR; cbn [som]; rewrite IH; ring]). rewrite P,(som_tel n (fun j => S (U j))),Bo0,Bo1. fold C0. replace (INR n*(e1*sg)) with (e1*(INR n*sg)) by ring. rewrite nsg. replace (e1*T0) with (eta/4) by (unfold e1; field; lra). nra. }
   apply som_le. intros j Hj. destruct (Mo j Hj) as [A1 A2]. pose proof (HU j ltac:(lia)) as [I1 J1]. pose proof (HU (Datatypes.S j) ltac:(lia)) as [I2 J2]. rewrite S_INR in J2. assert (E: t (U (Datatypes.S j))-t (U j) = sg) by (rewrite J1,J2; ring).
   assert (Lo: Kq (dfr (p (U j)) (p (U (Datatypes.S j))))<=sg*(S (U (Datatypes.S j))-S (U j)+sg*(e1-(W dl (p (U j))+h)))). { rewrite <- E. apply loc_; try lra. intros v Hv. apply Rlt_le. apply H1; try lra. rewrite Rabs_right by lra. lra. }
   destruct (W0 m1 m2 m3 M1 M2 M3 dl (p (U j)) Hdl (rel_n _ (Rp _ I1)) 0%nat ltac:(lia)) as [w1 [w2 _]]. set (w := W dl (p (U j))) in *. set (K_ := Kq (dfr (p (U j)) (p (U (Datatypes.S j))))) in *. pose proof (Kq0 m1 m2 m3 M1 M2 M3 (dfr (p (U j)) (p (U (Datatypes.S j))))) as K0. fold K_ in K0. set (Ds := S (U (Datatypes.S j))-S (U j)) in *.
   assert (Lo': K_/sg+sg*(w+h)<=Ds+e1*sg). { apply (Rmult_le_reg_l sg); auto. replace (sg*(K_/sg+sg*(w+h))) with (K_+sg*sg*(w+h)) by (field; lra). nra. }
   assert (R1: K_/tau<=(1+q)*(K_/sg)). { apply (Rmult_le_reg_l (tau*sg)). now apply Rmult_lt_0_compat. replace (tau*sg*(K_/tau)) with (sg*K_) by (field; lra). replace (tau*sg*((1+q)*(K_/sg))) with ((1+q)*tau*K_) by (field; lra). apply Rmult_le_compat_r; auto. apply (Rmult_le_reg_l (INR n)); auto. rewrite nsg. replace (INR n*((1+q)*tau)) with ((1+q)*Tn) by (unfold Tn; ring). nra. }
   assert (R2: tau*(w+h)<=(1+q)*(sg*(w+h))). { rewrite <- Rmult_assoc. apply Rmult_le_compat_r. lra. apply (Rmult_le_reg_l (INR n)); auto. replace (INR n*((1+q)*sg)) with ((1+q)*(INR n*sg)) by ring. rewrite nsg. fold Tn. nra. }
   apply Rle_trans with ((1+q)*(K_/sg+sg*(w+h))). lra. apply Rmult_le_compat_l; lra. Qed.
End C.
