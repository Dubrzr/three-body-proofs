(* Le mouvement des trois corps (avec la petite force forte dl), accompagne d'une racine complexe de chaque cote, comme solution d'une equation polynomiale. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot Topo1 Vis Outil26 Base30 Chaine30 Prog30. Import ListNotations. Open Scope R_scope.
Notation vec := (nat->R).
Definition oq i := nth i o30 0%nat.
Lemma ok30 : okpb 21 p30 = true /\ length o30 = 21%nat /\ forallb (fun o => Nat.ltb o (length p30+21)) o30 = true /\ forallb puro p30 = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma Op30 : okp 21 p30. Proof. apply okpb_ok,ok30. Qed.
Lemma Oo30 i : (i<21)%nat -> (oq i<length p30+21)%nat. Proof. intro Hi. destruct ok30 as [_ [Lo [Oo _]]]. rewrite forallb_forall in Oo. apply Nat.ltb_lt,Oo,nth_In. lia. Qed.
Lemma Pu30 : forallb puro p30 = true. Proof. apply ok30. Qed.
Notation ch30 := (ch p30 oq). Notation sv30 := (sv 21 p30 oq).
Definition F3 (k d:R) := 8*k^3+32*d*k^4.
Definition dq30 (x:vec) : vec := fun i => match i with
 | 0%nat => x 10%nat | 1%nat => x 11%nat | 2%nat => x 12%nat | 3%nat => x 13%nat
 | 4%nat => x 14%nat*(x 10%nat*x 4%nat+x 11%nat*x 5%nat) | 5%nat => x 14%nat*(x 11%nat*x 4%nat-x 10%nat*x 5%nat)
 | 6%nat => x 15%nat*(x 12%nat*x 6%nat+x 13%nat*x 7%nat) | 7%nat => x 15%nat*(x 13%nat*x 6%nat-x 12%nat*x 7%nat)
 | 8%nat => x 16%nat*((x 10%nat-x 12%nat)*x 8%nat+(x 11%nat-x 13%nat)*x 9%nat) | 9%nat => x 16%nat*((x 11%nat-x 13%nat)*x 8%nat-(x 10%nat-x 12%nat)*x 9%nat)
 | 10%nat => -(x 17%nat+x 18%nat)*(F3 (x 14%nat) (x 20%nat)*x 0%nat)-x 19%nat*(F3 (x 16%nat) (x 20%nat)*(x 0%nat-x 2%nat))-x 19%nat*(F3 (x 15%nat) (x 20%nat)*x 2%nat)
 | 11%nat => -(x 17%nat+x 18%nat)*(F3 (x 14%nat) (x 20%nat)*x 1%nat)-x 19%nat*(F3 (x 16%nat) (x 20%nat)*(x 1%nat-x 3%nat))-x 19%nat*(F3 (x 15%nat) (x 20%nat)*x 3%nat)
 | 12%nat => x 17%nat*(F3 (x 16%nat) (x 20%nat)*(x 0%nat-x 2%nat))-(x 18%nat+x 19%nat)*(F3 (x 15%nat) (x 20%nat)*x 2%nat)-x 17%nat*(F3 (x 14%nat) (x 20%nat)*x 0%nat)
 | 13%nat => x 17%nat*(F3 (x 16%nat) (x 20%nat)*(x 1%nat-x 3%nat))-(x 18%nat+x 19%nat)*(F3 (x 15%nat) (x 20%nat)*x 3%nat)-x 17%nat*(F3 (x 14%nat) (x 20%nat)*x 1%nat)
 | 14%nat => -4*x 14%nat^3*(x 0%nat*x 10%nat+x 1%nat*x 11%nat) | 15%nat => -4*x 15%nat^3*(x 2%nat*x 12%nat+x 3%nat*x 13%nat)
 | 16%nat => -4*x 16%nat^3*((x 0%nat-x 2%nat)*(x 10%nat-x 12%nat)+(x 1%nat-x 3%nat)*(x 11%nat-x 13%nat)) | _ => 0 end.
Lemma c21 (Q:nat->Prop) : Q 0%nat -> Q 1%nat -> Q 2%nat -> Q 3%nat -> Q 4%nat -> Q 5%nat -> Q 6%nat -> Q 7%nat -> Q 8%nat -> Q 9%nat -> Q 10%nat -> Q 11%nat -> Q 12%nat -> Q 13%nat -> Q 14%nat -> Q 15%nat -> Q 16%nat -> Q 17%nat -> Q 18%nat -> Q 19%nat -> Q 20%nat -> forall i, (i<21)%nat -> Q i.
Proof. intros. do 21 (destruct i as [|i]; [assumption|]). lia. Qed.
Lemma ch_eq x i : (i<21)%nat -> ch30 x i = dq30 x i.
Proof. revert i. apply c21; (match goal with |- ?a = ?b => let y := eval cbv [ch champ evR ev opA cs p30 oq o30 nth facR length Nat.add Nat.sub] in a in change (y = b) end); cbn [dq30]; unfold F3; ring. Qed.
Lemma sv_1 f A B : sv30 f A B -> forall t, A<t<B -> forall i, (i<21)%nat -> is_derive (fun t => f t i) t (dq30 (f t) i). Proof. intros H t Ht i Hi. rewrite <- ch_eq by auto. now apply H. Qed.
Definition vt (x:vec) : vec := fun i => x (10+i)%nat.
Definition Coh (x:vec) := rel x /\ forall e, (e<3)%nat -> x (14+e)%nat = /(2*ns e x).
Lemma borne (g:R->R) a b : a<=b -> (forall x, a<=x<=b -> continuous g x) -> exists M, 0<=M /\ forall x, a<=x<=b -> Rabs (g x)<=M.
Proof. intros ab C. destruct (continuity_ab_maj (fun x => Rabs (g x)) a b ab) as [c [Hc _]]. intros x Hx. apply continuity_pt_filterlim. apply (continuous_comp g Rabs). now apply C. apply continuous_Rabs. exists (Rabs (g c)). split. apply Rabs_pos. exact Hc. Qed.
Section Un.
Variables (x y v w p q k:R->R) (A B:R). Hypothesis HAB : A<0<B.
Hypotheses (Dx : forall t, A<t<B -> is_derive x t (v t)) (Dy : forall t, A<t<B -> is_derive y t (w t)) (Cv : forall t, A<t<B -> continuous v t) (Cw : forall t, A<t<B -> continuous w t)
 (Dp : forall t, A<t<B -> is_derive p t (k t*(v t*p t+w t*q t))) (Dq_ : forall t, A<t<B -> is_derive q t (k t*(w t*p t-v t*q t))) (Dk : forall t, A<t<B -> is_derive k t (-4*k t^3*(x t*v t+y t*w t))).
Hypotheses (K0 : 0<k 0) (N0 : 4*k 0^2*(x 0^2+y 0^2) = 1) (P0 : p 0^2-q 0^2 = x 0) (Q0 : 2*p 0*q 0 = y 0).
Let Cp (f g:R->R) t : continuous f t -> continuous g t -> continuous (fun t => f t*g t) t. Proof. apply (continuous_mult (K:=R_AbsRing)). Qed.
Let Cs (f g:R->R) t : continuous f t -> continuous g t -> continuous (fun t => f t+g t) t. Proof. apply (continuous_plus (V:=R_NormedModule)). Qed.
Lemma un_N t : A<t<B -> 4*k t^2*(x t^2+y t^2) = 1.
Proof. intro Ht. assert (Q: 4*k t^2*(x t^2+y t^2)-1 = 0); [|lra]. apply (lin0 (fun t => 4*k t^2*(x t^2+y t^2)-1) (fun t => -8*k t^2*(x t*v t+y t*w t)) A B HAB); auto; [| |lra].
 - intros s Hs. specialize (Dx s Hs). specialize (Dy s Hs). specialize (Dk s Hs). evar_last. apply (is_derive_minus (fun t => 4*k t^2*(x t^2+y t^2)) (fun _ => 1)). apply (is_derive_mult (fun t => 4*k t^2) (fun t => x t^2+y t^2)). apply (is_derive_scal (fun t => k t^2)). apply (is_derive_pow k 2). exact Dk. apply (is_derive_plus (V:=R_NormedModule)). apply (is_derive_pow x 2). exact Dx. apply (is_derive_pow y 2). exact Dy. intros; apply Rmult_comm. apply dcst. unfold minus,plus,opp,mult; simpl. eqR. ring.
 - intros s Hs. pose proof (cont_d _ _ _ (Dx s Hs)). pose proof (cont_d _ _ _ (Dy s Hs)). pose proof (cont_d _ _ _ (Dk s Hs)). apply Cp. apply Cp. apply continuous_const. apply (continuous_ext (fun t => k t*k t)). intro; eqR; ring. now apply Cp. apply Cs; apply Cp; auto. Qed.
Lemma un_k t : A<t<B -> 0<k t.
Proof. revert t. apply (signe k A B HAB); auto. intros s Hs. eapply cont_d. now apply Dk. intros s Hs E. pose proof (un_N s Hs) as K. rewrite E in K. lra. Qed.
Lemma un_p t : A<t<B -> p t^2-q t^2 = x t /\ 2*p t*q t = y t.
Proof. intro Ht. set (D := fun t => 2*k t*(p t^2+q t^2)-1). set (E1 := fun t => p t^2-q t^2-x t). set (E2 := fun t => 2*p t*q t-y t). set (En := fun t => D t^2+E1 t^2+E2 t^2).
 set (dD := fun t => -4*k t^2*(x t*v t+y t*w t)*D t+4*k t^2*(E1 t*v t+E2 t*w t)). set (dE := fun t => 2*D t*dD t+2*E1 t*(v t*D t)+2*E2 t*(w t*D t)). set (a := Rmin 0 t). set (b := Rmax 0 t).
 assert (Hab: a<=b /\ A<a /\ b<B /\ a<=0<=b /\ a<=t<=b). { unfold a,b. pose proof (Rmin_l 0 t). pose proof (Rmin_r 0 t). pose proof (Rmax_l 0 t). pose proof (Rmax_r 0 t). assert (A<Rmin 0 t) by (apply Rmin_glb_lt; lra). assert (Rmax 0 t<B) by (apply Rmax_lub_lt; lra). repeat split; lra. } destruct Hab as [ab [Aa [bB [h0 ht]]]].
 assert (DD: forall s, a<=s<=b -> is_derive D s (dD s)). { intros s Hs. assert (Hs': A<s<B) by lra. unfold D. evar_last. apply (is_derive_minus (fun t => 2*k t*(p t^2+q t^2)) (fun _ => 1)). apply (is_derive_mult (fun t => 2*k t) (fun t => p t^2+q t^2)). apply (is_derive_scal k). now apply Dk. apply (is_derive_plus (V:=R_NormedModule)). apply (is_derive_pow p 2). now apply Dp. apply (is_derive_pow q 2). now apply Dq_. intros; apply Rmult_comm. apply dcst. unfold minus,plus,opp,mult; simpl. eqR. unfold dD,D,E1,E2. ring. }
 assert (DE1: forall s, a<=s<=b -> is_derive E1 s (v s*D s)). { intros s Hs. assert (Hs': A<s<B) by lra. unfold E1. evar_last. apply (is_derive_minus (fun t => p t^2-q t^2) x). apply (is_derive_minus (fun t => p t^2) (fun t => q t^2)). apply (is_derive_pow p 2). now apply Dp. apply (is_derive_pow q 2). now apply Dq_. now apply Dx. unfold minus,plus,opp,mult; simpl. eqR. unfold D. ring. }
 assert (DE2: forall s, a<=s<=b -> is_derive E2 s (w s*D s)). { intros s Hs. assert (Hs': A<s<B) by lra. unfold E2. evar_last. apply (is_derive_minus (fun t => 2*p t*q t) y). apply (is_derive_mult (fun t => 2*p t) q). apply (is_derive_scal p). now apply Dp. now apply Dq_. intros; apply Rmult_comm. now apply Dy. unfold minus,plus,opp,mult; simpl. eqR. unfold D. ring. }
 assert (DEn: forall s, a<=s<=b -> is_derive En s (dE s)). { intros s Hs. unfold En. evar_last. apply (is_derive_plus (V:=R_NormedModule)). apply (is_derive_plus (V:=R_NormedModule)). apply (is_derive_pow D 2). now apply DD. apply (is_derive_pow E1 2). now apply DE1. apply (is_derive_pow E2 2). now apply DE2. unfold plus; simpl. eqR. unfold dE. ring. }
 destruct (borne (fun t => 8*(k t*k t)*(x t*v t+y t*w t)) a b ab) as [B1 [B10 H1]]. { intros s Hs. assert (Hs': A<s<B) by lra. pose proof (cont_d _ _ _ (Dx s Hs')). pose proof (cont_d _ _ _ (Dy s Hs')). pose proof (cont_d _ _ _ (Dk s Hs')). apply Cp. apply Cp. apply continuous_const. now apply Cp. apply Cs; apply Cp; auto. }
 destruct (borne (fun t => (8*(k t*k t)+2)*v t) a b ab) as [B2 [B20 H2]]. { intros s Hs. assert (Hs': A<s<B) by lra. pose proof (cont_d _ _ _ (Dk s Hs')). apply Cp; auto. apply Cs. apply Cp. apply continuous_const. now apply Cp. apply continuous_const. }
 destruct (borne (fun t => (8*(k t*k t)+2)*w t) a b ab) as [B3 [B30 H3]]. { intros s Hs. assert (Hs': A<s<B) by lra. pose proof (cont_d _ _ _ (Dk s Hs')). apply Cp; auto. apply Cs. apply Cp. apply continuous_const. now apply Cp. apply continuous_const. }
 assert (Bd: forall s, a<=s<=b -> Rabs (dE s)<=(B1+B2+B3)*En s). { intros s Hs. specialize (H1 s Hs). specialize (H2 s Hs). specialize (H3 s Hs). cbv beta in H1,H2,H3. assert (Q: dE s = -(8*(k s*k s)*(x s*v s+y s*w s))*D s^2+(8*(k s*k s)+2)*v s*(D s*E1 s)+(8*(k s*k s)+2)*w s*(D s*E2 s)) by (unfold dE,dD; ring). rewrite Q.
   set (u1 := 8*(k s*k s)*(x s*v s+y s*w s)) in *. set (u2 := (8*(k s*k s)+2)*v s) in *. set (u3 := (8*(k s*k s)+2)*w s) in *. unfold En. set (d := D s). set (e1 := E1 s). set (e2 := E2 s).
   assert (T: forall u z U Z, Rabs u<=U -> Rabs z<=Z -> 0<=Z -> Rabs (u*z)<=U*Z) by (intros; rewrite Rabs_mult; apply Rmult_le_compat; auto using Rabs_pos). assert (N1: Rabs (d*e1)<=d^2+e1^2+e2^2) by (apply Rabs_le; nra). assert (N2: Rabs (d*e2)<=d^2+e1^2+e2^2) by (apply Rabs_le; nra). assert (N3: Rabs (d^2)<=d^2+e1^2+e2^2) by (apply Rabs_le; nra).
   assert (Z0: 0<=d^2+e1^2+e2^2) by nra. eapply Rle_trans; [apply Rabs_triang|]. eapply Rle_trans; [apply Rplus_le_compat_r,Rabs_triang|]. rewrite !Rmult_plus_distr_r. apply Rplus_le_compat. apply Rplus_le_compat. apply T; auto. now rewrite Rabs_Ropp. apply T; auto. apply T; auto. }
 pose proof (gron2 En dE (B1+B2+B3) a b 0 t ltac:(lra) h0 ht DEn Bd) as G. assert (Z: En 0 = 0). { unfold En,D,E1,E2. rewrite P0,Q0. assert (I: (p 0^2+q 0^2)^2 = x 0^2+y 0^2) by (rewrite <- P0,<- Q0; ring). assert (2*k 0*(p 0^2+q 0^2) = 1). { set (u := p 0^2+q 0^2) in *. assert (0<=u) by (unfold u; nra). assert (0<=2*k 0*u) by (apply Rmult_le_pos; lra). assert ((2*k 0*u)*(2*k 0*u) = 1) by (replace ((2*k 0*u)*(2*k 0*u)) with (4*k 0^2*u^2) by ring; rewrite I; exact N0). nra. } rewrite H. ring. }
 rewrite Z,Rmult_0_l in G. unfold En in G. assert (E1 t = 0) by nra. assert (E2 t = 0) by nra. unfold E1,E2 in *. lra. Qed.
End Un.
Section Mv.
Variables m1 m2 m3 dl : R. Variables (f:R->vec) (A B:R).
Definition mv := sv30 f A B /\ A<0<B /\ Coh (f 0) /\ f 0 17%nat = m1 /\ f 0 18%nat = m2 /\ f 0 19%nat = m3 /\ f 0 20%nat = dl.
Hypothesis H : mv.
Lemma mv_c t i : A<t<B -> (i<21)%nat -> continuous (fun t => f t i) t. Proof. intros Ht Hi. eapply cont_d. now apply (sv_1 f A B (proj1 H)). Qed.
Lemma mv_x t i : A<t<B -> (i<4)%nat -> is_derive (fun t => f t i) t (vt (f t) i). Proof. intros Ht Hi. replace (vt (f t) i) with (dq30 (f t) i). apply (sv_1 f A B (proj1 H)); auto. lia. revert i Hi. apply q4; reflexivity. Qed.
Lemma mv_m t : A<t<B -> f t 17%nat = m1 /\ f t 18%nat = m2 /\ f t 19%nat = m3 /\ f t 20%nat = dl.
Proof. intro Ht. destruct H as [S [AB [_ [E1 [E2 [E3 E4]]]]]]. rewrite <- E1,<- E2,<- E3,<- E4. split; [|split; [|split]]; apply (cst0 (fun t => f t _) A B AB); auto; intros s Hs; [exact (sv_1 f A B S s Hs 17%nat ltac:(lia))|exact (sv_1 f A B S s Hs 18%nat ltac:(lia))|exact (sv_1 f A B S s Hs 19%nat ltac:(lia))|exact (sv_1 f A B S s Hs 20%nat ltac:(lia))]. Qed.
Lemma mv_s t e : A<t<B -> is_derive (fun t => s1 e (f t)) t (s1 e (vt (f t))) /\ is_derive (fun t => s2 e (f t)) t (s2 e (vt (f t))). Proof. intro Ht. apply dns. intros; now apply mv_x. Qed.
Lemma mv_coh t : A<t<B -> Coh (f t).
Proof. intro Ht. destruct H as [S [AB [[C1 C2] _]]]. pose proof (sv_1 f A B S) as D.
 assert (Q: forall e, (e<3)%nat -> 0<f t (14+e)%nat /\ 4*f t (14+e)%nat^2*(s1 e (f t)^2+s2 e (f t)^2) = 1 /\ (l1 e (f t)^2-l2 e (f t)^2 = s1 e (f t) /\ 2*l1 e (f t)*l2 e (f t) = s2 e (f t))).
 { intros e He. destruct (C1 e He) as [R1 [R2 R3]]. pose proof (C2 e He) as K. pose proof (ns2 e (f 0)) as N.
   assert (h1: forall t, A<t<B -> is_derive (fun t => s1 e (f t)) t (s1 e (vt (f t)))) by (intros s Hs; now apply mv_s). assert (h2: forall t, A<t<B -> is_derive (fun t => s2 e (f t)) t (s2 e (vt (f t)))) by (intros s Hs; now apply mv_s).
   assert (Cm: forall i j, (i<21)%nat -> (j<21)%nat -> forall s, A<s<B -> continuous (fun t => f t i-f t j) s) by (intros i j Hi Hj s Hs; apply (continuous_minus (V:=R_NormedModule)); now apply mv_c).
   assert (h3: forall t, A<t<B -> continuous (fun t => s1 e (vt (f t))) t) by (intros s Hs; destruct e as [|[|e]]; cbn [s1]; unfold vt; [apply mv_c; auto; lia|apply mv_c; auto; lia|apply Cm; auto; lia]). assert (h4: forall t, A<t<B -> continuous (fun t => s2 e (vt (f t))) t) by (intros s Hs; destruct e as [|[|e]]; cbn [s2]; unfold vt; [apply mv_c; auto; lia|apply mv_c; auto; lia|apply Cm; auto; lia]).
   assert (h5: forall t, A<t<B -> is_derive (fun t => l1 e (f t)) t (f t (14+e)%nat*(s1 e (vt (f t))*l1 e (f t)+s2 e (vt (f t))*l2 e (f t)))). { intros s Hs. revert e He R1 R2 R3 K N h1 h2 h3 h4. apply (t3 (fun e => _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _)); intros; [exact (D s Hs 4%nat ltac:(lia))|exact (D s Hs 6%nat ltac:(lia))|exact (D s Hs 8%nat ltac:(lia))]. }
   assert (h6: forall t, A<t<B -> is_derive (fun t => l2 e (f t)) t (f t (14+e)%nat*(s2 e (vt (f t))*l1 e (f t)-s1 e (vt (f t))*l2 e (f t)))). { intros s Hs. revert e He R1 R2 R3 K N h1 h2 h3 h4 h5. apply (t3 (fun e => _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _)); intros; [exact (D s Hs 5%nat ltac:(lia))|exact (D s Hs 7%nat ltac:(lia))|exact (D s Hs 9%nat ltac:(lia))]. }
   assert (h7: forall t, A<t<B -> is_derive (fun t => f t (14+e)%nat) t (-4*f t (14+e)%nat^3*(s1 e (f t)*s1 e (vt (f t))+s2 e (f t)*s2 e (vt (f t))))). { intros s Hs. revert e He R1 R2 R3 K N h1 h2 h3 h4 h5 h6. apply (t3 (fun e => _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _)); intros; [exact (D s Hs 14%nat ltac:(lia))|exact (D s Hs 15%nat ltac:(lia))|exact (D s Hs 16%nat ltac:(lia))]. }
   assert (K0: 0<f 0 (14+e)%nat) by (rewrite K; apply Rinv_0_lt_compat; lra). assert (N0: 4*f 0 (14+e)%nat^2*(s1 e (f 0)^2+s2 e (f 0)^2) = 1) by (rewrite K,<- N; field; lra).
   split; [|split]. apply (un_k (fun t => s1 e (f t)) (fun t => s2 e (f t)) (fun t => s1 e (vt (f t))) (fun t => s2 e (vt (f t))) (fun t => f t (14+e)%nat) A B AB); auto. apply (un_N (fun t => s1 e (f t)) (fun t => s2 e (f t)) (fun t => s1 e (vt (f t))) (fun t => s2 e (vt (f t))) (fun t => f t (14+e)%nat) A B AB); auto.
   apply (un_p (fun t => s1 e (f t)) (fun t => s2 e (f t)) (fun t => s1 e (vt (f t))) (fun t => s2 e (vt (f t))) (fun t => l1 e (f t)) (fun t => l2 e (f t)) (fun t => f t (14+e)%nat) A B AB); auto. }
 assert (Nz: forall e, (e<3)%nat -> 0<ns e (f t) /\ f t (14+e)%nat = /(2*ns e (f t))). { intros e He. destruct (Q e He) as [k0 [N _]]. rewrite <- ns2 in N. pose proof (ns0 e (f t)) as n0. set (k := f t (14+e)%nat) in *. set (n := ns e (f t)) in *. assert (kn: (2*k*n)*(2*k*n) = 1) by (rewrite <- N; ring). assert (0<=2*k*n) by (apply Rmult_le_pos; lra). assert (E: 2*k*n = 1) by nra. assert (n<>0) by (intro Z; rewrite Z in E; lra). split. lra. apply (Rmult_eq_reg_r (2*n)); [|lra]. rewrite Rinv_l by lra. lra. }
 split. intros e He. destruct (Q e He) as [_ [_ [q1 q2]]]. split; auto. split; auto. now apply Nz. intros e He. now apply Nz. Qed.
Lemma mv_v t i : A<t<B -> (i<4)%nat -> is_derive (fun t => vt (f t) i) t (acc m1 m2 m3 dl (f t) i).
Proof. intros Ht Hi. replace (acc m1 m2 m3 dl (f t) i) with (dq30 (f t) (10+i)%nat). apply (sv_1 f A B (proj1 H)); auto. lia. destruct (mv_coh t Ht) as [R K]. destruct (mv_m t Ht) as [E1 [E2 [E3 E4]]].
 assert (P: forall e, (e<3)%nat -> F3 (f t (14+e)%nat) dl = phi dl (ns e (f t))) by (intros e He; rewrite (K e He); destruct (R e He) as [_ [_ n0]]; unfold F3,phi; field; lra). pose proof (P 0%nat ltac:(lia)) as p0. pose proof (P 1%nat ltac:(lia)) as p1. pose proof (P 2%nat ltac:(lia)) as p2. simpl Nat.add in p0,p1,p2.
 revert i Hi. apply q4; cbn [dq30 Base30.acc Nat.add]; rewrite E1,E2,E3,E4,p0,p1,p2; reflexivity. Qed.
End Mv.
