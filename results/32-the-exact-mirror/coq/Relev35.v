(* Relever un chemin quelconque sans collision : une racine complexe continue de chaque cote. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Euler30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Lcb30 Paire30. Open Scope R_scope.
Lemma cont_ed (f:R->R) t : continuous f t <-> forall e, 0<e -> exists d, 0<d /\ forall u, Rabs (u-t)<d -> Rabs (f u-f t)<e.
Proof. split.
 - intros C e e0. destruct (proj1 (filterlim_locally f (f t)) C (mkposreal e e0)) as [d Hd]. exists d. split. apply cond_pos. intros u Hu. apply (Hd u Hu).
 - intros H. apply filterlim_locally. intros [e e0]. destruct (H e e0) as [d [d0 Hd]]. exists (mkposreal d d0). intros u Hu. apply (Hd u Hu). Qed.
Lemma cont_colle (f g:R->R) c u : f c = g c -> (u<=c -> continuous f u) -> (c<=u -> continuous g u) -> continuous (fun v => if Rle_dec v c then f v else g v) u.
Proof. intros E Cf Cg. apply cont_ed. intros e e0. destruct (Rtotal_order u c) as [L|[->|L]].
 - destruct (proj1 (cont_ed f u) (Cf ltac:(lra)) e e0) as [d [d0 Hd]]. exists (Rmin d (c-u)). pose proof (Rmin_l d (c-u)). pose proof (Rmin_r d (c-u)). split. apply Rmin_glb_lt; lra. intros v Hv. assert (v<=c). { apply Rabs_def2 in Hv. lra. } destruct (Rle_dec v c); [|lra]. destruct (Rle_dec u c); [|lra]. apply Hd. lra.
 - destruct (proj1 (cont_ed f c) (Cf ltac:(lra)) e e0) as [d [d0 Hd]]. destruct (proj1 (cont_ed g c) (Cg ltac:(lra)) e e0) as [d' [d0' Hd']]. exists (Rmin d d'). pose proof (Rmin_l d d'). pose proof (Rmin_r d d'). split. now apply Rmin_glb_lt. intros v Hv. destruct (Rle_dec c c); [|lra]. destruct (Rle_dec v c). apply Hd; lra. rewrite E. apply Hd'; lra.
 - destruct (proj1 (cont_ed g u) (Cg ltac:(lra)) e e0) as [d [d0 Hd]]. exists (Rmin d (u-c)). pose proof (Rmin_l d (u-c)). pose proof (Rmin_r d (u-c)). split. apply Rmin_glb_lt; lra. intros v Hv. assert (c<v). { apply Rabs_def2 in Hv. lra. } destruct (Rle_dec v c); [lra|]. destruct (Rle_dec u c); [lra|]. apply Hd. lra. Qed.
Lemma relev1 (w1 w2:R->R) a b P1 P2 : a<=b -> (forall u, a<=u<=b -> continuous w1 u /\ continuous w2 u) -> (forall u, a<=u<=b -> 0<w1 u^2+w2 u^2) -> P1^2-P2^2 = w1 a -> 2*P1*P2 = w2 a ->
 exists Q1 Q2, (forall u, a<=u<=b -> continuous Q1 u /\ continuous Q2 u /\ Q1 u^2-Q2 u^2 = w1 u /\ 2*Q1 u*Q2 u = w2 u) /\ Q1 a = P1 /\ Q2 a = P2.
Proof. intros ab Cw Pw E1 E2. destruct (minpos (fun u => w1 u^2+w2 u^2) a b ab) as [m [m0 Hm]]. { intros u Hu. destruct (Cw u Hu) as [c1 c2]. apply (continuous_ext (fun u => w1 u*w1 u+w2 u*w2 u)). intro; eqR; ring. apply ctp; now apply ctm. } auto.
 set (e := Rmin 1 (m/4)). assert (e0: 0<e) by (apply Rmin_glb_lt; lra). pose proof (Rmin_l 1 (m/4)) as e1. pose proof (Rmin_r 1 (m/4)) as e2. fold e in e1,e2.
 destruct (borne w1 a b ab (fun u Hu => proj1 (Cw u Hu))) as [B1 [B10 HB1]]. destruct (borne w2 a b ab (fun u Hu => proj2 (Cw u Hu))) as [B2 [B20 HB2]]. set (r := e/(1+B1+B2)). assert (r0: 0<r) by (apply Rdiv_lt_0_compat; lra).
 destruct (heine w1 a b (fun u Hu => proj1 (Cw u Hu)) r r0) as [d1 [d10 H1]]. destruct (heine w2 a b (fun u Hu => proj2 (Cw u Hu)) r r0) as [d2 [d20 H2]]. set (d := Rmin d1 d2/2). assert (d0: 0<d) by (unfold d; pose proof (Rmin_glb_lt _ _ _ d10 d20); lra). pose proof (Rmin_l d1 d2) as dd1. pose proof (Rmin_r d1 d2) as dd2.
 assert (Loc: forall x y, a<=x<=b -> a<=y<=b -> Rabs (x-y)<=d -> 0<w1 x*w1 y+w2 x*w2 y). { intros x y Hx Hy K. pose proof (H1 x y Hx Hy ltac:(unfold d in K; lra)) as k1. pose proof (H2 x y Hx Hy ltac:(unfold d in K; lra)) as k2. pose proof (Hm y Hy) as my. cbv beta in my. pose proof (HB1 y Hy) as b1. pose proof (HB2 y Hy) as b2.
   assert (q1: Rabs ((w1 x-w1 y)*w1 y)<=r*B1) by (rewrite Rabs_mult; apply Rmult_le_compat; auto using Rabs_pos; lra). assert (q2: Rabs ((w2 x-w2 y)*w2 y)<=r*B2) by (rewrite Rabs_mult; apply Rmult_le_compat; auto using Rabs_pos; lra). apply Rabs_le_between in q1. apply Rabs_le_between in q2. assert (r*(1+B1+B2) = e) by (unfold r; field; lra). replace (w1 x*w1 y+w2 x*w2 y) with ((w1 x-w1 y)*w1 y+(w2 x-w2 y)*w2 y+(w1 y^2+w2 y^2)) by ring. lra. }
 assert (Rec: forall n c, a<=c<=b -> c-a<=INR n*d -> exists Q1 Q2, (forall u, a<=u<=c -> continuous Q1 u /\ continuous Q2 u /\ Q1 u^2-Q2 u^2 = w1 u /\ 2*Q1 u*Q2 u = w2 u) /\ Q1 a = P1 /\ Q2 a = P2).
 { induction n as [|n IH]; intros c Hc Hn.
   - simpl in Hn. assert (E: c = a) by lra. subst c. destruct (releve w1 w2 a a P1 P2 ltac:(lra)) as [Q1 [Q2 [H [A1 A2]]]]; auto. intros u Hu. apply Cw. lra. intros u Hu. replace u with a by lra. apply Loc; try lra. rewrite Rminus_diag_eq,Rabs_R0; lra. exists Q1,Q2. split; auto. intros u Hu. destruct (H u Hu) as [h1 [h2 [h3 [h4 _]]]]. auto.
   - rewrite S_INR in Hn. set (c' := Rmax a (c-d)). pose proof (Rmax_l a (c-d)) as m1. pose proof (Rmax_r a (c-d)) as m2. fold c' in m1,m2. assert (Hc': a<=c'<=c) by (split; auto; apply Rmax_lub; lra). destruct (IH c' ltac:(lra)) as [Q1 [Q2 [H [A1 A2]]]]. { unfold c'. pose proof (pos_INR n). apply Rle_trans with (Rmax 0 (c-a-d)). unfold Rmax. destruct (Rle_dec a (c-d)); destruct (Rle_dec 0 (c-a-d)); lra. apply Rmax_lub. apply Rmult_le_pos; lra. lra. }
     destruct (H c' ltac:(lra)) as [_ [_ [h3 h4]]]. destruct (releve w1 w2 c' c (Q1 c') (Q2 c') ltac:(lra)) as [T1 [T2 [K [B1' B2']]]]; auto. intros u Hu. apply Cw. lra. intros u Hu. apply Loc; try lra. rewrite Rabs_right; lra.
     exists (fun v => if Rle_dec v c' then Q1 v else T1 v),(fun v => if Rle_dec v c' then Q2 v else T2 v). split; [|split; destruct (Rle_dec a c'); auto; lra]. intros u Hu. split; [|split].
     + apply cont_colle; auto. intro L. apply H. lra. intro L. apply K. lra.
     + apply cont_colle; auto. intro L. apply H. lra. intro L. apply K. lra.
     + destruct (Rle_dec u c'). apply H. lra. destruct (K u ltac:(lra)) as [_ [_ [k3 [k4 _]]]]. auto. }
 destruct (INR_grand ((b-a)/d)) as [n Hn]. specialize (Hn n (le_n n)). apply (Rec n b ltac:(lra)). apply (Rmult_le_compat_r d) in Hn; [|lra]. unfold Rdiv in Hn. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in Hn by lra. exact Hn. Qed.
(* un chemin de positions, releve depuis n'importe quel releve de son point de depart *)
Lemma s_cont (p:R->vec) e u : (forall i, (i<4)%nat -> continuous (fun t => p t i) u) -> continuous (fun t => s1 e (p t)) u /\ continuous (fun t => s2 e (p t)) u.
Proof. intro C. destruct e as [|[|e]]; cbn [s1 s2]; split; try (apply C; lia); apply ctn; apply C; lia. Qed.
Theorem relever (p:R->vec) a b X : a<=b -> (forall u, a<=u<=b -> forall i, (i<4)%nat -> continuous (fun t => p t i) u) -> (forall u, a<=u<=b -> forall e, (e<3)%nat -> 0<ns e (p u)) -> rel X -> ext4 X (p a) ->
 exists P:R->vec, (forall u i, (i<4)%nat -> P u i = p u i) /\ (forall u, a<=u<=b -> rel (P u)) /\ (forall u, a<=u<=b -> forall i, (i<10)%nat -> continuous (fun t => P t i) u) /\ ext10 (P a) X.
Proof. intros ab Cp Np RX EX. assert (H: forall e, (e<3)%nat -> exists Q1 Q2, (forall u, a<=u<=b -> continuous Q1 u /\ continuous Q2 u /\ Q1 u^2-Q2 u^2 = s1 e (p u) /\ 2*Q1 u*Q2 u = s2 e (p u)) /\ Q1 a = l1 e X /\ Q2 a = l2 e X).
 { intros e He. destruct (RX e He) as [r1 [r2 r3]]. destruct (s_ext e X (p a) EX) as [e1 [e2 _]]. apply relev1; auto. intros u Hu. apply s_cont. intros; now apply Cp. intros u Hu. rewrite <- ns2. pose proof (Np u Hu e He). now apply Rmult_lt_0_compat. now rewrite r1. now rewrite r2. }
 destruct (H 0%nat ltac:(lia)) as [A1 [A2 [HA [A3 A4]]]]. destruct (H 1%nat ltac:(lia)) as [B1 [B2 [HB [B3 B4]]]]. destruct (H 2%nat ltac:(lia)) as [C1 [C2 [HC [C3 C4]]]].
 exists (fun u i => match i with 4%nat => A1 u | 5%nat => A2 u | 6%nat => B1 u | 7%nat => B2 u | 8%nat => C1 u | 9%nat => C2 u | _ => p u i end). split; [|split; [|split]].
 - intros u i Hi. revert i Hi. apply q4; reflexivity.
 - intros u Hu. intros e He. pose proof (Np u Hu e He) as n. revert e He n. apply (t3 (fun e => 0<ns e (p u) -> _)); intro n; unfold l1,l2; cbn [Nat.add Nat.mul]. destruct (HA u Hu) as [_ [_ [k1 k2]]]. repeat split; auto. destruct (HB u Hu) as [_ [_ [k1 k2]]]. repeat split; auto. destruct (HC u Hu) as [_ [_ [k1 k2]]]. repeat split; auto.
 - intros u Hu. apply i10; try (apply Cp; auto; lia). apply HA; auto. apply HA; auto. apply HB; auto. apply HB; auto. apply HC; auto. apply HC; auto.
 - intros i Hi. revert i Hi. apply i10; try (symmetry; apply EX; lia). exact A3. exact A4. exact B3. exact B4. exact C3. exact C4. Qed.
