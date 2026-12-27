(* Le pliage : reflechir la fin d'un chemin apres le dernier passage par une forme alignee, pour ramener son bout dans la bonne face, sans changer son cout. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Topo31 Relie31 Coupe31 Deck31 RotS31 Seg31 Tour31 Iso31 Hopf31 Signe31. Open Scope R_scope.
Lemma mi_nio z : Nw (mi z) = Nw z /\ rh (mi z) = rh z /\ io (mi z) = -io z. Proof. unfold Nw,rh,io. destruct (mi_w z) as [-> [-> [-> ->]]]. repeat split; ring. Qed.
Lemma gm_nio e z : (e<3)%nat -> Nw (gm e 1 z) = (match e with 0%nat => -Nw z | 1%nat => -Nw z | _ => Nw z end) /\ rh (gm e 1 z) = (match e with 0%nat => -rh z | 1%nat => rh z | _ => -rh z end) /\ io (gm e 1 z) = (match e with 0%nat => io z | 1%nat => -io z | _ => -io z end).
Proof. intro He. unfold Nw,rh,io. destruct (gm_w e 1 z He) as [-> [-> [-> ->]]]. destruct e as [|[|e]]; repeat split; ring. Qed.
Lemma gm_ns e s z f : (e<3)%nat -> ns f (gm e s z) = ns f z. Proof. intro He. now destruct (s_ext f _ _ (gm_4 e s z)) as [_ [_ H]]. Qed.
Lemma rotS_n e th z : ns e (rotS th z) = ns e z. Proof. destruct (s_ext e _ _ (ext10_4 _ _ (rotS_10 th z))) as [_ [_ ->]]. apply rot_n. Qed.
(* les trois reflexions : f = 0 change N, f = 1 change rho, f = 2 change iota *)
Definition nio (f:nat) (z:vec) := match f with 0%nat => Nw z | 1%nat => rh z | _ => io z end.
Definition ref (f:nat) (z:vec) : vec := match f with 0%nat => gm 1 1 (mi z) | 1%nat => gm 2 1 (mi z) | _ => mi z end.
Lemma ref_iso f : isoS (ref f). Proof. destruct f as [|[|f]]; [apply (isoS_c (gm 1 1) mi)|apply (isoS_c (gm 2 1) mi)|apply iso_mi]; try apply iso_mi; apply iso_gm; try lia; ring. Qed.
Lemma ref_nio f g z : (f<3)%nat -> (g<3)%nat -> nio g (ref f z) = if Nat.eqb f g then -nio g z else nio g z.
Proof. intros Hf Hg. destruct (mi_nio z) as [a [b c]]. destruct (gm_nio 1 (mi z) ltac:(lia)) as [a1 [b1 c1]]. destruct (gm_nio 2 (mi z) ltac:(lia)) as [a2 [b2 c2]]. destruct f as [|[|[|f]]]; [| | |lia]; (destruct g as [|[|[|g]]]; [| | |lia]); cbn [nio ref Nat.eqb]; rewrite ?a1,?b1,?c1,?a2,?b2,?c2,?a,?b,?c; ring. Qed.
Lemma ref_n f z e : ns e (ref f z) = ns e z. Proof. destruct f as [|[|f]]; cbn [ref]; rewrite ?gm_ns by lia; apply mi_n. Qed.
Lemma nio_ext f x y : exS x y -> nio f x = nio f y. Proof. intros [_ [a [b [c d]]]]. destruct f as [|[|f]]; cbn [nio]; unfold Nw,rh,io; now rewrite a,b,c,d. Qed.
Lemma nio_rot f t z : nio f (rotS t z) = nio f z. Proof. destruct (rotS_nio t z) as [a [b c]]. destruct f as [|[|f]]; auto. Qed.
Lemma colle (u v:R->R) t0 t : continuous u t -> continuous v t -> u t0 = v t0 -> continuous (fun t => if Rlt_dec t t0 then u t else v t) t.
Proof. intros Cu Cv E. destruct (Rtotal_order t t0) as [L|[Eq|G]].
 - apply (continuous_ext_loc _ u); auto. assert (d0: 0<t0-t) by lra. exists (mkposreal _ d0). intros y Hy. assert (Rabs (y-t)<t0-t) by exact Hy. apply Rabs_lt_between in H. destruct (Rlt_dec y t0); auto. lra.
 - subst t. intros P HP. destruct (Rlt_dec t0 t0) as [L|_]. lra. assert (HU: locally (u t0) P) by (rewrite E; exact HP). specialize (Cu P HU). specialize (Cv P HP). destruct Cu as [d1 H1]. destruct Cv as [d2 H2]. assert (d0: 0<Rmin d1 d2) by (apply Rmin_glb_lt; [apply d1|apply d2]). exists (mkposreal _ d0). intros y Hy. assert (B: Rabs (y-t0)<Rmin d1 d2) by exact Hy. destruct (Rlt_dec y t0). apply H1. change (Rabs (y-t0)<d1). eapply Rlt_le_trans; [exact B|apply Rmin_l]. apply H2. change (Rabs (y-t0)<d2). eapply Rlt_le_trans; [exact B|apply Rmin_r].
 - apply (continuous_ext_loc _ v); auto. assert (d0: 0<t-t0) by lra. exists (mkposreal _ d0). intros y Hy. assert (Rabs (y-t)<t-t0) by exact Hy. apply Rabs_lt_between in H. destruct (Rlt_dec y t0); auto. lra. Qed.
Lemma cw4_ref f g t : cw4 g t -> cw4 (fun t => ref f (g t)) t.
Proof. intros [a [b [c d]]]. assert (O: forall u:R->R, continuous u t -> continuous (fun t => -u t) t) by (intros u Hu; now apply (continuous_opp (V:=R_NormedModule))). assert (N1: forall u:R->R, continuous u t -> continuous (fun t => 1*u t) t) by (intros u Hu; apply (ctm (fun _ => 1) u); auto; apply continuous_const).
 destruct f as [|[|f]]; unfold cw4; cbn [ref].
 - split; [|split; [|split]]; [apply (N1 (fun t => wc (g t)))|apply (N1 (fun t => -wd (g t)))|apply (N1 (fun t => wa (g t)))|apply (N1 (fun t => -wb (g t)))]; auto.
 - split; [|split; [|split]]; [apply (N1 (fun t => wa (g t)))|apply (N1 (fun t => -wb (g t)))|apply (N1 (fun t => -wc (g t)))|apply (N1 (fun t => --wd (g t)))]; auto.
 - split; [|split; [|split]]; auto; [apply (O (fun t => wb (g t)))|apply (O (fun t => wd (g t)))]; auto. Qed.
Lemma cw4_rot th g t : cw4 g t -> cw4 (fun t => rotS th (g t)) t.
Proof. intros [a [b [c d]]]. destruct (crw (fun _ => th) _ _ t (continuous_const th t) a b) as [q1 q2]. destruct (crw (fun _ => th) _ _ t (continuous_const th t) c d) as [q3 q4]. split; [exact q1|split; [exact q2|split; [exact q3|exact q4]]]. Qed.
Section D.
Variables dl h : R.
Notation aS := (atteintS 1 1 1 dl h).
Definition route (g:R->vec) (c:R->R) (T:R) := (forall t, 0<=t<=T -> relS (g t)) /\ (forall t, 0<=t<=T -> cw4 g t) /\ forall s t, 0<=s -> s<t -> t<=T -> aS (g s) (g t) (c t-c s).
Lemma plier1 f sg g c T : (f<3)%nat -> 0<T -> route g c T -> 0<sg*nio f (g 0) -> exists g', route g' c T /\ exS (g' 0) (g 0) /\ 0<=sg*nio f (g' T) /\ (forall k, (k<3)%nat -> k<>f -> nio k (g' T) = nio k (g T)) /\ forall e, ns e (g' T) = ns e (g T).
Proof. intros Hf T0 [G1 [G2 G3]] H0. destruct (Rle_dec 0 (sg*nio f (g T))) as [P|N].
 - exists g. split; [split; auto|]. split. apply exS_r. auto.
 - apply Rnot_le_lt in N. set (u := fun t => sg*nio f (g t)). assert (Cu: forall t, 0<=t<=T -> continuous u t). { intros t Ht. apply (ctm (fun _ => sg) (fun t => nio f (g t))). apply continuous_const. destruct (nio_c g t (G2 t Ht)) as [c1 [c2 c3]]. destruct f as [|[|f]]; auto. }
   assert (Z: exists t, 0<=t<=T /\ u t = 0). { apply NNPP. intro A. assert (B: forall t, 0<=t<=T -> u t<>0) by (intros t Ht E; apply A; now exists t). pose proof (signe_c u 0 T ltac:(lra) Cu B H0 T ltac:(lra)) as C. unfold u in C. lra. }
   destruct (dernier0 u 0 T ltac:(lra) Cu Z) as [m [Hm [Um _]]]. assert (sg0: sg<>0) by (intro E; rewrite E in H0; lra). assert (m0: 0<m). { destruct (Req_dec m 0) as [E|E]. subst m. unfold u in Um. lra. lra. } assert (mT: m<T). { destruct (Req_dec m T) as [E|E]. subst m. unfold u in Um. lra. lra. }
   assert (Fz: nio f (g m) = 0) by (unfold u in Um; apply Rmult_integral in Um; destruct Um; [contradiction|auto]). pose proof (G1 m Hm) as Rm. destruct (ref_iso f) as [I1 _].
   assert (Sm: forall k, (k<3)%nat -> nio k (g m) = nio k (ref f (g m))). { intros k Hk. rewrite ref_nio by auto. destruct (Nat.eqb_spec f k) as [E|E]; auto. subst k. rewrite Fz. ring. }
   destruct (hopf (g m) (ref f (g m)) Rm (I1 _ Rm)) as [phi Ep]. exact (Sm 0%nat ltac:(lia)). exact (Sm 1%nat ltac:(lia)). exact (Sm 2%nat ltac:(lia)).
   set (F := fun z => rotS phi (ref f z)). assert (IF: isoS F) by (apply (isoS_c (rotS phi) (ref f)); [apply iso_rot|apply ref_iso]). destruct IF as [F1 F2]. assert (IF: isoS F) by (split; auto).
   set (g' := fun t => if Rlt_dec t m then g t else F (g t)). assert (La: forall t, t<m -> g' t = g t) by (intros t Ht; unfold g'; destruct (Rlt_dec t m); auto; lra). assert (Lb: forall t, m<=t -> g' t = F (g t)) by (intros t Ht; unfold g'; destruct (Rlt_dec t m); auto; lra).
   exists g'. split; [split; [|split]|split; [|split; [|split]]].
   + intros t Ht. destruct (Rlt_dec t m) as [L|L]. rewrite La by lra. now apply G1. rewrite Lb by lra. apply F1. now apply G1.
   + intros t Ht. pose proof (G2 t Ht) as [a [b [c' d]]]. pose proof (cw4_rot phi (fun t => ref f (g t)) t (cw4_ref f g t (G2 t Ht))) as [a' [b' [c'' d']]]. destruct Ep as [_ [e1 [e2 [e3 e4]]]].
     split; [|split; [|split]].
     * apply (continuous_ext (fun t => if Rlt_dec t m then wa (g t) else wa (F (g t)))). intro v. unfold g'. now destruct (Rlt_dec v m). now apply (colle (fun t => wa (g t)) (fun t => wa (F (g t))) m t).
     * apply (continuous_ext (fun t => if Rlt_dec t m then wb (g t) else wb (F (g t)))). intro v. unfold g'. now destruct (Rlt_dec v m). now apply (colle (fun t => wb (g t)) (fun t => wb (F (g t))) m t).
     * apply (continuous_ext (fun t => if Rlt_dec t m then wc (g t) else wc (F (g t)))). intro v. unfold g'. now destruct (Rlt_dec v m). now apply (colle (fun t => wc (g t)) (fun t => wc (F (g t))) m t).
     * apply (continuous_ext (fun t => if Rlt_dec t m then wd (g t) else wd (F (g t)))). intro v. unfold g'. now destruct (Rlt_dec v m). now apply (colle (fun t => wd (g t)) (fun t => wd (F (g t))) m t).
   + intros s t Hs Hst Ht. destruct (Rlt_dec t m) as [L|L]. rewrite !La by lra. now apply G3. destruct (Rlt_dec s m) as [L'|L'].
     * rewrite La by lra. rewrite Lb by lra. destruct (Req_dec t m) as [E|E]. subst t. eapply aS_ext; [apply exS_r|exact Ep|]. apply G3; lra.
       replace (c t-c s) with (c m-c s+(c t-c m)) by ring. apply (aS_tr 1 1 1 dl h _ (g m)). apply G3; lra. eapply aS_ext; [apply exS_s; exact Ep|apply exS_r|]. apply (aS_isoS F dl h (g m) (g t)); auto. apply G3; lra.
     * rewrite !Lb by lra. apply (aS_isoS F dl h (g s) (g t)); auto.
   + rewrite La by lra. apply exS_r.
   + rewrite Lb by lra. unfold F. rewrite nio_rot,ref_nio by auto. rewrite Nat.eqb_refl. lra.
   + intros k Hk Hkf. rewrite Lb by lra. unfold F. rewrite nio_rot,ref_nio by auto. destruct (Nat.eqb_spec f k); auto. congruence.
   + intro e. rewrite Lb by lra. unfold F. now rewrite rotS_n,ref_n. Qed.
Theorem plier (sg:nat->R) g c T : 0<T -> route g c T -> (forall f, (f<3)%nat -> 0<sg f*nio f (g 0)) -> exists z, relS z /\ (forall f, (f<3)%nat -> 0<=sg f*nio f z) /\ (forall e, ns e z = ns e (g T)) /\ aS (g 0) z (c T-c 0).
Proof. intros T0 R0 H.
 destruct (plier1 0 (sg 0%nat) g c T ltac:(lia) T0 R0 (H 0%nat ltac:(lia))) as [g1 [R1 [E1 [P1 [Q1 N1]]]]].
 destruct (plier1 1 (sg 1%nat) g1 c T ltac:(lia) T0 R1) as [g2 [R2 [E2 [P2 [Q2 N2]]]]]. rewrite (nio_ext _ _ _ E1). apply H. lia.
 destruct (plier1 2 (sg 2%nat) g2 c T ltac:(lia) T0 R2) as [g3 [R3 [E3 [P3 [Q3 N3]]]]]. rewrite (nio_ext _ _ _ E2),(nio_ext _ _ _ E1). apply H. lia.
 exists (g3 T). split. apply R3. lra. split; [|split].
 - intros [|[|[|f]]] Hf; [| |exact P3|lia]. rewrite (Q3 0%nat) by lia. rewrite (Q2 0%nat) by lia. exact P1. rewrite (Q3 1%nat) by lia. exact P2.
 - intro e. now rewrite N3,N2,N1.
 - destruct R3 as [_ [_ R3]]. eapply aS_ext; [|apply exS_r|apply (R3 0 T); lra]. eapply exS_t. exact E3. eapply exS_t. exact E2. exact E1. Qed.
End D.
