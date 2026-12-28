(* Une fonction voisine n'a pas plus de zeros, quand les zeros sont simples et que les bouts ne sont pas des zeros. *)
From Coq Require Import Reals Lra Lia Psatz List Classical Arith. From Coquelicot Require Import Coquelicot.
Require Import Mono. Import ListNotations. Open Scope R_scope.
Lemma tiroirs {A B} (Q:A->B->Prop) : forall l' l, NoDup l' -> (forall z, In z l' -> exists y, In y l /\ Q z y) -> (forall z1 z2 y, In z1 l' -> In z2 l' -> Q z1 y -> Q z2 y -> z1 = z2) -> (length l'<=length l)%nat.
Proof. induction l' as [|z r IH]; intros l N E I. simpl. lia. inversion N as [|? ? Nz Nr]; subst. destruct (E z (or_introl eq_refl)) as [y [Hy Qy]]. destruct (in_split _ _ Hy) as [l1 [l2 ->]]. rewrite app_length. cbn [length]. assert (K: (length r<=length (l1++l2))%nat).
 { apply IH; auto. intros z2 H2. destruct (E z2 (or_intror H2)) as [y2 [Hy2 Q2]]. exists y2. split; auto. apply in_app_or in Hy2. apply in_or_app. destruct Hy2 as [|[->|]]; auto. exfalso. apply Nz. replace z with z2; auto. apply (I z2 z y2); simpl; auto.
   intros z1 z2 y0 H1 H2. apply I; simpl; auto. } rewrite app_length in K. lia. Qed.
Section Z.
Variables (g g':R->R)(T:R). Hypotheses (T0:0<=T)(Dg:forall t, 0<=t<=T -> is_derive g t (g' t))(Cg:forall t, 0<=t<=T -> continuous g' t)(g0:g 0<>0)(gT:g T<>0)(Si:forall t, 0<=t<=T -> g t = 0 -> g' t<>0).
Lemma cg t : 0<=t<=T -> continuous g t. Proof. intro H. apply (ex_derive_continuous g). exists (g' t). auto. Qed.
Lemma mini : exists c, 0<c /\ forall t, 0<=t<=T -> c<=Rabs (g t)+Rabs (g' t).
Proof. destruct (continuity_ab_min (fun t => Rabs (g t)+Rabs (g' t)) 0 T T0) as [m [Hm Im]].
 - intros t Ht. apply continuity_pt_filterlim. apply (continuous_plus (fun t => Rabs (g t)) (fun t => Rabs (g' t))). apply (continuous_comp g Rabs). now apply cg. apply continuous_Rabs. apply (continuous_comp g' Rabs). now apply Cg. apply continuous_Rabs.
 - exists (Rabs (g m)+Rabs (g' m)). split; auto. pose proof (Rabs_pos (g m)). pose proof (Rabs_pos (g' m)). destruct (Req_dec (g m) 0) as [Z|Z]. pose proof (Rabs_pos_lt _ (Si m Im Z)). lra. pose proof (Rabs_pos_lt _ Z). lra. Qed.
(* valeur atteinte entre deux points *)
Lemma entre (f:R->R) a b : a<=b -> (forall t, a<=t<=b -> continuous f t) -> f a<=0<=f b \/ f b<=0<=f a -> exists c, a<=c<=b /\ f c = 0.
Proof. intros ab C [H|H].
 - destruct (Req_dec (f a) 0) as [Z|Z]. exists a. split; auto. lra. destruct (premier f a b 0 ab C ltac:(lra) ltac:(lra)) as [u [Hu [Eu _]]]. exists u. split; auto. lra.
 - destruct (Req_dec (f a) 0) as [Z|Z]. exists a. split; auto. lra. destruct (premier (fun t => -f t) a b 0 ab) as [u [Hu [Eu _]]]; try lra. intros t Ht. apply (continuous_opp f). now apply C. exists u. split; lra. Qed.
Theorem zeros_voisins l : (forall t, 0<t<T -> g t = 0 -> In t l) -> exists c, 0<c /\ forall (G G':R->R), (forall t, 0<=t<=T -> is_derive G t (G' t)) -> (forall t, 0<=t<=T -> Rabs (G t-g t)<=c /\ Rabs (G' t-g' t)<=c) -> forall l', NoDup l' -> (forall z, In z l' -> 0<=z<=T /\ G z = 0) -> (length l'<=length l)%nat.
Proof. intro Hl. destruct mini as [m [m0 Hm]].
 assert (U: uniform_continuity g' (fun c => 0<=c<=T)). { apply Heine. apply compact_P3. intros t Ht. apply continuity_pt_filterlim. now apply Cg. }
 destruct (U (mkposreal (m/4) ltac:(lra))) as [d1 Hd1]. cbn in Hd1. pose proof (cond_pos d1) as d1p.
 destruct (eps_cont g 0 (Rabs (g 0)/2) (cg 0 ltac:(lra))) as [d2 [d2p Hd2]]. pose proof (Rabs_pos_lt _ g0). lra. destruct (eps_cont g T (Rabs (g T)/2) (cg T ltac:(lra))) as [d3 [d3p Hd3]]. pose proof (Rabs_pos_lt _ gT). lra.
 set (d := Rmin d1 (Rmin d2 d3)/2). assert (Dd: 0<d /\ d<d1 /\ d<d2 /\ d<d3). { pose proof (Rmin_l d1 (Rmin d2 d3)). pose proof (Rmin_r d1 (Rmin d2 d3)). pose proof (Rmin_l d2 d3). pose proof (Rmin_r d2 d3). assert (0<Rmin d1 (Rmin d2 d3)) by (repeat apply Rmin_glb_lt; auto). unfold d. lra. }
 pose proof (Rabs_pos_lt _ g0) as k0. pose proof (Rabs_pos_lt _ gT) as kT. set (k := Rmin (Rabs (g 0)) (Rabs (g T))). assert (Kk: 0<k /\ k<=Rabs (g 0) /\ k<=Rabs (g T)) by (unfold k; split; [now apply Rmin_glb_lt|split; [apply Rmin_l|apply Rmin_r]]).
 set (c := Rmin (m/8) (Rmin (k/4) (d*m/16))). assert (Cc: 0<c /\ c<=m/8 /\ c<=k/4 /\ c<=d*m/16). { assert (0<d*m) by (apply Rmult_lt_0_compat; lra). unfold c. split. repeat apply Rmin_glb_lt; lra. split. apply Rmin_l. split; (eapply Rle_trans; [apply Rmin_r|]). apply Rmin_l. apply Rmin_r. }
 exists c. split. lra. intros G G' DG CG l' Nd Hl'.
 (* pres d'un zero z de G : g' garde un signe et reste grand *)
 assert (Loc: forall z, 0<=z<=T -> G z = 0 -> d<z /\ z<T-d /\ exists s, (s = 1 \/ s = -1) /\ forall t, z-d<=t<=z+d -> m/2<=s*g' t).
 { intros z Hz Gz. destruct (CG z Hz) as [C1 C2]. rewrite Gz in C1. assert (gz: Rabs (g z)<=c) by (replace (g z) with (-(0-g z)) by ring; now rewrite Rabs_Ropp).
   assert (z1: d<z). { apply Rnot_le_lt. intro N. specialize (Hd2 z ltac:(rewrite Rabs_right; lra)). assert (Rabs (g 0)<=Rabs (g z)+Rabs (g z-g 0)). { pose proof (Rabs_triang (g z) (-(g z-g 0))) as Tr. rewrite Rabs_Ropp in Tr. replace (g z+-(g z-g 0)) with (g 0) in Tr by ring. exact Tr. } lra. }
   assert (z2: z<T-d). { apply Rnot_le_lt. intro N. specialize (Hd3 z ltac:(rewrite Rabs_left1; lra)). assert (Rabs (g T)<=Rabs (g z)+Rabs (g z-g T)). { pose proof (Rabs_triang (g z) (-(g z-g T))) as Tr. rewrite Rabs_Ropp in Tr. replace (g z+-(g z-g T)) with (g T) in Tr by ring. exact Tr. } lra. }
   split; auto. split; auto. pose proof (Hm z Hz) as Hmz. assert (P: 7/8*m<=Rabs (g' z)) by lra. assert (Q: forall t, z-d<=t<=z+d -> Rabs (g' t-g' z)<m/4) by (intros t Ht; apply Hd1; try lra; apply Rabs_def1; lra).
   destruct (Rle_dec 0 (g' z)) as [S|S]; [exists 1|exists (-1)]; (split; [auto|]); intros t Ht; specialize (Q t Ht); apply Rabs_def2 in Q. rewrite Rabs_right in P by lra. lra. rewrite Rabs_left in P by lra. lra. }
 apply (tiroirs (fun z y => z-d/2<=y<=z+d/2 /\ g y = 0) l' l Nd).
 - intros z Iz. destruct (Hl' z Iz) as [Hz Gz]. destruct (Loc z Hz Gz) as [z1 [z2 [s [Es Hs]]]]. destruct (CG z Hz) as [C1 _]. rewrite Gz in C1. apply Rabs_le_between in C1.
   assert (V: s*g (z-d/2)<=0<=s*g (z+d/2)).
   { assert (M1: s*g (z-d/2)-m/2*(z-d/2)<=s*g z-m/2*z). { apply (mono (fun t => s*g t-m/2*t) (fun t => s*g' t-m/2)). lra. intros t Ht. eapply is_derive_ext_loc; [apply filter_forall; reflexivity|]. evar_last. apply (is_derive_minus (V:=R_NormedModule) (fun t => s*g t) (fun t => m/2*t)). apply (is_derive_scal g). apply Dg. lra. apply (is_derive_scal (fun t => t)). apply (is_derive_id (K:=R_AbsRing)). unfold minus,plus,opp; simpl. change (@one R_AbsRing) with 1. ring. intros t Ht. pose proof (Hs t ltac:(lra)). lra. }
     assert (M2: s*g z-m/2*z<=s*g (z+d/2)-m/2*(z+d/2)). { apply (mono (fun t => s*g t-m/2*t) (fun t => s*g' t-m/2)). lra. intros t Ht. eapply is_derive_ext_loc; [apply filter_forall; reflexivity|]. evar_last. apply (is_derive_minus (V:=R_NormedModule) (fun t => s*g t) (fun t => m/2*t)). apply (is_derive_scal g). apply Dg. lra. apply (is_derive_scal (fun t => t)). apply (is_derive_id (K:=R_AbsRing)). unfold minus,plus,opp; simpl. change (@one R_AbsRing) with 1. ring. intros t Ht. pose proof (Hs t ltac:(lra)). lra. }
     assert (Sg: -c<=s*g z<=c) by (destruct Es as [-> | ->]; lra). lra. }
   destruct (entre g (z-d/2) (z+d/2)) as [y [Hy Ey]]. lra. intros t Ht. apply cg. lra. destruct Es as [-> | ->]; [left|right]; lra. exists y. split; [|auto]. apply Hl; auto. lra.
 - intros a b y Ia Ib [Ha _] [Hb _]. destruct (Hl' a Ia) as [Ra Ga]. destruct (Hl' b Ib) as [Rb Gb]. assert (W: forall a b, a<b -> b<=a+d -> 0<=a<=T -> 0<=b<=T -> G a = 0 -> G b = 0 -> False).
   { clear a b Ia Ib Ha Hb Ra Ga Rb Gb. intros a b ab bd Ra Rb Ga Gb. destruct (Loc a Ra Ga) as [_ [_ [s [Es Hs]]]]. destruct (MVT_gen G a b G') as [w [Hw Ew]]. intros t Ht. rewrite Rmin_left,Rmax_right in Ht by lra. apply DG. lra. intros t Ht. rewrite Rmin_left,Rmax_right in Ht by lra. apply continuity_pt_filterlim. apply (ex_derive_continuous G). exists (G' t). apply DG. lra. rewrite Rmin_left,Rmax_right in Hw by lra.
     rewrite Ga,Gb in Ew. assert (Gw: G' w = 0) by nra. destruct (CG w ltac:(lra)) as [_ C2]. rewrite Gw in C2. apply Rabs_le_between in C2. pose proof (Hs w ltac:(lra)) as H1. destruct Es as [-> | ->]; lra. }
   destruct (Rtotal_order a b) as [L|[L|L]]; auto; exfalso. apply (W a b); auto; lra. apply (W b a); auto; lra. Qed.
End Z.
