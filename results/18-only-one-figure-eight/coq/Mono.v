(* Petits outils : croissance par le signe de la derivee, premier instant ou un niveau est atteint. *)
From Coq Require Import Reals Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Lemma mono (g dg:R->R) a b : a<=b -> (forall t, a<=t<=b -> is_derive g t (dg t)) -> (forall t, a<=t<=b -> 0<=dg t) -> g a<=g b.
Proof. intros ab D P. destruct (MVT_gen g a b dg) as [c [Hc E]]. - intros x Hx. apply D. rewrite Rmin_left,Rmax_right in Hx by auto. lra.
 - intros x Hx. rewrite Rmin_left,Rmax_right in Hx by auto. apply continuity_pt_filterlim. apply (ex_derive_continuous g). exists (dg x). now apply D.
 - rewrite Rmin_left,Rmax_right in Hc by auto. specialize (P c Hc). assert (0<=dg c*(b-a)) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma monoi (g dg:R->R) a b : a<=b -> (forall t, a<=t<=b -> is_derive g t (dg t)) -> (forall t, a<=t<=b -> dg t<=0) -> g b<=g a.
Proof. intros ab D P. assert (Q: -g a<=-g b). { apply (mono (fun t => -g t) (fun t => -dg t)); auto. intros t Ht. apply (is_derive_opp g t (dg t)). now apply D. intros t Ht. specialize (P t Ht). lra. } lra. Qed.
Lemma monos (g dg:R->R) a b : a<b -> (forall t, a<=t<=b -> is_derive g t (dg t)) -> (forall t, a<=t<=b -> 0<dg t) -> g a<g b.
Proof. intros ab D P. destruct (MVT_gen g a b dg) as [c [Hc E]]. - intros x Hx. apply D. rewrite Rmin_left,Rmax_right in Hx by lra. lra.
 - intros x Hx. rewrite Rmin_left,Rmax_right in Hx by lra. apply continuity_pt_filterlim. apply (ex_derive_continuous g). exists (dg x). now apply D.
 - rewrite Rmin_left,Rmax_right in Hc by lra. specialize (P c Hc). assert (0<dg c*(b-a)) by (apply Rmult_lt_0_compat; lra). lra. Qed.
Lemma eps_cont (g:R->R) x e : continuous g x -> 0<e -> exists d, 0<d /\ forall y, Rabs (y-x)<d -> Rabs (g y-g x)<e.
Proof. intros C E. destruct (proj1 (filterlim_locally g (g x)) C (mkposreal e E)) as [d Hd]. exists d. split. apply cond_pos. intros y Hy. now apply Hd. Qed.
(* premier instant ou le niveau L est atteint *)
Lemma premier (g:R->R) a b L : a<=b -> (forall t, a<=t<=b -> continuous g t) -> g a<L -> L<=g b -> exists u, a<u<=b /\ g u = L /\ forall t, a<=t<u -> g t<L.
Proof. intros ab C Ha Hb. set (E := fun t => a<=t<=b /\ forall s, a<=s<=t -> g s<L).
 destruct (completeness E) as [u [Hu1 Hu2]]. - exists b. intros t [Ht _]. lra. - exists a. split. lra. intros s Hs. replace s with a by lra. auto.
 - assert (au: a<=u). { apply Hu1. split. lra. intros s Hs. replace s with a by lra. auto. } assert (ub: u<=b) by (apply Hu2; intros t [Ht _]; lra).
   assert (B: forall t, a<=t<u -> g t<L). { intros t Ht. apply NNPP. intro N. assert (u<=t); [|lra]. apply Hu2. intros s [Hs Ks]. apply Rnot_lt_le. intro K. apply N. apply Ks. lra. }
   assert (G: g u = L). { apply Rle_antisym.
     - apply Rnot_lt_le. intro K. destruct (Rle_lt_dec u a) as [Q|Q]. replace u with a in K by lra. lra. destruct (eps_cont g u (g u-L) (C u ltac:(lra)) ltac:(lra)) as [d [d0 Hd]]. set (t := Rmax a (u-d/2)). assert (T: a<=t<u /\ Rabs (t-u)<d). { unfold t. split. split. apply Rmax_l. apply Rmax_lub_lt; lra. apply Rabs_def1. assert (Rmax a (u-d/2)<u) by (apply Rmax_lub_lt; lra). lra. pose proof (Rmax_r a (u-d/2)). lra. } destruct T as [T1 T2]. specialize (Hd t T2). apply Rabs_def2 in Hd. specialize (B t T1). lra.
     - apply Rnot_lt_le. intro K. assert (Ub: u<b). { destruct ub as [Q|Q]; auto. rewrite Q in K. lra. } destruct (eps_cont g u (L-g u) (C u ltac:(lra)) ltac:(lra)) as [d [d0 Hd]]. assert (S: E (Rmin b (u+d/2))). { split. split. apply Rmin_glb; lra. apply Rmin_l. intros s Hs. destruct (Rlt_dec s u). apply B; lra. assert (s<=u+d/2) by (eapply Rle_trans; [apply Hs|apply Rmin_r]). assert (Q: Rabs (s-u)<d) by (apply Rabs_def1; lra). specialize (Hd s Q). apply Rabs_def2 in Hd. lra. }
       specialize (Hu1 _ S). assert (u<Rmin b (u+d/2)) by (apply Rmin_glb_lt; lra). lra. }
   exists u. split; [|split; auto]. split; auto. destruct au as [Q|Q]; auto. rewrite <- Q in G. lra. Qed.
(* passage a la limite dans une inegalite aux deux bouts d'un intervalle ouvert *)
Lemma bouts (g f:R->R) a b K : a<b -> continuous g b -> continuous f a -> 0<=K -> (forall s t, a<s -> s<=t -> t<b -> g t<=K*f s) -> g b<=K*f a.
Proof. intros ab Cg Cf K0 H. apply Rnot_lt_le. intro N. set (e := (g b-K*f a)/(2*(K+1))). assert (e0: 0<e) by (apply Rdiv_lt_0_compat; lra). assert (Ee: e*(2*(K+1)) = g b-K*f a) by (unfold e; field; lra).
 destruct (eps_cont g b e Cg e0) as [d1 [d1p H1]]. destruct (eps_cont f a e Cf e0) as [d2 [d2p H2]]. set (m := (a+b)/2). set (t := Rmax m (b-d1/2)). set (s := Rmin m (a+d2/2)). assert (m1: a<m<b) by (unfold m; lra).
 assert (T: m<=t<b) by (unfold t; split; [apply Rmax_l|apply Rmax_lub_lt; lra]). assert (T2: b-d1/2<=t) by (unfold t; apply Rmax_r). assert (S: a<s<=m) by (unfold s; split; [apply Rmin_glb_lt; lra|apply Rmin_l]). assert (S2: s<=a+d2/2) by (unfold s; apply Rmin_r).
 specialize (H s t ltac:(lra) ltac:(lra) ltac:(lra)). specialize (H1 t ltac:(apply Rabs_def1; lra)). specialize (H2 s ltac:(apply Rabs_def1; lra)). apply Rabs_def2 in H1,H2. nra. Qed.
