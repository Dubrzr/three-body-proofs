(* Valeurs intermediaires, premier passage, traversee d'une bande, points d'accumulation. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Outils. Open Scope R_scope.
Definition ctn (g:R->R) a b := forall t, a<=t<=b -> continuous g t.
Lemma ctn_inc g a b a' b' : a<=a' -> b'<=b -> ctn g a b -> ctn g a' b'. Proof. intros H K C t Ht. apply C. lra. Qed.
(* premier zero *)
Lemma premier g a b : a<=b -> ctn g a b -> 0<g a -> g b<=0 -> exists c, a<c<=b /\ g c = 0 /\ forall t, a<=t<c -> 0<g t.
Proof. intros ab C Ga Gb. set (E := fun t => a<=t<=b /\ forall s, a<=s<=t -> 0<g s). assert (Ea: E a) by (split; [lra|]; intros s Hs; now replace s with a by lra).
 destruct (completeness E) as [c [U L]]. exists b. intros t [Ht _]. lra. now exists a.
 assert (ac: a<=c) by (now apply U). assert (cb: c<=b) by (apply L; intros t [Ht _]; lra).
 assert (Pos: forall t, a<=t<c -> 0<g t). { intros t Ht. destruct (Rlt_dec 0 (g t)) as [|n]; auto. exfalso. assert (c<=t); [|lra]. apply L. intros s [Hs Ps]. destruct (Rle_dec s t); auto. exfalso. apply n,Ps. lra. }
 assert (Gc: g c<=0). { apply Rnot_lt_le. intro G. destruct (cont_ouv g c 0 (C c ltac:(lra)) G) as [d [d0 Hd]]. destruct (Req_dec c b) as [e|n]. rewrite e in G. lra. set (t := Rmin b (c+d/2)). assert (Ht: c<t /\ t<=b /\ t<=c+d/2) by (unfold t; split; [apply Rmin_glb_lt; lra|split; [apply Rmin_l|apply Rmin_r]]).
   assert (t<=c); [|lra]. apply U. split. lra. intros s Hs. destruct (Rlt_dec s c). apply Pos; lra. apply Hd. rewrite Rabs_right; lra. }
 assert (ac': a<c) by (destruct (Req_dec a c) as [e|n]; [rewrite <- e in Gc; lra|lra]). exists c. split. lra. split; auto. apply Rle_antisym; auto. apply Rnot_lt_le. intro G. destruct (cont_ouv (fun t => -g t) c 0) as [d [d0 Hd]]. apply (continuous_opp g). apply C. lra. lra.
 set (t := Rmax a (c-d/2)). assert (Ht: t<c /\ a<=t /\ c-d/2<=t) by (unfold t; split; [apply Rmax_lub_lt; lra|split; [apply Rmax_l|apply Rmax_r]]). pose proof (Pos t ltac:(lra)). specialize (Hd t). rewrite Rabs_left in Hd by lra. specialize (Hd ltac:(lra)). lra. Qed.
Lemma ctn_af g a b k c : ctn g a b -> ctn (fun t => k*g t+c) a b.
Proof. intros C t Ht. apply (continuous_plus (fun t => k*g t) (fun _ => c)). apply (continuous_scal_r k g). now apply C. apply continuous_const. Qed.
Lemma ivt g a b y : a<=b -> ctn g a b -> g a<=y<=g b \/ g b<=y<=g a -> exists c, a<=c<=b /\ g c = y.
Proof. intros ab C H. destruct (Req_dec (g a) y) as [E|N]. exists a. split; auto. lra. destruct H as [H|H].
 - destruct (premier (fun t => -1*g t+y) a b ab (ctn_af _ _ _ _ _ C)) as [c [Hc [E _]]]; try lra. exists c. split; lra.
 - destruct (premier (fun t => 1*g t+-y) a b ab (ctn_af _ _ _ _ _ C)) as [c [Hc [E _]]]; try lra. exists c. split; lra. Qed.
(* traversee d'une bande, de haut en bas *)
Lemma bande g a b lo hi : a<=b -> lo<hi -> ctn g a b -> hi<=g a -> g b<=lo -> exists s1 s2, a<=s1 /\ s1<s2 /\ s2<=b /\ g s1 = hi /\ g s2 = lo /\ forall s, s1<=s<=s2 -> lo<=g s<=hi.
Proof. intros ab lh C Ga Gb. destruct (premier (fun t => 1*g t+-lo) a b ab (ctn_af _ _ _ _ _ C)) as [s2 [Hs2 [E2 P2]]]; try lra.
 destruct (premier (fun t => -1*g (s2-t)+hi) 0 (s2-a)) as [c [Hc [E1 P1]]]; try lra.
 { apply (ctn_af (fun t => g (s2-t))). intros t Ht. apply (continuous_comp (fun t => s2-t) g). apply (continuous_minus (fun _ => s2) (fun t => t)). apply continuous_const. apply continuous_id. apply C. lra. } { rewrite Rminus_0_r. lra. } { replace (s2-(s2-a)) with a by ring. lra. }
 exists (s2-c),s2. repeat split; try lra. destruct (Req_dec s s2) as [->|n]. lra. specialize (P2 s ltac:(lra)). lra. destruct (Req_dec s (s2-c)) as [->|n]. lra. specialize (P1 (s2-s) ltac:(lra)). replace (s2-(s2-s)) with s in P1 by ring. lra. Qed.
Lemma bande2 g a b lo hi : a<=b -> lo<hi -> ctn g a b -> g a<=lo -> hi<=g b -> exists s1 s2, a<=s1 /\ s1<s2 /\ s2<=b /\ g s1 = lo /\ g s2 = hi /\ forall s, s1<=s<=s2 -> lo<=g s<=hi.
Proof. intros ab lh C Ga Gb. destruct (bande (fun t => -1*g t+0) a b (-hi) (-lo) ab ltac:(lra) (ctn_af _ _ _ _ _ C)) as [s1 [s2 [A1 [A2 [A3 [A4 [A5 A6]]]]]]]; try lra. exists s1,s2. repeat split; try lra; specialize (A6 s H); lra. Qed.
(* minimum strictement positif sur un segment *)
Lemma mini g a b : a<=b -> ctn g a b -> (forall t, a<=t<=b -> 0<g t) -> exists m, 0<m /\ forall t, a<=t<=b -> m<=g t.
Proof. intros ab C P. destruct (continuity_ab_min g a b ab) as [m [Hm Im]]. intros t Ht. apply continuity_pt_filterlim. now apply C. exists (g m). split. apply P; lra. intros t Ht. apply Hm; lra. Qed.
Lemma maxi g a b : a<=b -> ctn g a b -> exists m, forall t, a<=t<=b -> g t<=m.
Proof. intros ab C. destruct (continuity_ab_maj g a b ab) as [m [Hm Im]]. intros t Ht. apply continuity_pt_filterlim. now apply C. now exists (g m). Qed.
Lemma signe (g:R->R) A B : A<0<B -> (forall t, A<t<B -> continuous g t) -> (forall t, A<t<B -> g t<>0) -> 0<g 0 -> forall t, A<t<B -> 0<g t.
Proof. intros H C N P t Ht. destruct (Rlt_dec 0 (g t)) as [|n]; auto. exfalso. destruct (Rle_dec 0 t).
 - destruct (ivt g 0 t 0) as [c [Hc E]]; try lra. intros s Hs. apply C. lra. apply (N c); auto. lra.
 - destruct (ivt g t 0 0) as [c [Hc E]]; try lra. intros s Hs. apply C. lra. apply (N c); auto. lra. Qed.
(* point d'accumulation d'une suite de points du plan contenue dans un rectangle *)
Lemma accu (r p:nat->R) a b c d : (forall n, a<=r n<=b) -> (forall n, c<=p n<=d) -> exists r0 p0, forall e N, 0<e -> exists n, (N<=n)%nat /\ Rabs (r n-r0)<e /\ Rabs (p n-p0)<e.
Proof. intros Hr Hp. set (R1 := fun x => forall N, exists n, (N<=n)%nat /\ x<=r n). destruct (completeness R1) as [r0 [U L]]. exists b. intros x Hx. destruct (Hx 0%nat) as [n [_ Hn]]. pose proof (Hr n). lra. exists a. intro N. exists N. split; auto. apply Hr.
 set (P1 := fun x => forall e N, 0<e -> exists n, (N<=n)%nat /\ Rabs (r n-r0)<e /\ x<=p n).
 assert (Inf: forall e, 0<e -> exists N0, forall n, (N0<=n)%nat -> r n<r0+e). { intros e He. apply NNPP. intro A. assert (R1 (r0+e)). { intro N. apply NNPP. intro B. apply A. exists N. intros n Hn. apply Rnot_le_lt. intro G. apply B. now exists n. } pose proof (U _ H). lra. }
 assert (Sup: forall e N, 0<e -> exists n, (N<=n)%nat /\ r0-e<r n). { intros e N He. apply NNPP. intro A. assert (r0<=r0-e); [|lra]. apply L. intros x Hx. apply Rnot_lt_le. intro G. destruct (Hx N) as [n [Hn Kn]]. apply A. exists n. split; auto. lra. }
 destruct (completeness P1) as [p0 [V M]]. exists d. intros x Hx. destruct (Hx 1 0%nat ltac:(lra)) as [n [_ [_ Hn]]]. pose proof (Hp n). lra.
 { exists c. intros e N He. destruct (Inf e He) as [N0 H0]. destruct (Sup e (N+N0)%nat He) as [n [Hn Kn]]. exists n. split. lia. split. specialize (H0 n ltac:(lia)). apply Rabs_def1; lra. apply Hp. }
 exists r0,p0. intros e N He. assert (A: ~P1 (p0+e)) by (intro A; pose proof (V _ A); lra). apply not_all_ex_not in A as [e1 A]. apply not_all_ex_not in A as [N1 A]. apply imply_to_and in A as [e1p A].
 assert (B: exists x, P1 x /\ p0-e<x). { apply NNPP. intro B. assert (p0<=p0-e); [|lra]. apply M. intros x Hx. apply Rnot_lt_le. intro G. apply B. now exists x. } destruct B as [x [Px Hx]].
 destruct (Px (Rmin e e1) (N+N1)%nat (Rmin_pos _ _ He e1p)) as [n [Hn [K1 K2]]]. pose proof (Rmin_l e e1). pose proof (Rmin_r e e1). exists n. split. lia. split. lra. assert (p n<p0+e) by (apply Rnot_le_lt; intro G; apply A; exists n; split; [lia|split; [lra|auto]]). apply Rabs_def1; lra. Qed.
