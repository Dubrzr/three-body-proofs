(* Compacite en dimension finie : une fonction continue sur un ensemble ferme et borne atteint son minimum ; une famille bornee a un point d'accumulation. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Definition clo (m:nat) (r:R) (x y:nat->R) := forall k, (k<m)%nat -> Rabs (x k-y k)<r.
Fixpoint toT (n:nat) (x:nat->R) : Tn n R := match n with O => tt | S n => (x 0%nat,toT n (fun k => x (S k))) end.
Fixpoint ofT (n:nat) : Tn n R -> nat -> R := match n return Tn n R -> nat -> R with O => fun _ _ => 0 | S n => fun t k => match k with O => fst t | S k => ofT n (snd t) k end end.
Lemma to_bd n B : forall x, (forall k, (k<n)%nat -> Rabs (x k)<=B) -> bounded_n n (toT n (fun _ => -B)) (toT n (fun _ => B)) (toT n x).
Proof. induction n as [|n IH]; intros x H; cbn. exact I. split. apply Rabs_le_between. apply H. lia. apply IH. intros k Hk. apply H. lia. Qed.
Lemma clo_to n d : forall x (t:Tn n R), close_n n d (toT n x) t -> clo n d x (ofT n t).
Proof. induction n as [|n IH]; intros x t H k Hk. lia. destruct t as [t1 t2]. cbn in H. destruct H as [H1 H2]. destruct k as [|k]; cbn. exact H1. apply (IH (fun k => x (S k)) t2 H2 k). lia. Qed.
Lemma jauge m B (P:R->(nat->R)->Prop) : (forall r r' t, 0<r'<=r -> P r t -> P r' t) -> (forall t, exists r, 0<r<=1 /\ P r t) ->
 exists d, 0<d /\ forall x, (forall k, (k<m)%nat -> Rabs (x k)<=B) -> exists t r, d<=r /\ P r t /\ clo m r x t.
Proof. intros Mo Ex. assert (Bd: forall t:Tn m R, bound (fun r => 0<r<=1 /\ P r (ofT m t))) by (intro t; exists 1; intros r [H _]; lra). assert (Ne: forall t:Tn m R, exists r, 0<r<=1 /\ P r (ofT m t)) by (intro t; apply Ex).
 set (sp := fun t => proj1_sig (completeness _ (Bd t) (Ne t))). assert (Sp: forall t, is_lub (fun r => 0<r<=1 /\ P r (ofT m t)) (sp t)) by (intro t; unfold sp; destruct (completeness _ (Bd t) (Ne t)) as [s Hs]; exact Hs).
 assert (S0: forall t, 0<sp t). { intro t. destruct (Ne t) as [r [Hr Pr]]. destruct (Sp t) as [U _]. pose proof (U r (conj Hr Pr)). lra. }
 assert (Sh: forall t, P (sp t/2) (ofT m t)). { intro t. destruct (Sp t) as [U L]. pose proof (S0 t). destruct (classic (exists r, (0<r<=1 /\ P r (ofT m t)) /\ sp t/2<r)) as [[r [[Hr Pr] K]]|N]. apply (Mo r); auto. lra.
   exfalso. assert (sp t<=sp t/2); [|lra]. apply L. intros r Hr. apply Rnot_lt_le. intro K. apply N. now exists r. }
 assert (H2: forall t, 0<sp t/2) by (intro t; pose proof (S0 t); lra). destruct (compactness_value m (toT m (fun _ => -B)) (toT m (fun _ => B)) (fun t => mkposreal _ (H2 t))) as [d Hd]. exists d. split. apply cond_pos.
 intros x Hx. specialize (Hd (toT m x) (to_bd m B x Hx)). apply NNPP in Hd. destruct Hd as [t [_ [H1 H3]]]. exists (ofT m t),(sp t/2). split. exact H3. split. apply Sh. apply clo_to. exact H1. Qed.
Theorem mini m B (C:(nat->R)->Prop) (f:(nat->R)->R) : (exists z, C z) -> (forall z, C z -> forall k, (k<m)%nat -> Rabs (z k)<=B) -> (forall z, C z -> 0<=f z) ->
 (forall t, (forall r, 0<r -> exists z', C z' /\ clo m r z' t) -> exists z, C z /\ forall e, 0<e -> exists r, 0<r /\ forall z', C z' -> clo m r z' t -> Rabs (f z'-f z)<=e) -> exists z, C z /\ forall z', C z' -> f z<=f z'.
Proof. intros [z0 Z0] Bo Po Cl. apply NNPP. intro N. destruct (completeness (fun y => exists z, C z /\ y = -f z)) as [s [U L]]. exists 0. intros y [z [Cz ->]]. pose proof (Po z Cz). lra. exists (-f z0). now exists z0.
 assert (Gt: forall z, C z -> -s<f z). { intros z Cz. assert (-f z<=s) by (apply U; now exists z). destruct (Req_dec (f z) (-s)) as [E|E]; [|lra]. exfalso. apply N. exists z. split; auto. intros z' Cz'. assert (-f z'<=s) by (apply U; now exists z'). lra. }
 destruct (jauge m B (fun r t => forall z', C z' -> clo m r z' t -> -s+r<=f z')) as [d [d0 Hd]].
 - intros r r' t Hr H z' Cz' K. assert (-s+r<=f z'); [|lra]. apply H; auto. intros k Hk. pose proof (K k Hk). lra.
 - intro t. destruct (classic (forall r, 0<r -> exists z', C z' /\ clo m r z' t)) as [A|A].
   + destruct (Cl t A) as [z [Cz K]]. pose proof (Gt z Cz) as g. destruct (K ((f z+s)/2) ltac:(lra)) as [r [r0 Hr]]. exists (Rmin 1 (Rmin r ((f z+s)/2))). pose proof (Rmin_l 1 (Rmin r ((f z+s)/2))). pose proof (Rmin_r 1 (Rmin r ((f z+s)/2))). pose proof (Rmin_l r ((f z+s)/2)). pose proof (Rmin_r r ((f z+s)/2)).
     split. split; auto. apply Rmin_glb_lt. lra. apply Rmin_glb_lt; lra. intros z' Cz' c. pose proof (Hr z' Cz') as q. assert (Q: Rabs (f z'-f z)<=(f z+s)/2) by (apply q; intros k Hk; pose proof (c k Hk); lra). apply Rabs_le_between in Q. lra.
   + apply not_all_ex_not in A as [r A]. apply imply_to_and in A as [r0 A]. exists (Rmin 1 r). pose proof (Rmin_l 1 r). pose proof (Rmin_r 1 r). split. split; auto. apply Rmin_glb_lt; lra. intros z' Cz' c. exfalso. apply A. exists z'. split; auto. intros k Hk. pose proof (c k Hk). lra.
 - assert (Q: s<=s-d); [|lra]. apply L. intros y [z [Cz ->]]. destruct (Hd z (Bo z Cz)) as [t [r [H1 [H2 H3]]]]. pose proof (H2 z Cz H3). lra. Qed.
Theorem grappe m B (F:nat->(nat->R)->Prop) : (forall N z, F N z -> forall k, (k<m)%nat -> Rabs (z k)<=B) -> (forall N0, exists N z, (N0<=N)%nat /\ F N z) -> exists t, forall r, 0<r -> forall N0, exists N z, (N0<=N)%nat /\ F N z /\ clo m r z t.
Proof. intros Bo Ne. apply NNPP. intro A. destruct (jauge m B (fun r t => forall N z, 1<=INR N*r -> F N z -> ~clo m r z t)) as [d [d0 Hd]].
 - intros r r' t Hr H N z h Fz c. apply (H N z); auto. eapply Rle_trans; [exact h|]. apply Rmult_le_compat_l. apply pos_INR. lra. intros k Hk. pose proof (c k Hk). lra.
 - intro t. apply not_ex_all_not with (n:=t) in A. apply not_all_ex_not in A as [r A]. apply imply_to_and in A as [r0 A]. apply not_all_ex_not in A as [N0 A]. pose proof (pos_INR N0) as P0. set (q := Rmin 1 (Rmin r (/(INR N0+1)))). assert (q0: 0<q) by (apply Rmin_glb_lt; [lra|apply Rmin_glb_lt; [lra|apply Rinv_0_lt_compat; lra]]).
   assert (q1: q<=1) by apply Rmin_l. assert (q2: q<=r) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_l]). assert (q3: q<=/(INR N0+1)) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_r]). exists q. split. lra.
   intros N z h Fz c. apply A. exists N,z. split; [|split; auto; intros k Hk; pose proof (c k Hk); lra]. apply INR_le. assert (H: INR N*q<=INR N*/(INR N0+1)) by (apply Rmult_le_compat_l; auto; apply pos_INR). assert (K: 1*(INR N0+1)<=INR N*/(INR N0+1)*(INR N0+1)) by (apply Rmult_le_compat_r; lra). rewrite Rmult_assoc,Rinv_l in K by lra. lra.
 - destruct (nfloor_ex (/d)) as [n [_ Hn]]. apply Rlt_le,Rinv_0_lt_compat; auto. destruct (Ne (S n)) as [N [z [HN Fz]]]. destruct (Hd z (Bo N z Fz)) as [t [r [H1 [H2 H3]]]]. apply (H2 N z); auto. assert (INR n+1<=INR N) by (rewrite <- S_INR; now apply le_INR). assert (1<=INR N*d). { assert (/d*d<=INR N*d) by (apply Rmult_le_compat_r; lra). rewrite Rinv_l in H0 by lra. lra. } eapply Rle_trans; [exact H0|]. apply Rmult_le_compat_l; auto. apply pos_INR. Qed.
