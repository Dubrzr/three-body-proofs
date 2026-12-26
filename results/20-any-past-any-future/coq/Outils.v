(* Outils d'analyse reelle : recurrence le long de la droite, continuite, croissance. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Open Scope R_scope.
Lemma ind_reelle (P:R->Prop) T : (forall t, {P t}+{~P t}) -> P 0 -> (forall t, 0<=t<T -> P t -> exists d, 0<d /\ forall s, t<s<t+d -> P s) ->
 (forall t, 0<t<T -> (forall s, 0<=s<t -> P s) -> P t) -> forall t, 0<=t<T -> P t.
Proof. intros De P0 Ou Fe t1 Ht1. destruct (De t1) as [|N]; auto. exfalso. set (E := fun t => 0<=t<=t1 /\ forall s, 0<=s<=t -> P s).
 assert (B: bound E) by (exists t1; intros x [Hx _]; lra). assert (NE: exists x, E x). { exists 0. split. lra. intros s Hs. now replace s with 0 by lra. }
 destruct (completeness E B NE) as [m [U L]]. assert (m0: 0<=m). { apply U. split. lra. intros s Hs. now replace s with 0 by lra. } assert (m1: m<=t1) by (apply L; intros x [Hx _]; lra).
 assert (Q: forall s, 0<=s<m -> P s). { intros s Hs. destruct (De s) as [|n]; auto. exfalso. assert (m<=s); [|lra]. apply L. intros x [Hx Px]. destruct (Rle_dec x s); auto. exfalso. apply n,Px. lra. }
 assert (Pm: P m). { destruct (Req_dec m 0) as [->|n]; auto. apply Fe; auto. lra. } destruct (Req_dec m t1) as [e|n]. apply N. now rewrite <- e.
 destruct (Ou m ltac:(lra) Pm) as [d [d0 Hd]]. set (e := Rmin (d/2) (t1-m)). assert (e0: 0<e /\ e<=d/2 /\ e<=t1-m) by (unfold e; split; [apply Rmin_pos; lra|split; [apply Rmin_l|apply Rmin_r]]).
 assert (m+e<=m); [|lra]. apply U. split. lra. intros s Hs. destruct (Rlt_dec s m) as [a|a]. apply Q. lra. destruct (Req_dec s m) as [->|b]; auto. apply Hd. lra. Qed.
Lemma cont_ouv (h:R->R) t c : continuous h t -> c<h t -> exists d, 0<d /\ forall s, Rabs (s-t)<d -> c<h s.
Proof. intros C H. destruct (proj1 (filterlim_locally h (h t)) C (mkposreal (h t-c) ltac:(lra))) as [d Hd]. exists d. split. apply cond_pos. intros s Hs. specialize (Hd s Hs). change (Rabs (h s-h t)<h t-c) in Hd. apply Rabs_lt_between in Hd. lra. Qed.
Lemma cont_ferme (h:R->R) t c : 0<t -> continuous h t -> (forall s, 0<=s<t -> c<=h s) -> c<=h t.
Proof. intros t0 C H. destruct (Rle_dec c (h t)) as [|n]; auto. exfalso. destruct (cont_ouv (fun s => -h s) t (-c)) as [d [d0 Hd]]. apply (continuous_opp h). exact C. lra.
 set (s := Rmax 0 (t-d/2)). assert (Hs: 0<=s<t /\ t-d/2<=s) by (unfold s; split; [split; [apply Rmax_l|apply Rmax_lub_lt; lra]|apply Rmax_r]). pose proof (H s ltac:(lra)). specialize (Hd s). rewrite Rabs_left in Hd by lra. specialize (Hd ltac:(lra)). lra. Qed.
Lemma croit (h dh:R->R) a b : a<=b -> (forall t, a<=t<=b -> is_derive h t (dh t)) -> (forall t, a<t<b -> 0<=dh t) -> h a<=h b.
Proof. intros ab D N. destruct (Req_dec a b) as [->|n]. lra. destruct (MVT_cor2 h dh a b ltac:(lra)) as [c [E Hc]]. { intros c Hc. apply is_derive_Reals. now apply D. } specialize (N c Hc). assert (0<=dh c*(b-a)) by (apply Rmult_le_pos; lra). lra. Qed.
