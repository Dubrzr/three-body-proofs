(* A curve which, from some time on, bends always the same way and stays between two levels, tends to a limit. *)
From Coq Require Import Reals Lra Classical. From Coquelicot Require Import Coquelicot. Require Import Bend Bodies. Open Scope R_scope.
Section B.
Variables f f' f'' : R->R. Hypotheses (D1:forall t, is_derive f t (f' t)) (D2:forall t, is_derive f' t (f'' t)).
(* a nonincreasing curve, bounded below, has a limit *)
Lemma down T c : (forall t, T<=t -> f' t<=0) -> (forall t, c<=f t) -> settles f.
Proof. intros H B. set (E := fun y => exists t, T<=t /\ y = -f t). destruct (completeness E) as [s [U L]].
 { exists (-c). intros y [t [_ ->]]. specialize (B t). lra. } { exists (-f T). exists T. split; lra. }
 assert (M: forall s t, T<=s<=t -> f t<=f s). { intros a b [Ha Hb]. destruct (mvt f f' a b D1 Hb) as [x [Hx Ex]]. specialize (H x ltac:(lra)). assert (0<= -f' x*(b-a)) by (apply Rmult_le_pos; lra). lra. }
 exists (-s). intros eps e0. destruct (classic (exists t, T<=t /\ s-eps< -f t)) as [[t [Ht Hs]]|N].
 - exists t. intros u Hu. assert (-f u<=s) by (apply U; exists u; split; lra). pose proof (M t u ltac:(lra)). apply Rabs_le. lra.
 - exfalso. assert (s<=s-eps). { apply L. intros y [t [Ht ->]]. apply Rnot_lt_le. intro G. apply N. exists t. split; lra. } lra. Qed.
Theorem settle_up T c C : (forall t, T<=t -> 0<=f'' t) -> (forall t, c<=f t<=C) -> settles f.
Proof. intros H B. apply (down T c); [|intro t; apply B]. intros t Ht. apply Rnot_lt_le. intro P. set (d := (C-f t+1)/f' t). assert (d0: 0<=d). { unfold d. pose proof (B t). apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. lra. }
 destruct (mvt f f' t (t+d) D1 ltac:(lra)) as [x [Hx Ex]]. destruct (mvt f' f'' t x D2 ltac:(lra)) as [y [Hy Ey]]. assert (0<=f'' y*(x-t)) by (apply Rmult_le_pos; [apply H; lra|lra]). pose proof (B (t+d)) as Bd. assert (f' t*d<=f' x*d) by (apply Rmult_le_compat_r; lra). assert (f' t*d = C-f t+1) by (unfold d; field; lra). replace (t+d-t) with d in Ex by ring. lra. Qed.
End B.
Theorem settle_down (f f' f'':R->R) T c C : (forall t, is_derive f t (f' t)) -> (forall t, is_derive f' t (f'' t)) -> (forall t, T<=t -> f'' t<=0) -> (forall t, c<=f t<=C) -> settles f.
Proof. intros D1 D2 H B. destruct (settle_up (fun t => -f t) (fun t => -f' t) (fun t => -f'' t)) with (T := T) (c := -C) (C := -c) as [L HL].
 intro x. apply (is_derive_opp f). apply D1. intro x. apply (is_derive_opp f'). apply D2. intros t Ht. specialize (H t Ht). lra. intro t. specialize (B t). lra.
 exists (-L). intros eps e0. destruct (HL eps e0) as [T1 H1]. exists T1. intros t Ht. specialize (H1 t Ht). rewrite <- Rabs_Ropp. replace (-(f t- -L)) with (-f t-L) by ring. exact H1. Qed.
