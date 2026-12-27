(* A curve which never bends downwards and stays below a level is flat; a curve which never bends upwards and stays above a level is flat. *)
From Coq Require Import Reals Lra. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Lemma mvt (f f':R->R) a b : (forall t, is_derive f t (f' t)) -> a<=b -> exists c, a<=c<=b /\ f b-f a = f' c*(b-a).
Proof. intros D ab. destruct (MVT_gen f a b f') as [c [Hc E]]. intros x _. apply D. intros x _. apply continuity_pt_filterlim,(ex_derive_continuous f). eexists. apply D. rewrite Rmin_left,Rmax_right in Hc by lra. now exists c. Qed.
Section B.
Variables f f' f'' : R->R. Hypotheses (D1:forall t, is_derive f t (f' t)) (D2:forall t, is_derive f' t (f'' t)).
Lemma slope_up : (forall t, 0<=f'' t) -> forall s t, s<=t -> f' s<=f' t.
Proof. intros H s t st. destruct (mvt f' f'' s t D2 st) as [c [_ E]]. assert (0<=f'' c*(t-s)) by (apply Rmult_le_pos; [apply H|lra]). lra. Qed.
Theorem flat_above C : (forall t, 0<=f'' t) -> (forall t, f t<=C) -> forall t, f'' t = 0.
Proof. intros H B. assert (Z: forall t, f' t = 0).
 { intro t. destruct (Rtotal_order (f' t) 0) as [N|[E|P]]; auto; exfalso.
   - set (d := (C-f t+1)/(-f' t)). assert (d0: 0<=d). { unfold d. pose proof (B t). apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. lra. } destruct (mvt f f' (t-d) t D1 ltac:(lra)) as [c [Hc E]]. pose proof (slope_up H c t ltac:(lra)) as S. pose proof (B (t-d)) as Bd. assert (f' c*d<=f' t*d) by (apply Rmult_le_compat_r; lra). assert (f' t*d = -(C-f t+1)) by (unfold d; field; lra). replace (t-(t-d)) with d in E by ring. lra.
   - set (d := (C-f t+1)/f' t). assert (d0: 0<=d). { unfold d. pose proof (B t). apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. lra. } destruct (mvt f f' t (t+d) D1 ltac:(lra)) as [c [Hc E]]. pose proof (slope_up H t c ltac:(lra)) as S. pose proof (B (t+d)) as Bd. assert (f' t*d<=f' c*d) by (apply Rmult_le_compat_r; lra). assert (f' t*d = C-f t+1) by (unfold d; field; lra). replace (t+d-t) with d in E by ring. lra. }
 intro t. pose proof (is_derive_unique f' t _ (D2 t)) as U. rewrite <- U. transitivity (Derive (fun _ => 0) t). apply Derive_ext. exact Z. apply Derive_const. Qed.
End B.
Theorem flat_below (f f' f'':R->R) C : (forall t, is_derive f t (f' t)) -> (forall t, is_derive f' t (f'' t)) -> (forall t, f'' t<=0) -> (forall t, C<=f t) -> forall t, f'' t = 0.
Proof. intros D1 D2 H B t. assert (E: -f'' t = 0). { apply (flat_above (fun t => -f t) (fun t => -f' t) (fun t => -f'' t)) with (C := -C). intro x. apply (is_derive_opp f). apply D1. intro x. apply (is_derive_opp f'). apply D2. intro x. specialize (H x). lra. intro x. specialize (B x). lra. } lra. Qed.
