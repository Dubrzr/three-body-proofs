(* The area form is conserved ; the derivative of the next state is a matrix of determinant 1. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Bar Bar2 Rev Open Alg Var Grow Deriv Curve. Require Motion. Open Scope R_scope.

Section Omega.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Notation D := (D e). Notation arc := (arc e). Notation st := (st e). Notation fS := (fS e). Notation fX := (fX e).

(* two variations q, r along the same curve z *)
Definition om (z q r : nat -> R) := (dc1 z q*r 2%nat - dc1 z r*q 2%nat) + (dc2 z q*r 3%nat - dc2 z r*q 3%nat).
Definition gg (z q : nat -> R) := 2*z 4%nat*q 6%nat/z 6%nat + 2*e*z 0%nat*dc1 z q/z 6%nat - q 4%nat.
Lemma half (z q r : R -> nat -> R) u : 0 < z u 6%nat -> 0 < z u 0%nat -> inv (z u) -> JJ4 (z u) (q u) -> JJ4 (z u) (r u) ->
  aa1 z q u*bb1 e z r u - aa1 z r u*bb1 e z q u = 2*(dc1 (z u) (q u)*r u 2%nat - dc1 (z u) (r u)*q u 2%nat) + (q u 7%nat*gg (z u) (r u) - r u 7%nat*gg (z u) (q u))/z u 6%nat^2.
Proof.
intros P X I (_ & Jq & _) (_ & Jr & _). set (c := z u 6%nat*z u 0%nat). assert (cp : 0 < c) by (now apply Rmult_lt_0_compat). set (w := z u 2%nat) in *. set (dq := dc1 (z u) (q u)). set (dr := dc1 (z u) (r u)). set (phi := Motion.Fo e (rr1 z u) (rr2 z u)).
assert (S1 : aa1 z q u*bb1 e z r u - aa1 z r u*bb1 e z q u = 2*(dq*r u 2%nat - dr*q u 2%nat) + (dr*q u 7%nat - dq*r u 7%nat)*(2*c*phi + w^2/c^3) - (q u 7%nat*(w*r u 2%nat) - r u 7%nat*(w*q u 2%nat))/c^2).
{ unfold aa1, bb1, pp1. fold c w dq dr phi. field. lra. }
rewrite S1, Jq, Jr. destruct I as (i1 & i2 & _). fold w in i2. rewrite i2. assert (Ph : phi = -/c^4 + e/z u 6%nat^4). { unfold phi, Motion.Fo. replace (rr1 z u + rr2 z u) with (z u 6%nat^2) by (unfold rr1, rr2; transitivity (z u 6%nat^2*(z u 0%nat^2+z u 1%nat^2)); [rewrite i1; ring|ring]). unfold rr1. fold c. field. lra. }
rewrite Ph. unfold gg, dq, dr, dc1, c. field. lra.
Qed.
Lemma gg_sum z q : 0 < z 6%nat -> inv z -> JJ4 z q -> gg z q + gg (exch z) (exch q) = 0.
Proof.
intros P (i1 & _ & _ & i4) (j1 & _ & _ & j4). unfold gg, dc1. cbn [exch].
assert (E : 2*z 4%nat*q 6%nat/z 6%nat + 2*e*z 0%nat*(q 6%nat*z 0%nat+z 6%nat*q 0%nat)/z 6%nat - q 4%nat + (2*z 5%nat*q 6%nat/z 6%nat + 2*e*z 1%nat*(q 6%nat*z 1%nat+z 6%nat*q 1%nat)/z 6%nat - q 5%nat)
  = 2*q 6%nat/z 6%nat*(z 4%nat+z 5%nat+e*(z 0%nat^2+z 1%nat^2)) + 2*e*(z 0%nat*q 0%nat+z 1%nat*q 1%nat) - (q 4%nat+q 5%nat)) by (field; lra).
rewrite E, i1, j1. replace (z 4%nat+z 5%nat+e*1) with (- z 6%nat^2) by lra. replace (q 4%nat+q 5%nat) with (- (2*z 6%nat*q 6%nat)) by lra. field. lra.
Qed.
Lemma whole (z q r : R -> nat -> R) u : 0 < z u 6%nat -> 0 < z u 0%nat -> 0 < z u 1%nat -> inv (z u) -> JJ4 (z u) (q u) -> JJ4 (z u) (r u) ->
  (aa1 z q u*bb1 e z r u - aa1 z r u*bb1 e z q u) + (aa2 z q u*bb2 e z r u - aa2 z r u*bb2 e z q u) = 2*om (z u) (q u) (r u).
Proof.
intros P X1 X2 I Jq Jr. assert (H1 := half z q r u P X1 I Jq Jr). assert (H2 := half (fun u => exch (z u)) (fun u => exch (q u)) (fun u => exch (r u)) u P X2 (exch_inv e _ I) (JJ_exch _ _ Jq) (JJ_exch _ _ Jr)).
change (aa1 (fun u => exch (z u)) (fun u => exch (q u)) u) with (aa2 z q u) in H2. change (aa1 (fun u => exch (z u)) (fun u => exch (r u)) u) with (aa2 z r u) in H2. change (bb1 e (fun u => exch (z u)) (fun u => exch (r u)) u) with (bb2 e z r u) in H2. change (bb1 e (fun u => exch (z u)) (fun u => exch (q u)) u) with (bb2 e z q u) in H2.
cbv beta in H2. change (dc1 (exch (z u)) (exch (q u))) with (dc2 (z u) (q u)) in H2. change (dc1 (exch (z u)) (exch (r u))) with (dc2 (z u) (r u)) in H2. cbn [exch] in H2.
assert (Sq := gg_sum (z u) (q u) P I Jq). assert (Sr := gg_sum (z u) (r u) P I Jr). rewrite H1, H2. unfold om. replace (gg (exch (z u)) (exch (r u))) with (- gg (z u) (r u)) by lra. replace (gg (exch (z u)) (exch (q u))) with (- gg (z u) (q u)) by lra. field. lra.
Qed.
(* conservation *)
Lemma om_const (z q r : R -> nat -> R) A B : Sol z A B -> (forall u, A < u < B -> inv (z u)) -> (forall u, A < u < B -> 0 < z u 6%nat) -> (forall u, A < u < B -> 0 < z u 0%nat /\ 0 < z u 1%nat) ->
  var e z q A B -> var e z r A B -> (forall u, A < u < B -> JJ4 (z u) (q u)) -> (forall u, A < u < B -> JJ4 (z u) (r u)) -> forall s t, A < s < B -> A < t < B -> om (z s) (q s) (r s) = om (z t) (q t) (r t).
Proof.
intros S I P X Vq Vr Jq Jr. set (F := fun u => (aa1 z q u*bb1 e z r u - aa1 z r u*bb1 e z q u) + (aa2 z q u*bb2 e z r u - aa2 z r u*bb2 e z q u)).
assert (Ef : forall u, A < u < B -> F u = 2*om (z u) (q u) (r u)) by (intros u Hu; destruct (X u Hu); apply whole; auto).
assert (Dz : forall u, A < u < B -> is_derive F u 0).
{ intros u Hu. destruct (X u Hu) as (X1 & X2). assert (a1 := daa1 e z q A B S I P Vq Jq u Hu X1). assert (b1 := dbb1 e z q A B S I P Vq Jq u Hu X1 X2). assert (a2 := daa2 e z q A B S I P Vq Jq u Hu X2). assert (b2 := dbb2 e z q A B S I P Vq Jq u Hu X1 X2).
  assert (c1 := daa1 e z r A B S I P Vr Jr u Hu X1). assert (d1 := dbb1 e z r A B S I P Vr Jr u Hu X1 X2). assert (c2 := daa2 e z r A B S I P Vr Jr u Hu X2). assert (d2 := dbb2 e z r A B S I P Vr Jr u Hu X1 X2).
  evar_last; [exact (is_derive_plus _ _ u _ _ (is_derive_minus _ _ u _ _ (is_derive_mult _ _ u _ _ a1 d1 Rmult_comm) (is_derive_mult _ _ u _ _ c1 b1 Rmult_comm)) (is_derive_minus _ _ u _ _ (is_derive_mult _ _ u _ _ a2 d2 Rmult_comm) (is_derive_mult _ _ u _ _ c2 b2 Rmult_comm)))|].
  unfold minus, plus, opp, mult; simpl. unfold mult; simpl. assert (Pu := P u Hu). assert (s0 : rr1 z u + rr2 z u <> 0). { assert (0 < rr1 z u) by (apply pow_lt; now apply Rmult_lt_0_compat). assert (0 < rr2 z u) by (apply pow_lt; now apply Rmult_lt_0_compat). lra. }
  set (k1 := 2/(rr1 z u*(rr1 z u*(rr1 z u*1)))). set (k2 := 2/(rr2 z u*(rr2 z u*(rr2 z u*1)))). set (k3 := 2*e/((rr1 z u+rr2 z u)*((rr1 z u+rr2 z u)*((rr1 z u+rr2 z u)*1)))). ring. }
intros s t Hs Ht. assert (Q := const_fun F A B Dz s t Hs Ht). rewrite (Ef s Hs), (Ef t Ht) in Q. lra.
Qed.
End Omega.
