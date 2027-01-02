(* Variations of a motion, in the regular variables and in the physical ones. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alg. Require Growth Motion. Open Scope R_scope.

Section Var.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation Sol := (sol 8 (V e)).
Notation inv := (inv e).
Definition aaz (z : nat -> R) := z 1%nat^3*z 2%nat - z 0%nat^3*z 3%nat.
Definition ccz (z : nat -> R) := z 2%nat*z 1%nat + z 3%nat*z 0%nat.
Definition daa (z q : nat -> R) := 3*z 1%nat^2*q 1%nat*z 2%nat + z 1%nat^3*q 2%nat - 3*z 0%nat^2*q 0%nat*z 3%nat - z 0%nat^3*q 3%nat.
Definition dcc (z q : nat -> R) := q 2%nat*z 1%nat + z 2%nat*q 1%nat + q 3%nat*z 0%nat + z 3%nat*q 0%nat.
Definition W (z q : nat -> R) (i : nat) : R := match i with
 | 0%nat => q 1%nat*aaz z + z 1%nat*daa z q
 | 1%nat => -(q 0%nat*aaz z + z 0%nat*daa z q)
 | 2%nat => 2*(q 0%nat*z 1%nat^2 + 2*z 0%nat*z 1%nat*q 1%nat)*(z 4%nat + e*z 0%nat^2) + 2*z 0%nat*z 1%nat^2*(q 4%nat + 2*e*z 0%nat*q 0%nat)
 | 3%nat => 2*(q 1%nat*z 0%nat^2 + 2*z 1%nat*z 0%nat*q 0%nat)*(z 5%nat + e*z 1%nat^2) + 2*z 1%nat*z 0%nat^2*(q 5%nat + 2*e*z 1%nat*q 1%nat)
 | 4%nat => 2*(q 0%nat*z 1%nat + z 0%nat*q 1%nat)*(z 4%nat*ccz z + e*z 1%nat*z 2%nat) + 2*z 0%nat*z 1%nat*(q 4%nat*ccz z + z 4%nat*dcc z q + e*(q 1%nat*z 2%nat + z 1%nat*q 2%nat))
 | 5%nat => 2*(q 0%nat*z 1%nat + z 0%nat*q 1%nat)*(z 5%nat*ccz z + e*z 0%nat*z 3%nat) + 2*z 0%nat*z 1%nat*(q 5%nat*ccz z + z 5%nat*dcc z q + e*(q 0%nat*z 3%nat + z 0%nat*q 3%nat))
 | 6%nat => q 6%nat*z 0%nat*z 1%nat*ccz z + z 6%nat*(q 0%nat*z 1%nat + z 0%nat*q 1%nat)*ccz z + z 6%nat*z 0%nat*z 1%nat*dcc z q
 | 7%nat => 6*z 6%nat^2*q 6%nat*(z 0%nat*z 1%nat)^2 + 4*z 6%nat^3*(z 0%nat*z 1%nat)*(q 0%nat*z 1%nat + z 0%nat*q 1%nat)
 | _ => 0 end.
Definition var (z q : R -> nat -> R) A B := forall u, A < u < B -> forall i, (i < 8)%nat -> is_derive (fun u => q u i) u (W (z u) (q u) i).
Lemma var_of (Z z : R -> nat -> R) A B : sol 17 (G 8 (V e)) Z A B -> (forall u, A < u < B -> Z u 16%nat = 0) -> (forall u, A < u < B -> forall i, (i < 8)%nat -> Z u i = z u i) -> var z (fun u i => Z u (i+8)%nat) A B.
Proof.
intros S E0 Ez u Hu i Hi. assert (Q := S u Hu (i+8)%nat ltac:(lia)). rewrite (G2 8 (V e) i Hi) in Q. evar_last; [exact Q|]. specialize (E0 u Hu). specialize (Ez u Hu).
assert (E1 := fun j (Hj : (j < 8)%nat) => Ez j Hj). clear Ez Q S.
do 8 (destruct i as [|i]; [cbn [V du aa cc mm pR W]; unfold aaz, ccz, daa, dcc; cbn [Nat.add]; rewrite E0; rewrite ?(E1 0%nat), ?(E1 1%nat), ?(E1 2%nat), ?(E1 3%nat), ?(E1 4%nat), ?(E1 5%nat), ?(E1 6%nat), ?(E1 7%nat) by lia; ring|]). lia.
Qed.

Lemma W_exch z q i : (i < 8)%nat -> W (exch z) (exch q) i = exch (W z q) i.
Proof. intros Hi. do 8 (destruct i as [|i]; [cbn [W exch]; unfold aaz, ccz, daa, dcc; cbn [exch]; ring|]). lia. Qed.
Lemma exch_var z q A B : var z q A B -> var (fun u => exch (z u)) (fun u => exch (q u)) A B.
Proof. intros S u Hu i Hi. rewrite W_exch by exact Hi. do 8 (destruct i; [cbn [exch]; apply (S u Hu); lia|]). lia. Qed.

(* the variation respects the four relations *)
Definition JJ4 (z q : nat -> R) := z 0%nat*q 0%nat + z 1%nat*q 1%nat = 0 /\ z 2%nat*q 2%nat = q 4%nat*z 0%nat^2 + 2*z 4%nat*z 0%nat*q 0%nat /\ z 3%nat*q 3%nat = q 5%nat*z 1%nat^2 + 2*z 5%nat*z 1%nat*q 1%nat /\ q 4%nat + q 5%nat + 2*z 6%nat*q 6%nat = 0.
Lemma JJ_exch z q : JJ4 z q -> JJ4 (exch z) (exch q). Proof. intros (A & B & C & E). unfold JJ4; cbn [exch]. repeat split; lra. Qed.
Lemma JJ_keep z q A B s t : Sol z A B -> (forall u, A < u < B -> inv (z u)) -> var z q A B -> A < s < B -> A < t < B -> JJ4 (z s) (q s) -> JJ4 (z t) (q t).
Proof.
intros S I Vq Hs Ht (J1 & J2 & J3 & J4).
assert (K1 : forall u, A < u < B -> z u 0%nat*q u 0%nat + z u 1%nat*q u 1%nat = 0).
{ intros u Hu. rewrite <- J1. apply (const_fun (fun u => z u 0%nat*q u 0%nat + z u 1%nat*q u 1%nat) A B); auto. intros v Hv.
  assert (D1 := is_derive_mult _ _ v _ _ (dX1 e z A B v S Hv) (Vq v Hv 0%nat ltac:(lia)) Rmult_comm). assert (D2 := is_derive_mult _ _ v _ _ (dX2 e z A B v S Hv) (Vq v Hv 1%nat ltac:(lia)) Rmult_comm).
  evar_last; [exact (is_derive_plus _ _ v _ _ D1 D2)|]. cbn [W]. unfold plus, mult, aaz, daa; simpl. ring. }
assert (K2 : forall u, A < u < B -> z u 2%nat*q u 2%nat - (q u 4%nat*z u 0%nat^2 + 2*z u 4%nat*z u 0%nat*q u 0%nat) = 0).
{ intros u Hu. transitivity (z s 2%nat*q s 2%nat - (q s 4%nat*z s 0%nat^2 + 2*z s 4%nat*z s 0%nat*q s 0%nat)); [|lra]. apply (const_fun (fun u => z u 2%nat*q u 2%nat - (q u 4%nat*z u 0%nat^2 + 2*z u 4%nat*z u 0%nat*q u 0%nat)) A B); auto. intros v Hv.
  assert (Dx := dX1 e z A B v S Hv). assert (D1 := is_derive_mult _ _ v _ _ (dw1 e z A B v S Hv) (Vq v Hv 2%nat ltac:(lia)) Rmult_comm). assert (D2 := is_derive_mult _ _ v _ _ (Vq v Hv 4%nat ltac:(lia)) (is_derive_pow (fun u => z u 0%nat) 2 v _ Dx) Rmult_comm).
  assert (D3 := is_derive_mult _ _ v _ _ (is_derive_mult _ _ v _ _ (is_derive_scal (fun u => z u 4%nat) v 2 _ (dE1 e z A B v S Hv)) Dx Rmult_comm) (Vq v Hv 0%nat ltac:(lia)) Rmult_comm).
  evar_last; [exact (is_derive_minus _ _ v _ _ D1 (is_derive_plus _ _ v _ _ D2 D3))|]. destruct (I v Hv) as (I1 & _). specialize (K1 v Hv). cbn [W]. unfold minus, plus, opp, mult, scal, aaz, daa, ccz, dcc; simpl.
  transitivity (2*(q v 4%nat*z v 0%nat*z v 1%nat^2*z v 2%nat + z v 4%nat*q v 0%nat*z v 1%nat^2*z v 2%nat + 2*z v 4%nat*z v 0%nat*z v 1%nat*q v 1%nat*z v 2%nat + z v 4%nat*z v 0%nat*z v 1%nat^2*q v 2%nat)*(1-(z v 0%nat^2+z v 1%nat^2)) - 4*z v 4%nat*z v 0%nat*z v 1%nat^2*z v 2%nat*(z v 0%nat*q v 0%nat + z v 1%nat*q v 1%nat)); [unfold mult; simpl; ring|rewrite I1, K1; ring]. }
assert (K3 : forall u, A < u < B -> z u 3%nat*q u 3%nat - (q u 5%nat*z u 1%nat^2 + 2*z u 5%nat*z u 1%nat*q u 1%nat) = 0).
{ intros u Hu. transitivity (z s 3%nat*q s 3%nat - (q s 5%nat*z s 1%nat^2 + 2*z s 5%nat*z s 1%nat*q s 1%nat)); [|lra]. apply (const_fun (fun u => z u 3%nat*q u 3%nat - (q u 5%nat*z u 1%nat^2 + 2*z u 5%nat*z u 1%nat*q u 1%nat)) A B); auto. intros v Hv.
  assert (Dx := dX2 e z A B v S Hv). assert (D1 := is_derive_mult _ _ v _ _ (dw2 e z A B v S Hv) (Vq v Hv 3%nat ltac:(lia)) Rmult_comm). assert (D2 := is_derive_mult _ _ v _ _ (Vq v Hv 5%nat ltac:(lia)) (is_derive_pow (fun u => z u 1%nat) 2 v _ Dx) Rmult_comm).
  assert (D3 := is_derive_mult _ _ v _ _ (is_derive_mult _ _ v _ _ (is_derive_scal (fun u => z u 5%nat) v 2 _ (dE2 e z A B v S Hv)) Dx Rmult_comm) (Vq v Hv 1%nat ltac:(lia)) Rmult_comm).
  evar_last; [exact (is_derive_minus _ _ v _ _ D1 (is_derive_plus _ _ v _ _ D2 D3))|]. destruct (I v Hv) as (I1 & _). specialize (K1 v Hv). cbn [W]. unfold minus, plus, opp, mult, scal, aaz, daa, ccz, dcc; simpl.
  transitivity (2*(q v 5%nat*z v 1%nat*z v 0%nat^2*z v 3%nat + z v 5%nat*q v 1%nat*z v 0%nat^2*z v 3%nat + 2*z v 5%nat*z v 1%nat*z v 0%nat*q v 0%nat*z v 3%nat + z v 5%nat*z v 1%nat*z v 0%nat^2*q v 3%nat)*(1-(z v 0%nat^2+z v 1%nat^2)) - 4*z v 5%nat*z v 1%nat*z v 0%nat^2*z v 3%nat*(z v 0%nat*q v 0%nat + z v 1%nat*q v 1%nat)); [unfold mult; simpl; ring|rewrite I1, K1; ring]. }
assert (K4 : q t 4%nat + q t 5%nat + 2*z t 6%nat*q t 6%nat = 0).
{ apply (zero_any (fun u => q u 4%nat + q u 5%nat + 2*z u 6%nat*q u 6%nat) (fun u => 2*(z u 0%nat*z u 1%nat*(z u 2%nat*z u 1%nat + z u 3%nat*z u 0%nat))) A B) with s; auto.
  - intros v Hv. assert (D1 := is_derive_plus _ _ v _ _ (Vq v Hv 4%nat ltac:(lia)) (Vq v Hv 5%nat ltac:(lia))). assert (D2 := is_derive_mult _ _ v _ _ (is_derive_scal (fun u => z u 6%nat) v 2 _ (drh e z A B v S Hv)) (Vq v Hv 6%nat ltac:(lia)) Rmult_comm).
    evar_last; [exact (is_derive_plus _ _ v _ _ D1 D2)|]. destruct (I v Hv) as (_ & _ & _ & I4). cbn [W]. unfold plus, mult, scal, aaz, daa, ccz, dcc; simpl.
    transitivity (2*(z v 0%nat*z v 1%nat*(z v 2%nat*z v 1%nat + z v 3%nat*z v 0%nat))*(q v 4%nat + q v 5%nat + 2*z v 6%nat*q v 6%nat)
      + 2*((q v 0%nat*z v 1%nat + z v 0%nat*q v 1%nat)*(z v 2%nat*z v 1%nat + z v 3%nat*z v 0%nat) + z v 0%nat*z v 1%nat*(q v 2%nat*z v 1%nat + z v 2%nat*q v 1%nat + q v 3%nat*z v 0%nat + z v 3%nat*q v 0%nat))*(z v 4%nat + z v 5%nat + e + z v 6%nat^2)); [unfold mult; simpl; ring|].
    replace (z v 4%nat + z v 5%nat + e + z v 6%nat^2) with 0 by lra. ring.
  - intros v Hv. assert (Cz : forall i, (i < 8)%nat -> continuous (fun u => z u i) v) by (intros i Hi; now apply (sol_cont 8 (V e) z A B)).
    apply (continuous_scal_r 2 (fun u => z u 0%nat*z u 1%nat*(z u 2%nat*z u 1%nat + z u 3%nat*z u 0%nat))). apply (continuous_mult (fun u => z u 0%nat*z u 1%nat) (fun u => z u 2%nat*z u 1%nat + z u 3%nat*z u 0%nat)).
    + apply (continuous_mult (fun u => z u 0%nat) (fun u => z u 1%nat)); apply Cz; lia.
    + apply (continuous_plus (fun u => z u 2%nat*z u 1%nat) (fun u => z u 3%nat*z u 0%nat)); [apply (continuous_mult (fun u => z u 2%nat) (fun u => z u 1%nat))|apply (continuous_mult (fun u => z u 3%nat) (fun u => z u 0%nat))]; apply Cz; lia. }
split; [now apply K1|]. split; [specialize (K2 t Ht); lra|]. split; [specialize (K3 t Ht); lra|exact K4].
Qed.
End Var.
