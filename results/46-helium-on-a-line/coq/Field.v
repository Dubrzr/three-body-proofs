(* The equations of helium on a line, in variables which are regular when one electron hits the nucleus.
   r_i = (rh X_i)^2 : distance of the electron i to the nucleus, X1^2 + X2^2 = 1 ; w_i = rh X_i p_i, p_i = speed ; E_i = rh^2 e_i, e_i = p_i^2/2 - 1/r_i ;
   t : the time ; the derivatives are with respect to another time u, dt/du = 2 rh^3 X1^2 X2^2. The total energy is -1. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff. Open Scope R_scope.

(* a solution of f' = g f keeps its sign *)
Lemma const_fun (f : R -> R) A B : (forall u, A < u < B -> is_derive f u 0) -> forall s t, A < s < B -> A < t < B -> f s = f t.
Proof.
intros D. assert (H : forall s t, A < s < B -> A < t < B -> s < t -> f s = f t).
{ intros s t Hs Ht L. destruct (MVT_gen f s t (fun _ => 0)) as (c & _ & E).
  - intros x Hx. rewrite Rmin_left, Rmax_right in Hx by lra. apply D. lra.
  - intros x Hx. rewrite Rmin_left, Rmax_right in Hx by lra. apply continuity_pt_filterlim. apply (ex_derive_continuous f). eexists. apply D. lra.
  - lra. }
intros s t Hs Ht. destruct (Rtotal_order s t) as [L|[->|L]]; [now apply H|reflexivity|symmetry; now apply H].
Qed.
Lemma zero_fun (f g : R -> R) a b : a <= b -> (forall u, a <= u <= b -> is_derive f u (g u*f u)) -> (forall u, a <= u <= b -> continuous g u) -> f a = 0 -> f b = 0.
Proof.
intros ab D Cg Z. destruct (maj1 g a b ab Cg) as (C & C0 & HC).
assert (L : (fun u => f u^2) b <= (fun u => f u^2) a*exp (2*C*(b-a))).
{ apply (growth_exp (fun u => f u^2) (fun u => 2*g u*f u^2)); [exact ab| |].
  - intros u Hu. evar_last; [apply (is_derive_pow f 2 u _ (D u Hu))|simpl; ring].
  - intros u Hu. specialize (HC u Hu). apply Rabs_le_between in HC. apply Rmult_le_compat_r; [apply pow2_ge_0|lra]. }
cbv beta in L. rewrite Z in L. replace (0^2*exp (2*C*(b-a))) with 0 in L by ring. assert (P := pow2_ge_0 (f b)). nra.
Qed.
Lemma zero_any (f g : R -> R) A B : (forall u, A < u < B -> is_derive f u (g u*f u)) -> (forall u, A < u < B -> continuous g u) -> forall s t, A < s < B -> A < t < B -> f s = 0 -> f t = 0.
Proof.
intros Df Cg s u Hs Hu Z. destruct (Rle_dec s u) as [L|L].
- apply (zero_fun f g s u L); [intros v Hv; apply Df; lra|intros v Hv; apply Cg; lra|exact Z].
- assert (Q := zero_fun (fun v => f (-v)) (fun v => - g (-v)) (-s) (-u) ltac:(lra)). cbv beta in Q. rewrite !Ropp_involutive in Q. apply Q; [| |exact Z].
  + intros v Hv. evar_last; [apply (is_derive_comp f (fun v => -v)); [apply Df; lra|auto_derive; [exact I|reflexivity]]|]. match goal with |- scal ?a ?b = ?c => change (a*b = c) end. ring.
  + intros v Hv. apply (continuous_opp (fun v => g (-v))). apply (continuous_comp (fun v => -v) g); [apply (ex_derive_continuous (fun v : R => -v)); auto_derive; exact I|apply Cg; lra].
Qed.
Lemma pos_any (f g : R -> R) A B : (forall u, A < u < B -> is_derive f u (g u*f u)) -> (forall u, A < u < B -> continuous g u) -> forall s t, A < s < B -> A < t < B -> 0 < f s -> 0 < f t.
Proof.
intros Df Cg s t Hs Ht P. destruct (Rlt_dec 0 (f t)) as [H|H]; [exact H|exfalso].
assert (Cf : forall u, A < u < B -> continuity_pt f u) by (intros u Hu; apply continuity_pt_filterlim; apply (ex_derive_continuous f); eexists; now apply Df).
assert (Z : exists c, A < c < B /\ f c = 0).
{ destruct (Req_dec (f t) 0) as [E|E]; [now exists t|]. destruct (Rtotal_order s t) as [L|[->|L]]; [|lra|].
  - destruct (IVT_interv (fun u => - f u) s t) as (c & Hc & E'); [intros u Hu; apply continuity_pt_opp; apply Cf; lra|exact L|lra|lra|]. exists c. split; lra.
  - destruct (IVT_interv f t s) as (c & Hc & E'); [intros u Hu; apply Cf; lra|exact L|lra|lra|]. exists c. split; [lra|exact E']. }
destruct Z as (c & Hc & Zc). assert (Q := zero_any f g A B Df Cg c s Hc Hs Zc). lra.
Qed.

Section Field.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Definition aa := Mi (Ti (Ti (Ti (Va 1) (Va 1)) (Va 1)) (Va 2)) (Ti (Ti (Ti (Va 0) (Va 0)) (Va 0)) (Va 3)). (* X2^3 w1 - X1^3 w2 *)
Definition cc := Pl (Ti (Va 2) (Va 1)) (Ti (Va 3) (Va 0)). (* w1 X2 + w2 X1 *)
Definition mm := Ti (Ti (Va 0) (Va 1)) cc.
Definition V (i : nat) : pol := match i with
 | 0%nat => Ti (Va 1) aa
 | 1%nat => Ti (Co (-1)) (Ti (Va 0) aa)
 | 2%nat => Ti (Co 2) (Ti (Ti (Va 0) (Ti (Va 1) (Va 1))) (Pl (Va 4) (Ti (Co e) (Ti (Va 0) (Va 0)))))
 | 3%nat => Ti (Co 2) (Ti (Ti (Va 1) (Ti (Va 0) (Va 0))) (Pl (Va 5) (Ti (Co e) (Ti (Va 1) (Va 1)))))
 | 4%nat => Ti (Co 2) (Pl (Ti (Va 4) mm) (Ti (Co e) (Ti (Ti (Va 0) (Ti (Va 1) (Va 1))) (Va 2))))
 | 5%nat => Ti (Co 2) (Pl (Ti (Va 5) mm) (Ti (Co e) (Ti (Ti (Va 1) (Ti (Va 0) (Va 0))) (Va 3))))
 | 6%nat => Ti (Va 6) mm
 | 7%nat => Ti (Co 2) (Ti (Ti (Va 6) (Ti (Va 6) (Va 6))) (Ti (Ti (Va 0) (Va 1)) (Ti (Va 0) (Va 1))))
 | _ => Co 0 end.
Lemma OV i : (i < 8)%nat -> okv 8 (V i). Proof. intros _. do 8 (destruct i; [cbn; lia|]). exact I. Qed.
Notation Sol := (sol 8 V).

(* the derivatives of a solution *)
Section Der.
Variables (z : R -> nat -> R) (A B u : R).
Hypothesis S : Sol z A B. Hypothesis Hu : A < u < B.
Notation X1 := (z u 0%nat). Notation X2 := (z u 1%nat). Notation w1 := (z u 2%nat). Notation w2 := (z u 3%nat). Notation E1 := (z u 4%nat). Notation E2 := (z u 5%nat). Notation rh := (z u 6%nat).
Lemma dX1 : is_derive (fun u => z u 0%nat) u (X2*(X2^3*w1 - X1^3*w2)). Proof. evar_last; [apply (S u Hu 0%nat); lia|simpl; ring]. Qed.
Lemma dX2 : is_derive (fun u => z u 1%nat) u (-(X1*(X2^3*w1 - X1^3*w2))). Proof. evar_last; [apply (S u Hu 1%nat); lia|simpl; ring]. Qed.
Lemma dw1 : is_derive (fun u => z u 2%nat) u (2*X1*X2^2*(E1 + e*X1^2)). Proof. evar_last; [apply (S u Hu 2%nat); lia|simpl; ring]. Qed.
Lemma dw2 : is_derive (fun u => z u 3%nat) u (2*X2*X1^2*(E2 + e*X2^2)). Proof. evar_last; [apply (S u Hu 3%nat); lia|simpl; ring]. Qed.
Lemma dE1 : is_derive (fun u => z u 4%nat) u (2*X1*X2*(E1*(w1*X2 + w2*X1) + e*X2*w1)). Proof. evar_last; [apply (S u Hu 4%nat); lia|simpl; ring]. Qed.
Lemma dE2 : is_derive (fun u => z u 5%nat) u (2*X1*X2*(E2*(w1*X2 + w2*X1) + e*X1*w2)). Proof. evar_last; [apply (S u Hu 5%nat); lia|simpl; ring]. Qed.
Lemma drh : is_derive (fun u => z u 6%nat) u (rh*(X1*X2*(w1*X2 + w2*X1))). Proof. evar_last; [apply (S u Hu 6%nat); lia|simpl; ring]. Qed.
Lemma dt : is_derive (fun u => z u 7%nat) u (2*rh^3*(X1*X2)^2). Proof. evar_last; [apply (S u Hu 7%nat); lia|simpl; ring]. Qed.
End Der.

(* ---------- symmetries ---------- *)
Definition exch (z : nat -> R) (i : nat) : R := match i with 0%nat => z 1%nat | 1%nat => z 0%nat | 2%nat => z 3%nat | 3%nat => z 2%nat | 4%nat => z 5%nat | 5%nat => z 4%nat | _ => z i end.
Lemma exch_sol z A B : Sol z A B -> Sol (fun u => exch (z u)) A B.
Proof. intros S u Hu i Hi. do 8 (destruct i; [evar_last; [apply (S u Hu); lia|simpl; ring]|]). lia. Qed.
Definition flip (z : nat -> R) (i : nat) : R := match i with 0%nat => - z 0%nat | 2%nat => - z 2%nat | _ => z i end.
Lemma flip_sol z A B : Sol z A B -> Sol (fun u => flip (z u)) A B.
Proof.
intros S u Hu i Hi. destruct i as [|[|[|[|[|[|[|[|]]]]]]]]; [| | | | | | | |lia]; cbn [flip].
- evar_last; [apply (is_derive_opp (fun u => z u 0%nat)); apply (S u Hu); lia|simpl; unfold opp; simpl; ring]. - evar_last; [apply (S u Hu); lia|simpl; ring].
- evar_last; [apply (is_derive_opp (fun u => z u 2%nat)); apply (S u Hu); lia|simpl; unfold opp; simpl; ring]. - evar_last; [apply (S u Hu); lia|simpl; ring].
- evar_last; [apply (S u Hu); lia|simpl; ring]. - evar_last; [apply (S u Hu); lia|simpl; ring]. - evar_last; [apply (S u Hu); lia|simpl; ring]. - evar_last; [apply (S u Hu); lia|simpl; ring].
Qed.
(* time reversal around the time T ; the clock t is counted from the end *)
Definition back (z : nat -> R) (c : R) (i : nat) : R := match i with 2%nat => - z 2%nat | 3%nat => - z 3%nat | 7%nat => c - z 7%nat | _ => z i end.
Lemma back_sol z A B T c : Sol z A B -> Sol (fun u => back (z (T-u)) c) (T-B) (T-A).
Proof.
intros S u Hu i Hi. assert (D : is_derive (fun u => T-u) u (-1)) by (auto_derive; [exact I|ring]).
assert (C : forall j, (j < 8)%nat -> is_derive (fun u => z (T-u) j) u (- pR (V j) (z (T-u)))).
{ intros j Hj. evar_last; [apply (is_derive_comp (fun u => z u j) (fun u => T-u)); [apply (S (T-u)); [lra|exact Hj]|exact D]|]. match goal with |- scal ?a ?b = ?c => change (a*b = c) end. ring. }
destruct i as [|[|[|[|[|[|[|[|]]]]]]]]; [| | | | | | | |lia]; cbn [back].
- evar_last; [apply C; lia|simpl; ring]. - evar_last; [apply C; lia|simpl; ring].
- evar_last; [apply (is_derive_opp (fun u => z (T-u) 2%nat)); apply C; lia|simpl; unfold opp; simpl; ring]. - evar_last; [apply (is_derive_opp (fun u => z (T-u) 3%nat)); apply C; lia|simpl; unfold opp; simpl; ring].
- evar_last; [apply C; lia|simpl; ring]. - evar_last; [apply C; lia|simpl; ring]. - evar_last; [apply C; lia|simpl; ring].
- evar_last; [apply (is_derive_minus (fun _ => c) (fun u => z (T-u) 7%nat)); [apply @is_derive_const|apply C; lia]|simpl; unfold minus, plus, opp, zero; simpl; ring].
Qed.

(* ---------- invariants ---------- *)
Definition inv (z : nat -> R) : Prop := z 0%nat^2 + z 1%nat^2 = 1 /\ z 2%nat^2 = 2 + 2*z 4%nat*z 0%nat^2 /\ z 3%nat^2 = 2 + 2*z 5%nat*z 1%nat^2 /\ z 4%nat + z 5%nat + e = - z 6%nat^2.
Lemma inv_keep z A B s t : Sol z A B -> A < s < B -> A < t < B -> inv (z s) -> inv (z t).
Proof.
intros S Hs Ht (I1 & I2 & I3 & I4).
assert (J1 : forall u, A < u < B -> z u 0%nat^2 + z u 1%nat^2 = 1).
{ intros u Hu. rewrite <- I1. apply (const_fun (fun u => z u 0%nat^2 + z u 1%nat^2) A B); auto. intros v Hv. assert (D1 := dX1 z A B v S Hv). assert (D2 := dX2 z A B v S Hv).
  evar_last; [apply (is_derive_plus (fun u => z u 0%nat^2) (fun u => z u 1%nat^2)); [apply (is_derive_pow _ 2 v _ D1)|apply (is_derive_pow _ 2 v _ D2)]|unfold plus; simpl; ring]. }
assert (J2 : forall u, A < u < B -> z u 2%nat^2 - 2*z u 4%nat*z u 0%nat^2 = 2).
{ intros u Hu. transitivity (z s 2%nat^2 - 2*z s 4%nat*z s 0%nat^2); [|rewrite I2; ring]. apply (const_fun (fun u => z u 2%nat^2 - 2*z u 4%nat*z u 0%nat^2) A B); auto. intros v Hv.
  assert (D1 := dX1 z A B v S Hv). assert (D2 := dw1 z A B v S Hv). assert (D3 := dE1 z A B v S Hv). specialize (J1 v Hv).
  evar_last; [apply (is_derive_minus (fun u => z u 2%nat^2) (fun u => 2*z u 4%nat*z u 0%nat^2)); [apply (is_derive_pow _ 2 v _ D2)|apply (is_derive_mult (fun u => 2*z u 4%nat) (fun u => z u 0%nat^2)); [apply (is_derive_scal (fun u => z u 4%nat)); exact D3|apply (is_derive_pow _ 2 v _ D1)|intros; apply Rmult_comm]]|].
  transitivity (4*z v 4%nat*z v 0%nat*z v 1%nat^2*z v 2%nat*(1 - (z v 0%nat^2 + z v 1%nat^2))); [unfold minus, plus, opp, mult; simpl; ring|rewrite J1; ring]. }
assert (J3 : forall u, A < u < B -> z u 3%nat^2 - 2*z u 5%nat*z u 1%nat^2 = 2).
{ intros u Hu. transitivity (z s 3%nat^2 - 2*z s 5%nat*z s 1%nat^2); [|rewrite I3; ring]. apply (const_fun (fun u => z u 3%nat^2 - 2*z u 5%nat*z u 1%nat^2) A B); auto. intros v Hv.
  assert (D1 := dX2 z A B v S Hv). assert (D2 := dw2 z A B v S Hv). assert (D3 := dE2 z A B v S Hv). specialize (J1 v Hv).
  evar_last; [apply (is_derive_minus (fun u => z u 3%nat^2) (fun u => 2*z u 5%nat*z u 1%nat^2)); [apply (is_derive_pow _ 2 v _ D2)|apply (is_derive_mult (fun u => 2*z u 5%nat) (fun u => z u 1%nat^2)); [apply (is_derive_scal (fun u => z u 5%nat)); exact D3|apply (is_derive_pow _ 2 v _ D1)|intros; apply Rmult_comm]]|].
  transitivity (4*z v 5%nat*z v 1%nat*z v 0%nat^2*z v 3%nat*(1 - (z v 0%nat^2 + z v 1%nat^2))); [unfold minus, plus, opp, mult; simpl; ring|rewrite J1; ring]. }
assert (J4 : forall u, A < u < B -> z u 4%nat + z u 5%nat + e + z u 6%nat^2 = 0).
{ set (f := fun u => z u 4%nat + z u 5%nat + e + z u 6%nat^2). set (g := fun u => 2*(z u 0%nat*z u 1%nat*(z u 2%nat*z u 1%nat + z u 3%nat*z u 0%nat))).
  assert (Df : forall v, A < v < B -> is_derive f v (g v*f v)).
  { intros v Hv. assert (D1 := dE1 z A B v S Hv). assert (D2 := dE2 z A B v S Hv). assert (D3 := drh z A B v S Hv). unfold f, g.
    evar_last; [apply (is_derive_plus (fun u => z u 4%nat + z u 5%nat + e) (fun u => z u 6%nat^2)); [apply (is_derive_plus (fun u => z u 4%nat + z u 5%nat) (fun _ => e)); [apply (is_derive_plus (fun u => z u 4%nat) (fun u => z u 5%nat)); eassumption|apply @is_derive_const]|apply (is_derive_pow _ 2 v _ D3)]|].
    unfold plus, zero; simpl. ring. }
  assert (Cg : forall v, A < v < B -> continuous g v).
  { intros v Hv. assert (Cz : forall i, (i < 8)%nat -> continuous (fun u => z u i) v) by (intros i Hi; now apply (sol_cont 8 V z A B)).
    unfold g. apply (continuous_scal_r 2 (fun u => z u 0%nat*z u 1%nat*(z u 2%nat*z u 1%nat + z u 3%nat*z u 0%nat))). apply (continuous_mult (fun u => z u 0%nat*z u 1%nat) (fun u => z u 2%nat*z u 1%nat + z u 3%nat*z u 0%nat)).
    - apply (continuous_mult (fun u => z u 0%nat) (fun u => z u 1%nat)); apply Cz; lia.
    - apply (continuous_plus (fun u => z u 2%nat*z u 1%nat) (fun u => z u 3%nat*z u 0%nat)); [apply (continuous_mult (fun u => z u 2%nat) (fun u => z u 1%nat))|apply (continuous_mult (fun u => z u 3%nat) (fun u => z u 0%nat))]; apply Cz; lia. }
  assert (Z : f s = 0) by (unfold f; lra). intros u Hu. exact (zero_any f g A B Df Cg s u Hs Hu Z). }
split; [now apply J1|]. split; [specialize (J2 t Ht); lra|]. split; [specialize (J3 t Ht); lra|]. specialize (J4 t Ht). lra.
Qed.
End Field.
