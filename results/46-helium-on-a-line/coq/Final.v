(* Theorem 1, for every charge Z >= 2 and every energy E < 0. *)
From Coq Require Import Reals ZArith Lra Lia Psatz. From Coquelicot Require Import Coquelicot.
Require Import Statement Atom One Build Scale Bound. Open Scope R_scope.

Section Units.
Variables Z E : R.
Hypothesis HZ : 2 <= Z. Hypothesis HE : E < 0.
Definition kk0 := Z/(-E). Definition nn0 := sqrt (-E)/kk0.
Lemma kp : 0 < kk0. Proof. apply Rdiv_lt_0_compat; lra. Qed.
Lemma np : 0 < nn0. Proof. apply Rdiv_lt_0_compat; [apply sqrt_lt_R0; lra|exact kp]. Qed.
Lemma k2n2 : kk0^2*nn0^2 = -E. Proof. assert (K := kp). unfold nn0. replace (kk0^2*(sqrt (-E)/kk0)^2) with (sqrt (-E)*sqrt (-E)) by (field; lra). apply sqrt_sqrt. lra. Qed.
Lemma k3n2 : kk0^3*nn0^2 = Z. Proof. replace (kk0^3*nn0^2) with (kk0*(kk0^2*nn0^2)) by ring. rewrite k2n2. unfold kk0. field. lra. Qed.
Lemma ee : 0 < 1/Z <= 1/2. Proof. split; [apply Rdiv_lt_0_compat; lra|]. apply Rmult_le_compat_l; [lra|]. apply Rinv_le_contravar; lra. Qed.
Lemma to_atom r1 r2 : motion 1 (1/Z) (-1) r1 r2 -> helium Z E (sc kk0 nn0 r1) (sc kk0 nn0 r2).
Proof.
intros H. assert (Q := motion_scale _ _ _ kk0 nn0 r1 r2 kp (Rgt_not_eq _ _ np) H). rewrite k3n2, k2n2 in Q. unfold helium. replace (1*Z) with Z in Q by ring. replace (1/Z*Z) with 1 in Q by (field; lra). replace (-1*-E) with E in Q by ring. exact Q.
Qed.
Lemma of_atom R1 R2 : helium Z E R1 R2 -> motion 1 (1/Z) (-1) (sc (/kk0) (/nn0) R1) (sc (/kk0) (/nn0) R2).
Proof.
intros H. assert (K := kp). assert (N := np). assert (Q := motion_scale _ _ _ (/kk0) (/nn0) R1 R2 (Rinv_0_lt_compat _ K) (Rgt_not_eq _ _ (Rinv_0_lt_compat _ N)) H).
assert (a : (/kk0)^3*(/nn0)^2 = /Z) by (transitivity (/(kk0^3*nn0^2)); [field; lra|now rewrite k3n2]). assert (b : (/kk0)^2*(/nn0)^2 = /(-E)) by (transitivity (/(kk0^2*nn0^2)); [field; lra|now rewrite k2n2]). rewrite a, b in Q. replace (Z*/Z) with 1 in Q by (field; lra). replace (1*/Z) with (1/Z) in Q by (field; lra). replace (E*/(-E)) with (-1) in Q by (field; lra). exact Q.
Qed.
End Units.

Theorem main : theorem1.
Proof.
intros Z E HZ HE. split; [|split].
- intros R1 R2 H B. assert (B1 := bound_again Z 1 E R1 R2 H ltac:(lra) B). destruct (numbered Z 1 E R1 R2 H B1 (bound_again Z 1 E R2 R1 (motion_swap _ _ _ _ _ H) ltac:(lra) (bound_swap _ _ B))) as (a & b). eexists _, _. split; [exact b|exact a].
- intros c Bo. destruct (some_motion (1/Z) (ee Z HZ) c Bo) as (r1 & r2 & T & Mo & Hi). assert (Mo' := to_atom Z E HZ HE r1 r2 Mo). assert (Hi' := hits_scale c _ _ r1 r2 T (kp Z E HZ HE) (np Z E HZ HE) Hi). eexists _, _, _. split; [exact Mo'|]. split; [|exact Hi']. apply again_bound; [exact (again1 _ _ _ c _ _ _ Mo' Hi' Bo)|exact (again2 _ _ _ c _ _ _ Mo' Hi' Bo)].
- intros c R1 R2 T S1 S2 T' Bo H1 I1 H2 I2. assert (K := kp Z E HZ HE). assert (N := np Z E HZ HE). set (k := kk0 Z E) in *. set (n := nn0 Z E) in *. assert (K' := Rinv_0_lt_compat _ K). assert (N' := Rinv_0_lt_compat _ N).
  destruct (one_motion (1/Z) (ee Z HZ) c Bo _ _ _ _ _ _ (of_atom Z E HZ HE R1 R2 H1) (hits_scale c _ _ R1 R2 T K' N' I1) (of_atom Z E HZ HE S1 S2 H2) (hits_scale c _ _ S1 S2 T' K' N' I2)) as (tau & Q1 & Q2). fold k n in Q1, Q2.
  exists (/n*tau). split.
  + intros t. destruct (Q1 (n*t)) as (a & b). unfold sc in a, b. replace (/n*(n*t+tau)) with (t+/n*tau) in a, b by (field; lra). replace (/n*(n*t)) with t in a, b by (field; lra). split; [apply (Rmult_eq_reg_l (/k)); [exact a|lra]|apply (Rmult_eq_reg_l (/k)); [exact b|lra]].
  + intros j. specialize (Q2 j). apply (Rmult_eq_reg_r (/(/n))); [|apply Rinv_neq_0_compat; lra]. unfold Rdiv in Q2. rewrite Q2. field. lra.
Qed.
Print Assumptions main.
