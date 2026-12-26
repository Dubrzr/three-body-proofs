(* Une case acceptee par le calcul ne contient le depart d'aucun douzieme de huit. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot ProgH Huit1 Huit3 Huit4 Huit5 Huit6 Huit7 Huit8. Require Statement9. Import ListNotations. Open Scope R_scope.
Definition dans_case (k:cas) (p la:R) := exists u0 u1, Rabs u0<=1 /\ Rabs u1<=1 /\ p = (iz (cp k)+iz (dp_ k)*u0)/Poly.u1 /\ la = (iz (cl k)+iz (dl_ k)*u1)/Poly.u1.
Theorem case_vide m A B T k : Statement9.eight_arc m A B T -> essai k = true -> dans_case k (pA m) (qA m*qA m) -> False.
Proof. intros H E [u0 [u1 [b0 [b1 [Ep El]]]]]. pose proof (RR0 m A B T H) as R0. destruct (aT m A B T H) as [a0 [t0 tb]].
 assert (h1: A/RA m<0) by (unfold Rdiv; replace 0 with (0*/RA m) by ring; apply Rmult_lt_compat_r; [now apply Rinv_0_lt_compat|exact a0]). assert (h2: T/RA m<B/RA m) by (unfold Rdiv; apply Rmult_lt_compat_r; [now apply Rinv_0_lt_compat|exact tb]). assert (h3: 0<T/RA m) by (now apply Rdiv_lt_0_compat).
 apply (essai_ok _ _ _ _ u0 u1 (ar_sol m A B T H) h1 h2 b0 b1 (ar_dpT m A B T H) (ar_neg m A B T H) (ar_sym m A B T H) k h3 E).
 intros i Hi. rewrite (ar_z0 m A B T H i Hi). unfold depart. rewrite <- Ep,<- El. reflexivity. Qed.
