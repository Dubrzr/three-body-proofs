(* Les lemmes de Loin.v, pour le mouvement issu d'un depart. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Outils Topo1 Phy Loin. Open Scope R_scope.
Section O.
Variable x : vec. Hypothesis I : Inv x.
Definition cr t := mv x t 0%nat. Definition cp_ t := mv x t 1%nat. Definition cz t := mv x t 2%nat. Definition cw t := mv x t 3%nat. Definition cu t := mv x t 4%nat. Definition ck t := mv x t 5%nat. Definition cth t := mv x t 6%nat. Definition cT t := mv x t 7%nat.
Lemma Dcr t : is_derive cr t (2*cr t*cp_ t). Proof. exact (mv_d x t 0%nat I ltac:(lia)). Qed.
Lemma Dcp t : is_derive cp_ t (2*cu t^2-2*cu t-8*cr t^2*ck t^3). Proof. exact (mv_d x t 1%nat I ltac:(lia)). Qed.
Lemma Dcz t : is_derive cz t (2*cr t*cw t). Proof. exact (mv_d x t 2%nat I ltac:(lia)). Qed.
Lemma Dcw t : is_derive cw t (-24*cr t*cz t*ck t^3). Proof. exact (mv_d x t 3%nat I ltac:(lia)). Qed.
Lemma Dcu t : is_derive cu t (-2*cp_ t*cu t). Proof. exact (mv_d x t 4%nat I ltac:(lia)). Qed.
Lemma Dck t : is_derive ck t (-2*cr t*ck t^3*(cr t*cp_ t+cz t*cw t)). Proof. exact (mv_d x t 5%nat I ltac:(lia)). Qed.
Lemma Dcth t : is_derive cth t (2*cu t). Proof. exact (mv_d x t 6%nat I ltac:(lia)). Qed.
Lemma DcT t : is_derive cT t (4*cr t). Proof. exact (mv_d x t 7%nat I ltac:(lia)). Qed.
Lemma Iv_ t : cr t*cu t = 1 /\ 0<cr t /\ 0<ck t /\ ck t^2*(cr t^2+cz t^2) = 1 /\ cp_ t^2/2+cu t^2/2-cu t+cw t^2/6-4*ck t = -1/8. Proof. exact (mv_I x t I). Qed.
Lemma Bn_ t : 1/40<=cu t<=10 /\ 1/10<=cr t<=40 /\ -5<=cp_ t<=5 /\ -9<=cw t<=9 /\ 0<ck t<=cu t. Proof. exact (bornes (mv x t) (mv_I x t I)). Qed.
End O.
