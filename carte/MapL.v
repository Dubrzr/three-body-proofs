(* Une case en entiers (unite 1/4096) : etoile, x1, x2, y1, y2. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Poly Pas Trois NewtL CelL. Import ListNotations. Open Scope R_scope.
Definition etoile (k:nat) := (k = 1 \/ k = 2 \/ k = 3)%nat.
Definition uni (z:Z) : BigZ.t := BigZ.of_Z (z*2^43).
Definition bonne (k:nat) (x1 x2 y1 y2:Z) := etoile k /\ (0<y1)%Z /\ exists a, cellL k 8 (uni (x1+x2)) (uni (x2-x1)) (uni (y1+y2)) (uni (y2-y1)) a = true.
Lemma uni_ok z : iz (uni z)*8192 = IZR z*u1.
Proof. unfold uni. rewrite BigZ.spec_of_Z, mult_IZR. replace u1 with (IZR (2^56)) by (unfold u1; f_equal; vm_compute; reflexivity). replace (IZR (2^56)) with (IZR (2^43)*8192) by (rewrite <- mult_IZR; f_equal). ring. Qed.
Theorem bonne_ok k x1 x2 y1 y2 : bonne k x1 x2 y1 y2 -> forall m A x y, A<0 -> (forall B, newton m A B) -> part_de m x y -> IZR x1/4096<=x<=IZR x2/4096 -> IZR y1/4096<=y<=IZR y2/4096 -> part m k.
Proof. intros [Hk [y0 [a E]]] m A x y A0 NI Hd Hx Hy. pose proof u1p as U. assert (y0': 0<IZR y1) by now apply IZR_lt.
 apply (cellL_ok k 8 _ _ _ _ a Hk E m A x y A0 NI Hd). lra.
 - pose proof (uni_ok (x1+x2)) as a1. pose proof (uni_ok (x2-x1)) as a2. rewrite plus_IZR in a1. rewrite minus_IZR in a2. apply Rabs_le. split; apply Rmult_le_reg_r with 8192; try lra; ring_simplify; nra.
 - pose proof (uni_ok (y1+y2)) as a1. pose proof (uni_ok (y2-y1)) as a2. rewrite plus_IZR in a1. rewrite minus_IZR in a2. apply Rabs_le. split; apply Rmult_le_reg_r with 8192; try lra; ring_simplify; nra. Qed.
