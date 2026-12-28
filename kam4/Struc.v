(* Structure du champ prolonge : lineaire en le coefficient de plus haut ordre. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot. Require Import Gen1 Gen2 Gen5 Prog2 Boule2 Champ2 Prog3 Jets Jets2 Champ3. Import ListNotations. Open Scope R_scope.
Definition eJ (x a b c:vec) : env jt := fun i _ => Jt (x i) (a i) (b i) (c i).
Definition FJ (k:nat) (x a b c:vec) (i:nat) : R := jc k (evJ p_base (eJ x a b c) (oo o_base i) false).
Definition o_ : vec := fun _ => 0.
Lemma FJ0 x a b c i : (i<11)%nat -> FJ 0 x a b c i = F x i. Proof. intro H. cas i 11%nat; try lia; reflexivity. Qed.
Ltac dep := cbv [FJ jc evJ ev p_base o_base oo nth opA cs eJ jad jsu jmu jfa j0 j1 j2 j3 L F Fa_ Fb_ pr dG3 dG2 dG1 G3 G2 G1 dq3 dq2 dq1 q3 q2 q1 s3 s2 s1 X1 Y1 U1 V1 facR o_].
Lemma FJ1 x a b c i : (i<11)%nat -> FJ 1 x a b c i = L x x a i. Proof. intro H. cas i 11%nat; try lia; dep; try change R0 with 0; ring. Qed.
Lemma FJ2 x a b c i : (i<11)%nat -> FJ 2 x a b c i = L x x b i+FJ 2 x a o_ o_ i. Proof. intro H. cas i 11%nat; try lia; dep; try change R0 with 0; ring. Qed.
Lemma FJ3 x a b c i : (i<11)%nat -> FJ 3 x a b c i = L x x c i+FJ 3 x a b o_ i. Proof. intro H. cas i 11%nat; try lia; dep; try change R0 with 0; ring. Qed.
